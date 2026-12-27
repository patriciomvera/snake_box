import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2546963 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (lf 32438747488267) (lf 58829979639883) (lf 1630362445917470794)) (node (node (lf 9961593089371192508422) (lf 11678277678) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 35737416622097) (lf 101553901350691461298487368) (lf 134706483601589)) (node (node (lf 3691175943) (lf 113262583201856) (lf 3691175943) (lf 3691175943)) (lf 1396146674501828630) (lf 729173) (lf 3244321)) (node (lf 10625756967207516209168) (lf 864795044787683500) (lf 53332287299617) (lf 3490127))) (node (node (node (lf 4765048839) (lf 9664118800) (lf 4765048839) (lf 4765048839)) (lf 8633913991695816810658) (lf 1053962173398212746) (lf 68726792478765)) (node (node (lf 13892968591) (lf 15436374118) (lf 13892968591) (lf 13892968591)) (lf 132504104607919) (lf 132506252353681) (lf 14020102025498824769596)) (node (node (lf 10537361547) (lf 1015875) (lf 10537361547) (lf 10537361547)) (lf 4362543129) (lf 15034163400) (lf 3359023)) (node (lf 1876137) (lf 106115490054320) (lf 133606435250403) (lf 3490139))) (node (node (node (lf 109962438189190) (lf 442392) (lf 109962438189190) (lf 109962438189190)) (lf 11611234445) (lf 14832738445) (lf 13577380161132188794928)) (node (node (lf 936828446616682632) (lf 11677769774) (lf 936828446616682632) (lf 936828446616682632)) (lf 32439284424723) (lf 119860996235410) (lf 3195139)) (node (node (lf 51129505521691) (lf 133055537627226) (lf 51129505521691) (lf 51129505521691)) (lf 103916399583387) (lf 1810525) (lf 3522871)) (node (lf 96218610196615) (lf 1876181) (lf 1612345848116297798) (lf 3309929))) (node (node (node (lf 13624500363) (lf 95667980976156) (lf 13624500363) (lf 13624500363)) (lf 97318524510375) (lf 113813011087502) (lf 1666395090623021106)) (node (node (lf 12013756563) (lf 15704342582) (lf 12013756563) (lf 12013756563)) (lf 3825639445) (lf 16443416725) (lf 3211535)) (node (node (lf 10335993998) (lf 16242221170) (lf 10335993998) (lf 10335993998)) (lf 68723570860077) (lf 121510733455517) (lf 3547567)) (node (lf 89464347826477860678582280) (lf 7047028807) (lf 7047274569) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (lf 90068884478223274941366282) (lf 99740291179273090748661770) (lf 130307900334283)) (node (node (lf 9731956871) (lf 12483584058) (lf 9731956871) (lf 9731956871)) (lf 35737416572945) (lf 114912858316945) (lf 7852597337)) (node (node (lf 48929945346057) (lf 15369502784) (lf 48929945346057) (lf 48929945346057)) (lf 35737953558581) (lf 729161) (lf 3260709)) (node (lf 811043) (lf 864795044384964764) (lf 106390194929471083827036192) (lf 3162451))) (node (node (node (lf 13355786375) (lf 119856431841296) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 7315497035) (lf 110016382146554406048989228)) (node (node (lf 26939175854089) (lf 16107462768) (lf 26939175854089) (lf 26939175854089)) (lf 106114751733905) (lf 8855446076609772716176) (lf 1056893)) (node (node (lf 120407060603027) (lf 15369617486) (lf 120407060603027) (lf 120407060603027)) (lf 12886417576) (lf 12765570287955625001034) (lf 3506479)) (node (lf 1026919682631073954) (lf 106115490054320) (lf 1876069) (lf 3440993))) (node (node (node (lf 5033287691) (lf 13825064984) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 12322848423588720623686) (lf 132507057660081)) (node (node (lf 1204243) (lf 131953073193006) (lf 1204243) (lf 1204243)) (lf 92487031319405306755432466) (lf 6241820755) (lf 3326211)) (node (node (lf 85837127663781805736280084) (lf 126458870415456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103366643826842) (lf 53332555816989) (lf 3473723)) (node (lf 8486285992611741450374) (lf 6912811079) (lf 128108608643239) (lf 3457387))) (node (node (node (lf 9887797121270329483274) (lf 10469531676) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 792729753094504590) (lf 44535523155985) (lf 16309313747)) (node (node (lf 15944596496403) (lf 105565599039546) (lf 15944596496403) (lf 15944596496403)) (lf 12416622771) (lf 6376071191) (lf 3195157)) (node (node (lf 10335993998) (lf 131956831289446) (lf 10335993998) (lf 10335993998)) (lf 68723839311917) (lf 1008927827197329612) (lf 3260741)) (node (lf 15637749927) (lf 99135754527527676485877768) (lf 108807456308923179341512744) (lf 3342709)))) (node (node (node (node (lf 89070240874630) (lf 3441023) (lf 89070240874630) (lf 89070240874630)) (lf 129204361732267) (lf 129207314784459) (lf 129758144512202)) (node (node (lf 13892722831) (lf 13825761358) (lf 13892722831) (lf 13892722831)) (lf 91882494582086001678942224) (lf 132506252353743) (lf 1693423836420964408)) (node (node (lf 1269787) (lf 133053792796736) (lf 1269787) (lf 1269787)) (lf 35737953558553) (lf 53332287332377) (lf 3211559)) (node (lf 1859747) (lf 35737953509409) (lf 15101296856) (lf 3342675))) (node (node (node (lf 11208417415) (lf 128652524994576) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 7315628109) (lf 1067481769849749676)) (node (node (lf 44533509398537) (lf 1335420) (lf 44533509398537) (lf 44533509398537)) (lf 7084346957107568115856) (lf 7718264915) (lf 1056881)) (node (node (lf 12550627467) (lf 133054732320846) (lf 12550627467) (lf 12550627467)) (lf 33539064422427) (lf 121510733439179) (lf 3277107)) (node (lf 56628540153895) (lf 811075) (lf 958565) (lf 3309923))) (node (node (node (lf 9597722763) (lf 1875992) (lf 9597722763) (lf 9597722763)) (lf 1433647) (lf 114912858300615) (lf 132506990543024)) (node (node (lf 5570224147) (lf 12885426230) (lf 5570224147) (lf 5570224147)) (lf 837768498751226002) (lf 7852499029) (lf 3482023)) (node (node (lf 121508719730829) (lf 15033401440) (lf 121508719730829) (lf 121508719730829)) (lf 1548349) (lf 68725987057749) (lf 3326269)) (node (lf 3288670247) (lf 98531217785703672605851654) (lf 15504007367) (lf 3375473))) (node (node (node (lf 918828892453707914) (lf 10469810204) (lf 918828892453707914) (lf 918828892453707914)) (lf 96218677297294) (lf 62128917192783) (lf 1099011914909499570)) (node (node (lf 99516339626131) (lf 12483076154) (lf 99516339626131) (lf 99516339626131)) (lf 16443187381) (lf 6375923735) (lf 3424537)) (node (node (lf 35736342732817) (lf 133056611369066) (lf 35736342732817) (lf 35736342732817)) (lf 95507501207548606221221916) (lf 794719) (lf 3211591)) (node (lf 12416524425) (lf 13490512009) (lf 1080992019110461608) (lf 3424633)))) (node (node (node (node (lf 1543626759) (lf 9663873040) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 129207314768011) (lf 129207784521898)) (node (node (lf 113811198697611) (lf 15033720928) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783081) (lf 123709085556881) (lf 68727329366077)) (node (node (lf 50031738707987) (lf 15033172035) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 6510288921) (lf 3244331)) (node (lf 1417379) (lf 11806492703664571285536) (lf 63229100089443) (lf 3539287))) (node (node (node (lf 22541666230281) (lf 10469212184) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 14832771277) (lf 62129722695729)) (node (node (lf 114908697059469) (lf 11677491246) (lf 114908697059469) (lf 114908697059469)) (lf 1466419) (lf 133605361361107) (lf 8657969217)) (node (node (lf 120409073868939) (lf 15369715802) (lf 120409073868939) (lf 120409073868939)) (lf 1414163272302936090) (lf 990912328639266970) (lf 3408183)) (node (lf 56628540137479) (lf 1745097) (lf 2007269) (lf 3457383))) (node (node (node (lf 11476787339) (lf 16241279000) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417126) (lf 114363102478534) (lf 64329148424243)) (node (node (lf 12013707411) (lf 15033172022) (lf 12013707411) (lf 12013707411)) (lf 3825639475) (lf 14832836821) (lf 3522823)) (node (node (lf 990895282651873420) (lf 15705350250) (lf 990895282651873420) (lf 990895282651873420)) (lf 68723839311931) (lf 68725718491165) (lf 3440961)) (node (lf 3825606697) (lf 113263121064070) (lf 1044962122311188646) (lf 3482023))) (node (node (node (lf 43431850270727) (lf 131951865233436) (lf 43431850270727) (lf 43431850270727)) (lf 62125695688749) (lf 53331750395921) (lf 68727329415253)) (node (node (lf 1677910035) (lf 131953878499386) (lf 1677910035) (lf 1677910035)) (lf 31339772796967) (lf 1540282755513368598) (lf 3375389)) (node (node (lf 53328528744465) (lf 16241361010) (lf 53328528744465) (lf 53328528744465)) (lf 103916399665309) (lf 778319) (lf 3359055)) (node (lf 32438747504683) (lf 14564270217) (lf 59930565173323) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3441021) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 50033081278475) (lf 1630362445917470762)) (node (node (lf 9731956875) (lf 442403) (lf 9731956875) (lf 9731956875)) (lf 62126769446959) (lf 101553310987325458780586000) (lf 134705476960436)) (node (node (lf 10134634630) (lf 119859653066816) (lf 10134634630) (lf 10134634630)) (lf 1396146674501730326) (lf 6510288969) (lf 3178789)) (node (lf 319523) (lf 864795044787683484) (lf 106390194929471084095537232) (lf 3539279))) (node (node (node (lf 79187223900077411688054791) (lf 102264245534736) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8633859947400709554314) (lf 1679437) (lf 68727060930637)) (node (node (lf 7600842263877932630150) (lf 15704342563) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030849681) (lf 8855446076609906966728) (lf 14020102025498287898684)) (node (node (lf 12550643867) (lf 119860592590926) (lf 12550643867) (lf 12550643867)) (lf 3825541145) (lf 1794139) (lf 3408175)) (node (lf 1482925) (lf 12953551032) (lf 1053968771944571042) (lf 3318163))) (node (node (node (lf 1138699) (lf 12482723864) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 1695823) (lf 13577380161131920359472)) (node (node (lf 936845489248256140) (lf 15369355310) (lf 936845489248256140) (lf 936845489248256140)) (lf 63225878470707) (lf 133055135768722) (lf 3260675)) (node (node (lf 51131384602653) (lf 14630748250) (lf 51131384602653) (lf 51131384602653)) (lf 102816351084699) (lf 53332555817045) (lf 3359035)) (node (lf 127005338443943) (lf 125358554317000) (lf 1612345848116297766) (lf 3342697))) (node (node (node (lf 15944059559947) (lf 10469425180) (lf 15944059559947) (lf 15944059559947)) (lf 97318524510351) (lf 1712209) (lf 16443662563)) (node (node (lf 14161240211) (lf 16107044918) (lf 14161240211) (lf 14161240211)) (lf 7852204085) (lf 6376071251) (lf 3457297)) (node (node (lf 1261718) (lf 1015909) (lf 1261718) (lf 1261718)) (lf 68723570860061) (lf 121510733389981) (lf 3178821)) (node (lf 11879653543) (lf 5973352521) (lf 7047274537) (lf 3424627)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (lf 90068884532266470469812234) (lf 99740291233316286277107722) (lf 130307900334251)) (node (node (lf 96216999387271) (lf 12885426211) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446953) (lf 123709085573321) (lf 7852597305)) (node (node (lf 84628054252200188107210772) (lf 126456722931776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772813337) (lf 5973286937) (lf 3309861)) (node (lf 1368227) (lf 1581121) (lf 123709890961617) (lf 3195219))) (node (node (node (lf 10134610055) (lf 123154966773776) (lf 10134610055) (lf 10134610055)) (lf 3288703019) (lf 6241787981) (lf 110016824868412175078228012)) (node (node (lf 44531361898505) (lf 16241279011) (lf 44531361898505) (lf 44531361898505)) (lf 132504104607913) (lf 1728595) (lf 8658067569)) (node (node (lf 120409073885339) (lf 126457662455886) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 12765570287955625000986) (lf 3522863)) (node (lf 1368103) (lf 581699) (lf 827491) (lf 3490145))) (node (node (node (lf 2885902347) (lf 14630469656) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 12322848423588720623630) (lf 132506789224625)) (node (node (lf 3422724115) (lf 133052584837166) (lf 3422724115) (lf 3422724115)) (lf 102816485367955) (lf 7852433491) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 128657893703776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103366643761306) (lf 68725718605909) (lf 3506491)) (node (lf 1035920284480454790) (lf 6912860231) (lf 15638257863) (lf 3244397))) (node (node (node (lf 86321394720907) (lf 113260167282716) (lf 86321394720907) (lf 86321394720907)) (lf 96768768688294) (lf 53331750412361) (lf 16309313715)) (node (node (lf 29139004497941) (lf 113262180548666) (lf 29139004497941) (lf 29139004497941)) (lf 12685058227) (lf 5973270551) (lf 3227925)) (node (node (lf 18143888220177) (lf 133056342933606) (lf 18143888220177) (lf 18143888220177)) (lf 68723839311901) (lf 995415378645057692) (lf 3293509)) (node (lf 12416589993) (lf 14027399367) (lf 132506789404873) (lf 3252619)))) (node (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (lf 102815948431499) (lf 129207314800843) (lf 129758144512170)) (node (node (lf 113811198713999) (lf 14630469667) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783085) (lf 123709085573265) (lf 1693423836420833336)) (node (node (lf 32437539397651) (lf 12885917760) (lf 32437539397651) (lf 32437539397651)) (lf 4362543159) (lf 5973385241) (lf 3260711)) (node (lf 368681) (lf 70922862469153) (lf 15101296848) (lf 3359063))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 14027432139) (lf 1080994217999302828)) (node (node (lf 44533509529617) (lf 11677384750) (lf 44533509529617) (lf 44533509529617)) (lf 8855301943827497320616) (lf 6107586579) (lf 1056865)) (node (node (lf 14698111115) (lf 13825441870) (lf 14698111115) (lf 14698111115)) (lf 32439015923739) (lf 121510733373595) (lf 3309875)) (node (lf 30239724199943) (lf 630857) (lf 1876195) (lf 3342691))) (node (node (node (lf 10403029131) (lf 15435874328) (lf 10403029131) (lf 10403029131)) (lf 26941189349415) (lf 114912858300559) (lf 132506722107568)) (node (node (lf 5570256915) (lf 548918) (lf 5570256915) (lf 5570256915)) (lf 1089973376486105250) (lf 14564368595) (lf 3514795)) (node (node (lf 846763051944411276) (lf 15435874405) (lf 846763051944411276) (lf 846763051944411276)) (lf 35738222026805) (lf 68725987057741) (lf 3350935)) (node (lf 3825541159) (lf 127007486189767) (lf 15504007335) (lf 3408241))) (node (node (node (lf 1171471) (lf 15369207836) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 53331750412305) (lf 2007157)) (node (node (lf 117108525670547) (lf 15369453626) (lf 117108525670547) (lf 117108525670547)) (lf 12685058197) (lf 1540282755513466950) (lf 3490073)) (node (node (lf 53328528777233) (lf 15704490090) (lf 53328528777233) (lf 53328528777233)) (lf 106115557187765) (lf 6510338127) (lf 3424585)) (node (lf 15637881001) (lf 14564335817) (lf 1049465172316979368) (lf 3449251)))) (node (node (node (node (lf 2617368583) (lf 85771570872336) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 981897982156300426) (lf 1941613)) (node (node (lf 11745222791) (lf 1876003) (lf 11745222791) (lf 11745222791)) (lf 97318524493969) (lf 132506252353737) (lf 68727329235005)) (node (node (lf 50031738707979) (lf 1876035) (lf 50031738707979) (lf 50031738707979)) (lf 4362543157) (lf 5973286937) (lf 3309867)) (node (lf 1482915) (lf 11806492703664302850080) (lf 106993846205060452603936802) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 286744) (lf 40133852274697) (lf 40133852274697)) (lf 90673421238059478307651596) (lf 15906513101) (lf 62129454063665)) (node (node (lf 114910844559503) (lf 113261375242286) (lf 114910844559503) (lf 114910844559503)) (lf 32439284441139) (lf 120410819158163) (lf 8657838145)) (node (node (lf 8043618171440365453450) (lf 126458467762266) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1414162721943142426) (lf 120960977617050) (lf 3424567)) (node (lf 88858040197222780681601030) (lf 1876169) (lf 1892455) (lf 3506535))) (node (node (node (lf 13624270987) (lf 1015832) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417102) (lf 936862535504150670) (lf 1666395641519816786)) (node (node (lf 10403111059) (lf 827446) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 16443449557) (lf 3211529)) (node (node (lf 8117414155484147122316) (lf 16107044965) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064504349) (lf 123709890978005) (lf 3473729)) (node (lf 7046832169) (lf 126457260597382) (lf 1908841) (lf 3506545))) (node (node (node (lf 43433863553039) (lf 133051376877596) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622121) (lf 62128917192777) (lf 8389566549)) (node (node (lf 1677910023) (lf 133053390143546) (lf 1677910023) (lf 1677910023)) (lf 31339772796951) (lf 1540282755110715414) (lf 3391773)) (node (lf 53330676293657) (lf 103916399599773) (lf 1843297) (lf 3408207)) (node (lf 25841543503883) (lf 15638012041) (lf 59930565173291) (lf 3219847))))) (node (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 58829174300683) (lf 1630362445917274154)) (node (node (lf 96216999387275) (lf 1335350) (lf 96216999387275) (lf 96216999387275)) (lf 62125695688721) (lf 123709085573325) (lf 1990887)) (node (node (lf 31337759301653) (lf 123158187999296) (lf 31337759301653) (lf 31337759301653)) (lf 1396146124410372118) (lf 794713) (lf 3195173)) (node (lf 352291) (lf 864795044787617948) (lf 106390194929471084095537184) (lf 3211601))) (node (node (node (lf 9597689991) (lf 105562780467216) (lf 9597689991) (lf 9597689991)) (lf 8633913990596238000266) (lf 5436448843) (lf 68727060930605)) (node (node (lf 1187857) (lf 15704809578) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 8265082710607389065360) (lf 1056863)) (node (node (lf 14698127515) (lf 123159127523406) (lf 14698127515) (lf 14698127515)) (lf 12886417588) (lf 51133398278219) (lf 3440943)) (node (lf 1876141) (lf 12953551024) (lf 1089997568963535010) (lf 3375457))) (node (node (node (lf 2885787659) (lf 12885426200) (lf 2885787659) (lf 2885787659)) (lf 12685025453) (lf 44535523139599) (lf 132507057856721)) (node (node (lf 936845489248256136) (lf 126455514972206) (lf 936845489248256136) (lf 936845489248256136)) (lf 63225610002451) (lf 1744981) (lf 3285391)) (node (node (lf 51129237020685) (lf 15033213024) (lf 51129237020685) (lf 51129237020685)) (lf 846779546229620890) (lf 53332555817037) (lf 3391803)) (node (lf 127005338427527) (lf 1630279) (lf 1612345848116068390) (lf 3359083))) (node (node (node (lf 24740957921293) (lf 102265050841116) (lf 24740957921293) (lf 24740957921293)) (lf 97318524477583) (lf 53331750412365) (lf 16443662547)) (node (node (lf 14161436819) (lf 16241279030) (lf 14161436819) (lf 14161436819)) (lf 7852236853) (lf 5973368855) (lf 3522833)) (node (node (lf 1261710) (lf 1876092) (lf 1261710) (lf 1261710)) (lf 68723839311925) (lf 123709890928797) (lf 3195205)) (node (lf 12416524455) (lf 7047094345) (lf 7584161865) (lf 3506547)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 113809185431687) (lf 12886237248) (lf 113809185431687) (lf 113809185431687)) (lf 62125695639569) (lf 132505178595529) (lf 7047159865)) (node (node (lf 84628054252196339615170568) (lf 128655746220096) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3825655861) (lf 729113) (lf 3326245)) (node (lf 1400995) (lf 35738222010401) (lf 123709823844560) (lf 3277139))) (node (node (node (lf 11208351879) (lf 15369109520) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 7315529805) (lf 132507057873101)) (node (node (lf 26940249612303) (lf 16241680498) (lf 26940249612303) (lf 26940249612303)) (lf 132503030800529) (lf 6107603027) (lf 8658067553)) (node (node (lf 12550627475) (lf 128656685744206) (lf 12550627475) (lf 12550627475)) (lf 33539064487979) (lf 12765570287955624935450) (lf 3211569)) (node (lf 30239724216359) (lf 614467) (lf 860261) (lf 3514795))) (node (node (node (lf 5033385995) (lf 15033171992) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 12322848423588720590862) (lf 132506990739664)) (node (node (lf 1812127763) (lf 11677958190) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 7852466261) (lf 3416479)) (node (node (lf 103914386186381) (lf 131956428636256) (lf 103914386186381) (lf 103914386186381)) (lf 846779546229620890) (lf 68725718605901) (lf 3522875)) (node (lf 1035923583015338118) (lf 5302181895) (lf 15638257831) (lf 3309933))) (node (node (node (lf 112710479126669) (lf 119857237147676) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 62127843434569) (lf 16309182643)) (node (node (lf 46731190542357) (lf 119859250413626) (lf 46731190542357) (lf 46731190542357)) (lf 12685090997) (lf 6376022039) (lf 3293461)) (node (node (lf 35736342732825) (lf 15436054630) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 1008927826794610844) (lf 3342661)) (node (lf 11879653513) (lf 14564270279) (lf 132506789404841) (lf 3375481)))) (node (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (lf 129205167038635) (lf 120410416439435) (lf 129758144315562)) (node (node (lf 11745222795) (lf 14631067738) (lf 11745222795) (lf 11745222795)) (lf 97318524526737) (lf 132505178595473) (lf 1693423835615526968)) (node (node (lf 32437539397643) (lf 13825065027) (lf 32437539397643) (lf 32437539397643)) (lf 3825655849) (lf 6510288969) (lf 3309863)) (node (lf 10773348927599370633250) (lf 11806492703664571351088) (lf 15101264080) (lf 3424599))) (node (node (node (lf 13356032135) (lf 133050571571216) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 14832738507) (lf 1974385)) (node (node (lf 82209907429036952849072140) (lf 102266258800686) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8855234388183685070992) (lf 7718199315) (lf 1056833)) (node (node (lf 14698373275) (lf 123159932829786) (lf 14698373275) (lf 14698373275)) (lf 1414163272303001642) (lf 120410684874907) (lf 3391797)) (node (lf 56628540203047) (lf 11953940565911115726914) (lf 1908965) (lf 3359079))) (node (node (node (lf 13624254603) (lf 15704342552) (lf 13624254603) (lf 13624254603)) (lf 26941189316623) (lf 114912858267791) (lf 1085497268139327664)) (node (node (lf 5570453523) (lf 13825065014) (lf 5570453523) (lf 5570453523)) (lf 1089970077883973778) (lf 14832804051) (lf 3547567)) (node (node (lf 990878240020267148) (lf 15436914790) (lf 990878240020267148) (lf 990878240020267148)) (lf 35738222026797) (lf 68725987057693) (lf 3375425)) (node (lf 2751782921) (lf 113812943986823) (lf 127008828350631) (lf 3441009))) (node (node (node (lf 25839664226315) (lf 126454307012636) (lf 25839664226315) (lf 25839664226315)) (lf 35737416622125) (lf 62127843434513) (lf 8389566579)) (node (node (lf 116560313360530) (lf 126456320278586) (lf 116560313360530) (lf 116560313360530)) (lf 16443220149) (lf 1540282755513466902) (lf 3522841)) (node (node (lf 53330676293661) (lf 133057014022256) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187757) (lf 778331) (lf 3244363)) (node (lf 15637749897) (lf 15638077641) (lf 1080992018976014504) (lf 3473785)))) (node (node (node (node (lf 2617434119) (lf 10939924496) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 1053955576194228362) (lf 68727060930667)) (node (node (lf 13892706439) (lf 1876131) (lf 13892706439) (lf 13892706439)) (lf 132503030849705) (lf 123709085524113) (lf 14020102025498824900700)) (node (node (lf 10404368996933625331722) (lf 15435874371) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 3825639449) (lf 15034163412) (lf 3326251)) (node (lf 1417385) (lf 106115557171377) (lf 106994141352965631956762658) (lf 3391835))) (node (node (node (lf 9740205152083120300038) (lf 1335320) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879686315) (lf 14027432077) (lf 13577380161132188991568)) (node (node (lf 114910844559501) (lf 119858445107246) (lf 114910844559501) (lf 114910844559501)) (lf 63225610018867) (lf 133604958691475) (lf 3162371)) (node (node (lf 1286173) (lf 128657491050586) (lf 1286173) (lf 1286173)) (lf 103916399648939) (lf 120960977551514) (lf 3473719)) (node (lf 88859811084653856798556166) (lf 1745101) (lf 57731273482279) (lf 3178857))) (node (node (node (lf 11476885643) (lf 10469269532) (lf 11476885643) (lf 11476885643)) (lf 1360113478899384334) (lf 114363102478478) (lf 1666395641519816754)) (node (node (lf 12013723795) (lf 1876022) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 14564368533) (lf 3227913)) (node (node (lf 990895282651824268) (lf 16108003440) (lf 990895282651824268) (lf 990895282651824268)) (lf 68723570860085) (lf 123709890977997) (lf 3506497)) (node (lf 7046897705) (lf 1646665) (lf 7584161895) (lf 3539313))) (node (node (node (lf 43433863536651) (lf 10469998620) (lf 43433863536651) (lf 43433863536651)) (lf 26941189333009) (lf 62127843385361) (lf 8389566517)) (node (node (lf 3691192343) (lf 12483264570) (lf 3691192343) (lf 3691192343)) (lf 31339772698647) (lf 1777753) (lf 3490077)) (node (lf 53330676293649) (lf 106115557138589) (lf 53332555800609) (lf 3440975)) (node (lf 58827026571307) (lf 1663051) (lf 59930564976683) (lf 3375485))))) (node (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (lf 90067113590792198824411146) (lf 99739700883462732043010058) (lf 1630361895557480490)) (node (node (lf 113809185431691) (lf 12482723875) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446957) (lf 132505178595533) (lf 1982694)) (node (node (lf 31338296188951) (lf 12885729344) (lf 31338296188951) (lf 31338296188951)) (lf 1515577) (lf 6510288921) (lf 3227941)) (node (lf 417827) (lf 851282596235411612) (lf 106390194929471084095471648) (lf 3244369))) (node (node (node (lf 10134560903) (lf 113259361976336) (lf 10134560903) (lf 10134560903)) (lf 8633913991695749628042) (lf 6241755211) (lf 68726792233005)) (node (node (lf 44531361898509) (lf 16107044899) (lf 44531361898509) (lf 44531361898509)) (lf 132504104607917) (lf 8855378520966094717072) (lf 25636634718)) (node (node (lf 102814874558611) (lf 13825253454) (lf 102814874558611) (lf 102814874558611)) (lf 12416614568) (lf 51133398278171) (lf 3457327)) (node (lf 1876149) (lf 12953518256) (lf 1089999767986790562) (lf 3408225))) (node (node (node (lf 1812062219) (lf 548888) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 44535523106831) (lf 132507057856689)) (node (node (lf 936845489248239752) (lf 128654538260526) (lf 936845489248239752) (lf 936845489248239752)) (lf 92487031301390908245950482) (lf 5973385299) (lf 3293443)) (node (node (lf 85835946946058649289785356) (lf 15369764960) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 103366643826858) (lf 68725987057755) (lf 3440955)) (node (lf 783718705347707014) (lf 5302198343) (lf 1612345298024710182) (lf 3391851))) (node (node (node (lf 42333143965709) (lf 105563585773596) (lf 42333143965709) (lf 42333143965709)) (lf 96218744414351) (lf 62127843434573) (lf 16443662515)) (node (node (lf 1220629) (lf 1015862) (lf 1220629) (lf 1220629)) (lf 93091568025198314593337364) (lf 6376071239) (lf 3178773)) (node (node (lf 1228942) (lf 128658296356966) (lf 1228942) (lf 1228942)) (lf 35738221912093) (lf 123709890863261) (lf 3227973)) (node (lf 11342766217) (lf 7047028745) (lf 7584161833) (lf 3309941)))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 96218878664843) (lf 129206509478091) (lf 129207851638955)) (node (node (lf 11745239183) (lf 13825064995) (lf 11745239183) (lf 11745239183)) (lf 62126769446929) (lf 114912858284177) (lf 1693423836420964440)) (node (node (lf 84628054252200188107210760) (lf 131954281152576) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558569) (lf 6510288981) (lf 3162407)) (node (lf 1466531) (lf 35738221944865) (lf 123709823844560) (lf 3293523))) (node (node (node (lf 13355835527) (lf 126453501706256) (lf 13355835527) (lf 13355835527)) (lf 3020251149) (lf 5436448781) (lf 132507057873069)) (node (node (lf 44532435656719) (lf 1015843) (lf 44532435656719) (lf 44532435656719)) (lf 132504104607889) (lf 7718215763) (lf 8658067521)) (node (node (lf 14698111123) (lf 131955220676686) (lf 14698111123) (lf 14698111123)) (lf 33539064487963) (lf 12765570287405265141786) (lf 3162419)) (node (lf 56628003282983) (lf 680003) (lf 893029) (lf 3162467))) (node (node (node (lf 5033517067) (lf 827416) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 12322848423038629232654) (lf 132506990739632)) (node (node (lf 3422740499) (lf 12482723894) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 5973385237) (lf 3449251)) (node (node (lf 121508719730843) (lf 133055940280416) (lf 121508719730843) (lf 121508719730843)) (lf 102816283967642) (lf 68725718605853) (lf 3244349)) (node (lf 1384489) (lf 6912794631) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 918828891648401546) (lf 123155772080156) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768655502) (lf 44535523123217) (lf 133605898215603)) (node (node (lf 10182981059645553156114) (lf 123157785346106) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416622741) (lf 5570617367) (lf 3375385)) (node (node (lf 53328528777241) (lf 131957099724906) (lf 53328528777241) (lf 53328528777241)) (lf 68723570745373) (lf 6510338139) (lf 3162439)) (node (lf 15637815465) (lf 15638012103) (lf 132506789159081) (lf 3408249)))) (node (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (lf 102816082649227) (lf 129206509461643) (lf 1062978719843958954)) (node (node (lf 13892706443) (lf 15033172003) (lf 13892706443) (lf 13892706443)) (lf 132503030849709) (lf 132506252353741) (lf 68727329366109)) (node (node (lf 50031738724379) (lf 14630469699) (lf 50031738724379) (lf 50031738724379)) (lf 3825655833) (lf 53332287234073) (lf 3522857)) (node (lf 1384611) (lf 11806492703664571351072) (lf 1859683) (lf 3490135))) (node (node (node (lf 13745036271623) (lf 9664692240) (lf 13745036271623) (lf 13745036271623)) (lf 7315267629) (lf 15906480331) (lf 62129722695761)) (node (node (lf 97316511015053) (lf 105564793733166) (lf 97316511015053) (lf 97316511015053)) (lf 8855301943827363070096) (lf 102158438020455122562727954) (lf 8657969249)) (node (node (lf 120409073868947) (lf 14630559834) (lf 120409073868947) (lf 120409073868947)) (lf 1414163272303001626) (lf 120960977617098) (lf 3359031)) (node (lf 56628003266567) (lf 1679561) (lf 1941733) (lf 3424615))) (node (node (node (lf 10403045515) (lf 16107044888) (lf 10403045515) (lf 10403045515)) (lf 25841409253391) (lf 113813078204559) (lf 1990771)) (node (node (lf 10134659219) (lf 14630469686) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 14295916693) (lf 3383707)) (node (node (lf 990895282651873428) (lf 15704342629) (lf 990895282651873428) (lf 990895282651873428)) (lf 35738222026781) (lf 68725718556701) (lf 3408193)) (node (lf 7046766631) (lf 127007486173319) (lf 15503777959) (lf 3457393))) (node (node (node (lf 25839664226311) (lf 128653330300956) (lf 25839664226311) (lf 25839664226311)) (lf 26941189365777) (lf 62128917192781) (lf 7852679221)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 9002857885867424759956) (lf 1540279456575832086) (lf 3162395)) (node (node (lf 35736342700049) (lf 16107143280) (lf 35736342700049) (lf 35736342700049)) (lf 106115557187741) (lf 6376087631) (lf 3342667)) (node (lf 1400875) (lf 15638143177) (lf 1925227) (lf 3539321)))) (node (node (node (node (lf 4764917767) (lf 95667175669776) (lf 4764917767) (lf 4764917767)) (lf 6862972516324592599178) (lf 1053962173263995018) (lf 68726792478797)) (node (node (lf 113811198697607) (lf 15435874339) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783057) (lf 132505178546321) (lf 14020102025498824900668)) (node (node (lf 10537361555) (lf 16241279043) (lf 10537361555) (lf 10537361555)) (lf 4362543145) (lf 14564360392) (lf 3457325)) (node (lf 1482921) (lf 106115490054320) (lf 106994141370980030466244642) (lf 3440987))) (node (node (node (lf 110512261177481) (lf 11677319192) (lf 110512261177481) (lf 110512261177481)) (lf 12684992683) (lf 15906611405) (lf 13577380161132188991536)) (node (node (lf 792713258540826760) (lf 123156980039726) (lf 792713258540826760) (lf 792713258540826760)) (lf 63225878454323) (lf 133605361344659) (lf 3187075)) (node (node (lf 33537319477275) (lf 131956025983066) (lf 33537319477275) (lf 33537319477275)) (lf 103916399648923) (lf 120410617757850) (lf 3506487)) (node (lf 88859811120682653817520134) (lf 1876173) (lf 57731273252903) (lf 3211625))) (node (node (node (lf 13624369291) (lf 10940022812) (lf 13624369291) (lf 13624369291)) (lf 1360112928808026126) (lf 114363102445710) (lf 1666395641519685682)) (node (node (lf 14161207443) (lf 15435874358) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 16443482325) (lf 3178765)) (node (node (lf 10403111055) (lf 16241279077) (lf 10403111055) (lf 10403111055)) (lf 33539064438813) (lf 123709890977949) (lf 3522881)) (node (lf 7046766601) (lf 5436416071) (lf 62129454243913) (lf 3359091))) (node (node (node (lf 43433863536647) (lf 11677319203) (lf 43433863536647) (lf 43433863536647)) (lf 62125695688745) (lf 62128917192721) (lf 112434676543674628493180980)) (node (node (lf 3691175955) (lf 12885450816) (lf 3691175955) (lf 3691175955)) (lf 1396146674501828646) (lf 6510288981) (lf 3211553)) (node (lf 10625612834976674545680) (lf 106115557073053) (lf 53332555735073) (lf 3457359)) (node (lf 58827831877675) (lf 50033081294923) (lf 58830516477995) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ee4158285117d 0x25f6142828f116d 0x25f440f82831049 0x11c42b9844892fb) (w 0x26061f983c292ff 0x260e23083eb08b9 0x1ed24c2c97d0c85 0x1fcc3924987901a)) (q (w 0x262e2ee89489313 0x1d524c6c51910a5 0x146442b498f901a 0x122422e4991929a) (w 0x1d7e36a875e9327 0xd224c6c98d1291 0x1fcc3f849958222 0x1f524ccc759132f))) (q (q (w 0x26763f8899b8fe6 0xa3c1cd499f8c86 0x268e40687209343 0x1ea24d2c5dd1189) (w 0x26a63f889a78fe6 0x1a3a4d5c6930b12 0x202c35349ad8bba 0x20343f649af8dae)) (q (w 0x26ce19086929363 0x26d636787f10d25 0x1e944dbc80d1015 0x26ee2c489b98d4e) (w 0x1d0a4c3c9870fd9 0x11fc41749bd901a 0x1b443dc49bf92d2 0x26de4db87ec9383)))) (q (q (q (w 0x27164d689c38d4e 0x1cda4e3c98f0e41 0x104c29b49b19362 0xac02d80109393) (w 0x273621989809397 0x20343e849cf88be 0x190c4e9c80b13a3 0x123c1e149d58d4e)) (q (w 0x1fac3e5448f8912 0x18ae1da862b0ece 0x9623e5c21904e1 0x7dc1a549d7836a) (w 0x268e4d187d093b3 0x21e24edc50d1099 0x1a9a4eec93f0a92 0xd5c43c49df902a))) (q (q (w 0x278e06d816493c3 0x15d449a49e582ce 0x273c23049e78ae2 0x26162ee8984939f) (w 0x190a4f4c20304b5 0xb3c00849eb8d1a 0x124c22f49ed831e 0x1cbe3fc872e93df)) (q (w 0x17ca4f8c31305fd 0xe522e7c3ef0b9e 0xbc434149f386b2 0x19f41ae869e93eb) (w 0x179c31f49f78d52 0x27443da427f84fe 0x18fa4e8c63d0f6b 0x18742ee8695133a))))) (q (q (q (q (w 0xd444ca49f98d52 0x27ee17482d0932b 0x1baa4fec9bd0ea9 0x134c4e646eb8fd6) (w 0x14f429d85910b26 0x28063f5876693ff 0x1e9a501c2a1074d 0x1652502c7ff1002)) (q (w 0x2840b24a078922 0x22cc05088d49413 0x233404a80109417 0x1eb43d54a0d9162) (w 0x1dfa3aec75d141f 0x126c2ca4a118fb2 0x28563d687809427 0x1b3c39d4a178e52))) (q (q (w 0x1d5a50dc3031433 0xe6450ec7ff1002 0x1e6e406879a943f 0x1d12510c6d30e95) (w 0x28843d04a239002 0x225644a80109443 0x250a512c79b0ff9 0x22c40084a278aea)) (q (w 0x28ae44680109453 0x42516c8990021 0x47c09088899112 0x28c61228386945f) (w 0x1db2519c3a3074e 0x28d638683b50d96 0x28de2ae848b0785 0xe9251cc8110d4d)))) (q (q (q (w 0x2844914a3b8492 0x25c4914a3d917a 0x1b443934a3f912a 0x290e3ad825d1483) (w 0x291651680971249 0x22fa523c5790ae2 0x2412524c9250142 0x15c45244a4b8ae2)) (q (w 0x293e24283c2949b 0x235a528c9091202 0x15d449c4a538aea 0x227644e801094ab) (w 0x295e09781330021 0xc0a52cc80d0e6d 0x23643498a5b9362 0x297e4cc869294bb))) (q (q (w 0xc0c530ca590ea9 0x1b4e369873e94c7 0x1e4a532c7f30f29 0x29a63f68a67901a) (w 0x42535c69309f2 0x1f644094a6d910a 0x1c9e353872714df 0x1b543954a7184ba)) (q (w 0x1df2539c25d0e57 0x29de27c8a7594ca 0xe9253cc20f04d9 0x141446c4a7b8526) (w 0x29fe53387a494fb 0x2412540c8010ffd 0x5a2541c8d90626 0x156c1e14a858142)))))) (q (q (q (q (q (w 0x2a2604b8164950f 0xa4c0d44a8b8262 0x2a364b288b1119a 0x42547c0a104d9) (w 0x221644288d51516 0x1c2416486c50e61 0x2a3414c88cc8d8b 0x2a2e3b183b48e13)) (q (w 0x22c64b288b10351 0x1b2e0ca86cb0e19 0xb861da82e10eda 0x592386c0df0a75) (w 0x4d40b44a8d812a 0x2a4e04b8a2a9523 0x2a5604b80951175 0x4d4098812d1129))) (q (q (w 0x2a6604a8168952f 0x2a4c4804a9b8262 0x4c409680109527 0xcdc5118738953b) (w 0x4bc0b14a9f860a 0x2a8e40687789543 0x20043ce4aa58f4a 0x2aa63db85c4954f)) (q (w 0x25da374c7fb0dd1 0x2aa2555c9330922 0x262439d4aa98d9e 0x117421a85929313) (w 0xe92556c0a1090a 0x10d41e14aaf854e 0x14da558c59308b2 0x12c449d4ab3882a)))) (q (q (q (w 0x21f255bc96b156b 0x202a55cc35906ae 0x263e3538399131e 0x2aee430836b1199) (w 0x2af643b836b12e5 0x190a55fc5dd0b89 0x22040084ac18f6a 0x2b162ba89029587)) (q (w 0x2b1e2bc8a93025e 0x9b2448c8910021 0x62c0e44ac9842e 0x193c1fa85f28393) (w 0x1eb440a4acb8ca2 0x1ac4359894c902b 0xfcc1fb8652959b 0x2b4636887d6959f))) (q (q (w 0x21bc4a8854f1269 0x16dc21d863295a7 0x117c0198a2c95ab 0x16544f389250266) (w 0x2b5e0b3816501b6 0xc9419381eb0749 0x19d43494ad985e2 0x1b3c4a787f115b7)) (q (w 0x19044a487d50d0a 0x2b7630e86a513f2 0x1f44342898b0c79 0x1cdc33a86d7129e) (w 0x236407e830314ba 0x2b74139826f0356 0x187418386a50a1a 0x15e42b889250142))))) (q (q (q (q (w 0x2b7e40687c495bb 0x2b8631e899d0d29 0x117a571c57113b5 0xd40e54ae587ae) (w 0x27e4139826f03ca 0x27e644c83071292 0x27e41e9852115ad 0x213456e846308be)) (q (w 0x15c449280a115c6 0xa8419449f98af2 0x121c3294ad783d6 0x1a5456585db0c62) (w 0x1b5c4a787ed0d0a 0x68c52e87370cea 0x236419380fd0606 0x2b5c13781ab03ca))) (q (q (w 0xc1c352884d0a1a 0x252c4fc894d128e 0x15e449280a112a2 0x80c19c49f98ae2) (w 0x23bc4378ad786c6 0x2b760888135024a 0xc96194819f0649 0xca60ce81a3064d)) (q (w 0x19d42cb8671129d 0x14d434986070ce6 0x11843f687c907fa 0xcc10186d70da2) (w 0x27ec3a187490a1a 0x2b74426810311de 0x59c0b280db026a 0x24944f383070d4a)))) (q (q (q (w 0x252c4a888990af2 0x14d62b889f9117e 0x6d4338867314b9 0x1a9434289490b46) (w 0x297646c89471132 0xb0c1a8834911dd 0x1cdc3ff83010d42 0x1fb43f786d70d9a)) (q (w 0x29744a786750d26 0x213429d850d0a82 0x3dc06f80dd11b2 0x4bc2b883070d4a) (w 0xa041cd4a5d93ce 0xa04521839a95c7 0x29740b14a438d4a 0x27452389e7025e))) (q (q (w 0x25444fc88bf0a6a 0x14d62bc8571124a 0xd1c1a580e105a9 0x1f8e3f987e293f3) (w 0x9ac21d82430c61 0x253445f86530c9e 0x176c4c581ab036a 0x1fb439c869105fe)) (q (w 0x1f7c3f086d70d9a 0x16644a386a50cba 0x254433a894b1292 0x1184219841e94bb) (w 0x1874327894c95cf 0x20343ef4ae98c36 0x193c21d863095d7 0x2bb60d081f30ca6))))))) (q (q (q (q (q (q (w 0x14ec29f84350839 0x2bc6081816895df 0x2740084af380b2 0x28741cb4af5825e) (w 0x6d449d4af78d42 0x28743504af991ae 0x2bee4008738943b 0x4b40b14afd8fc2)) (q (w 0x2c0608f816295ff 0x1a52581c2ed070d 0x26f43f64b058fda 0x2c2628c8848960f) (w 0x117a585c13502c9 0x19444ba4b0d88c6 0x2c462db8630961f 0x1a9430e85dd15c1))) (q (q (w 0xba4176834895c3 0x6d413788be9627 0x2c2c4774b158356 0x2c6607b8166962f) (w 0x2c6e1cb89fd066d 0x2c7612f898905fd 0x88a58fc2c30406 0xd241a78b21847e)) (q (w 0x249409a80971647 0x2c9644c857913ce 0x25c04e8a9d1645 0xd3c02c8b20953b) (w 0x1fe435e4b218692 0x6540018703164f 0x2cae59288ee9653 0x944039894f163e)))) (q (q (q (w 0x2444114b1f8572 0x15c458f4b2d91d6 0x24b454e88f6963f 0x22944b885730586) (w 0xae41288b1f1296 0x2cbe28c8692963f 0x1cec34984e90605 0x19cc36b86cf0fda)) (q (w 0x97c33887210e4a 0x23bc5168203097e 0x2c942d18097013a 0x22644a3894b124a) (w 0x2c7c2bc89e70ae2 0x16ec03986a50572 0x16ec52e4b1f84a2 0xb3c04e8a4494bb))) (q (q (w 0x253c2bc8925164a 0x252c10188ef14ba 0x974139825f04a2 0xbfc39d86cf0e4a) (w 0x58a522c073163e 0x15c45224a5d81ba 0x2c7e40087e0948b 0x2932524c5791491)) (q (w 0x2914524ca490ae6 0x197457e8300948b 0x29140da8a48949b 0x1a4c2748300948b) (w 0x1b5c36687ed0e72 0x13a635287df0fc2 0x138c18089b10d25 0x1a94274865f09da))))) (q (q (q (q (w 0xae41618b2a89c7 0x249433a80a109c6 0x2524342894f0af2 0x58a274ca4512a2) (w 0x1f7e18084ed81ee 0x97a274c57109d1 0x15c446c47e18406 0x195c34344e989d2)) (q (w 0x292618b884c948b 0x13a62748afd91b2 0x271e12d89c70731 0xa274c57109d1) (w 0xf6a35ec6bf0d7a 0x2c08146bf87d6 0x26d44014b25800a 0x2cae0928164936b))) (q (q (w 0x88c1ba823d0741 0xc5c1814227844e 0xff43e286049663 0x37c3fe853f0dae) (w 0x2a043e94b338d46 0x2cde5928168966b 0x2ba45994b3980ba 0x6a401881e9145a)) (q (w 0x89409a837302d2 0xe840fb823f1672 0x279c352826f04da 0x2ba64a589471132) (w 0x9c401a85d70395 0x117c1fe860503ee 0x1f4c320846308ba 0x1ffc36b86cd0f8a)))) (q (q (q (w 0x253430e86a30ffa 0x2ba413982990542 0x24944a588990d4a 0xd441d147c58af2) (w 0x2cce019845e95d3 0x1c36097870d02d1 0x89259bc133166d 0xe8c1d38271048a)) (q (w 0x59409a81670062 0x1f142a0870d145a 0x15c444c89e7166e 0x15c44a8853515d2) (w 0xc5c27147c589d2 0x1a144a782c30cea 0x2cee33a865e9673 0x15c459c4b3d8586))) (q (q (w 0x1d2452082589673 0x1c9418b8a1a967f 0x2ce44a481b504b2 0x2364101857101fa) (w 0x21341398b0b11de 0x97a50dc9e70ae2 0x1bbc392810f0152 0x1cdc39d86d70d9e)) (q (w 0x3f418b850d0606 0xc0c4d886948153 0x22fc50d83a68d9f 0x15c44a8894b0f8a) (w 0x279a29ac4e90a6a 0x1afc22e473b9616 0x49443746bf88c2 0x1d541cb816d02ca)))))) (q (q (q (q (q (w 0x3f418187370dae 0x23bc1ac884d0622 0x279c3528b150e76 0x89239bc8d91496) (w 0xc40b3473b847a 0x4cc0978a2d0f8b 0x1d1440087229363 0x80c59f8adc9437)) (q (w 0x26c413888bf036a 0x252c44c81330e76 0x594195827311b2 0x13a439b8b1713ce) (w 0x1cde4a8853513ce 0x19d427182c3162d 0x2524342894f1506 0x279c27488d90e6e))) (q (q (w 0x9ba274c9510a6a 0x13a229ac2710e76 0x13542b644e98ae2 0x62c0c682708e6f) (w 0xce229ac5350e77 0xd641cb889993fa 0xe1c1d049b18d4a 0x2b760ce819f0556)) (q (w 0x2c564598313116d 0x276258bc1350a75 0xb0c19d49d986a2 0x1b5636a874c9673) (w 0x2cba59fc6750d41 0x37c0b14b2f862e 0x2d0e07b81689683 0x123422e809d148d)))) (q (q (q (w 0x90c21f86330786 0x12fc25c86690c22 0x13a4209853f0a7a 0x2d1e0198166968b) (w 0x171a5a4c09d08c2 0x16cc2d24b4b836a 0x26f43fe45a58322 0x2d3e04e8166969b)) (q (w 0x1cf25a8c5550d39 0x17c30c4b538da2 0x15e44924b5580ba 0x19241374b578826) (w 0x2d66121821f15aa 0x24945adc41308c1 0x13a40af80330af2 0x279c0978133145a))) (q (q (w 0x2d643084b5d8ae2 0x2d3c4924b598c32 0x4cc5168b5d0af2 0x2d764f38571025e) (w 0x193c32883f50949 0x16402d861896bf 0x138e33a84e296c3 0x2d0429f4b638586)) (q (w 0x249404e8413148e 0x279c2b884e90af2 0x2d144924a4796ba 0x5a406f85790986) (w 0x13545238571128e 0x279c5ae853f0a7a 0x186433484c2968b 0x14f426a8b4501be))))) (q (q (q (q (w 0x5a44f384e90a7e 0x279c5ab8b5d148e 0xe6a274c4e90ae2 0x177458249e78626) (w 0x11fc1428642948f 0x2d162ee8694960b 0x2c6a5abc6d10eb5 0x9b258dc6a506ae)) (q (w 0x2d5c3eb4b5d8432 0x2d9618b884896af 0x96a58dc2c31635 0x1640b24b6780e6) (w 0xd2410f4b6980ba 0x2db652b853e96d7 0x2dbe1cb8a610601 0x9b25b8c7d90f91))) (q (q (w 0x9b25b9c23f048a 0xc40e54b7583c6 0x2dde136827103c6 0x2de629a805d04e1) (w 0xcda5a9cb530f71 0x80c3024b7b8586 0x2dfe40087c696fb 0x5925c0c2a9017d)) (q (w 0x123422f4b838a66 0x2e1e36a8334970b 0x96a5c4c5eb0c99 0x79c2ec49a39346) (w 0x2e2e09a834e83cf 0x1e225c6c61b0c99 0x2e3e3b187898ff2 0x1f7a5c8c0fd1099)))) (q (q (q (w 0x2bd442447df8e72 0x59c02b884b107a 0x3dc3ef85750af2 0x1f7e39c830101fa) (w 0x165451bc55b146d 0x12442c64af58b22 0x2740508ac29727 0x22ec04d8890972b)) (q (w 0x15c51e812f172a 0x14fa5cbc16702c6 0x37c54e8b998826 0x59401581030142) (w 0x20f4421813502c6 0x1a525cdc5751096 0x143424886530bb6 0x96c1428273127e))) (q (q (w 0x13a43528a3d1052 0x1fbc39185750af2 0x23d25cec09100e6 0xf0c0da83f70bb2) (w 0x165447988b50b4e 0x157422984571642 0x14ec29f84130ab6 0x28400780df173a)) (q (w 0x58c0b2802b0206 0x3f418181ab09d2 0x2222590c7391736 0x2745ce8a97025e) (w 0x17625cec57500ae 0xa1434386430bb6 0x23e45bc85a7116a 0x4d420988f31046)))))))) (q (q (q (q (q (q (q (w 0x124423084630d4a 0x2e7e274845f0926 0x14343498675144d 0xcc5cf87ef0d4a) (w 0x59c06d81030012 0x195c3e98b21173a 0x2e6c07e83030356 0x1ce43ef82b90586)) (q (w 0xd3c0c68b22944f 0x2c8e1fc80c69643 0x96c24e82730b2a 0x107410c88bb0146) (w 0x1c444880df0a7e 0xac03980590786 0x5942ad855d0abe 0xd2411f89ff02c6))) (q (q (w 0x24a44758135069e 0x15e42748a271246 0xb0c15c87230aea 0x1a944d047df8fbe) (w 0x289e13986409343 0x20ca5cdc0a1116d 0xa0c5cec8c90502 0x25f45ce4b9f84a2)) (q (w 0x2e863528b44973b 0x1a8a5d1c1ab0605 0x4cc5154ba58c3a 0x2e9e29b853d01c6) (w 0x16941c48b6b0c31 0x12fc0ce819f01ca 0x2b1c54981c90a7e 0xf4c22e80a1012e)))) (q (q (q (w 0x156c2ae83c30916 0x242401a8ba70abe 0x24042098a4b111a 0x2dae2ba89030af2) (w 0x122c2428a87174d 0x2dac2308459013a 0x240452589090826 0x2a1e2ba89030af2)) (q (w 0x15741e1848b08b1 0x292c4848ba70ab6 0x15d448185791202 0x2ea604e846096d7) (w 0x2dae2bc890116d6 0x243a5d5ca670fa1 0x2eb630d861d0c9a 0xf0c1e980a10399))) (q (q (w 0x295c29e855b0aba 0x240c4468b6b006a 0x15e448089090aea 0xf0c245845d1496) (w 0x295c29e855b0aba 0x15d44818a4b006a 0x22345b585791202 0x18744894b6b9212)) (q (w 0x1c8436b87d10c82 0x22dc4be820304b2 0x295c0b24baf8d4a 0x15d4481888d0f8a) (w 0xd444fc88e89763 0x1874302869f0406 0x244444686a50cea 0x1b343fe87c71226))))) (q (q (q (q (w 0x97439087230dae 0x88c329890f12fa 0x1a140ce819f03c6 0x22340e681c70b9a) (w 0xff4543890d0356 0x1cc2ba8903082a 0x2e6c048809d0142 0x15e44808bb108a6)) (q (w 0x187432041cd96d6 0x1f1e3f987b68e43 0x27e6480848b14a1 0x14da528c55d0785) (w 0xd8c4334a878aba 0x2ec626c83c296d7 0x2a4a5d9c0a108b9 0x14ea549c901013a))) (q (q (w 0x7bc2f94bb5886a 0x9625dbc64d0ca2 0xc5c05483031312 0xfb41e140a981fa) (w 0x1e7657d879c9773 0x2bee562853302c5 0x164a5ddc5d90d0d 0x13a40b3845315f6)) (q (w 0x2bec2bc890095f7 0x27e425d8a9295f7 0x2ef6480845908c2 0x13a457d85790a6e) (w 0x2f064fc8458977f 0x2f02562cbbf1589 0x15d448089030ab6 0x2bec5628a4b0af2)))) (q (q (q (w 0x9642de8602958b 0x1f4439187c90c7e 0x1d2436b86cd0da2 0x187419c87430e8a) (w 0x1b3610186a506c6 0x1fda368c55b14a1 0x25f436646d794e6 0xd8c1a488e88d9b)) (q (w 0x1434349474386a2 0x58a3e4c6750e93 0x240422e802f158e 0x2b1e5628afb0af2) (w 0x24345bc86cd116d 0x4440e6888d16b2 0x1694487891311d2 0x124c24884b91216))) (q (q (w 0x27e454983d710ce 0x4cc09a81251202 0x14f40718579174e 0x2b1c5628afb0a6e) (w 0x240422a81668d9b 0x1b3422ac9030aee 0x1152366cac7158a 0x1b3421c83c30ab6)) (q (w 0x2b144848ac707d6 0x29643e8445589d2 0x17145a983028d9b 0x190c3da85c4958b) (w 0x86c13847b58d4a 0x2ce451187de958f 0x242c18b86851222 0x2ebc45b81b50406)))))) (q (q (q (q (q (w 0x104c48681cd16f2 0x57c08888d1108a 0x240c09a88e908aa 0x243c24984630aea) (w 0x292c2bc89010922 0x57c2bc890108be 0x15d44818a570066 0x18120e6c455111a)) (q (w 0x80c40287df96e2 0x2a743a188e90d46 0x2845cd89cb01ba 0xfb41fb845f175a) (w 0x115444686a50b2a 0x1504209890d07fa 0x156c1e189f91226 0x24242bc8901081a))) (q (q (w 0x14ec525855f10ce 0x1d0e2ba8903039a 0x5924e5c45302c9 0x1d0c06f8a93039a) (w 0x2ef20e6c4550af2 0x240c5d385370066 0x292c2bc8575039a 0x2a4c22e474388aa)) (q (w 0x156c4fc845501be 0x292c2ba89030e86 0x2a760e685791202 0x295c0af803308b5) (w 0x2bec54e853e95f7 0x22343a1855b13f2 0x15e44808a4b08aa 0x7360e685751206)))) (q (q (q (w 0x28ea22ac48b149d 0x11823a1cad5049a 0x124422c488d8142 0x6d436b8ba093f3) (w 0x28ee2ba88948daf 0xe9241ec83d0021 0x293e1d38a4b85da 0x2a760cf81a3056a)) (q (w 0x1d8a4c4c9890605 0x2b561da8003164e 0x3b4074803b006e 0x3b60b5810b021e) (w 0x27ec16882eb0745 0xaec1608b2895f7 0x6d456085c2964f 0xbd43414ac18bba))) (q (q (w 0x2b063528ac09673 0xc9a0cbc1970021 0xe941d18b5383d6 0x2e6e24d83c296b3) (w 0x16425d3c08302c9 0x147c5d6c5950872 0x248a5d7c3b7077a 0x59a5dec5790aea)) (q (w 0x15e44944bbf81b6 0x2f0e2bc88909783 0xe8a51aca350329 0x2e825e2c3a7048a) (w 0xfcc2c84b07960e 0x15e44964bc78b26 0x2f2e2bc88269793 0x24ba5e6c5791175))))) (q (q (q (q (w 0x15d44764bcf8af2 0x2f4e2ba893a97a3 0x212a5eac5751179 0x15d449f4bd78aea) (w 0x168e2d985a297b3 0xfe0d0803f0785 0xf625edc0df0205 0x11fc2c44bdd87da)) (q (w 0x1f6e3d687da97bf 0xe6a5f0c41308b1 0x2c545f1c30114c2 0x6525f2c8b3116e) (w 0x2ed429f46c58d8a 0x2f9e1b18338976b 0x164a5f4c5d50b49 0x26dc3494beb8932))) (q (q (w 0x2fb633a89b78d4e 0x203a5f7c9b90b09 0x1a9c2948bf1954e 0xe4191810e97e7) (w 0x14ac3ce830097eb 0x2b523cec4b10586 0x10725fbc3ff0806 0x2fe629d853700be)) (q (w 0x2fee357836b072d 0x297e35a8a5f072d 0xd22318c43f0c61 0x183c1a74bfd826a) (w 0x193a5ffc1350a7e 0x2a942c14c018556 0x1802552c4710896 0xfc40204c038c3a)))) (q (q (q (w 0x30160f883f18052 0x120c1da8a010f0d 0x12cc2568ad48907 0x28062ed86528f0f) (w 0x125c5cd4c0784e6 0x193412486309737 0xe343494c098ca6 0x83c0d44c0b8b0a)) (q (w 0x30360e281c30022 0x31c06180250081 0x27408f8010804b 0x303e2a3852c8083) (w 0x11725bacb7504e1 0x1a82608c05f00ae 0x302e28286751816 0x28a3edc7db0f55))) (q (q (w 0x1b4c3cb4c1396c2 0x20fa60ac3010da7 0x1aa44664c1781fa 0x1e544d385849833) (w 0x306e238863c934f 0x20fa60ec46b0b11 0x170260fc81f02f2 0x2182610c7b10b3e)) (q (w 0x153c1a8815b82b6 0x1e5a611c69d0d3e 0x1a9a40ac6a7102a 0x15545f74c25901e) (w 0x27b4121821e984f 0x30ae2a388cc9853 0x203a616c54717dd 0x1a9c407c7ff1002))))))) (q (q (q (q (q (q (w 0xed2618c69d185f 0x30ac2c2476d8eda 0x30d660b84f89867 0x30de4ef87ad0f2e) (w 0x20fa0adc36302b5 0x165c30c4c398a1a 0x1a9c53787b89877 0x1ee646485dd0b82)) (q (w 0x20043f78b2f107d 0x186c2a3869d0ffe 0x29be1218c3a8fff 0x1a5261dc4630b19) (w 0x23242ee85c1130e 0x25c0b44987918a 0x27464e885c0987b 0x1a7261fc7ad100d))) (q (q (w 0x23342a38583140a 0x1646144c418ce6 0x54a614c66b0c32 0xd8c430804101e6) (w 0x1a8c1a88347116a 0x160c3d587ad100e 0x18bc466806f0a8e 0x25c04880110952)) (q (w 0x310461486710c16 0x186c440857b0a0a 0x11642318461077a 0x90c30c404187b6) (w 0xef433188078c66 0x310618b883e9853 0x30e434a4c439166 0x1f5c3ec87f51886)))) (q (q (q (w 0x23242ee87d78c7a 0x118c02088bf13f2 0x186c5ea83db08b2 0x2742020c8bd118a) (w 0x1e5a622c5dd08e2 0x203c3514c478f5a 0x3dc27c480f8d4e 0x20443f981670f2a)) (q (w 0x312e2bb86a71893 0x11ac20181010f0d 0x113c27c84f308ca 0x1eb43c08797089a) (w 0x22e462589df00e6 0x312e1e588c110fe 0x137c2c84c4d8aee 0x31044c34c4f89b6))) (q (q (w 0xef446188070b2e 0xf2c61b48079166 0x1044c3c8bb0aee 0x10645988c5117a) (w 0x1a9c19d86d5102d 0x2db461c8040986f 0x19cc3ff40419102 0x267431e47ff919a)) (q (w 0x231446485dd135a 0x1e0461f8c22933b 0xf2c2248b5500aa 0x267424888bb0836) (w 0x1ffc45f858d08c6 0xff446283bd0c36 0x2f5445e88b30c12 0x137c27084db0ce6))))) (q (q (q (q (w 0x297202acc39119a 0x2204008878181c2 0x2d5402d8af0933b 0x19c4304899d0016) (w 0x2676020860900aa 0x205c3a0c7610e81 0xc5c578c6a70602 0x308e41f8b6d81fa)) (q (w 0x203a52bc88114ad 0x19c44f688b506c6 0x15042b084df10c2 0x30fc52b853a987f) (w 0x104c20c88cd179a 0x186c0208609133a 0x117401784588083 0x295e4dc8582933b))) (q (q (w 0x31464ce8c3f88c6 0x23423083c513a1 0x17744ce84630952 0x22ec1e58c4493a3) (w 0x274645f88c913a2 0x22f2622c363066d 0xc5c53547ff8ffe 0xf2c41f850d01fa)) (q (w 0x1ffc45f8b931176 0x230c02a8bd51852 0x136c33988b3118a 0x2d44430405589be) (w 0x202c40681250ffa 0x1ffe466861b0d4e 0x112428680fd14ed 0x22fc2c68463107e)))) (q (q (q (w 0x22ec5e683cb0ffe 0x14dc29d83fd0826 0x19cc26d84df00aa 0x160a02ac8b3118a) (w 0x22ea3edc63d0fb6 0x22cc4628c51189a 0x2f5428288cd0a8e 0x1ffe45e88bf0082)) (q (w 0x234535cb4708bd 0x2324231847f103e 0x29dc2ee87da94ef 0x29de462861b1192) (w 0xe9a5a8c307074d 0xaac3298c2983e6 0x314615c8c22989b 0x1ffc3048c538ce2))) (q (q (w 0x1ffe5ea80551166 0x1f6462ac8130d4d 0xf2c5d488ba98af 0x1044628807078a) (w 0x2ea6248899c900f 0x261a62ccc531165 0x22cc46288071752 0x30e43ff88bd0082)) (q (w 0xae461188b28fff 0x1ffc304867117aa 0x29bc31947ff80aa 0x231430d88c313a2) (w 0x18641a1821e900f 0xd1c45a43438cd6 0x30924c3c35106c6 0x261c40749d19002)))))) (q (q (q (q (q (w 0x18bc1a186710c16 0x233443084e9100e 0x14dc2a085610ab6 0xef430d88810a7e) (w 0x1ffc0208055000a 0xd0e23185928083 0x104c3388bcd18a1 0x1543ff80410c12)) (q (w 0xc12020c6851166 0x306402040558e82 0x1ffe048881e8083 0x201e22c899d07b5) (w 0x151c28284710fb5 0x147c2c647db8d56 0x17743ed88bf130f 0x2f5440388bd1176))) (q (q (w 0x10dc30d88c50a6e 0x18b4464843b087e 0x230c02083c3119a 0x2eac27940418d0a) (w 0x1adc23883cb0c7a 0x4fc0ab88608fb7 0x14ac537c3510222 0x1ff43cf8c330d46)) (q (w 0x1e5440687f30f4a 0x22ec1e584f30f26 0x22ec35b8a769753 0x15bc46485dd0fb6) (w 0x163253bc61b118a 0x1a9a5d5c43f0876 0x1fe43b149d393a6 0x19ec2cf83b50f5e)))) (q (q (q (w 0x18f44d685c108da 0x1eb43e887ed0f76 0x13cc3c98797101a 0x17023b1c3cb0bba) (w 0x266c31e47978bba 0x1d8c27984670f2a 0x1d8e61c85dd0796 0x1a723b3c7670769)) (q (w 0x27443a2499b966a 0x1d8a4e8c3390e8b 0x201c46688bb179a 0x21fc45c84370876) (w 0x231430d85f71182 0x423b1c8c91832 0x233420b854714ee 0x29de44082430c32))) (q (q (w 0x18ca611cc1709e9 0x14143ed88bb14ee 0x23242ee861b1186 0x118c3eb47db918a) (w 0x2f543ed88bf0b1a 0x12e426984d5117a 0x17743b183c3097a 0x186c32b88c31192)) (q (w 0x231402086690956 0x201a25ecc190d0a 0x160c294846307fa 0x20343f987a50f3e) (w 0x22cc61187930f2a 0x14142a38ba90a8e 0x1d8e60c88c50c36 0x2f543b18591117d))))) (q (q (q (q (w 0x135c26984d5117a 0x18b446683c30972 0x1042558685097a 0xff430a40419186) (w 0x3fc27d44bd83ee 0x201a26bc78717ee 0xf0c22a8763881e 0x1f6e2088a868faf)) (q (w 0x1b1c2ef87a31841 0x12cc00c80030f0e 0x113427984f90806 0x1eec3bc879312fe) (w 0x1eac3d287ad101a 0x11c41e585710b06 0x11340398c488bbf 0xf2c40987d90efe))) (q (q (w 0x13e453f858294ef 0x1dae3b583b494ff 0x2a1e190816d072d 0x1ffa11bc2370c55) (w 0x12b45fb462b82fa 0x13cc2f0801d0966 0x1e4c2e085c70892 0x1eb440687bb0ef2)) (q (w 0x160c53f87ab0f4a 0xed23c9c3cb0d66 0x29fe25b87bb971e 0x14fa3d0c7ad0f41) (w 0x27144644b8f8272 0x1ee63dc88c49753 0x30e45d4cba91189 0x11fc3ff845e9843)))) (q (q (q (w 0x20343d2858308c6 0x1ee435383c51016 0x2eda3ffc5471192 0x18420d4c238922) (w 0x1a82619c6130c22 0x200c2c28c0f14de 0x1e7e2a387a90f3e 0x29fa3a2c745066d)) (q (w 0x112406885e108ca 0x1dfc27c84f30b82 0x1fcc3ec87950f6e 0x29be1e588111026) (w 0x15c44e4855b117d 0x30ac3c94a7f97aa 0x1e4e460887f1172 0x300432782a70351))) (q (q (w 0x26e64dc85869893 0x148c61985970f71 0x231445d83cb077a 0x7dc15c833498a3) (w 0x1d8430986710e9a 0x1a9c3dc88170b2e 0x4d443088b506c6 0x22f42ad853b024a)) (q (w 0xf2c02088cd18a2 0x135a3a6c8c51176 0x17840dc840307fe 0x1dfc2e085c70892) (w 0x1fcc3ec87950f6e 0x165c35388111026 0x21fc45c85231866 0x13141de88b31182))))))))) (q (q (q (q (q (q (q (q (w 0x1dfa0dcc8bb0796 0x14dc1fe844918ae 0x118c0dc88bd0ab6 0x22ec1e5874d176e) (w 0x6e602088c51186 0x135e3538bf10a55 0x1d362c984d90b29 0x20343f68c430d29)) (q (w 0x177461c86a71016 0x27223bfc8c51192 0x308c3bf47958ab6 0x6e602088c30372) (w 0x30cc23885970f25 0x314a3bfc5231176 0x1dfc45987ff0b2e 0x6e445f85051192))) (q (q (w 0x1dfe02088c5077a 0x45c3538bf10a59 0x1dfe3bf88cc8f6f 0x48c408c3770691) (w 0x2fc660b88b29027 0x295a60bcc410d29 0x230c5db84630a8e 0x6e445f85050efe)) (q (w 0x176c60b477f8082 0x1dfe3bf88cc982f 0x2314611c3cb0f71 0x31042cb8c589883) (w 0x150461f880698a3 0x314445d89c90826 0x22f40dc88bf0a0a 0x15042c14c3f8efe)))) (q (q (q (w 0x20341fe87a50a6e 0x165c353880b14de 0x131432b88c11172 0x231462c8505117a) (w 0x2ffc5f388b49017 0x4443d587ad0e96 0x160c43081f70cd6 0x158430a86110a7e)) (q (w 0x22ec4e484130a82 0x2edc23188cd1016 0x14143bf88bd187e 0x10446181b9117e) (w 0x1fe42368a8a8373 0x19ec2cf87af14ee 0x22e43538ba90f72 0x23141e588c110fe))) (q (q (w 0x17dc335cc391192 0x2eda3a5c8bb0846 0x1f5c466874b1736 0x6e41e180410cae) (w 0x1ffc466474b9186 0x22ec20786110b2e 0x21fc45c8c2b0bbe 0x232421185f71182)) (q (w 0x308c45d45df918a 0x14dc2cb8439100e 0x177c45e84110c22 0x1e4c45e45df918a) (w 0x22ec30885370b2e 0x118c24384330872 0x22fc28285df176e 0x230c0dc83c30e96))))) (q (q (q (q (w 0x6e646280410cae 0x13a45e68a7f0fad 0xf2c22445df9186 0x10d421989868e97) (w 0x18444618c4f0786 0x1042ef81b90cc6 0x1e4e1e5897e8eff 0x138426f879f1199)) (q (w 0x103c20983c3117a 0x1fcc3be87931176 0x19cc46189ad0fe2 0x15542c1477d87fa) (w 0x203409287a510c2 0xf2c29d84490ef2 0x1de61fe88bb0836 0x1a4c2ed8c491629))) (q (q (w 0x1e7c3f987f10d1e 0x23343bc8413117a 0xf0c34084e109be 0x23245db84630866) (w 0x1dfc45f85050efa 0x184c308806107fa 0x22040dc86730cc6 0x177c46280411186)) (q (w 0xe6a0dcc6851832 0x6442d144e18622 0x71e0c581c68b47 0xb522d3c1910b4d) (w 0x63410f42d5831e 0x8860c68220843f 0x88a112c18d0449 0x62c0e54223831a)))) (q (q (q (w 0x173e2da85ce8397 0xb42169c18f05a5 0x16e44fa42d1831e 0x198e2dc86828bbf) (w 0x17d22f8c5b50be1 0x16dc31945f58b6a 0x17ce2da85f28c67 0x2e72341c18f13f5)) (q (w 0x25c5ca47798716 0x1dfe26f8b388efb 0x17a2104c1850411 0x16c433f45e98b5a) (w 0x102e1d6840a8cff 0x101a204c3ad0811 0x6141054407875a 0xb260c382c88417))) (q (q (w 0x6ea163c187058d 0x16bc31441bb8306 0x12de1d784b68c53 0x6fa103c185040d) (w 0x60c0de41bf8306 0xf461d583d0837b 0x166a2cec1890b39 0x6242cf459b8312)) (q (w 0x1e4e3598b2e8b3f 0x303a3cfc095158d 0x1ac413f47ab8ade 0x89e0c6822684ff) (w 0x2cda39dc73b16ed 0x63c57d47b9812e 0x1ffe35b8bde8fe3 0x3032405c6b71549)))))) (q (q (q (q (q (w 0xeb45fb480d831a 0x22062b78c2c875b 0xa3c3c3af0f0d 0x1b2400146c78d8e) (w 0x1b0636080028d93 0x8a001c6c30005 0x1c0c0ca40238db2 0x1b6638281948d87)) (q (w 0x652381c7070329 0x1c5c0f041958e16 0x8ee38f823a83c3 0xed2173c73505cd) (w 0x1da41da47058eca 0xfa63b983e8876b 0x1bea353c8170d4d 0x200417346fb9002))) (q (q (w 0x1bc63f986f085cf 0x1b8a1f4c7f307d1 0x1f6411d46e38fb2 0x1bce3d686f28477) (w 0x1b9237ec7ad0df9 0x1d8437a46e58ec2 0x8e3b080228deb 0x1eba0f0c76103c1)) (q (w 0x1fe43b747078ff2 0x1bde3fc86f68e17 0x1e2a387c7f90e1d 0x1fec36047178ff6) (w 0x1b663fd86d88d83 0x1b72382c7fb0e09 0x1fac38146dd8fd6 0x1c7e3f587668e07)))) (q (q (q (w 0xa389c7cf0e25 0x1f3c1da40038f9e 0x1bb63d186ec876b 0x1b1a39ac7a30f1d) (w 0x1e8c3b546c78f46 0x1c763a9871c8ec3 0x1b223a8c7530ea1 0x62c00846c98ea6)) (q (w 0x66e0cd80108317 0x420c8c1910021 0x63c008418d831a 0x6660cc8010831f) (w 0x423a9c8a10021 0x22a40084765915a 0x1da642f80108ecf 0x423b5c8a50021))) (q (q (w 0x240d44011903a 0x3600681a88013 0x1672007c00f0351 0xec42cd41a98762) (w 0x16761d8859e8b37 0x166a0d4c5ab0351 0x16ac2ce459b8b56 0x167e2d985a68b3b)) (q (w 0x1dfa2d3c1e90b9d 0x1abc4f945b98b72 0x1dbe2b9880a8b9f 0x22023b9c6b11309) (w 0x15d43ce477f8d5a 0x135426985908f17 0x6e446183c30f1f 0x142428087608f3b))))) (q (q (q (q (w 0x1eb61e284588f47 0x1aa42198bb70cd5 0x18444668bcd1176 0xef421186690fae) (w 0x17dc32b88c30f3a 0x19ae34281b90082 0x22ec3a5c4010e95 0x18f430e88cc8f3b)) (q (w 0x1ebe33588c70bba 0x1e723e7caa70ef5 0x194a3cec4630922 0x2c44124819d0be6) (w 0x31123f5cbb70fb3 0x1e7461047f3822e 0x22f45ea8c551422 0x163446686a9118a))) (q (q (w 0x34004818e8ff3 0x20063d788c88ff7 0x2fca405caa71849 0x10fc32848178802) (w 0x217e1f18a34903b 0x28d2440c3a3116d 0x40a450c5e10bc6 0x22960b281630056)) (q (w 0x2c82454c05d0445 0x1d52456c00b01c6 0x2654295497f935e 0x30943fe8aa70d42) (w 0x274c3204985935e 0x26561988604930f 0x13d24d6c77d08bd 0x201a4f9c69314d2)))) (q (q (q (w 0x1e74400440d881a 0x22f433588c708c6 0x137c629479d97aa 0xf0c45985a309aa) (w 0x137e3358bd51186 0x20061bb812302ad 0x231c33984db0ff1 0x134c62947f98cd6)) (q (w 0x28443fc879d0b1a 0x137c4d78c550fa2 0xf0c45988c50b46 0x30643358bd51186) (w 0x1f743a0830089bf 0x1ebc07e83170572 0x2bd426d883f0ce2 0x230c23184911192))) (q (q (w 0x22cc33585a3118a 0x19ac5fc874d0972 0x230c1e1855b0972 0x137e5d78c1909be) (w 0x1cc335c11102c9 0x116402d841e8f3b 0x92458847af88be 0x31523fcc64d0ca6)) (q (w 0x231c4648c0316e2 0x27ee091834893eb 0xe62537c3690d95 0x55253bc97d1576) (w 0x2a96090816500a2 0x18f2563c37f0749 0x25fc1cd4afb93a6 0x2ce61de851e965f))))))) (q (q (q (q (q (q (w 0x56406b82f301e9 0x1eca5bbc16302aa 0x159c5f54b958d92 0xe8c1a886a2973b) (w 0x2bc461283071502 0x2f7e15c88b301fa 0xdd45f3c0590445 0x2fae0b28349069e)) (q (w 0x176c1cd89990d29 0x2fce328864d04e6 0x3400780091585 0x303618b89b697ef) (w 0x203a607c0070275 0x203e46388c90c3a 0x16324c3c61d130d 0x10cc29b4c219672))) (q (q (w 0x137e34284de9847 0xe92616c4910b25 0x31161398c3f86a2 0xff4229866b0a59) (w 0x312645e86111866 0x2aec627cc2f0d41 0x28942954c51916e 0x1f943d0852a944b)) (q (w 0x165c0b2865b0222 0x314e2538c330176 0x124c62bc3290569 0xe8c1d281eb18a6) (w 0x1a8430e8351118e 0x1d0c25885410d3a 0x22f446686751192 0x232c46183c30ab6)))) (q (q (q (w 0x31245f54c5389be 0x45c2cb82b9116a 0x14ac32d865f0222 0x314c3fe879b15d6) (w 0x12c443085410e86 0x22f42b288cd0cea 0x232c46183c30ab6 0x15942a08c5109be)) (q (w 0x233426f88cb0cea 0x2fea5f5c8c30786 0x2fac3a64a1d943a 0x27ca5f5c8c30786) (w 0x20fc28689f381fa 0x304a624c3a3060e 0x231c0b181650056 0x196c08884010b2e))) (q (q (w 0x1e6c575852b0a52 0x31241a886a10ffa 0x304e25888bb0cea 0x2c5455d81711439) (w 0x207c4598c13116e 0x21842a084910942 0x2f544668675117a 0x304e18383a2943b)) (q (w 0x2f545f58a1d0e99 0x230c1e1855b0aca 0xb5250ec4df1196 0x2fae1a58347025a) (w 0x1a82624c27316a1 0x28961b18117144a 0x1a72628c363189d 0x2a04294865b0bf2))))) (q (q (q (q (w 0x2c7c15c865e8bf3 0x1a824c2cc25130a 0x19d42a7836b143e 0x90c3194a1f82e2) (w 0x184462cc61918a7 0x317650e859098b7 0x317e13983070741 0x28d2630c0fd09e9)) (q (w 0x27dc2f285e70466 0x1ff431e86410d3e 0xb40c54c638fa2 0x27ce18b89f298cb) (w 0x19d44664c679166 0x12c441f84fd18ce 0x319e26f88cb18ba 0xf34634c3c70759))) (q (q (w 0x31b636487c298d7 0x8e431487610f99 0x1b643df85e88c53 0x2e565ca859a8f9b) (w 0x22ca637c1350a79 0x2db2606c675181a 0x4d445a88b30586 0x134c638c83f0a76)) (q (w 0xf0c63388bd18ba 0x137c4658a1d1186 0xc8458d88b298bb 0x17d40f78c2898cf) (w 0x59c01886870bb2 0x30a463388b69853 0x1244228881f02d6 0x137c46585930926)))) (q (q (q (w 0x22d43be8861179a 0x4bc092859f1586 0x2acc41f8111026a 0x2f3429b853b14fe) (w 0x31742c884d317aa 0x287446183c309be 0x28962a78a24943b 0x29fe31286231469)) (q (w 0x1a2c1d382730c85 0x1f443f68695060e 0x13b2559c7ed0d1e 0x2a0434f4c298222) (w 0xa9c1ba83a498bb 0x316e2098c5a98cf 0x190a639c359131d 0x28725abc39b16ae))) (q (q (w 0x2ebc50e4c75975a 0x176c4e1868e98ef 0x31e633a862d0c9a 0x23125fbc8c317ed) (w 0x232c34288b31896 0x295e2388a569897 0x1a3c63dc1dd0bd1 0x1cc0b04c7d936e)) (q (w 0xff42944c7f8222 0x6e42d084ab0c22 0x190c0ec86909903 0x17742cd4c838bce) (w 0xb6c16f865d0d22 0x1d843d88c83032a 0x1a7435086250c46 0x2a0456885150a1e)))))) (q (q (q (q (q (w 0x315452b87e3132e 0x11c433a8a39184a 0x321e30e869c990b 0x2a042a38675190a) (w 0x12c432d4c85984a 0x21fc64288cc9913 0x2e32642c8c11172 0x2e36347869d0bb6)) (q (w 0x28e44cb88cd0cea 0x160c2318c251502 0x232428289df141e 0xabc1d24c85990a) (w 0x30ae6158c849917 0x193a642c3b71865 0x1ec2646c65107ea 0x32146404c8f8e6a))) (q (q (w 0x194a640c5230b42 0x642274c85855e 0x1842648c3cd09f2 0xb8c33f4c938b42) (w 0x231264ac68f0d2a 0x32664658c978d0a 0x312a64dc6851195 0x6ea615c5051856)) (q (w 0x1a540ea801505fa 0x17841f4844d0b8a 0x230438983b508d6 0x564cb87c71172) (w 0x1d840ca83691101 0x7742f0835105be 0x2fb4347869f060e 0x543c684b70cea)))) (q (q (q (w 0x230430d88cd0aa6 0x2a044cb887f1172 0x13244ef8a15184a 0x299427984f901a2) (w 0x11220ddc3cb1472 0x1b220eac42b084e 0x112440f804900f2 0x1934231849f089a)) (q (w 0x2eda03cc87f1172 0xfa62dd88c308c6 0x112402480190d91 0x1e41f44019889a) (w 0x13e427980d10032 0x22e443f83cb0a0a 0x1a3c2ed85e10eda 0x1e3425b88cd0cea))) (q (q (w 0x3440dd81d5002a 0x285427984f90992 0x28e44ef8a65132e 0x30ac45c88c10796) (w 0xbec45940158a0a 0x12da03cc65f09ea 0x6ee27984f901a2 0x1e421f4c12502c1)) (q (w 0x13e406884b70032 0x265c63e401989e6 0x1cc1f440d19472 0x1efc06843e981ee) (w 0xfa422640d18e0a 0x34423583c709f2 0x15542a9867510c2 0x22e44608c99119a))))) (q (q (q (q (w 0x18d42828c2b117a 0x285451c8a65002a 0x1544466401593be 0x1eec0dd4015802a) (w 0x6e41ee83b481a3 0x13cc0dd84ab0f1a 0xfa646588b91182 0x230c1e184b90371)) (q (w 0x1786092853a884f 0x1c4e3478c7b0d25 0x1a7a3ddc7050f7e 0x65431286410466) (w 0x1ec42cd865d05b2 0x320c34785e50ec2 0x265c3f1867517da 0x2b446128a811472))) (q (q (w 0x1a5c34742d998aa 0xb6464d47bf8c7a 0x21fc45c88c10bee 0x8cc1b842d9918a) (w 0x1a7c631839105be 0x81a440c67517da 0x1014115819513ee 0x22040d489f50c06)) (q (w 0xb64463861d0c82 0x26bc43f88b91182 0x2b446128a8116fe 0x17743d888c918aa) (w 0x1c7c3b087190e9e 0x15443df85e70bca 0x22e446085550aa6 0x31545688a39132e)))) (q (q (q (w 0x11c44ef8a0f0b12 0x141400a88cd1192 0x81e3d8859a802b 0xb6631684110c21) (w 0x8da202c2af074d 0x177431e86430862 0x22dc15783a8846f 0x302c18383a986a2)) (q (w 0x23345f686750d42 0x283c2c18473103e 0x30944ef89971502 0x5452b88c91472) (w 0xea23dfcc990e9f 0x26dc3508307071a 0x3421d4cc251502 0x1efc1e583a90cf6))) (q (q (w 0x232461588b91182 0x29945f7874f14ae 0x207c232846b1472 0x277c507858308e6) (w 0x161200ac8cd002a 0x19d464340d18eba 0x5628280148753 0x32123a7c4190a79)) (q (w 0x10d4619475d8bb6 0xb523dfc5a11926 0x27d61a5888185d6 0xc5c1804c0b869e) (w 0x312e3aa839a9857 0x318e29e80e30985 0xef42ae84110fb6 0x157c62888608fb7)))))))) (q (q (q (q (q (q (q (w 0x5445f86750a82 0x22fc46189fe98a3 0x1e44db4c7b802a 0x28e453287e31872) (w 0x19d46288c710956 0x31e203cc8cd1196 0x287424b8c7509fa 0x22fa628c015117e)) (q (w 0x164a63ac01518ee 0x2f1c63a4c779736 0x1a8263ac015117e 0x2a0432f852b065e) (w 0x28e461287e3154e 0x22f42588c750a82 0x2334465867500f2 0x130c0718c7a80f3))) (q (q (w 0x289e51383a4865f 0x173a03cc0791169 0x137a63cc28b063e 0x31ee00a88bf178e) (w 0x31f632683f70b29 0x309454086a30c36 0xee44618b9b06c6 0x157c430854109be)) (q (w 0x5445f807918f6 0x3102641c8b5119a 0x1d843d8859d0d0a 0x1a8c35086230cf6) (w 0x203c2fb8c251502 0x21841b18c831192 0x230463d85410abe 0x195c45a88cd1172)))) (q (q (q (w 0x22fc03c84df07ba 0x230c63b4c7b802a 0x2fc427c4c838772 0x28e4532859509fa) (w 0x2fc634288c50796 0x137c1dc88c31736 0x1e4643c015117e 0x8a40e886ca9933)) (q (w 0x186c31989f70c7e 0x16742e287b31866 0x31041e585dd0b2e 0x23042fb8685118a) (w 0x22d4466844310fe 0x1e426f83b70cae 0x1f1c63d8015117e 0x2b446128a811472))) (q (q (w 0x326e64c88c918aa 0x100430e89950a59 0x233464d88c7101e 0x2a9c63d88bd116a) (w 0x32644648c2516fe 0x26542a08bc6932b 0x5445f807909be 0x265662888ca80f3)) (q (w 0x3082628c61b0ca9 0x205a610ca1d092e 0x15042ae88bd0962 0x28744ca88c71842) (w 0x26564658015117e 0xee4465832f18e1 0x310c61c8692865f 0x186c34e8803132e))))) (q (q (q (q (w 0x1a1c24d85eb0c9a 0x5445f832f0a82 0x23344ca88cb0cea 0x5464188be865f) (w 0x30842a089849843 0x19d419788bd0962 0x233403c89951196 0x26161e584f2865f)) (q (w 0x3032197cc87065d 0x2656466883f0a1a 0x232a456c0e51159 0x29dc45b4c0d932a) (w 0x218455d8a8694ef 0xd2411e88a8950f 0xd445ef8347074a 0x2324463880f0c3a))) (q (q (w 0x22fc5f88c0c97bf 0x5c453b4bf1802a 0x29de40f8861116e 0x203c30e8351144d) (w 0x315456888c9118e 0x1ec421487a2944f 0x1674224863d1566 0x231462083cb0bba)) (q (w 0x29dc51385f70d0a 0x23045f88463093a 0x1d7c4d788cd1172 0x2b444ef8a150d4e) (w 0x195c19788c918aa 0x157c2a08c0d09be 0x10a600a88bf18ea 0x29de34a85dd192d)))) (q (q (q (w 0x265c27e883f0642 0x325a5f8c8c91472 0x1654231849d0ee6 0x315456888b717e2) (w 0x5445f84df1192 0x232427e8a768ee7 0x269253bca39132e 0x1d0c51386431902)) (q (w 0xc1c53b859508c6 0xddc1d283a304e6 0x1e446684430ee6 0x31545688c25154e) (w 0x15ac2a0832f1192 0x137c1db83b918ea 0x22f400a88bf181a 0xa2c1ca40158852))) (q (q (w 0x19f433d8a7f063e 0xd2a03cc6a30d42 0x18f2197c375042a 0x1dce23384298c46) (w 0x26961db85eb0ff1 0x289e54089971719 0x38c53bc41d0a79 0x2e365fc84c30016)) (q (w 0xf0a2f0c4ab0bc1 0x314a2b0c5630ac2 0x158e3088619087e 0x1c6638187190411) (w 0xff432d86970c01 0x49429d853d0956 0x592300c55510c2 0x18b43084bf180e6)))))) (q (q (q (q (q (w 0x154427f8582981b 0x136421c89809843 0x30e6316864c9303 0xe5a620cc630a6d) (w 0x4a429d4c4386b2 0x314e1ac83988253 0x196e51c87e30cb5 0x318e1dc83bd1439)) (q (w 0x31c61e380ff0759 0x30e24c2c4b11309 0x20544c24c399736 0x26163d38582902b) (w 0xf0a63ac3f31349 0x15043514c7b8872 0x320e1ba83a09903 0x1b0a643c3631169))) (q (q (w 0xff43d64c978e0e 0x326e04881649933 0x32642944c9d8222 0x3266533879b09e6) (w 0x1e8427a8c290a55 0x18b41e14c9f988e 0x328e0928c9a9943 0x5bc0bc8861103e)) (q (w 0xfb44034ca5907e 0x134c4e44ca788b2 0x327e64f89de9393 0x90c10f4ca98962) (w 0xa4436c872c9957 0x1cb62838c608523 0x13d4279801f07a1 0x1e9c51387a898c3)))) (q (q (q (w 0x32b602c845c944f 0x30324e4c4d91391 0x26a42c24c0d881e 0xa1c14586ca9353) (w 0x32c632c8300995f 0x2fbc652cca51179 0x232c00a88bb1952 0x18fa654c8bf0a0a)) (q (w 0x10d45d84cb384e6 0x11641e283e89763 0x311c2c1846308ee 0x26bc4ef867b0f4a) (w 0x22f420988c91752 0xfa632b80151176 0x117265ac7a10a59 0x4dc29f4cb7882e))) (q (q (w 0x14a445e4cb9897e 0x264e20789929977 0x1d8a65ec4370c99 0x17c0b24763876e) (w 0x10dc3ec4cbf88c2 0x330617582d08fb3 0x2eda65eccbd0ff1 0x330e40387d98fb2)) (q (w 0xd3a662c5ed1801 0xe9c58a4cc7859e 0x18fc34a8273060e 0x18744d787d10fda) (w 0xe9c53f8cb29993 0x1a541838b15062a 0x19f43e887ed07ba 0x2ea44d784ad0372))))) (q (q (q (q (w 0x231c1f48c9f0956 0x230446485dd1992 0x2314459887f1172 0x109c1fe8cba87d3) (w 0x12ac3348c0d0c22 0x26120dcc1b90082 0x6e45db8aa708c6 0x141434288c30082)) (q (w 0x160c2318cc28083 0x230c02089af0f4a 0x23341f480151176 0x1932020c6850a0a) (w 0x3640ad41b9982e 0x2443be88b500de 0x1a8c33883510696 0x186c31786090c1a))) (q (q (w 0x6e400a88bb00b6 0x289c25581110ce6 0x22f42b485290f56 0x117c22c83fd0826) (w 0x12341dc83b71166 0xfa400a88bb0082 0x1e943cd8685119a 0x1ea44cb87a71502)) (q (w 0x22fc65485050b0a 0x56c1e28c3482b7 0x22cc2c287a514ce 0x307a0adc8bf0a0a) (w 0x18ac45b8c8d055e 0x109e0488c1e8373 0xf5420b89e51585 0x56c213845f08ba)))) (q (q (q (w 0x5445d8041091a 0x1a1428288cd07d2 0x2d420adc8bf1952 0x6e434a88b70c8e) (w 0x26bc22f87ed0c56 0x1fe42ed83ef17de 0x1041db848d02b6 0x5445d88cd07d2)) (q (w 0x32a445f85050d0a 0x56e4e186948083 0x16220dcc7610fcd 0xf943dd43e98a0a) (w 0x1e943f685890d1e 0x18ae25d853a884f 0x26bc3d285050ffd 0x2d0c27a47a79192))) (q (q (w 0x277c40f8c470122 0x49400a88bb0f4e 0x13b427a47a7917a 0x16ec33a842714ce) (w 0x1e9c31a88b91182 0x1504092853b0956 0x155443088cb117a 0x1042a385510aa6)) (q (w 0x1802213c8bf119a 0x16646128b7f163e 0x49429e8413118e 0x22f42a0855510c2) (w 0x22ec45f80410a8e 0x14142134601802a 0x23344658601118a 0x12fc0944427917e))))))) (q (q (q (q (q (q (w 0x13cc1e289ac8253 0x311c2c484630bc2 0x4a44d789df0f4a 0x218400a88bb084e) (w 0x23342a388bd0aaa 0x14140208541117e 0x311c3f24427917e 0x1e9e048845e8c03)) (q (w 0x78c0e347a9878a 0x1a5431d839a83c7 0x283c4cb87550b12 0x1eee4ef8a39135e) (w 0x32923f2c3d508bd 0x5445d88cd0a8e 0x10645f8041084e 0x13ca213c4b109e9))) (q (q (w 0xfb43d347e78962 0x11542ca8b9d143a 0x230c00a88bb18c6 0x19d452f47ff8082) (w 0x318c22a859290ff 0x230c00a88bb0082 0x19d425889f2916b 0x23064d78a469173)) (q (w 0xdf40a948c79192 0x58c06b8c4d17ee 0x12ac64c48c9823e 0xe6c33187550ce2) (w 0x2f9445b819f0572 0x9cc03788c90562 0x1934329862f0c12 0x232c34288c5118e)))) (q (q (q (w 0x22cc07e83171172 0x22f42a087ff0efa 0x20fc1fb84fd119a 0x117c2af87af082e) (w 0x28742ca83ed08b2 0x318c22a88b50ace 0x230c00a88bb0082 0x18bc03788c88563)) (q (w 0x1a1446288c70c9a 0x22cc18b88b91196 0xac40bb88b70efa 0x1ebc22f8459082e) (w 0x13f41fb83ed107e 0x22ec63184550b2a 0x207c46688c3002a 0x22f42b38a1d0ffe))) (q (q (w 0xac602088b50abe 0x1fe2331ca210671 0x28741fb83ed17c2 0x1df64618c6308aa) (w 0x164a3ffc0fd0605 0x22ec63184550ad6 0xedc15888c3002a 0x1044ca88cb09be)) (q (w 0x203c5ef8c86903f 0x2a1c45b85930a82 0x116420986a70ebe 0x11541f6877d107e) (w 0x230c00a88bb18c6 0xedc1588861119a 0x1044ca88cb09be 0x318c22a8595103e))))) (q (q (q (q (w 0x10400a88bb1186 0x168c33840159832 0x1d0418140418d0a 0x1df607e878a8563) (w 0x59a3c5c4d317f1 0x7bc2fa480f8122 0x19ec53f481f87ee 0x301406248618cfa)) (q (w 0x22de5418690916b 0x185245cc17b1081 0x133c17048bb8436 0x5240ec8235085e) (w 0x47c53642358296 0x10be0fb825a85c3 0x2102267c50d1081 0x8641a748bd82f2))) (q (q (w 0x231e0b78840918b 0x9ba464c16d1081 0x122420f4985853e 0xd8c351499588c2) (w 0x17942f38a7e935b 0xb8609082e09387 0x2fba50ec21d069d 0xd941cb4a278a32)) (q (w 0x9ec3614a478636 0x15941e14a8784ea 0x9ec0ca4ac38ace 0x4d429f4b1584ea) (w 0x2ea6175834e973b 0x345364bdf8696 0x20825f2c8dd001e 0x4ac1a54bf788e6)))) (q (q (q (w 0xb413281e2981b 0x305e150826a83c7 0x4325f2c00917c9 0x22f4410410d81de) (w 0x307e2e6826a9833 0x9b2045c08b04dd 0x8641a54c358546 0x321e325826e98c7)) (q (w 0x321a64cc29704d9 0x72c1384c878b9a 0xd41384c9f96ea 0x294626c8a50994b) (w 0x38e29e80e30a6d 0x592654c2a304dd 0x134c29d4cb38246 0x28422f4cbb89b2))) (q (q (w 0x14fc10c841c9987 0x1a1a664c34f176a 0x330a665c5a30ce2 0x2f1c28f4ae795ce) (w 0x333e1668346999b 0x29b2668c4db0a3d 0x106a669c131025a 0x335630c8613086e)) (q (w 0x147628e83b90a41 0x2fa0dcc1b91929 0x2f92290c3a5029a 0xb840ab4be591ba) (w 0x7ac1528be505de 0x164a64ac3a3074a 0x2f45994cd78926 0x2440ae8c9502ce)))))) (q (q (q (w 0xbbc420816f10c6 0xe940f582a517ca 0x325666b88d90746 0x218a66cc2e11935) (w 0x2b1a66cccd9118e 0x150465a4ac7854a 0x1adc1be8c9513be 0xa9415488e317ca)) (q (w 0x1184290849507fa 0x235c019802708be 0x326c09281670222 0x234420816f10c6) (w 0x22e427488d119b2 0xb3c1a445218af6 0x36c0198a6c9173 0x5940b3845f1822))) (w 0x148446c84930122 0xa43 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,11677712430),(12,3813882065134348640283395877810807422956617762),(17,130868802688602808906743815),(18,7674746351356946292876),(31,954875282531164297),(32,1099011915446370482),(42,1950088878576943126),(60,4237577170420660711688805435076120600887394338),(69,792729752825897095),(84,16624464202816157068238865),(104,97021019827457707991564320),(113,120960977551507),(118,3122240455364105195389349438561857214248787978),(134,381162111102365694651421744963710412275720),(148,1094495670428213395),(173,576517933217022008),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(212,194621209362531),(220,511805950012325080320407124920532285849666),(221,846853145309238580850943754310),(222,10847144907794660253702),(223,10847144912192706764806),(227,95668787273862),(228,1035923583082487942),(229,126455112851590),(230,12885680192),(234,12322848430735546228806),(240,130870057148278909912268808),(241,11879637135),(243,8560329705973257412745),(259,222108463186019),(260,10994736874783114616842),(261,10994736881380184383498),(271,837765199746654346),(272,1053944579064430763),(273,1053937981860438154),(274,1053944578930204810),(275,8633945522390900760714),(282,212523165492200682788326650029407069528578917757329434),(283,4103511361706824287961695936856609728141787202),(285,128452353101016640017219596),(319,1657386792527454249),(328,2271877479334687806636249575604240),(344,1950089428668301334),(355,11289920813158069854226),(356,11289920815357093109778),(360,102266662445202),(361,133053390684339),(362,133052988022930),(364,1085496717980950733),(368,86322065752118),(371,126034796609696959604080660),(402,1573049),(404,1515693),(407,1058452027854921882),(417,15101296721),(468,114852675792885824166387804),(470,2028466290842674116885172300431366),(474,14794739153262386675778),(488,12027736546106405347334),(500,12987084341976450596896),(504,13356040329),(514,132504104665233),(515,12175256455500821782538),(516,12175328513094859710474),(517,12175328519691929477130),(518,8486488676587890385096),(531,12618090912057635045398),(532,111225898334040836526440525),(535,1360181098931675150),(554,1026944424327389391),(577,2028478670243140771177216585777168),(583,1026937277300465809),(603,12470512453668838203410),(606,129758143275051),(615,729142),(619,4722789871818260496410),(623,1094498417932353582),(624,96718788228417419192041497),(625,4612203984615096377394),(628,1835103),(630,1261591),(654,1835225),(656,113809184702497),(666,8633913992245169733770),(688,1026942225773822109),(689,1080993118353596618),(717,194620672491619),(718,194621209395299),(719,16242262243),(721,15705358563),(722,16242229475),(723,15637995687),(732,16443482301),(743,11806479192865622130736),(751,16443408569),(752,120960977182803),(756,13282160193960348811304),(760,131957033582760),(761,128108541313192),(762,131957033337000),(764,4650209049288385189583074884517069763633700946),(768,3039575),(788,2271899778577775247328590166507581),(789,990912328840200339),(792,1067481769849888940),(793,131957301805228),(813,4722888963654916227154),(817,1562782060006162458),(821,1163291),(831,13724936101522781667380),(833,102266997989522),(851,28992077918),(862,14351864145614343323654),(863,1035941727305842822),(864,14499438098204019736582),(865,14315123789751604543522),(866,2312442300355490579888528234397714),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3023159),(871,38689463546783022402813974),(872,1026944424931451080),(873,2810167),(874,3547451),(875,2292167329575966641278903319388174),(876,14499591230488700059682),(878,3252489),(881,3481873),(882,3547409),(884,3219733),(885,3252501),(886,3318037),(888,3449113),(889,3514649),(890,3547417),(891,3186971),(893,3416349),(894,3514653),(897,14647165183078376472610),(898,14499591248083033849922),(899,3187043),(900,869293696008290350),(901,3187015),(902,120960977100942),(903,3186983),(905,931039717589260245355782144072),(907,3219795),(908,2150183021712667094620374800023562),(910,3350827),(911,14647165200672710262850),(912,111225898334040836727767088),(915,20335034462),(917,3547439),(918,12618009847263738126361),(919,3186995),(922,3318099),(923,1008927826727501980),(925,1035924132972388494),(928,3547447),(929,131957301846209),(930,4722789854223926706202),(932,1693423836420571161),(933,100949254004975754705240143),(934,15101239504),(935,1058466873409224843),(936,3350845),(937,1035908187906162790),(942,1085481872358776937),(943,3547457),(944,14942313105852063088706),(945,1058472370229600461),(946,1089951383434608754),(947,1080944184179867760),(948,702641815480746012),(949,1053922586415644778),(950,15052993570294320398402),(951,34155733486843123370377230),(953,111225898334040836526432333),(956,1080959577744744497),(958,284754017687061764280986845209),(959,563003285842886688),(960,1466515),(963,247615513981974117185715519494),(964,3187027),(965,70730278001255868624650444),(967,15101239507),(969,1693417238075727897),(970,8670983144970466771151),(971,1612350795918622790),(973,3383643),(974,221199),(975,129204361674891),(976,3514715),(977,1824012830639751234),(979,114363102445713),(980,114363102011463),(981,12765709902292852490266),(982,114363102478407),(983,8634058125577939419334),(986,279805884750263087619675389990),(987,38689094629935189449990173),(988,14698537099),(989,316946805790553200695861248032),(991,73450951463264434129682638),(994,11208343687),(995,3449191),(996,13872528072909080952857),(997,1058448728514674830),(998,2271889873848535090615370251567138),(999,2842959),(1003,71032878431577794735104200),(1004,72846414743961176427290824),(1005,1090000317541212365),(1007,1914089222441615402),(1008,11142315338119445266446),(1009,3449203),(1010,936862535436583047),(1011,12618090912057635045446),(1013,72846414743961176427299016),(1016,106115355795602),(1017,11585118278274758623261),(1020,1085496168627699916),(1021,8412526043962317013138),(1023,1396146674501730329),(1024,990898033444233364),(1027,1035942277397692616),(1029,23287824478),(1030,69823878608786598065922194),(1031,13892763793),(1032,869297544366366874),(1033,106115422896285),(1034,38689869442727531560763471),(1035,38689574254288856049926223),(1038,1085489020191482032),(1039,131957033476273),(1054,80273610948632),(1071,16617155289764583561958767352223170594),(1072,2535590912581827826698625258684450),(1087,37783175010446620269936672),(1088,133053592002706),(1090,842253403660337206),(1092,837749804301860922),(1094,113813011087535),(1096,927821796849270862),(1098,981864992377716826),(1100,1445688469694529562),(1102,125903880405126),(1104,2129908054257763068531062230843426),(1106,1261714),(1108,1053937981860438171),(1110,1053958323832209555),(1112,98967590600828),(1114,7674741852705658118286),(1115,113647292049881669286297696),(1116,1094478076094660755),(1117,1062978718233125003),(1118,53329938096145),(1120,4722875446258695864376),(1122,1058448728716075162),(1123,53329938096157),(1124,35737752051741),(1213,8264925050529462878257),(1214,864786795631353905),(1215,21542994014),(1216,125359158403281),(1217,113813011112078),(1218,869290946491195534),(1219,38690238422652149052342320),(1220,1364621477110136854),(1221,1035951067181686880),(1222,126458870415449),(1223,4722789856972772868128),(1224,131956428636249),(1225,1058459725644046478),(1226,579421832554398342737652990090),(1227,3449209),(1228,3088705),(1229,13614273655877214765148),(1230,114363102478471),(1231,13909421554458692288560),(1232,96718234961208694821617681),(1233,1661854653933240334),(1234,1085496168560591049),(1235,103670111835338168452448288),(1236,113945981302062516437450784),(1237,316947712484917911668748910624),(1238,114852675792881974466011165),(1239,27717009502),(1240,309513724207903388917081309210),(1241,13872528067959466762265),(1242,1715941834557685816),(1243,576524530286788664),(1244,4722803383716721328160),(1245,4722803383716452892704),(1246,3383611),(1247,8855473062466563088465),(1248,3481959),(1249,2535581007852440150095804284436514),(1250,4722888962555740143704),(1251,316932297315451575566866841614),(1252,1058466323519676623),(1253,114912858300570),(1254,1026940026280878283),(1255,8412692695292820635790),(1256,4722789854223926640666),(1257,24764219486),(1258,4722875446808451612720),(1259,11142297321521979711530),(1260,102814672461867),(1261,15033172057),(1262,8855419025868775497821),(1263,28723642462),(1264,8855139778499468304443),(1265,10134642830),(1266,1204366),(1267,11806492703664235741216),(1268,11142315338119512449038),(1269,111225898279984445247660080),(1270,1094477525801844870),(1271,1013423728900579470),(1272,1396151622304153638),(1273,38689906295679983194398745),(1274,8929066403223441719442),(1275,1711436585125765173),(1276,1085491219147604166),(1277,103366643826845),(1278,2629947),(1279,1026944424864342170),(1280,132505111232617),(1281,132504104665263),(1282,3121505),(1283,132506252411087),(1284,13892968602),(1285,78620316319790),(1286,657604169671082030),(1287,3514721),(1288,3481935),(1289,132506252411081),(1290,3514703),(1291,2744623),(1292,3449143),(1293,2580783),(1294,1058448728715903115),(1295,316950433232081307792522321937),(1296,2842939),(1297,3416379),(1298,316950433268988321034756644893),(1299,4722803383716720934937),(1300,80273610948732),(1301,864771402066083904),(1302,1008886590141939808),(1303,837755852756664378),(1304,851282596235452572),(1305,869296995013394588),(1306,2028448957264014187371642338213922),(1307,8412728729038447321295),(1308,28186771550),(1309,981864992377716831),(1310,981863339888590894),(1311,8043438020307035308110),(1312,3481903),(1313,235228254575038016285747322894),(1314,1884275),(1315,11806492736650255704096),(1316,123151745228855),(1317,106115288703152),(1318,35063091961344752762634262),(1319,12953493680),(1320,8412728729038447386824),(1321,14630510646),(1322,15369715807),(1323,38689795628729639025442895),(1324,3383607),(1325,1697887849535553558),(1326,12013748371),(1327,4280040977605979471904),(1328,2629943),(1329,1445686270402805782),(1330,3449175),(1331,3383639),(1332,3088727),(1333,114363101986951),(1334,80273610948662),(1335,1012672734756945604285477224482),(1336,4722789847626051534862),(1337,1950085030084919310),(1338,2810191),(1339,70730278001249820706291850),(1340,792729753295634571),(1341,106115489980589),(1342,15033114678),(1343,20771479616325677961960456857401491490),(1344,3416445),(1345,123158187999289),(1346,113811198787734),(1347,117269494144196338226946082),(1348,13892796555),(1349,14315123807345938333762),(1350,11745312907),(1351,113811266068650),(1352,120409073827982),(1353,864771402401169472),(1354,78624410157102),(1355,102814740168794),(1356,96217603424395),(1357,102816082477195),(1358,1080970025589129360),(1359,18136064257745605194104854),(1360,14698070163),(1361,3383631),(1362,120956816359563),(1363,3416411),(1364,1896072624640409638),(1365,1013424823445880910),(1366,123708951339183),(1367,132504104698029),(1368,68917073707744516361486534),(1369,124526480440042138572095568),(1370,1035947768780996691),(1371,1089997568291422291),(1372,85766269542459),(1373,783712101432008750),(1374,1053928081825734717),(1375,1612350795918393382),(1376,279805582334340743224279564335),(1377,1026944424931295389),(1378,31435871654542306642804758),(1379,106114483200145),(1380,842269899086741643),(1381,8892393619499202773160),(1382,16107962497),(1383,132505715417264),(1384,3481969),(1385,1008926173768187997),(1386,2028448957264014187361744988487686),(1387,94905289007684416478355482),(1388,16443211961),(1389,13872528072909081215032),(1390,8892199940523017183388),(1391,3383659),(1392,309519165923816336767138267192),(1393,96718788228417968880746513),(1394,1040445877024571527),(1395,70730204160225930346872970),(1396,12953518141),(1397,3383667),(1398,8892384587557446713513),(1399,8634062630277010899082),(1400,4722789852024635015190),(1401,770200208474726534),(1402,1026944424797208783),(1403,316950433268979299540374323232),(1404,1035947767102824487),(1405,4722875449008146071632),(1406,15033172025),(1407,12550586515),(1408,10537320595),(1409,851282596570955932),(1410,111225898279992692725637137),(1411,11621957729826135277624),(1412,113256207949902),(1413,14698373262),(1414,113812742193233),(1415,8929287095548503801968),(1416,130307833036972),(1417,102816753819802),(1418,122105197422654854925770786),(1419,120960977617083),(1420,1163287),(1421,2332712332674627857776404397793306),(1422,16926990841658739207225358),(1423,3416435),(1424,8633918497494601515146),(1425,8006823787225169404044),(1426,1237131),(1427,16616688732438838669006218255830958086),(1428,2028404384168011861222355525255174),(1429,14698127502),(1430,837748151007264784),(1431,4722789856972504432672),(1432,1396146123604959254),(1433,936862532081139847),(1434,3121521),(1435,14698004619),(1436,14564303048),(1437,1666400589322010674),(1438,13651153627725911515191),(1439,14020102025498757660732),(1440,14161232019),(1441,10335928343),(1442,13872528066311206142008),(1443,13355827335),(1444,13893189767),(1445,13208332681418425950255),(1446,3121467),(1447,13892763783),(1448,12953452601),(1449,12416614577),(1450,129207784136843),(1451,316946806048744554688024018976),(1452,12953551028),(1453,1058466322848465038),(1454,1058448728581857422),(1455,72846488503903778604712080),(1456,129207784038539),(1457,4612203984615297712183),(1458,113254932619319),(1459,1360165705768886314),(1460,1400971),(1461,7084252354570109820987),(1462,576512433041326105),(1463,316932297315487608762469187606),(1464,3481963),(1465,103915594293390),(1466,96218677321870),(1467,990908476791406732),(1468,8633913992245169840270),(1469,11585073225236054728730),(1470,13355929156954310008879),(1471,3416427),(1472,7121204400513036157064),(1473,121510733373582),(1474,1085481323140268174),(1475,1950091627960090666),(1476,1085497268072218825),(1477,120409074057386),(1478,73148646153823889913397452),(1479,986403780672577675),(1480,123151745212439),(1481,1085491220020134095),(1482,262474119589653374185372729350),(1483,82469412519982),(1484,1058466323049865370),(1485,1085492869623087313),(1486,120410617757883),(1487,1080943079768596527),(1488,13872460506818700574776),(1489,1396207697464320022),(1490,114852675792884724251983932),(1491,10335953035),(1492,851283146058317978),(1493,130307229155533),(1494,15101264077),(1495,1843405),(1496,1026942225639629000),(1497,114363102478511),(1498,120410617782426),(1499,8892393619499203035336),(1500,1026940026280837319),(1501,1089998668340707494),(1502,14631419999),(1503,10403078286),(1504,15369617503),(1505,927821796849270879),(1506,12953518253),(1507,15101296841),(1508,128656685744223),(1509,113259362115600),(1510,113261375381550),(1511,131955220676703),(1512,119859250454586),(1513,126458467762271),(1514,119858445148206),(1515,14630510616),(1516,131956025983071),(1517,14161207430),(1518,119310837670022),(1519,102816485294234),(1520,1058466322915647686),(1521,316932297167909149824252117014),(1522,98967590600758),(1523,1053937981860438159),(1524,133056142303399),(1525,1089974476467503274),(1526,4722929496051294076984),(1527,4722803383716721393696),(1528,1261583),(1529,596758433233332599421036593184),(1530,84628054184646193696653329),(1531,648571678091763766),(1532,8634067138824709456076),(1533,11806479192865420607517),(1534,120409141239986),(1535,8670992152169519997106),(1536,1085497268139204777),(1537,13356005721448725102666),(1538,13356179593),(1539,132505110650929),(1540,8892384613399460028624),(1541,1089973925570625682),(1542,986391685037899933),(1543,8043618171440365387911),(1544,114363102093451),(1545,12953550905),(1546,1544765462205054998),(1547,1085473624813813926),(1548,79171347202081),(1549,111225898279994892219064399),(1550,871548476862227118711013711904),(1551,1049465718582927530),(1552,106390195055573523063545936),(1553,990912328639324365),(1554,27918336094),(1555,38690238350587407785787421),(1556,221207),(1557,1396146124410265622),(1558,132506252443855),(1559,25569525854),(1560,4722929496601989464156),(1561,8707921672962785788108),(1562,1085463728873414798),(1563,4722789853673566847002),(1564,72846451646456524242059469),(1565,123709823844433),(1566,113809789468811),(1567,12953452605),(1568,1089992070801293514),(1569,96718788498638895130804256),(1570,12952510513),(1571,3514711),(1572,12952477745),(1573,15200693613226860347424),(1574,132505111371945),(1575,4722929496601049923644),(1576,1085495067505197165),(1577,96718788498638895130738720),(1578,28455207006),(1579,8855270418630105694352),(1580,8855504637700056121546),(1581,8855495625552529318092),(1582,15385161086953331720252),(1583,106115489013809),(1584,846849518089057878094476066888),(1585,1058449279075868826),(1586,91819019985034),(1587,132504104689837),(1588,2028466290842674116884622544617478),(1589,247615514018881117783767400466),(1590,13318846477486608433158),(1591,120960977551547),(1592,16617195854583186365518839431452352518),(1593,38690238337060664039047200),(1594,1085496168560664777),(1595,1085492869623152852),(1596,11806479219254303875113),(1597,1026942225304133832),(1598,1085497267669565641),(1599,10066550799),(1600,14020520861914041778236),(1601,869297544769175725),(1602,1085495067505336465),(1603,8892380109248801398926),(1604,1666395641519816795),(1605,132504104698001),(1606,132506990485680),(1607,2908499),(1608,103375480425478781204512775),(1609,1094504467595583690),(1611,13097638680886774136866),(1612,1085463729074946190),(1613,13892796561),(1614,13892722715),(1615,1035924132972314758),(1616,8892398125847609508040),(1617,120410416062609),(1618,896312544523829383),(1619,1035947225267167434),(1620,1085463728604979342),(1621,1067455377946534026),(1622,936862535503929483),(1623,123616834470152191827386402),(1624,93696068076206599713513494),(1625,12550643854),(1627,1058460275534053515),(1628,1094495119531794579),(1629,120411087610010),(1630,1085496168627699915),(1631,113812742193291),(1632,103916332540050),(1633,114363102445743),(1634,1085497268072095913),(1635,1094477525197996179),(1636,542281213413427157804422217866),(1637,1099006967375610034),(1638,123709823852756),(1639,1094478076094881962),(1640,16443449544),(1641,102814740168758),(1642,8670987648019868237962),(1643,123709823770769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546963,get4 s2546963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117422f84351771 0x32561be83a29773 0x30406181ed07e1 0x32d6049826e83db) (w 0x33661bf837d17c9 0x336e2e583ef0be5 0x9266ec5d70395 0xfee06381f507f6)) (q (w 0x316266fc0330205 0x1a7262ccc930b42 0x70c13546898d12 0xd2c07083469927) (w 0x282c0478bf699c3 0x24446a4bf79166 0x338e23f84711042 0x5540ab824b00dd))) (q (q (w 0x238c23a882099cb 0x36c6088a6c99cf 0x6d452d8ba099d3 0x1236246845894b7) (w 0x33ae06e802b031d 0x33b60ce82971595 0x293633a83171499 0x268a677c72b04b5)) (q (w 0x2dba4d1c7210406 0xe225b7c6a50622 0xd5c5b74cf185d6 0x2f8e1888be296df) (w 0x63a679ca630735 0x135463d4cf581ba 0xfac63dc53f0a7a 0xc44531839699ef)))) (q (q (q (w 0x302a531c6a506ae 0x1a945f14cf9842e 0x6340c5827097c7 0x33ce1888cf299f7) (w 0x20a265fc097197d 0xa0c140893f092a 0x298e0b68a6299fb 0x29aa67fc1771341)) (q (w 0xfc422f4a6b813a 0xb520fac0c503ea 0xfc61a5834f06e6 0x286e12d8a1b0669) (w 0x184630c8cab0c21 0x1172655c28117c5 0x2ca267bc46119ee 0x208a680c1b7035e))) (q (q (w 0xb0c32f4d03850a 0xff430d86149a0b 0x197e58f865e9a0f 0xbfa684c72b04b1) (w 0xa0c2704d0b8586 0xec42d58b2889c3 0x320e1538c829a1b 0x343e0fb8351138d)) (q (w 0x314a688c47f12e9 0x37c0b44d138502 0x10bc1a74d15825e 0xd24687834e885f) (w 0x130c26a853c9a1f 0x14344d94d17971e 0x346626a84c29367 0x2e1268dc1b51291))))) (q (q (q (q (w 0x118c50043d587aa 0xaec1ae83349403 0x1a9407e8cf2970b 0x33ce2ba884b02ee) (w 0x59406d8b331129 0x244249880f177a 0x2ef42748cf31052 0x7d43294cf38aea)) (q (w 0x33f44148bd90122 0x33cc13982810506 0x28ea0fac575177a 0x59422f803301b6) (w 0x2b92679cbbd02ce 0x2ec42c94cfd813a 0x1c143c284809763 0xec03a80b514fe))) (q (q (w 0x42c08780ed028a 0x2f620a2c5590aae 0x13f42858b9314fe 0x15e4274857b028a) (w 0x245c4498937177a 0x5162ab85410aea 0x20a406e82811a1d 0x2740488a3f02c6)) (q (w 0x1a94659812300e6 0x7ec03a89c68903 0x1dc436c86c106ce 0x19641f384f707a2) (w 0x1bc43498695021e 0x1d543ac8a67132e 0x32ac1cd82c5057a 0x3f418986a50502)))) (q (q (q (w 0x1d345dc43678a1a 0x124c66b84f78b2a 0x1e16274850b8122 0xd9c5e8848110d9) (w 0x3dc1808bd70586 0x245c44989370af2 0x1a144a081ad0366 0xa041cd875514b2)) (q (w 0x29545de87851052 0x6d45e983130d4a 0x21b21b3c57503ea 0x2a5c08f8bd11636) (w 0x58c04e8a3f0222 0x2ef42bc836702ce 0x2f4c18986851282 0x7d62ba81f5036a))) (q (q (w 0x20a40fa81771095 0x15d452a8bbd0f0a 0x1844207863283eb 0x29321b3c21f0c26) (w 0x80c49e83670b2e 0x250c12882c31436 0xc5c28686d68903 0x12044a0868517a6)) (q (w 0x28fc00782ab17b2 0x29542bc8073013a 0x2f441398575177a 0x1a145e9448181fa) (w 0x165c5b18ac11282 0x118420f8367062e 0x12442428cdf17b2 0x59467980db08c6)))))) (q (q (q (q (q (w 0x2f444a1848102ce 0x13a41bb8c9517ae 0x9cc1a88251177a 0x240c1d183a7048a) (w 0xd9e2ba8a5303ea 0x164c3a68baf0ad5 0x67c15a84910903 0x2ef43c284e9070e)) (q (w 0x28ea4e3c24514aa 0x286e52a8009001e 0x4ec51dc09d02c9 0x9444e34a3f912a) (w 0x2cfc0a2869e938f 0x1fbc37286f51502 0x138c34982bd0fee 0x2f4c34289410cea))) (q (q (w 0x15d4352831714b6 0x2f6428680fd02d6 0x286c4a181cf0556 0x21b45eb89c706e6) (w 0xd44139824506ce 0x7d448183a3074e 0x2ef43c2882914a6 0x250a0fac57514aa)) (q (w 0x2b6c4a043678cea 0x2f4c3ea8685132e 0x2f641428ae10e42 0x164c27e84630922) (w 0xc1c27486a50b22 0x29545de87851052 0x19d44da83a88fab 0x1b5c5e986851282)))) (q (q (q (w 0x2ac24dac6a5050a 0x30241fb81f319b6 0x2ee403989b517b2 0x13a427e898109b2) (w 0x2ef43c28829060e 0x250c3ea854114aa 0x7ac62b49b5927a 0xd441b58903074a)) (q (w 0x21b43e98a810d46 0x1594142861d0e42 0x118c248845517b2 0x1f542a089b50b2a) (w 0x13a4352893d1286 0x1e144148a5304a2 0x296a3e9ca55177a 0x17743da84f109ce))) (q (q (w 0x270c32144e7836a 0x1fd45408ad10d3a 0x1902278c6a50fde 0x13c434889c31336) (w 0x25042718675057a 0x1a942738bd30d0a 0x15d448b8893126e 0x2f64262828509e3)) (q (w 0x13a4231849108aa 0x29545de87851052 0x1ed62a085751286 0x1fdc54b872b085d) (w 0x2d8c15c869317a2 0x2504217c4e30cea 0xa1436b8bd30d0a 0x10ba36bc5750d4a))))) (q (q (q (q (w 0x2622217c5750d4a 0x6d45eb825d01fa 0x10bc4a0868517a6 0x3282217c4fd0aea) (w 0x10bc1398651159e 0x1cc04e86d717b2 0x16543a684fd1772 0x20a418384e90f6a)) (q (w 0x250c52a8bbd0f0a 0x6b40a2442f8aea 0x21b4181864102d6 0x1b9437a874115a2) (w 0x2f443fb87f51002 0x19d45b182bd0d26 0x3f4342894109c6 0x2f5c19284f117a6))) (q (q (w 0x131426e828509ce 0x118c248845517b2 0x10bc2c8859309fa 0xc1c27486a51286) (w 0x2ef43c2882914a6 0x15d43e9857514aa 0xb0c5b7414583ea 0xaf61f783da83eb)) (q (w 0x25c217cb2502cd 0x5165de814509c7 0xce2273c12102c9 0xc5c1a88bd3160e) (w 0x137440f815d0bb2 0x1bc2b2859109fa 0x8443078bd1147e 0x223457381f70432)))) (q (q (q (w 0xc4019827104de 0x2f5c217889514a6 0x59c0b280db0222 0x15e40a28a3d17aa) (w 0x15d422a84850926 0x13a42488bd914aa 0xcc44a44f1977a 0x36c278845f1822)) (q (w 0x15d451e816702ca 0x5165de81450af2 0x14341cd89991741 0x2ca2278c6a50642) (w 0x1862031c06300ca 0x1132032c613086e 0x11d432146d78796 0x1c9e393825e8f0b))) (q (q (w 0x240a3dac1b514e1 0x346c46c47d38efe 0x10442ae853c8fab 0x26260918162922f) (w 0x184a4cdc5550b09 0x1aac31e49b58c5e 0x286e238844a938f 0x18fc23882831201)) (q (w 0x1adc60d4a3d8c7a 0x293609a834a947f 0xd64529cb870d4d 0x296e363871a94ab) (w 0x299e41a829f1221 0x258400680090ec9 0xa64149800894e3 0x34004888895b7))))))) (q (q (q (q (q (q (w 0x26c0b34b0791e6 0x11d432888e29637 0x62c1354b6f88c6 0x2e1e0068009031a) (w 0x9b4135805718c9 0x2c1e0078b0697a3 0xd2a5e9c54f11cd 0x33845e84bd58262)) (q (w 0x2e1e0078b8697b3 0x28aa5eccbd90695 0x2424004800d001e 0x315e04d8a2a9837) (w 0x193c329843b1621 0x25404d819a8877 0x315e04a8c5698cb 0x9bc107809b0319))) (q (q (w 0x1a4a650c29704d6 0x2840e449a99352 0x28aa0e4c167169e 0x14fa655c12d0262) (w 0xf2c4854cf381ca 0x346e17683469a1f 0x34760f581e504d5 0xd2a260c4d50981)) (q (w 0x346a68fc20d16e6 0x7941344d1b85d2 0x11fc4974d2183d6 0x152443e4d2388e6) (w 0x4b45164d258a8e 0x212a693c8ef0262 0x2e6c3294d298a32 0x23bc2a488649a57)))) (q (q (q (w 0x26c0f281ca9a5b 0xc9a697c26d04d6 0x1ecc0d44a4b9496 0x10042244d318d96) (w 0x34d6200844a9a67 0x159c2c9843d02b9 0x348402e82249a6f 0x2540084d2182ca)) (q (w 0xd3a69cc09b011e 0x33d40b44d3b99ea 0x21b42aa89429a7b 0x19d441a4d259a4a) (w 0x19d44a04d3f906e 0x59402c834a9a83 0x2eb42b54d438262 0x33ac1a44d458b22))) (q (q (w 0x269c2134ceb82ca 0x351e2cc88de934f 0x1c23dec70f0f79 0x352605f80c5087a) (w 0x2082675cd4319d5 0xffc3c34d4382d6 0x33d40b14d4b8806 0x353e09681649a9b)) (q (w 0x54c0ab844100dd 0x354610c8cd48883 0xe8a6a9c4fd0b29 0x18626aac3731a36) (w 0xc43e54d578432 0x1a142cf85d89ab3 0x2eee2cf8bba9ab7 0x35760058b4115dd))))) (q (q (q (q (w 0x357e1db83b90ad5 0x2b4a6b0c2630749 0x357c5e34ad39a4a 0x358e34288e49abf) (w 0x10ea6b2c4fd0b21 0x354a6b3c26b0432 0x7141374d5388c6 0x126424e83c29ad3)) (q (w 0xac018826e9ad7 0x35be10889b49adb 0x76416f842b10bd 0x1a7c34e863d0466) (w 0x129242fc6ab0c7e 0x11c42c34d71877a 0x9bc02c82249ae7 0x7940ce8d1d1aeb))) (q (q (w 0x177431f4d7783d6 0x26926bdc2831af3 0x9b24d2c3b91736 0x2e6c2c64d7d80e6) (w 0x35fe39587988b1b 0x14ea6c0c4010a59 0x187457d4d838256 0xfdc2fa4afb8d56)) (q (w 0x361e10186029b0b 0x28d24f9c50d13e5 0x117201cc03b0072 0x24c22e403b8826) (w 0x68c1c24d898926 0x1acc4a843838706 0xc4459743858d52 0x210a6c5c17b0d76)))) (q (q (q (w 0xfd42fa4d8d8a1a 0x363e286883c8beb 0x36460d2824d1595 0x129a4edc50513b5) (w 0x62a6c9c3b9077a 0x25ca6cac12f0266 0x141c42a4d978802 0x141c4a74d999296)) (q (w 0x1641354d9b90b2 0x18043304d9d84de 0x9ba300c4b1084e 0x260a6cfc1ef03d2) (w 0x2b224c1c3b7083e 0xb2c1a44ac9812a 0x62c09681688597 0x368409881689b43))) (q (q (w 0xd2c10b8cf49b43 0x14ec5694da38692 0x1c743bb4da58a82 0xaac1538be48e3b) (w 0xa941548be48eef 0x36a62af89fe9b4f 0x36ae5cd8d6b0569 0x39c15c867305ed)) (q (w 0xbde2db863081cf 0x314a318c03519b9 0x1aac3904c538d5e 0x1fee00787fa8e43) (w 0x2e9259fc6a9167d 0x15d42134ba58d56 0x1d2e2bb874a884f 0x291a610c5711841)))))) (q (q (q (q (q (w 0x6246864a478d52 0x343635b8d7299bb 0x20526b9c6b11af5 0x13645dc48158aee) (w 0x7d60b681f49773 0x27126aec12f1ab9 0x1aa45f649c58d62 0x32462bc8c9097db)) (q (w 0x295a206c3b70819 0x1aa450f4a578d6e 0x2bde3578af6943f 0x270a53fc5af14fd) (w 0x16bc43049c38b5a 0x28f635b8a3c90c3 0x2282680c1831a01 0x1ac455948a18b5a))) (q (q (w 0x2fce35a8bf29567 0x1dca610c6ad1841 0x15c439647738d56 0x1f9e2ba87e68e5b) (w 0x343250dc5731435 0x1ac41d44d0d8ae6 0x344e3578d128753 0x33b26bdc9811771)) (q (w 0x2c67c4ced834a 0x138635c84e099f3 0x205a52bc57314ad 0x28457348178aee) (w 0x31ce3578c729b5b 0x268a52ac6af14a9 0x1ac411b49a38d56 0x36be1ab898e846f)))) (q (q (q (w 0xf2c239807b0899 0x14cc20f4db18ae2 0x23cc5834db380be 0x36262098d88960f) (w 0x237a6dac36b15ed 0x8946974d639ac6 0x47c2204db7874e 0x3c6005837d01e2)) (q (w 0x170a220c5410a75 0x146074db98b32 0x36ee2098cf6981f 0x164a6dec3290741) (w 0x339a6bdc5951af6 0x20da673c29f0542 0x21aa6dfc93308e6 0x8926e0c81b08e6))) (q (q (w 0x370e30680610486 0x17126e2c3b71621 0x16dc3274dc78796 0xf2c4b64dc98b6a) (w 0x37142f94dcb9266 0xf6e4c183da9b8b 0x2f424c1c16f10cd 0x15041a14dcd80ba)) (q (w 0x37462ee896c9b9f 0x2e926e9c09509cd 0x2741ea4dd58a9e 0x375e209853487ab) (w 0x376641584751249 0x2cca6edc08f02cd 0xd8c59f4ddd813e 0x184c03286329bbf))))) (q (q (q (q (w 0x37862ee896a80cb 0x33ea6f1c5dd12cd 0x2b6c0068de5801e 0x1afa6f3c2930532) (w 0x24d26f4c005082e 0x1a8a6f5c94f084e 0x37be3508ded90c2 0x2f626f8c4010c0d)) (q (w 0x169c22f4df38432 0xdcc5c34df584de 0x36c1a44df786ea 0x22a645483489bf3) (w 0x25926fdc47d14fd 0x29c26fec9610cea 0x340078a290cea 0x6426fecdfd0012))) (q (q (w 0x16cc004800d001e 0x38060fb83469bff 0x24c2701c00f0315 0x25d2702c83508ea) (w 0x2502703c9770cea 0x2352704c87b0a9e 0x17743484ce799ce 0x4dc67983489c17)) (q (w 0x3a4075806299e7 0x2e3a074c14b0292 0x2cd43904b8f8832 0x1c82706cba5166b) (w 0x49c1a24e0f95a2 0x14342134e1186ee 0x19412486129c27 0x37166e2843a9c2b)))) (q (q (q (w 0x2cfa220c4ab0881 0x2cfa617c6a9185e 0x194a502c585140a 0xa646494e178922) (w 0x661e580189c33 0x386270dc413100d 0x14243474e1d8432 0x387e3548a7f1386)) (q (w 0xc5c28680fd0d9d 0x388616183008d9f 0x104c22f81e31775 0xd4461785791092) (w 0xc4c42283a70746 0x216433a8693060e 0x1aa4342853f1082 0x150422c85310a66))) (q (q (w 0x177460488569777 0x21245f08bbb10a6 0x214452883ed0af2 0x29462ed858b09fa) (w 0x21043ee81b514e5 0x177430e82850c7e 0x24441f88571032 0x117c6618c0900e6)) (q (w 0x2154354885110a6 0x29ce2bc884917c2 0x2eee1d4868510b1 0x13a42ca8a5117ad) (w 0x1aa431f864108c6 0xe9c602845e94a3 0x21140488493018a 0x9cc14282831032)))))))) (q (q (q (q (q (q (q (w 0x200c568899714a2 0x13a42a08bbb100a 0x28dc5eb4c058c3a 0x18141fe8bb31c47) (w 0x2944139826d03ee 0x2b7c56889970142 0x1ff44028803107e 0x15044288bbb180a)) (q (w 0x294642a861d09d2 0x2b7e27488511c45 0x2f844d28a5110ad 0x15741e1885b07a6) (w 0x214456f8bd70ab6 0x16542744a5189d2 0xfb41fb8a7295bf 0x156c1e18a5115be))) (q (q (w 0x13a442d855d10a2 0x13a44288e2317ae 0x29ce2bc884894a3 0x2846fa4a5194a2) (w 0x34007883c9777 0x2f5e428800910a2 0x3c00680090ed5 0x240c64c0592b2)) (q (w 0x244484df5801e 0x388e494800f001a 0x389649581b511a9 0x389e49284011269) (w 0x38a60d581f704d5 0x2b12715c07b1261 0x80c4704ac5836a 0x1acc4dc4e2d919e)))) (q (q (q (w 0x21643598a269c5f 0x28b2513c4e9129e 0x38c6006800f0012 0x20ac437816b1099) (w 0x5cc0b788189c67 0x55c029806e9c6b 0x1acc4dd405382ba 0x238469a88d49c6f)) (q (w 0x38e600680109a6b 0x38ee28c86b30b05 0x1d4a718c9471c61 0x2554006800f0012) (w 0x38fe18b88549c7b 0x2162538c00f14e1 0x285c2254e41862e 0x34243534a1784b6))) (q (q (w 0x390e24a86529a13 0x9c2722c6ab18a9 0xac0b14e478136 0x392e14183989c93) (w 0x822726c2c10609 0x393e19a83370096 0x16c40e982e30329 0x34162588d0485c7)) (q (w 0x25f65cf897d121d 0x23845cfc1b512cd 0x2432728c25d13d2 0x361a729c9730b9e) (w 0xc4c5974e558c3a 0x395e14f83a4965f 0xe9261ac08f1869 0x2743f24e59854a))))) (q (q (q (q (w 0x11d44c34e5b88aa 0x198c2964e5d8d56 0x397e0e0826e8cc7 0x29ba730c5510ec1) (w 0x33ac0b14a6f86ca 0x10a2731c12319d7 0x13f42c7442988ee 0x15443b6458f8a82)) (q (w 0x106430c4e658aa6 0x307628a8c1c9ccf 0x34c2730c5531cc1 0x6fa734c6750cfa) (w 0x6fe12c825b0036 0x6f2735c08f1965 0x1a242c14e6d803a 0xc5418686ca8d13))) (q (q (w 0x39c60918c9a9cdf 0x39ce31f868b0d3d 0x6fe361870f037d 0x592046c08d15c9) (w 0x2dc43014e75811e 0x39e62a385869cef 0x2e9a73dc41301c5 0x104c4ce4e7d8242)) (q (w 0x39fe1bb8e62933b 0x12fc338860f0a7d 0x187473b8e449d03 0x3a1625086509d07) (w 0x3a1e316840f0c29 0x147a744c4930b29 0x15946b54e8b89a6 0x17a2746c5950b22)))) (q (q (q (w 0x36b23dec1bd0f7a 0x9c464f8005006a 0x3a4603180b49d1f 0x17f635185fd0a59) (w 0x38da206c4850819 0x4ea749c4e913b6 0x10be0b289e5085e 0x39e6355847f1cf1)) (q (w 0xb46175878105a1 0xf0a3c0c70f0d85 0x13740ae4e95975e 0x3a662c984e89d2f) (w 0x4ea74dc2c30e89 0x1b0a74ec0db164a 0x1ac4705435f86be 0x3a861418c729d3f))) (q (q (w 0x18440998b6119ed 0xa0c2e74cf78826 0x2b3c21f83c29d47 0x6a46c34ea58ca2) (w 0x3aa61fd86549d4f 0x2c9a755c2af1c85 0x7e410081b3035a 0x3abe16e86a09d5b)) (q (w 0x294a3cdc79b0f55 0x31241814a538406 0xca45814c4984ba 0x35cc36689f09d63) (w 0x19dc32e46cd836a 0x3ace3d881950b36 0x3a9275ac4a10b25 0x92430a4ea589b2)))))) (q (q (q (q (q (w 0x80c19a4eb7847a 0x1a54266867e9d73 0x127c32944cd8d22 0x17744ea467f8bd6) (w 0x3aee2f783c293ab 0x27fa5bec40116f9 0x383c3ad4ebd824a 0x21ec33a887c8eb7)) (q (w 0x1f4e3e989129c1f 0x235a75fc4b11675 0xa044f34ec18efe 0x3b0e282858493cf) (w 0xd241a7823f0711 0x3b1e04f826e9d8b 0x3b261d583af09f5 0x6ac12a826f0029))) (q (q (w 0x35a212ac27300e6 0xf2c5a54d69813e 0x3b3604f82709d97 0xfa26e0cdc107d1) (w 0x3b0c6e085551b7e 0x209c238883287d3 0x11cc4914d239a46 0x37062c285890a8e)) (q (w 0x9b2627c547189d 0x3b3e1068ec3852a 0x3b4618983211081 0x3b4e18983171089) (w 0x26d2760cec111cd 0xa0c4c749b5842a 0x37d60068df49dab 0x29c2454c8a9068d)))) (q (q (q (w 0xc4c4104a7192c2 0x3b5e1cc83970502 0x3b6641b85471051 0x3b6e43c836b12ed) (w 0x14b429480d30d79 0x111603f807d088a 0x1a3a105ca5b0415 0x18a252dc5b10b5a)) (q (w 0x10b634e86a1085a 0x18a6004800f1c71 0x38e635a8283165d 0x3b5276ec9c30c85) (w 0x6d46e34ed58d72 0xc4c28286949b8f 0xf2c2e34edf8d76 0x3b8e16683489dc3))) (q (q (w 0x3b96496861d125d 0x2352773c98102a9 0xc4c5f24ee98626 0x2400787689dd7) (w 0x3c3b34eed801a 0x1982777c00d0012 0x1f32778c2c30962 0x93421d4ef3835a)) (q (w 0x151c49e4ef58c9e 0x46c3634ef792e6 0x15244334ef98232 0x3bf611e8df49df7) (w 0x208a77fc1b51b71 0x382c47c4db19b62 0x80c4b74f0191ea 0x68c15a4f0391f2))))) (q (q (q (q (w 0x340c47c4f05833e 0x24bc14288269a07 0x39661ba8e589e0f 0x3c2642b817b121d) (w 0x3c00680091129 0x3bbe4ae8eee912b 0x26ea785c3cb12d1 0x24e444a4f0d88e2)) (q (w 0x11cc28c8818912b 0x3c3e2c285871612 0x206a314c82d0c51 0x38d671a883902f2) (w 0x3c465eb816f1dd9 0x210a789c51910b5 0x15544994f158a32 0x151c6df4f1790d6))) (q (q (w 0x21e278cc5890b0a 0x3c4a78dc9770aaa 0x3bba78ecf0f0a8e 0x3c6278fc2a5055e) (w 0x5bc4354f199e3a 0x151c42d4f1d9092 0x3c8676c81791096 0x3c8e42b816f10f1)) (q (w 0x21ca792cf1d14ae 0x3c467888bd702de 0x6e21cfc2a5073d 0x11ec215899709a2) (w 0x2fbc51c85dd138a 0x106c30b41b99c6e 0x250c6948dc08c2f 0x34a67878f191db2)))) (q (q (q (w 0x20d21cfc37f073d 0x25d26e0c93108e6 0x25ca76cc97717da 0x380a787c8fd0406) (w 0x10ea701c00d0012 0x6741558f198bda 0x3b7676e86409e4f 0x274e14289d30f09)) (q (w 0x30c2582c5dd1609 0x63430c4f298c3a 0x3bb64398eec9e57 0x1cde29e87370a7d) (w 0xef420885631881 0x3cb60908a888ac7 0x2cda5b4cb69043d 0x3c945f74b378106))) (q (q (w 0x1d4c46087669e4b 0x2abe1bf8aae9e5f 0x36ca715ce2b1069 0x9444be4db3886a) (w 0xb8e0c182e292fb 0x269278fc2a91e3d 0x15e436b49a58776 0x34ce2bb8d328daf)) (q (w 0x37e261cc3bf1871 0x68c0784df981ba 0x10a6355842881e3 0x35e22b9c5731839) (w 0x15bc73c4c1d8d62 0x2c163588b049af3 0x39a2565cdc91595 0x61c7564e698312))))))) (q (q (q (q (q (q (w 0x26ae35989aa9cf3 0x313a593c187164d 0x15bc4d34c4f8d5a 0x34860ce8d20934f) (w 0xfa272dc3b91cb5 0x1acc34443e98ae2 0x11162bb84448ae3 0x3a2344c6a91db9)) (q (w 0x1ae403c40e982d6 0x15ce359857280f3 0x39a22bbc5771b01 0x1ad44f34d818b62) (w 0x15d62ba860093cf 0x261a300c6b5165d 0x372475249878d56 0x15be2b78c4e965f))) (q (q (w 0x6216cc2d90ac5 0x11cc22540198af2 0x313e02d8d168ac7 0x29da6b8c3b91ae1) (w 0x2bbc26184d5077a 0x215c70387488987 0x1da40b7883c89ab 0x39a605b83a494ef)) (q (w 0x3a9641181791085 0x24ec4148b05127d 0x3b7630e894a9d5b 0x19f433d83231bf5) (w 0x1a3c34a863f0c86 0x313e0058c4e8647 0x17e65538b1f0bf1 0x20c26fdc12b1021)))) (q (q (q (w 0x3cc61018f03050a 0x3cce2ca874d0a3d 0xea279acbaf094e 0x45c43e4b35966a) (w 0x3ce602b80a29e6f 0x374279dc55b1735 0x164279ec15b17da 0x30ba74bc5651d2e)) (q (w 0x3cfe4a7895115a6 0x3d061ba837314e1 0x38c2606c3771819 0xf2c49d4f4386fa) (w 0x58a7a2c4f9084e 0x59a79cc1671e72 0x16ac6984f4780e6 0x187472a827f13ee))) (q (q (w 0x395623a86d684ff 0x924d1c4751345 0x192591c5951646 0x45c49d4f49849a) (w 0x14144774f4b90ea 0x56c79e8de09e9b 0x3cf628688529bc3 0x383a6e2cdc51595)) (q (w 0x3504351869f0a9e 0x378476c4d418d3e 0x383e78989509bc3 0x253253dc37f14f5) (w 0xa14417497b92f6 0x155c34e4f4f92d2 0x98c22e469d8cf6 0x29fc42f4f518c2a))))) (q (q (q (q (w 0x268e14289a290bf 0xcd26efc54f1bbd 0x9aa7a9c35103ee 0x14147184d759aea) (w 0x227c48e8a349eab 0x28d663284e6923b 0x20927abc18d00c9 0x4cc29e4f5982f2)) (q (w 0x5f469c4f5b882a 0x5ec4214f5d98ae 0x21c6f44f5f91d2 0x3d8628c8844810f) (w 0x3d8e09681230ed1 0x3d96098812d0ecd 0x21127b3c32110b1 0x86c7334f599eb2))) (q (q (w 0x3bee77d89029ccf 0x2b8a7b4c3cb1261 0x624330497f92fe 0x1846564f6b830e) (w 0x13e47b4896a995b 0x10dc5db4f69884e 0x1ebc22c83b7077e 0x3dbe3178cec9edb)) (q (w 0x24027b8c4731045 0x16c0b44f739a1e 0x3dde200892a9eeb 0x1afe02f80570d7d) (w 0x20627bcc4530835 0x2f820bec17d02f6 0x212263dc41318f6 0x192452744f189e2)))) (q (q (q (w 0x18441eb85a49ef7 0x3df6002841316b6 0x21fa7bfc36b10fd 0x233646588cd1576) (w 0x2d5a55dc0a119f5 0x327c0c5dd0642 0x3e0253ccde714f2 0x4e468b4f818d4a)) (q (w 0x4bc3154d178016 0x15e4278892a8c57 0x1f642da8cbc89e3 0x1f641fb8cbc8fb3) (w 0x19327c1cca70826 0x2ce27c2c5b50b6e 0x25c65b4b39876e 0x3e1e141863e996f))) (q (q (w 0x2fe27c4c23d16d1 0xc1c7104c239846 0xc5c5284f8b81ee 0x3e3e18b88509f1b) (w 0x1a9427e8f8d0d25 0x2f8463a8f829f23 0x3dfc4b64c7587da 0x268a7bfc96b10ea)) (q (w 0x6d44f849a380f6 0x3e4e09a8cea9f07 0xd4455c836b11fa 0x3e5e0b888189f2b) (w 0x2fe27ccc57911a9 0x13c25fcc3bd0972 0x1b442c944f1851e 0x3e762bc89329f37)))))) (q (q (q (q (q (w 0x206a7cfc50d1091 0x11727d0c16d02ee 0x3e5c41c4db39b66 0x20cc0bb88569f2f) (w 0x20dc6da881a9f47 0x6647ab481b9a7e 0x36d679984e89a7f 0x1a82706c28f1c19)) (q (w 0x381e4bb8edb1c0e 0x34fa76dc28f1f01 0x4cc3a74d3f8322 0x3d5e334853e8e9f) (w 0xd3a7c0c57910d5 0x91c0384fa58cda 0x3e9e06080c5048f 0x188c31285e71239))) (q (q (w 0x186c5f98bcf1742 0x2a044cb86a30d2a 0x19ec33e87570eb2 0x5b452f8bfb0b62) (w 0x1a147688a5109fa 0x36d41ee86a50b2a 0x13a42af8f810a82 0x157c7c08f95028a)) (q (w 0x164c0a28f9d09d2 0x15e4498491d89d2 0x3e467c88f9897e7 0x2cfc401899715be) (w 0x15042af8f8106d6 0x164c33a814509d2 0x3e74274891d17e6 0x3a067408cc6923b)))) (q (q (q (w 0xac0818cf51aba 0x5940b185b9164a 0x20227cac13519d6 0x2f343518e250562) (w 0x2cbc32682a10c36 0x150456f8f990d4a 0x6c45408dee8563 0x17745d086cf0fde)) (q (w 0x23ac1b182b1179e 0x3f448a888f1256 0x1a943428f950af2 0x15041fb84fd07ba) (w 0x2b7c7cc8a51062e 0x36d45e3855f1f02 0x23aa158c14509d2 0xd441b18f930af2))) (q (q (w 0x3e443f78a810d42 0x3e041588bf30cea 0x2b7c5e385410abe 0x13a4352891d039a) (w 0xac67ce81451b6a 0x281a48ecba11efd 0x5146da84e918ea 0x19cc6654c758562)) (q (w 0x58c4cb8cf50d26 0x1de47d0839b0eb2 0x14c4299809d0122 0x273c5f08cc3082a) (w 0x1a9427e83ed194e 0xac46da83bb0772 0x13a42af868518ea 0x40c0b14415828a))))) (q (q (q (q (w 0x294420a85949eff 0x105674c8ed109d2 0x332c2dc85df0745 0x14cc04e816319ea) (w 0x273c3dc8be10a62 0x2b7c5e383ed194e 0x13a43428415039a 0x5146da83bb0772)) (q (w 0x247470344158562 0x6ac54089970bb2 0xe6c52187570eb2 0x3e843bc881b119a) (w 0x330c03980910b3e 0xfdc1f689cf17c2 0xeec1dc86a509fa 0x31d415881451b6a))) (q (q (w 0x157c2a08595082a 0x2944768814509d2 0x177e0f283a68a63 0x1a1c2ec81e3038e) (w 0x2f84661809d0b3e 0x2b7c1fb83ed139e 0xeec1dc8531039a 0x105415881451b6a)) (q (w 0xe20e3c4e90b26 0xe6085810f01d6 0x23844318ad7119d 0x3f40fa88ea8563) (w 0x18c20facf990af2 0x105629a8225033a 0x14c60e384631db5 0x118c147875b19fd)))) (q (q (q (w 0x14c44b34631838e 0xa3c5ab8dd10c62 0x3b440e384630d4a 0x1644274453182ee) (w 0xc441b588388eb7 0x1f743af89a10732 0x71c23186a50e42 0x85c64f4779851e)) (q (w 0x279408181668fbb 0xd447c988f29037 0x25c43188858919b 0xa3c411491d906a) (w 0x2b4434f872106b2 0x1a4c3f787f51502 0x71c23186a50cea 0xe923f7ced10c3a))) (q (q (w 0x38323fac3a71d62 0x2b8449549a186d6 0x3e3452885790a1a 0x3e742ad8b9b179e) (w 0x3e6427484631792 0x1a140a281c71782 0x71404a8bc2939f 0x293c5e6880d04da)) (q (w 0x176459a8273050a 0x273c2cf8bf30d0e 0x2f2c4d081cd1aba 0x35ac1fa83eb179e) (w 0x2f047ce86d11736 0x15042318f811792 0x13a42af855b038e 0x25741e143f5828a))))))))) (q (q (q (q (q (q (q (q (w 0x2e944d688cc901b 0x2c2a466c61d0d4a 0xe944618b030142 0x1c841398285074e) (w 0x734466880515a2 0x20b44b288731342 0x203451b81a512b2 0xfd424884930916)) (q (w 0x150421c855b0abe 0x5140e3846309d2 0x20165b188ea87eb 0x308c5e38e8b0b21) (w 0xfd40a281c709d2 0x233618b88569187 0x137c7668031169d 0x13a424581f70406))) (q (q (w 0xae461544df838e 0x136c665885701ee 0x286457a8685169e 0xd8c26f83390e8e) (w 0x4d409288f910f2 0x257425c853b0222 0x3d6c3b3896f11c6 0x20342218aab0c56)) (q (w 0x5141fa84850916 0x71c27488c30922 0x124446688e28e8f 0x23e2466c1c709d2) (w 0x25d44668b631616 0x18ac3b3809d0e8e 0xfd40a28aab1eb6 0x124440688e30886)))) (q (q (q (w 0x71c46184850916 0x2d8c47b474789d2 0x230c249891d0fde 0xc4c3a381c709d2) (w 0x21543428530901b 0x5c43bc48cd9062 0x26c23bcc8191072 0x3e84411801109be)) (q (w 0x44409287790c62 0x124c31584b90a76 0x137e7ad81c709d2 0xf0c416863110a1) (w 0x122c249848509be 0xc4c46681c709d2 0x1d1c0e384e90926 0x137e1fa81451186))) (q (q (w 0x136c665862b0fe1 0x1d6c342851f09a6 0x71c27488c30916 0x21023bcc3f5028a) (w 0x137c47088210c62 0x124c3bc81cd1da2 0x1d1c0e384e91186 0x36345b1891c89bf)) (q (w 0x230c249880d1da2 0x18c63a381c709d2 0x207c08180310bb1 0x114c22887f502ce) (w 0x32ec3158537024a 0x1d6c343851f09a6 0x122c24883f5028a 0x167c0e384e91186))))) (q (q (q (q (w 0x133c3f788e088a3 0x7347688631123a 0x13a4461849308a2 0x137e26f8747038e) (w 0x2f8c161868512f1 0x1d1c147853102ee 0x13a447e8493106e 0x239c07e88c3038e)) (q (w 0x1de4228453189be 0x137c42d8531039a 0x4d44e5853c88a3 0x230c1fa814508a2) (w 0x1b445fc43f5838e 0x137e5928f7488a3 0x2f2c7d0868509e1 0x71c5cd8d6b179e))) (q (q (w 0x13a42af855b14a2 0x7d45f944f19782 0x2ef42af84f11f02 0x2e820fac4e914a2) (w 0x2f3c49585dd133e 0x2e6c2bc83170a1a 0x1a943428f991782 0x13c60e3846309d2)) (q (w 0x2fcc2bc83171009 0x13c4298cf991f3a 0x7d40e687f504e6 0x13a45de855b0abe) (w 0xaec17341f594a2 0x391c5e640eb81d6 0x26c44488e2503ee 0x44409781330d0a)))) (q (q (q (w 0x15e45e084e913fe 0x3f40b68a630356 0x13a2173cf99062e 0x2c9a278cbc11d7a) (w 0x2a7c2f1820103f2 0x5ac71286cf0152 0x12841508bcb179a 0x249c0e384e90d4a)) (q (w 0x24ac7cc80fd122a 0xa7c5e640a98af2 0x2a45e784a71582 0x2f0c33880130b2e) (w 0x4bc09984b90fe2 0x136c139892b0222 0x2ebc4ff8bc70a3e 0x7343ad87f50d0a))) (q (q (w 0x71c23184e905ce 0x3e041b18bc11f32 0x15e44758f9d09e2 0x14c453981f5177a) (w 0x27b474040a994e6 0x16e40158b250206 0x4d47c9816302ca 0x27343ad41cd87ea)) (q (w 0x14ec29e8bc10972 0x71c5de8135039a 0x2d840b241cd8152 0x8740c641f596aa) (w 0xb9e1fa8881069e 0xd3c6b582190145 0xb9c00580dd1782 0x3e4c0b181650056)))))) (q (q (q (q (q (w 0x4d40e384e90ab6 0x2f044ff42e787ea 0x7345de813505ce 0x1e52054c0a909d2) (w 0x31642d987d70972 0xfd40a2841318b6 0x2a42458491090a 0x5a20e6c1c709d2)) (q (w 0xf5c5ad42e7813a 0x3d6c0718d3f013a 0x316c2d985a50da2 0xfd40e681450826) (w 0x2a42458491090a 0x2e52054c1c709d2 0x3e847cb41458762 0x210c0b68864838f))) (q (q (w 0xec605489ae839b 0x25da1faced311a1 0x250a26dc6b10d52 0x13a64b989330aee) (w 0x15da278cf371285 0x5e442a45319016 0x2a463945799062 0x18c6054880a8c57)) (q (w 0x5b443646a58aee 0xd8c33147479096 0x2e92331c0a9022e 0x1ff430285770662) (w 0x277c4d78b710f42 0x2a430e86ab1c8a 0x5ec42a43318802 0x284c561475b921a)))) (q (q (q (w 0xedc1dc85688ef3 0x21340bb882a8ad3 0x6d4393417d82fa 0x10e440e47278152) (w 0x2494298894a8f2b 0x10fc5db45318152 0x12742ca44398872 0xc540d88302887f)) (q (w 0x1fbe041876a8faf 0x1a0a402c3eb0b29 0x8fc5b4468381ba 0x203605489b89017) (w 0x24fa40ecedd1299 0x300a40fc92308e2 0x9cc6e448c38802 0x245604180c0919b))) (q (q (w 0x20a233fc2a30cfd 0xa0c1ca491d82e2 0x1adc35d890e92cb 0x5f47ac8904933f) (w 0x26be3c9884a9343 0xe6a4d8c9e1121d 0x1ad448949b99da2 0xc1c64146b58d52)) (q (w 0x20bc0da8820939b 0xb3410687fa939f 0x290e0ce8f1893c3 0x27861a589e10691) (w 0x2c82045c1c50115 0x3d7c4774a5193da 0x29ce14e8e5e94c7 0x21240bd80d109c1))))) (q (q (q (q (w 0x2494480892f11aa 0x20744a840d18152 0x2b0610b818c953f 0xe5c139835117b1) (w 0xe8c54e8b5295bf 0x138442d4a9d874a 0x25a40da88e289c3 0x28e60548a3895c3)) (q (w 0xe6a300c0a90c01 0xec43d24adf95be 0x135e05484d69617 0x346492899f01a1) (w 0x1fce6ef8b4d0fe5 0x13ca4cfc0a91351 0x2a42c444f38152 0x161605485848b13))) (q (q (w 0x14aa296c0a90a59 0x2a4294452b8152 0x161e05485868a53 0x13e22c1c0a90b05) (w 0x2a427d44f98152 0x13d605484f489f7 0x112a297c0a90a5d 0x2a4226444b8152)) (q (w 0x11260548448889b 0x2fba227c0a9089d 0x2a45f649a98152 0x2bc60548af0966b) (w 0x28925a6c0a916d9 0x2a44db4a258152 0x1a9e05486a6936f 0x277a5a9c0a91849)))) (q (q (q (w 0x2a462a49df8152 0x27ce05489f296af 0x6ea5b0c0a9186d 0x2a40ea41bb8152) (w 0x56054801483ab 0x26ea5b1c0a918c1 0x2a452a49bb8152 0x1ede05487b694ab)) (q (w 0x196a57dc0a915f5 0x2a44d5465b8152 0x2db60548d8a9357 0x27125cac0a91b5d) (w 0x2a469a49c58152 0x285e0548a169743 0x30ba5dec0a91861 0x2a43a24bc18152))) (q (q (w 0x2f0e0548e3a8e8b 0x38da5e4c0a91cb9 0x2a47174bcb8152 0x2f3e0548e44979b) (w 0x17f25f1c0a91d05 0x2a452945fd8152 0x261e054898694a7 0x263a5f6c0a91d41)) (q (w 0x2a42b8498f8152 0x2fbe0548d088ae3 0x9523dac0a90f69 0x2a44e842558152) (w 0x2fce0548e3893a3 0x3a6a5fcc0a91da9 0x2a40dc4c238152 0x30960548de08373))))))) (q (q (q (q (q (q (w 0x3b62460c0a91181 0x2a47944c2b8152 0x274e05489d2985f 0x3d12618c0a91e7d) (w 0x2a42b14c378152 0x31560548f2e8ac7 0x34a24cdc0a91335 0x2a40ad4c5b8152)) (q (w 0x309e0548c2682b7 0x3b22630c0a91e49 0x2a42fc4c738152 0x28160548a048bf3) (w 0x3da24bfc0a912fd 0x2a47864c758152 0x1eee05487ba9977 0x13e2054c0a913a9))) (q (q (w 0x305427a49d5988e 0x198e2a78662982b 0x18be3178eb70ca1 0x6740f582f70ca9) (w 0x21d41b188f499ff 0x34a632585949a13 0x34d6136802d0395 0x1db2127c20d049d)) (q (w 0x2502288c5110a2e 0x15542a3887b1656 0x10041018a168a2f 0x362e5978594942f) (w 0x21626d7c51910b1 0x34c56a4db582f6 0x74c12c40d38992 0xd4c1ca41bf837e)))) (q (q (q (w 0x80436381950612 0x96c0d681b303f2 0x74e3af872b04ba 0x2b5604480830ec9) (w 0x118c6efcb0b0b05 0x1acc2828dde9bc3 0x20d40bc88589bbf 0x145c4bc4e079cfa)) (q (w 0xff43cd87a48a2f 0x23423184611786 0x1adc18b88c112d6 0x25d44bc8a571262) (w 0x4444a088591916 0x15ec6cd8b2b11ca 0x2e04538479b82ca 0x2e061bf837d029a))) (q (q (w 0x9c01985170f36 0x244456a876502ca 0x21640bc88351b6a 0x39a40a945179c0e) (w 0x176c62886a28f37 0xc5c0ad87fd1bc2 0x1ab452b83b112ea 0xdf453889790552)) (q (w 0x24c43cd835106fe 0x14ec4a0479b9936 0x1e6c2a089790a8e 0x36c47281651b36) (w 0x20d428b80df01ae 0x24442bd885902f2 0x5bc42c45179b6a 0x29c228bc51710f6))))) (q (q (q (q (w 0x2b540b3479b8552 0x21ec5e1c163023e 0x21640bc816f106a 0x1e6c1d345178a2e) (w 0x54a3cdcac7192a 0x96a6dac0b7073a 0xc0c3818e7904f2 0x2bc452087410576)) (q (w 0x37863558bcf0d4e 0x3ad4703c151018d 0x378447d4e0d8942 0x7c4706837712ea) (w 0x293c5388979039e 0x35c4728db5074a 0x57c0478ad51196 0x22ac48f895f00e6))) (q (q (w 0x1e6c18380f7158e 0xf4256810c82bf 0xb042f385e509ea 0x2bc40ad86f3188e) (w 0x25d416b86b113be 0x2e046458b590a1a 0x23ec009802711ca 0x279465989410eca)) (q (w 0xc1c0af81651656 0x1bac5e180f70f36 0x60473e87010dba 0x216428b894f0716) (w 0x572086c0a5027a 0x1ff46f640bd817a 0x57e0e783b1136e 0xe8c1a8837f14e2)))) (q (q (q (w 0x606455891f192a 0xd441be815f064d 0x239418b88ab123e 0x352c296415f90b2) (w 0x4c4ef84d70f42 0x24c40b287650222 0x3c46618c65146a 0x57c1d28b591e0a)) (q (w 0x6044a088ab12be 0xf742af88e5062e 0x25e431a84db1586 0x4342c9854112c2) (w 0xfb428b894f10b2 0x253c4b085931586 0x379a0afc4fd0a2e 0x40c0298d6d06fa))) (q (q (w 0x11544f2816709ba 0x29ec4c080a1090a 0x145c4a783f31e6a 0x25840af8635021a) (w 0x1f4434489788303 0x2d341d889b705ba 0x1ac426288e5062e 0x2164455891f0a3e)) (q (w 0x57c1f9846309fa 0x20d40c088cb050a 0x39e4181415f821a 0x1a9c4e887410303) (w 0x9ba242c0fd169a 0x79424280150136 0x1aa41d388e5060e 0x29c44bc87650556)))))) (q (q (q (q (q (w 0xd441be8111023e 0x20040298ce511f6 0x31dc5d784dd154a 0x2abc48f895f12c2) (w 0x145c4a7815f12ea 0x2cba242c859021a 0x8b477946dd8556 0x1ff412d825d0d46)) (q (w 0x1a9c1d8815b0e56 0x22ac4af8e2b0f6a 0x32fc3b246eb8d52 0x193430d86eb07aa) (w 0x293c13982a11196 0x1b7453882d701e2 0xfb41fb88e5062e 0x162c561897907ba))) (q (q (w 0x25d455784850a82 0x253c4b084fd02be 0x57e42c810d0a2e 0x1e142f388610e91) (w 0xf74455891f0c82 0x25e435589611586 0xe941a88dee890b 0xc5c2428273051a)) (q (w 0x1f443f687fd11ca 0x20d4455891f0762 0x258456183dd0a82 0x145c4a789790d56) (w 0x118c24589751262 0x16442ca8ac30ef2 0x253c4b0810d02be 0x14b2086c8590a2e)))) (q (q (q (w 0x270c6a58d41027e 0x13d416e83c7079a 0x2d343a484f91566 0x247c4af850d01fa) (w 0xc5c4a0887b1156 0x1fb44ef87a1188e 0x156c47283b10ffa 0x118c49885910a82)) (q (w 0x5ac41a8d6b098a 0x253c42c810d10f6 0x350209fc9610a2e 0xe943fa8351162e) (w 0x19f453f864104e6 0x1f443fe85e70bca 0x247c1d8815b136e 0x239418b810d1156))) (q (q (w 0x13f44c084d310b2 0x118c6b584c5027e 0x20d428b894f12c2 0x2164086887b02d6) (w 0x1d842338640827f 0xdbc1d2819504e6 0x19ec53f86a306a2 0x1ff42f385e50cfa)) (q (w 0xec40ad89b70fa2 0x247c4af88e5062e 0x164c27e85411156 0x145c4a7813f0b2a) (w 0x24c4086885910f6 0x2584358850b12f2 0x5ac41a8517129e 0x4fe42c810d10f6))))) (q (q (q (q (w 0x1b74538824b1645 0x3ad46458a4f0b2a 0x4fc4ba82af0942 0x43443d816b106a) (w 0x43628b894f10b2 0x287209fc0951931 0x32042c9415f8262 0x18741d884630ffa)) (q (w 0x1ff403c436f930e 0xd6435383b10ebe 0x2a045a944858d5e 0x1bae0058dcc8dbb) (w 0x2742380c75f0d4d 0x1d94018826903ee 0x39d406d88fb0222 0x20d40478ddb1cd6))) (q (q (w 0x21640b6887b02ee 0x24441c7839304e6 0x2cbc3bc4269821a 0x25d41c9c4a11d6a) (w 0x9cc13488cb0506 0x20d428b894f12c2 0x21640b6887b02ee 0xd12134c10d1222)) (q (w 0x2b5406e825b03ee 0x48c659898900e6 0xe542e7835111f6 0xec45ab87551482) (w 0x5dc41a816d10f6 0x43448886af10b2 0x43448888590642 0x22642e7434592f2)))) (q (q (q (w 0x9c40fb897906b2 0x1d9447280310622 0x39d406d88fb0222 0x540478ddb1cd6) (w 0x5b443d8269068a 0x244442c8177106a 0x1ac48a4269821a 0x2b0c2c583f904d2)) (q (w 0x20d40b6887b1d1a 0x434488885902ee 0xd164b08517129e 0x162e035812102a9) (w 0x164c6b584dd04d2 0x20d443d8e8d068a 0x244442c817702da 0x258428b894f021a))) (q (q (w 0x9a610c8b74821b 0x2d821a2c1b3164d 0x10cc7bc45178406 0x20065b688588f37) (w 0xfce1f983ed17c1 0x234248acbf1089d 0x109c4814a1d81fa 0x14bc3e7844a946b)) (q (w 0x2db606f8aee8f9f 0x29a43a44b81826e 0x327a5f0ce130cea 0x2dd40064bf18432) (w 0x3682640c2171a3e 0x1a144854c99838a 0x368625884d69a83 0x1e1a6dac4b10a5d)))))))) (q (q (q (q (q (q (q (w 0x246f24205840a 0xc4442b400d801a 0x378639688449b9b 0x9aa68dcd1b17d5) (w 0xd1c47c4d359a6a 0x37b613880149bcb 0x15da1f7c3ef0f5d 0x18468b4def8f42)) (q (w 0x28744224d178446 0x8e41188338943b 0xfd676883f48473 0x164a706c2c31829) (w 0x345c1104e2f9ad6 0x312e1d88c4a8443 0x394447a87b5119d 0x38de258852a9a2f))) (q (q (w 0x2412380c701072d 0x1f4271cce3502fa 0x86456f4e3b8762 0x16741e485c095bf) (w 0x397677489009c8b 0x2d5c6258ad113d5 0x39a6147860093d7 0x826204871d0411)) (q (w 0x13ea204c2111d85 0x1b7434f471d988e 0x3a0e1418c4a9cd7 0x2d5a32fc65f16a5) (w 0x174c1384e8b9422 0x12846c58eb49d33 0x1f7e3ef8b569d37 0x3b9a750c5470b09)))) (q (q (q (w 0x17b43294eb18172 0x67c0d182b29d6f 0xdd41498bd88567 0xbc1ec4bd9841a) (w 0x3b0e5b88b56805f 0x39ae30e86ab1cd5 0x37ce12682491be5 0x3a0a764c0e505a9)) (q (w 0x7dc68d4ed58d72 0x3b6e06786c49db3 0x162276ec2db0d89 0x3dc6ed4ee788e2) (w 0x3bce0e28ecc9dd3 0x1f32786c08f04dd 0xfac01741db83b6 0x70c75b826f0bb2))) (q (q (w 0xc5c4db402f8bda 0x1f36189870087d7 0x1f7a78cc3b10fd9 0x38043934f258802) (w 0x6d450c82ff0572 0x3ca60da8bee9c03 0x112a797c5471019 0x4b45e84f3787fa)) (q (w 0xdec1bc8b869e7f 0x12c4200852e9e8b 0x239446b88d511c2 0x3d6e35488e69eb3) (w 0x12447afcb2f0b25 0x2c441268dbc9ed3 0x12443288f691756 0x19341fb8f9a9623))))) (q (q (q (q (w 0x2eae503849111ba 0x191c2488c090b25 0x2c4646e8b111756 0xdac36ec6dd0d45) (w 0x30b42a0855f10c6 0x23447ad861b11ce 0xfdc5034b119622 0x237461686d11757)) (q (w 0x2c462488b110c9a 0x1faa1f7c3b707dd 0xfbe1f787af0b96 0x10d40f78cdb13f1) (w 0x124460483ef0f2a 0x1e5428f8b928f2b 0xef41db88dd1622 0x1e541f787f88f2b))) (q (q (w 0xfbe46e84911622 0x1e2e1e186d10f15 0x1e2e3c586d10b21 0x14862c285211831) (w 0x340a3cac43508b1 0x1fae12e825f1e62 0x1fe63588b4511bd 0x14823a5ce8b0e95)) (q (w 0x59402d841d1616 0xfbc14288e28a43 0x233c39588d913d2 0x133c59086a70a42) (w 0x3d6c299854119ea 0x2084050809d00e6 0x10742218a0b0122 0x2e0c0b188e1086a)))) (q (q (q (w 0xfbe29984df0a66 0xe941d181eb1df9 0x137e5118b52886b 0x14860508cd302c9) (w 0x17643258d9f0be9 0x27441ac88e68a67 0x234435a81f70222 0x146d68219119e)) (q (w 0xcc0188ecd1412 0x28409a8dd69623 0x3d6c26788c0968b 0x238c64a88df060e) (w 0xa8456d813b0a66 0x36b458882190c1e 0x37747668461168a 0x237401880331ada))) (q (q (w 0x282400380050142 0x2032588c0a102ce 0x9c25a2c6ad0aaa 0x2e0e0508c9f0bae) (w 0x11745c180610829 0x30f25c9c0a108be 0x1054005805d19be 0x2c4429080a11706)) (q (w 0x107c1f7870c882b 0x17c54443ef94da 0x1054230843307de 0x2c4429080a11726) (w 0x10565df8a0887df 0x2e0c230841714da 0x14861f78b110142 0x86c53680a1177d)))))) (q (q (q (q (q (w 0x59458883ef0a42 0x18c47ac43ef8142 0x174c3428b551eb6 0x4cc02e82710e76) (w 0xfbc0b281670222 0xe62290c9e514da 0x218c46783571132 0x2f4c6f743998222)) (q (w 0x4d447088d713be 0x23440b683990f96 0x4441f788d50d6a 0x35b4139884102ca) (w 0x1484018827103ee 0x261c473439990c6 0x1c3647187cb11c2 0x4441b186ab13a1))) (q (q (w 0x238c38688cf11ce 0x7dc1cc82a119ce 0xc46b6827104e6 0x218c0b2852107de) (w 0x12f4470439982ce 0x15dc29689d10c36 0x239c2a783630d46 0x277c1d887a10ffa)) (q (w 0x12f646b811111aa 0x12c447386751449 0x12f2290c68511ca 0x4b409788cf1eb6) (w 0x254536886307de 0x277a25ec3990136 0x1cee1e5870d93aa 0x235439d852111bd)))) (q (q (q (w 0x2f0447245219eb6 0xd8c39d88df0d0a 0x235c4ff854111ce 0x3dc46a88dd0a42) (w 0x2e82290cf5b02c6 0x186c4ef8b6f142a 0x23846ae88d71e4a 0xd3c46281f704c6)) (q (w 0x3d6c2678521119e 0x1cc43183ef11aa 0x58c67a808f1042 0x26c04a8a6d097a) (w 0x12fc57743998732 0x15041ac8bc0897b 0xc1c5f0452191ce 0x2f9414c8f5b074e))) (q (q (w 0x14844688a7b01e2 0x210407b8e7511ce 0x26c5468a6d02c6 0xe646d488d702ca) (w 0x10f40aa452191ba 0x1cea44ccce50b26 0x1a1446f8f5b099e 0x226429088e5144b)) (q (w 0x26c53680f701ae 0x5945468e7502c6 0x233c1cc83ef11aa 0x29947ad8a388a43) (w 0x28944728b119c26 0x235c0b3884101ee 0x148417081250136 0x14861cc83ef11aa))))) (q (q (q (q (w 0x28e44728a651c25 0x3dc46b8841144a 0x39fc0b18da90d6a 0x23741cc85210246) (w 0x21021ccc3ef11aa 0x32ec47145219622 0x5bc6b685190546 0x36c4318a6d1082)) (q (w 0x39d459b81671656 0x3d6c1f788d5011e 0x26ea512c39911b2 0x289441084731eb6) (w 0xe6446c83ef11aa 0xe6445e88d89623 0x22f42828b10917b 0xe6446c8a251042))) (q (q (w 0x218c2a48da0917b 0x58c04d811105c2 0x235c29080f702ce 0xe6446c8f5b117a) (w 0xfbc39d88d48a43 0x29f434288df1eb6 0xfbe1cc852111ca 0x23641288bf702cd)) (q (w 0x14861f780f70732 0xb822a4cee907dd 0x58c0b388630136 0x152441089bb02e6) (w 0x29f41f780f70a42 0xe661cc88d91eb6 0x2ef21f7c3590db9 0x1e1c27945218cea)))) (q (q (q (w 0x16740db85c68a93 0x1b765e286b4836f 0x181a45ec7a11b69 0xc4c4744a259d86) (w 0x57c10e89f49623 0x2074646856082bf 0x19b4302853b0c36 0xd441a5834903ee)) (q (w 0x251c300839704e6 0x2a0c482812b11b2 0x2d5c5b886a70ebe 0x19424fac6a91296) (w 0x272e30d881d1396 0x15040fb8fa51b05 0xe3c4e586a30c0a 0x1ff4482812b04e6))) (q (q (w 0x252c5ab8b710762 0x272e1fe89f50d52 0x272c1ca83511f25 0x241454186a70ebe) (w 0x2d3442649cb8d52 0x28541e5891493eb 0x39fc4e589df124a 0x252435483fd0256)) (q (w 0x9544f8412b8d0a 0xd3c1a882b9072a 0xf2c030844f0696 0x9561fe89250842) (w 0x327c15c8f83117d 0x14030805b069e 0x108646c86851292 0x1404284828f0905))))))) (q (q (q (q (q (q (w 0x262c4608c1d0c7a 0x10cc3ec894d103a 0x108420f83b70846 0x251448c82550886) (w 0x2854541890511b2 0x1a9c3a0875f13be 0x252435483b10fa2 0x39fc09581230d0a)) (q (w 0x2b4c318852c8257 0x4444a883850256 0x181212ac93507fa 0x1ff45b886a313b2) (w 0x4ac56983b116ae 0x2edc4a88385103a 0x107c1db8433086e 0x252c34283fd128e))) (q (q (w 0xae44fa442184aa 0x1084030834f070a 0x4d412ac8d904aa 0xd242dc853a8843) (w 0xbda211c6670cca 0x4ac6784437849a 0x2a7c366412b92a2 0x34d456588bf129a)) (q (w 0x10dc095819d048a 0x23643428949067a 0x19b429d82b9120a 0x1f7a095c42104aa) (w 0x90c5658385153e 0x1a140ce81f7047a 0x154353433d9296 0xff419e8a4c80ab)))) (q (q (q (w 0x2a7c60e425584aa 0x10de3428949129a 0x33b445f82031e51 0x23641398249086e) (w 0x1a144a483b10fa2 0x2e4418142499296 0x92469a88bf036a 0x23640ce86a70e82)) (q (w 0x23bc57e83fd067a 0x10de1c286851292 0x4ac1bd84211d89 0x68c21b825506ea) (w 0x3946d28bc08257 0xd444a7834f1102 0x4d4618425592a2 0x4ac12ac37b04aa))) (q (q (w 0x27d2210c23f06a2 0x236421bc3850586 0x253c21088ef0907 0x10dc47744218256) (w 0x68c2108beb0c63 0x1996095894f11b2 0x2414333c3270741 0x1b360ce81a306b2)) (q (w 0x1a4418382271505 0x181440e864f0bb6 0xec45ab87ed16e2 0xcd2113c1f71296) (w 0x23bc16186cd09be 0x254433a8227049e 0x7dc03082430482 0xff446c83850cca))))) (q (q (q (q (w 0x186210812b129e 0x2cd457884e51675 0x236457e82c3044f 0x2fac4778b53163e) (w 0x8f41c2894f12a2 0x68c095842100c2 0x4ae1c28a2480c3 0x195c120c1a317d5)) (q (w 0x34040df85ce849f 0x35416182bf120a 0x12432d865d054e 0x361c4f48675153e) (w 0x2dfc58f8a4112a2 0x2d4c5ab8bef0eaa 0x246411483850762 0x80c0958945112e))) (q (q (w 0x91411e824f11de 0x2492095c94b04e6 0x171c76583c508c2 0x1ed40da89c100e6) (w 0xe144a488d916ae 0x184095894f0d0a 0x89c4a8412b84e6 0x2fac47782c315fa)) (q (w 0x2c7c46c81a30cae 0xa9c541422796a6 0xae460e82ff129a 0x6d44eb83470bf6) (w 0x1a14124894911de 0x29043a08227129e 0x9cc5ab86a715a2 0x4ac46c823d048a)))) (q (q (q (w 0x4ae1c2894b117e 0x18040b88e6310dd 0x9cc12488d911de 0x20ac14989050d6a) (w 0x89e122812b052a 0x89c122823d0481 0x19d41ac8e6a847b 0x8f4477894f12a2)) (q (w 0xa4c4a68905044e 0x4ae4a5812b052e 0x68c5f5835104a9 0x89e24188ef0cae) (w 0x2cec56982b913f5 0x19d449a84b10bf2 0x2ff211ecb1f12a2 0x252c11e8cf305aa))) (q (q (w 0x89c11f865716a6 0x68c24188ef070a 0x1b3c426422780c2 0x90645f81b5047b) (w 0x1f5c124c4eb157d 0x1e8c5c281950362 0x27044608a230e82 0x2d4c3538afb084a)) (q (w 0x23bc19e8bcf15fa 0x8a40fb8241041a 0xe144a288971232 0x262c4a5894911b2) (w 0x906113894f0d0a 0x371c55f87ad1249 0x2d5c57d89c108c6 0x90469a88bf036a)))))) (q (q (q (q (w 0xe140958061033a 0x262c4a5894911b2 0x2544113894f0d0a 0x320c1838e008483) (w 0xa04101890511de 0x1cc415825f04ba 0xf1422c8461092a 0x6d46e385c5124a)) (q (w 0xbfc4e68904849f 0x9561a382b913e2 0x33c08080490d79 0xbfc39386050d86) (w 0x2bf410189f70606 0x93c2f1825511de 0x2dfc52089c10e82 0x2d5c3538a390ffa))) (q (q (w 0x22fc0da83b116a6 0x93412189511a6a 0x9044a68acb0c36 0x1a141c2894911b2) (w 0x8a40ce8227129e 0x252c4a288971232 0x2d82030c12b00c2 0xa0c12c412b8586)) (q (w 0x90635589de844f 0x3882121c29d1925 0x2984621424f8da6 0x131c25b42559c42) (w 0x216214ac4f909f6 0x3f442c433d8622 0x2fba241c8e50843 0x131e47d89710406)))) (q (q (w 0x314063805100e1 0x4dc4568aee89bf 0x16c3cd45c78016 0x87610e8bd480b7) (w 0x216a2fcc5dd1589 0x17ee4a8887d02de 0x1fea332c981165d 0x33bc35346cd852e)) (q (w 0x26a422084f48d9f 0x13d2220ca3914ca 0x277a369c73b156e 0x2a7c7c3479b8d6a) (w 0x1eb635a8905129a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(10,1425454),(12,465561775529117575924051360210525262200866),(17,130868802688602808906743815),(18,7674746351356946292876),(23,72846304045470238884880553),(28,209530010094338696736556621852831749666599765115322385),(29,1058466322915647630),(31,954875282531164297),(32,1099011915446370482),(41,66498447197157976588845200),(42,576490992228941846),(45,119860794843279),(48,128657894252640),(49,16616688715103144019930474951534026758),(50,1080993118353195178),(60,517282369375238866231122870084985850134562),(67,1058472370161983627),(69,1040428282691068039),(70,1040445877024596103),(84,576522881623261232),(94,66498631664601462463430801),(104,594278926303804251265594671151),(105,16617236416925606785221221818539524102),(113,120960977551507),(115,6936804533559882047509),(116,3166841946425577600608726120151796729356886022),(117,8458052024947925037261734990290969),(118,3122240455364105195389349438561857214248787978),(120,869294244422115472),(134,16241279009),(148,1094495670428213395),(149,4722884429266077171738),(159,1085463729074946187),(162,32040297801453765893636102),(173,70375724220472),(175,8929282580402528206987),(190,123154966519841),(192,51509613241051774149857492653679403030),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(212,194621209362531),(219,886472062269703258505560317959),(220,21270163233633991685543990853955502112),(221,103375628089504463544025158),(222,10847144907794660253702),(223,411078048925822023393198867443441444667426),(227,85771571175457),(228,1035941725024346262),(229,126455112851590),(230,837755296960430113),(233,4828285576670432177931104467669742351640838158),(234,1504253408134668358),(237,2271889873848535090615370587144226),(240,130870057148278909912268808),(241,11879637135),(243,8560329705973257412745),(246,936858133631975564),(250,15772434571),(258,17780452909913790132056418558895472646),(259,222108463186019),(260,262466865186225998015146319882),(261,2150098843603310626698781677142022),(270,129205234262155),(271,837765199746654346),(272,8929278094396429271211),(273,1053937981860438154),(274,1053944578930204810),(275,11142342363015744405542),(282,212523165492200682788326650029407069528578917757329434),(283,500916249433730844048614312445708524388418),(284,1414190210337841178),(285,128452353101016640017219596),(286,8264717862955230093350),(288,28723617905),(289,1085494515534741673),(291,918831641232777354),(292,13208377720164753653783),(295,12654984380961251581974),(298,2596457949036250815727311991865366),(308,1058448728514699406),(319,4237642543515028411062389326459038458808991778),(328,2271877479334687806636249575604240),(330,103375628089504462335557650),(344,777497073694557694128294322202),(345,1080969475833340078),(350,128108541304966),(355,11289920813158069854226),(356,11289920815357093109778),(357,846779546430816403),(360,12685099187),(361,133053390684339),(362,133052988022930),(364,1090000317608321229),(368,86322065752118),(369,1819518574713471015),(371,113809789468807),(379,130307833176236),(401,4193041014238048285591927744674081321420791825),(402,1573049),(404,1515693),(407,1058452027854921882),(408,37783101309053563839307835),(414,1089933786348986423),(417,15101296721),(418,16616688732438838669019731254139215882),(431,960671695881713977011655163933),(435,119854620106842),(439,68006800282817843731857456),(449,105565801365660),(450,1835137),(457,8892357587949914923153),(460,1433654),(463,869295894763380881),(468,14020088509202183315548),(470,2028466290842674116885172300431366),(472,3383424),(474,14794739153262386675778),(488,12027736546106405347334),(490,132505044328583),(493,579425459663898580501503492230),(500,106393072887286451007135776),(501,576524529883865113),(503,4722929492202868973627),(504,8929093429219252453522),(505,1058466323519627465),(506,1572921),(509,1049453074198962316),(514,132504104665233),(515,12175256455500821782538),(516,1058442131310518414),(517,12175328519691929477130),(518,1035951624051876045),(522,113811198730382),(528,133048557821975),(529,1103515514066919578),(531,1540294300586934294),(532,13577366650333038387277),(534,4237315833064222388369022851401518292576829506),(535,119859250954382),(538,1026926830530494635),(539,1008869544892522551),(540,8892366596801457397960),(541,1085496168627437740),(543,123709555286161),(544,66194370797589734380273686),(546,64640729236572871077548868048787881999),(548,1504246261309063238),(549,1504246261309063182),(550,1504246261309030414),(551,1504245711217672206),(552,601709589665870997346227699912),(554,1026944424327389391),(576,123709689561244),(577,16241278999),(578,2535581005131877314506286954930210),(582,1085481323207401670),(583,1026937277300465809),(603,12470512453668838203410),(606,73450877604216796861325450),(608,121510666330258),(609,73148646149313139567640714),(611,599233708037336827705537454118),(614,931043344366755119139970809908),(615,729142),(618,13873041546489392660536),(619,576511335945879578),(621,1966209),(623,62871669684270893469147272),(624,96718640870643109657436192),(625,1695883),(627,10537255051),(628,104580717454789896468922394),(630,1261591),(632,981870488995717147),(633,188022394601542),(634,188022394601494),(635,8412728729037709107342),(636,188022394503190),(637,188021991850006),(645,125359426756753),(648,123314123386405014953541657),(651,4722848400468722704410),(654,1835225),(656,576529479498563676),(660,1558296054712647754),(661,1558296054712647706),(662,1558296054712582170),(663,1558295504352788506),(664,579423645832091459789945266202),(665,571996610170284746407102693518),(666,8633913992245169733770),(676,56826525286097205055880275287808753670),(688,1026942225773822109),(689,12322861933837510909966),(692,123160135155913),(695,563013731606028348),(696,940940819941187561208723243088),(697,1585320400450560032),(698,4243192539750364233750),(699,12765628834750780792858),(700,1053921484756230177),(705,12987084341976316444752),(706,12987084341976316444704),(707,12987084341976316379168),(708,12987084341976047943712),(709,990878239617589387),(710,8892357587952868196564),(711,123709017530457),(717,194620672491619),(718,194621209395299),(719,16242262243),(721,15705358563),(722,16242229475),(723,15637995687),(732,16443482301),(739,8634062628076712738963),(743,11806479192865622130736),(751,106114684625063),(752,120960977182803),(756,13282160193960348811304),(760,131957033582760),(761,128108541313192),(762,131957033410728),(764,34155954748675222285967382),(765,123155772309537),(766,63145347830456800377835441619514777626),(768,35737819283488),(776,8670987639222433071242),(779,584378731273512068515273982090),(788,810742502202146832),(789,562985691509030944),(791,1085496716772851885),(792,1008908578830680119),(793,131957301805228),(813,576524531696156754),(815,576524531696025650),(817,4612095886679368613917),(818,1085492869354692784),(819,869298094256554152),(821,1163291),(831,1085494517279613073),(833,102266997989527),(836,7464236253308889878523228207841314),(846,14020102025498287841309),(850,4722848418613416288282),(851,3539072),(858,1572993),(862,14351864145614343323654),(863,1035941724151701638),(864,14499438098204019736582),(865,14315123789751604543522),(866,2312442300355490579888528234397714),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,72846193157825370428661928),(871,576487143736950798),(872,1026944424931451080),(873,846824135369770922095881609238),(874,3547451),(875,1504258905759932430),(876,14499591230488700059682),(878,12349448321),(881,3481873),(882,3547409),(884,3219733),(885,96768768565387),(886,3318037),(888,3449113),(889,3514649),(890,3547417),(891,3186971),(893,3416349),(894,3514653),(896,576496490458316832),(897,14647165183078376472610),(898,14499591248083033849922),(899,3187043),(900,869293696008290350),(901,3187015),(902,70374650331158),(903,3186983),(905,931039717589260245355782144072),(907,3219795),(908,2150183021712667094620374800023562),(910,235850747658262),(911,14647165200672710262850),(912,13577366650333239574576),(915,4722830383870988599310),(917,3547439),(918,1540284404378034201),(919,3186995),(922,3318099),(923,8265127745504016564378),(925,576517383058481174),(928,3547447),(929,131957301846209),(930,576493741612089370),(931,981870486714064929),(932,1693423836420571161),(933,4722848424660730249295),(934,15101239504),(935,129207382007947),(936,3350845),(937,1035908187906162790),(941,1053947873035296801),(942,1085481872358776937),(943,3547457),(944,14942313105852063088706),(945,1058472370229600461),(946,1089951383434608754),(947,1080944184179867760),(948,702641815480746012),(949,1053922586415644778),(950,15052993570294320398402),(951,34155733486843123370377230),(953,13577366650333038239821),(955,1085473625149415478),(956,8892357587952935305373),(958,284754017687061764280986845209),(959,563003285842886688),(960,10884029392041627942946),(962,111225898279992691517685777),(963,247615513981974117185715519494),(964,3187027),(965,70730573176183744783548616),(967,15101239507),(969,1693417238075727897),(970,995409880751382726),(971,1612350795918622790),(973,3506368),(974,221199),(975,129204361674891),(976,3514715),(977,1824012830639751234),(979,114363102445713),(980,114363102011463),(981,12765709902292852490266),(982,911196413097301898448935321647),(983,8634058125577939419334),(986,4722830383871055749134),(987,4722780864068108902429),(988,14698537099),(989,38689795628726338678358048),(990,277330306866150141094611181574),(991,73450951463264434129682638),(994,11208343687),(995,3449191),(996,13872528072909080952857),(997,1058448728514674830),(998,576496490458308640),(999,27506088022592307956236302),(1001,8043645160598039691296),(1002,1035951066040360999),(1003,1396172513025007638),(1005,1090000317541212365),(1006,8486344543253510054022),(1008,11142315338119445266446),(1009,3449203),(1010,936862535436583047),(1011,1540294300586934342),(1013,747788327911460538984306098190),(1015,8633733831765856927850),(1016,106115355795602),(1017,4612203982416274407453),(1018,106115355771036),(1020,13872987433472191037494),(1023,1396146674501730329),(1024,8928737595363619692592),(1026,123709555286215),(1027,1035942277397692616),(1029,103916332499115),(1030,576514084792041504),(1031,13892763793),(1032,869297544366366874),(1033,106115422896285),(1034,4722884453457749278799),(1035,4722848418613416312911),(1037,1163398),(1039,8855419053355559501905),(1054,80273610948632),(1071,2329668603827925542803029412029136331589442111276283396130),(1072,309520375071023889232731373602),(1087,37783175010446620269936672),(1090,842253403660337206),(1092,837749804301860922),(1094,113813011087535),(1096,927821796849270862),(1098,981883686357368922),(1100,68010194627865137105731722),(1102,125903880405126),(1104,259998541189180248672323338274),(1106,1261714),(1108,8633923006042299809964),(1110,1053958323832209555),(1112,98967590600828),(1114,7674741852705658118286),(1115,113647292049881669286297696),(1116,1094478076094660755),(1117,1062978718233125003),(1118,1932107468168052762),(1120,576522881623326776),(1121,109412398870107956041179215),(1122,1058448728716075162),(1123,53329938096157),(1124,35737752051741),(1126,16175112241),(1163,1058469622188712090),(1166,8043428983966091452445),(1202,96718788444595699669467183),(1213,8855446057364291846193),(1214,1080969473349263407),(1215,4722659247634904252433),(1216,125359158403281),(1217,7084252339176946802713),(1218,869290946491195534),(1219,563012083009585200),(1220,12550643862),(1221,1035951067181686880),(1222,126458870415449),(1223,576496490458251296),(1224,131956428636249),(1225,1058459725644046478),(1226,579421832554398342737652990090),(1227,3449209),(1228,3088705),(1229,106390195055573522660458525),(1230,1058466322915647623),(1231,38689906309192981502427168),(1232,123158188392481),(1233,37783101309046414865981457),(1234,1085496168560730313),(1235,316947410253454002462004609046),(1236,576514084792107040),(1237,4280081522648351703072),(1238,114852675792881974466011165),(1239,13872933391926534291511),(1240,8855301932278463569979),(1241,1693423836420644889),(1242,1085496717980688557),(1243,70376529526840),(1244,1441222253865205792),(1245,576514084523606048),(1246,3383611),(1247,8855473062466563088465),(1248,3481959),(1249,309519165997612314212440637474),(1250,63779258556504),(1251,13577366650333306880080),(1252,1058466323519676623),(1255,1035907082286850064),(1256,576493741612023834),(1257,4722875446807444709393),(1258,235851150311446),(1259,11142297321521979711530),(1261,1835097),(1262,8855419025868775497821),(1263,3506304),(1264,73450656103665879947215002),(1265,10134642830),(1266,1204366),(1267,11806208971389616259089),(1268,11142315338119512449038),(1269,38689795592693143612817440),(1270,1094477525801844870),(1271,1013423728900579470),(1272,1396151622304153638),(1273,576524529481211929),(1274,1008876691718070322),(1275,1711436585125765173),(1276,1085491219147604166),(1278,2629947),(1279,1026944424864342170),(1280,132502963167313),(1281,132504104665263),(1282,316950433232108344236378128416),(1283,132506252411087),(1284,13892968602),(1285,78620316319790),(1286,657604169671082030),(1287,3514721),(1288,3481935),(1289,132506252411081),(1290,3514703),(1291,264946674421302480245042307086),(1292,3449143),(1293,12322934001327489499150),(1294,12885426199),(1295,37783175023957418346520593),(1296,2842939),(1297,3416379),(1298,576519582752784426),(1299,1089994262777135136),(1300,80273610948732),(1301,864771402066083904),(1302,1008886590141939808),(1303,837755852756664378),(1304,851282596235452572),(1305,869296995013394588),(1306,103371201222221288081719318),(1307,8412728729038447321295),(1308,3440768),(1309,13892796551),(1310,911186135677808726171221499951),(1311,13577312604388730871887),(1312,3481903),(1313,1085496168560328873),(1314,1884275),(1315,1441220604597805088),(1316,123151745228855),(1317,106115288662184),(1318,120409141239978),(1319,12953493680),(1320,73450877460084016599351430),(1321,4722848401019082522671),(1322,562985691509047338),(1323,508960090381549647),(1324,3383607),(1325,206716776783960),(1326,12013748371),(1327,4280040977605979471904),(1329,1008911882129981473),(1330,3449175),(1331,8929021365024385925136),(1332,3088727),(1333,13960339591),(1334,80273610948662),(1335,123617277192009961460531234),(1336,1089970077414260850),(1337,1085463728806281351),(1338,2810191),(1339,5756041752418271895585),(1340,68915892971990466314748043),(1341,106114617548957),(1342,15033114678),(1343,2535581007851665260734022372622370),(1344,3416445),(1345,123158187999289),(1346,113811198787734),(1347,117269494144196338226946082),(1348,13892796555),(1349,14315123807345938333762),(1350,11745312907),(1351,113811266068650),(1352,120409073827982),(1353,864771402401169472),(1354,78624410157102),(1355,102814740168794),(1356,96217603424395),(1357,102816082477195),(1358,1080970026058891408),(1359,1080992568462647392),(1360,14698070163),(1361,3383631),(1362,120956816359563),(1363,3416411),(1364,1896072624640409638),(1365,1013424823445880910),(1366,123708951339183),(1367,132504104575133),(1368,68917073707744516361486534),(1369,15200986373594140049488),(1370,1035947768780996691),(1372,85766269542459),(1373,932341339932147846),(1374,1053928081825734717),(1375,1612350795918393382),(1376,842269349062525062),(1377,1026944424931295389),(1379,106114483200145),(1380,102816149790859),(1382,16107962497),(1383,132505715417264),(1384,3481969),(1385,123159933321309),(1386,1089951383904444530),(1387,94905289007684416478355482),(1388,16443211961),(1389,8412584591307564245127),(1390,8892199940523017183388),(1391,792352656434416219274722344992),(1392,1080990361922691111),(1393,96718788228417968880746513),(1394,1040445877024571527),(1395,70730204160225930346872970),(1396,12953518141),(1397,3383667),(1398,8892384587557446713513),(1399,8634062630277010899082),(1400,576491542320398358),(1401,770200208474726534),(1402,1026944424797208783),(1403,37783211921949166198521888),(1404,1035947767102824487),(1405,563012083009781840),(1406,15033172025),(1407,12550586515),(1408,10537320595),(1409,851282596570955932),(1410,13577312601639481630737),(1411,837768498281513018),(1412,113256207949902),(1413,2891904),(1414,113812742193233),(1415,8929287095548503801968),(1416,864793386929299511),(1417,102816753819802),(1418,122105197422654854925770786),(1419,120960977617083),(1420,1163287),(1421,11745280135),(1422,16926990841658739207225358),(1423,3416435),(1424,8633918497494601515146),(1425,8301971678660090011788),(1426,1237131),(1427,2028404386284037923462673126735878),(1428,2028404384168011861222355525255174),(1429,14698127502),(1430,837748151007264784),(1432,1396146123604959254),(1433,936862532081139847),(1434,68727194976312),(1435,14698029195),(1436,1777869),(1437,1666400589322010674),(1438,13651153627725911515191),(1439,1711436585595797564),(1440,14161232019),(1441,10335928343),(1442,563003285104230429),(1443,13355827335),(1444,13893189767),(1445,13208332681418425950255),(1446,70372435574809),(1447,13892763783),(1448,12953452601),(1449,3408000),(1450,129207784136843),(1451,3473536),(1452,12953551028),(1453,1058466322848465038),(1454,1058448728581857422),(1455,72846488503903778604712080),(1456,576493191252230170),(1457,103375185313602399072010312),(1458,113254932619319),(1459,1360165705768886314),(1460,102266259734699),(1461,7084252354570109820987),(1462,70730241049186287272222858),(1464,3481963),(1465,103915594293390),(1466,96218677321870),(1467,990908476791406732),(1468,8633913992245169840270),(1469,11585073225236054728730),(1470,109411771653779054783848495),(1471,3416427),(1472,70730241049204429214081162),(1473,932354536018100358),(1474,11585118260682304167978),(1475,8412526042313250930856),(1476,1085497268072218825),(1477,120409074057386),(1478,73148646153823889913397452),(1479,1058466323049701515),(1482,4722659249284238802973),(1483,82469412519982),(1484,1058466323049865370),(1485,1085492869623087313),(1486,120410617757883),(1487,8634112112688173015079),(1488,100953939941839588544659470),(1489,1396207697464320022),(1490,14020088508102268911676),(1491,10335953035),(1492,851283146058317978),(1493,1085495618402115785),(1494,15101264077),(1495,1843405),(1496,8412728726838685819080),(1497,114363102478511),(1498,120410617782426),(1499,8892393619499203035336),(1500,8412710712440176369806),(1501,1049453076279591087),(1502,576529479565672540),(1504,68727195009084),(1505,1089957431553958002),(1507,15101296841),(1508,4612194984014454849553),(1509,53332220182560),(1510,53332488618016),(1511,28455182449),(1512,792729753094414482),(1515,98967590600728),(1516,106115422871725),(1517,14161207430),(1518,119310837670022),(1519,102816485294234),(1520,38690238431650549663473686),(1521,563012083009732650),(1523,1053937981860438159),(1524,133056142303399),(1525,1089974476467503274),(1526,4612194960923368480800),(1527,576487143736950822),(1528,8671005645373866885254),(1529,508942495712141344),(1530,84628054184646193696653329),(1532,508942496047685664),(1533,11806479192865420607517),(1534,120409141239986),(1535,8670992152169519997106),(1536,1085497268139204777),(1537,13356005721448725102666),(1538,1053941280395296874),(1539,132505110650929),(1540,8892384613399460028624),(1541,1089973925570625682),(1542,986394433816969373),(1543,981886983818403975),(1544,114363102093451),(1545,12953550905),(1546,3246996282932342439958),(1547,1085473624813813926),(1549,864790096045736000),(1550,1657386792527913008),(1551,1049465718582927530),(1552,1585335794821406800),(1553,4722884429816101527578),(1554,8929305122038419750968),(1555,4722929486155286315037),(1556,221207),(1557,1090003058735906872),(1559,4722929496602325114972),(1561,8707921672962785788108),(1562,132502896590993),(1563,103371644061172647422713878),(1564,8892389116998885998797),(1565,123709823844433),(1567,12953452605),(1568,1089992070801293514),(1569,96718788498638895130804256),(1570,12952510513),(1571,3514711),(1572,767614105377007611212613206030),(1573,576496490189815840),(1574,132505111371945),(1575,8929210522808490254475),(1576,1085495067505197165),(1577,11806479192865622065184),(1578,594280737478681213076761149496),(1579,864787345521631296),(1580,8966198612941531087050),(1581,106393515834324201404899360),(1582,15385161086953331720252),(1583,106115489013809),(1584,72543149938068035941924952),(1585,1058449279075868826),(1586,99517547561103),(1587,132504104689837),(1588,2028466290842674116884622544617478),(1589,247615514018881117783767400466),(1590,13318846477486608433158),(1591,120960977551547),(1592,16617195854583186365518839431452352518),(1593,22951780374),(1594,103372086837123639960862742),(1595,1085492869623152852),(1596,11806479219254303875113),(1597,71032804604059206840533146),(1598,1085497267669565641),(1599,10066550799),(1600,68915671611061580860604555),(1602,1085495067505336465),(1603,8892380109248801398926),(1604,1666395641519816795),(1605,132504104698001),(1607,2908499),(1608,12619077197076688879623),(1609,1040428282691272873),(1610,106115221594269),(1611,13097638680886774136866),(1612,8523238031402606968974),(1613,13892796561),(1614,13892722715),(1615,1035924132972314758),(1616,1085463729074913426),(1617,120410416062609),(1618,896312544523829383),(1619,1035947225267167434),(1620,1085463728604979342),(1621,864793943195304000),(1622,114363102224523),(1623,123616834470152191827386402),(1624,93696068076206599713513494),(1625,12550643854),(1626,932341891634348177),(1627,129206576603275),(1628,1094495119531794579),(1629,4722875442959758254112),(1630,1085496168627699915),(1631,13893157003),(1632,103916332540050),(1633,114363102445743),(1634,1085497268072095913),(1635,1094477525197996179),(1636,542281213413427157804422217866),(1637,1099006967375610034),(1638,123709823852756),(1639,1094478076094881962),(1640,16443449544),(1642,8670987648019868237962),(1643,123709823770769),(1644,869298643206905910),(1646,29922832695026112912244742),(1647,13355901074),(1648,103366643761299),(1649,644076875631173686),(1650,66498447057536491931697290),(1652,7674777865008324853814),(1653,12617998490),(1655,1950085030084952078),(1656,864795044317855900),(1658,98416425255046),(1659,71032804635591001771557038),(1660,1089973925906169995),(1661,788210208669253766),(1662,127007553347719),(1663,72846414752964527391187113),(1665,8855274904080005603375),(1666,13651113095329869160503),(1667,129204025663563),(1668,8486340029207381065789),(1669,11437499272096421175334),(1670,12987016787981905813536),(1671,1035933472713662528),(1672,8929305058264664907793),(1673,96718677547955175890878481),(1674,120410684416142),(1675,747786514375157155654841786382),(1676,133055739748498),(1677,1089974476467544234),(1678,101716571013289),(1679,842269349196808334),(1680,8633913997743332073614),(1681,1080977169931051089),(1682,119857237205085),(1683,1008891537675518010),(1684,1085495618402189489),(1685,8892375604000980631728),(1686,8264979100320718872634),(1687,1035929630933377194),(1688,282281160255261575416230772770),(1689,12322906976431257542726),(1690,1035924683063902376),(1691,1013422628717961364),(1692,96217066496016),(1693,6899847980176555196550),(1694,806229005225246854),(1695,1080993112984207494),(1696,133603548512320),(1697,648548035370131481),(1698,1013429777423040668),(1699,1035891143395270710),(1700,53199082445646305766228104),(1701,247615513981987629636415406086),(1702,98416626581638),(1703,12550561934),(1704,71032730812578761746538634),(1705,15100223569),(1706,106115422920874),(1707,1058470170803527855),(1708,8670811983991209574535),(1709,1053969871657287846),(1710,128657558978707),(1711,123709689503900),(1712,869298093920968847),(1713,7651246134),(1714,15101296729),(1715,72846340763301508094984358),(1716,1040445325188653191),(1717,1026944424327389329),(1718,96768768532615),(1719,1085496717980590253),(1720,1008923428546789520),(1721,13577312604388663500847),(1722,8633913992795529773222),(1723,1053944579802652841),(1724,106390084321065885076029457),(1725,1026944424058937486),(1726,96768768688143),(1727,2810159),(1728,4612212995665527406632),(1729,990912328639144093),(1730,131957033476264),(1732,8670983144970063831185),(1733,1085491220087177392),(1734,12482977850),(1735,80273610948697),(1736,8892366575357960495272),(1737,1080981022584717456),(1738,120407731691654),(1739,1053910488633172043),(1740,128657893703769),(1741,133055940280409),(1742,96768768655499),(1743,128104850071694),(1744,576523980396781594),(1745,6936818041062713122950),(1746,1008921775722152029),(1747,869293696008462390),(1748,1026944424796725402),(1749,564568667813847565138505597096),(1750,8634058125027579388042),(1751,133048558166105),(1752,827000166606372321210824867887),(1753,8634071636376821129358),(1754,1558308699096301594),(1755,579425458741466788581682282634),(1756,13208386729564038815782),(1757,8670996655768945770638),(1758,106115489988781),(1759,927820696397815889),(1760,8929151952371149709393),(1761,130305752514731),(1762,8892384612296458338472),(1763,13208337187767436369967),(1764,16175112368),(1765,126457662636103),(1766,1080925487582617655),(1767,15100256337),(1768,126452159619177),(1769,11745337483),(1770,114852565058373786857340957),(1772,8265069165717538734161),(1773,11745280145),(1774,936862533691826311),(1775,6510313552),(1776,12618437690877605838903),(1777,1053968764226060393),(1778,8855283929978474725434),(1779,8412584591307564245134),(1780,1058472370161959051),(1781,103372086810108639601950742),(1782,93469629595694),(1783,15827788350986566361114),(1784,13355924648408021327914),(1785,1067482316853862573),(1786,1026919682631098536),(1787,68915893012529460567990440),(1788,103366643605651),(1789,986394433817034909),(1790,1089970077414260853),(1791,124806650757288),(1793,1026919682631073959),(1794,8929151952371149840465),(1795,66800826230520022209536136),(1796,8929206002164486258781),(1797,13872528067961144795192),(1798,34759864310205170449834006),(1799,15033401433),(1800,7121285483450149871763),(1801,1540294300586418198),(1802,1080993118353236138),(1803,1085495068646301872),(1804,1040437628540108969),(1805,8671005662968268054728),(1806,8671010152272834715817),(1807,62476251390327747775662809015124295714),(1808,11437499272096421175318),(1809,927840490828922958),(1810,1035941169227751463),(1811,8265123242997524987979),(1812,96768767647783),(1813,8929151952371149299727),(1814,1053944571010342955),(1815,1026944424864284817),(1816,1008905284121591904),(1817,1008892088102420513),(1818,85771571437601),(1819,1558308699163549722),(1820,1008911880117420065),(1821,3022976),(1822,1035926881885814886),(1823,128649974456375),(1824,133048557838391),(1825,1085495067438088337),(1826,108211921663782136115421257),(1827,96218677297287),(1828,10335936647),(1829,96718788444595699669393440),(1830,11437247068317056942099),(1831,777516413555760094553181634604),(1832,91282533492991351870316558),(1833,96722699510146236577939504),(1834,12322934004626023915534),(1835,106115489980561),(1836,106115422855313),(1837,1026944423991779463),(1838,113262583201849),(1839,792729753027199111),(1840,122408351372412926619615298),(1841,12617998493),(1842,123315045737123898500644930),(1843,1058470171944280203),(1844,508942495712018449),(1845,563013732679901244),(1846,10847144907794660253719),(1847,15089887043596923011106),(1848,113812004118673),(1849,7708226811946787223634977770381360),(1850,11745312913),(1851,1914089222441812010),(1852,247607957310063223079140941863),(1853,1058466873409659027),(1854,10537279627),(1855,12953542813),(1856,604188190085763268651303256211),(1857,4722875425365424463904),(1858,1085497267669303441),(1859,1085496716705767594),(1860,123709555335313),(1861,2744448),(1862,1026944424595398801),(1863,70730646931628243079741582),(1864,203543699298603833271004418297796624095009789440016390),(1865,123151812526112),(1866,125359426797768),(1867,1013427026764472460),(1868,1040456320237781134),(1869,132506252083345),(1870,981886983818403991),(1871,1693417239149862968),(1872,106390195055573522862243872),(1873,96718677764131257345048623),(1874,837748702038147105),(1875,896375582583995310105178890287),(1876,8892393607401084952716),(1877,1085495067438227601),(1878,911196412949700897872745807919),(1879,114852675792873176225456179),(1880,564566249851293671611146838159),(1881,67133518563449852033142546417290903586),(1882,132506252443793),(1883,1085494517749383337),(1884,11585037196439035723823),(1885,8892380107599735521449),(1886,1026944424864342173),(1887,1666400589322084402),(1888,981838050986737696),(1891,932341891634348167),(1892,133055068405939),(1893,13208332681419029930031),(1894,932341341542989959),(1895,842269349196734606),(1896,532537),(1897,12885368887),(1898,508942495779250208),(1899,96719378807960052785602592),(1900,1089974476467544107),(1901,2312442300355490579888528234397719),(1902,2312442301262406305528384630046738),(1903,1693410641006043191),(1904,1612345298024783910),(1905,1094478076094881946),(1906,8855491110951476633678),(1907,106390195001530327132397600),(1909,810742502201499705),(1910,810742502202245148),(1911,1080962878159519856),(1912,13651108582384392953911),(1913,1040445325121503367),(1914,1085496168627544240),(1915,1053962166686457949),(1916,122407096840672632358789126),(1917,8043645193034236928064),(1918,1026919682966642856),(1919,108203104088588605979025455),(1920,931003453578122858288237723704),(1921,8855491099955487432747),(1922,1080963428250927248),(1923,8855364976073895190575),(1924,1080969471202172961),(1925,1080990361922953287),(1926,96768768655505),(1927,1053944575707963435),(1928,6641602578040792817697),(1929,8322293849),(1930,102261091672122),(1931,927827291655610446),(1932,3088512),(1933,1080949679992873053),(1934,927827291655487521),(1935,869293696008462448),(1936,981863890114289697),(1937,1080949679992872993),(1938,4722852930459380867114),(1939,1085496168560468137),(1941,8670987639219748421766),(1942,13892821131),(1943,4722929486155488034848),(1945,15101198536),(1946,1080987619453108368),(1947,1504313881341321230),(1948,927837190817448070),(1949,8892357587952935330001),(1950,15435874393),(1951,842269899086971035),(1952,8929093430319905046642),(1953,67706967192906584519057504),(1954,68915745429563624255717533),(1955,1228815),(1956,8855504637700055998634),(1957,8486484144393913065499),(1958,123157785288762),(1959,8855473062466562695215),(1960,71335294263840300300902575),(1961,1414234198319259698),(1962,1008905284121591897),(1963,1094499518719279258),(1965,1056822),(1966,7084337934513203847201),(1967,1085491219818741936),(1968,105559626555456),(1969,842258351731556380),(1970,1080966725309087856),(1971,133048557903929),(1973,203417369329699),(1974,72846414743955678869184710),(1975,1085496718249025709),(1976,6862837367098044964922),(1977,1035941176878358592),(1979,8486430074260350001227),(1981,1085497816351514805),(1982,599234011486632664189098901639),(1983,10335961222),(1986,16175112400),(1988,102266461077675),(1989,11437814574651831443511),(1991,15368396855),(1993,14698381499),(1999,13825155150),(2001,1080943082922844193),(2003,62871669594184056575180936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248a3ecc9d50f35 0x37644a647df986e 0x86430947fb9a46 0x2206359899e903b) (w 0x3cda45fc9a7127d 0x11d422649159422 0x269e14f83a6933f 0x141c4e5c0fd09f1)) (q (w 0x10560508414939b 0x117a35fc0050d7d 0x22c2219c4610866 0x1aa44bc49d58d52) (w 0x27ee1b989d493b3 0x34aa530c4911f09 0x2b3c2c64ab79d76 0x14142c2458d8786))) (q (q (w 0x2b2e2828588958b 0x5a2567c31110a9 0x5bc42a4b2f9bf2 0x2e4659b876a96df) (w 0x3d8a5c9c3bd1871 0x1ab44cd4bbf8262 0x2f163578c429337 0x4fa35cc6b91c95)) (q (w 0x1ab4750413f841e 0x2f4e35b8ee6841f 0x1f2234ec6a90d39 0x2c5c047c98d52) (w 0x12f600584bc9703 0x19925eacdf31039 0x3e1460446659b92 0x2ede7c28bb697cb)))) (q (q (q (w 0x10e2075c35b01d5 0x7cc67f4439876e 0x2f863548be097ef 0x76a38cc1850e31) (w 0x1abc12a41db8b5a 0x135626d84d484ab 0x309a604c6ab185d 0x1aa45024c198d5a)) (q (w 0x2a635880a8940b 0x3202069c3af01a5 0xa740174c278262 0x57e005815e805f) (w 0x30923ddc6bb0f75 0x5ac01c4c2589b6 0xc8e35883228073 0x30b6249809108b9))) (q (q (w 0x396a4fdc9fb0d69 0x1ac44604c2f8776 0x3ae18580ea9183 0x148221cc3bf0871) (w 0x1abc1f745218d52 0x4e609c8c4e87df 0x309a357c6b71975 0x108c33846b7812a)) (q (w 0x309e04f8e5e8847 0x2202618c0f709e9 0x1ec36b48818a0a 0x17be2f786549873) (w 0x250a61ec13513fd 0x1aa441b4c438d52 0xa4c5b983a4989f 0x92c1268ea89903))))) (q (q (q (q (w 0xe9412686509907 0x1aa447e4c8d854e 0x13c635484f09977 0x20a449f8e551275) (w 0x336e03d883299a7 0x1da2673ce8b1ca9 0x23ba3b4ca291336 0x151c4254ced9376)) (q (w 0x16242c385071e26 0x33fe3198c3299e7 0x239a680ce1504d9 0x361e4a8885b0f26) (w 0x250a6ebc2111a69 0x2a7c7924d979b2e 0x2b3449a89251296 0x25344c588b6953f))) (q (q (w 0x2c4446748b7959a 0x238c6e6890e9623 0x37ce1898bc49b9b 0x37662258a1b1bb1) (w 0x23f2700c5471265 0x2ae655c886506d6 0x76a700ce011245 0xa743664e4b9142)) (q (w 0x4dc1678e808d9b 0x396e1e584f2826f 0x346629e8d190a7d 0x124c6168bb11d11) (w 0xf142e24bb19abe 0x6d4039863b08b6 0x18ee231872713ae 0x397e099812f1455)))) (q (q (q (w 0xc40198b5b0a69 0x59c09a8e5f0266 0xcea740c0a102ca 0x12c4161852f1442) (w 0x24140bc89ba8677 0x243c24a8491104a 0x242c1fa850d1182 0x23a419d89110d0a)) (q (w 0x211413887cb03ee 0xff42318a2b0062 0x1ad4446845f197e 0x44420a8e811206) (w 0x2840b388d102ca 0x327c2ea86188677 0x28ac02f805d0f3e 0x59420a833b0066))) (q (q (w 0x214a19dc0a102ce 0x370c32745d581fa 0x28860508b5d151e 0x98630782610a65) (w 0x98413885d30c25 0x321c4468a210c92 0x25e2510c0a11986 0x3c2c4974c879c12)) (q (w 0x13d42ea88de997f 0x11ac73245d59cb6 0x1c62661c5850b12 0xcdc19a804b0456) (w 0x8d61f182348e33 0xc5408080ff1651 0x1fce16187f287c7 0x1fe24f9c4b113e5)))))) (q (q (q (q (q (w 0x38261838dc3899e 0x3a265ab8a11089d 0x271a750c4010895 0xfc26f49c78c3a) (w 0x80c4e844df8552 0x3ade1558eb69d53 0x212a75dc59b0cb5 0x26ce35a89031366)) (q (w 0x1ad41cb86b91b99 0xa561e682948d73 0x1652761c2830c81 0x218a6c2cd850bea) (w 0x1c9a762c839062e 0x3932773c20100fa 0xbe42e74e4d81fe 0xec45298bef0eaa))) (q (q (w 0x2112774c3590406 0x3c2e41c884d02ea 0x23d2794c16d10dd 0x2382798c8f70b32) (w 0x14144dd4d479a8e 0x3a3e0508e8e9e6f 0xf0a7acc20313ad 0x164a1f9c9c907e6)) (q (w 0x285422749c99586 0x17fc3e38eca9ec7 0x3a2c22787271472 0x4bc5cc4f698796) (w 0x3dd64808a93097e 0x3a2635a8d0f1d11 0x14fc1fe8f798d0a 0x20c5158e5f097e)))) (q (q (q (w 0x3de2041c0730112 0x3de61fe8f7500e6 0x286450e83f50605 0x23440da825f0e4a) (w 0x1a14485861903ee 0x14fc25f8c57002a 0x3d5a62bc0731ef2 0x315c2d08e8907fa)) (q (w 0x2a4e0038a9300e6 0x18442cb8ecb11a1 0x3a2451c83fd0f8e 0x350400a86b50b76) (w 0x397c09a80570136 0x315a308cf7500e6 0x1a7438f4c578b42 0x157c3ba861b10ce))) (q (q (w 0x2414489840b0c2a 0x11a4237804300b2 0x12fc2268a2b08e6 0x14fc29e87fd142a) (w 0x3a241fe83b113be 0x18445498c571a1e 0x241c35a85f700e6 0x20c412852311fe)) (q (w 0x27b446240439eea 0x102e27583028107 0x16743d98e6f02b6 0x1d045ab89c10b86) (w 0xdcc771446f8d4e 0x1a761b98cce8c23 0x1c7e3a28e7913a1 0x377a515c6751a09))))) (q (q (q (q (w 0xbcc0ac4a938a8e 0x3d6005806b01ea 0x5660928e491655 0xbce4b6836b10e9) (w 0x17c62f88bab0be5 0x16ac49b8c8912bd 0x3afc41b49378b62 0x2b2c4a44bab9052)) (q (w 0x315e62384f49597 0x632599c02b1665 0x105c45d4c8981be 0x105c65686149177) (w 0x37c06d8b98995b 0x1404c87dc999f 0x1f760d788608133 0x33c64628cf118c5))) (q (q (w 0x27ae14189eb1795 0x1d542728aeb1675 0x18e434f4aeb84aa 0x1a3442f4639872a) (w 0x218a346c31b063e 0x21c443283611cde 0x141459a4d0590ba 0x3aca687c86f1d8a)) (q (w 0x382c2f389c305b6 0x189433a86b10d22 0x341419583709a83 0x1d446a0868d05be) (w 0x1894311876d0ec2 0x14843e887fd0fc6 0x21c41d88a391782 0x3024358886910ba)))) (q (q (q (w 0x3b1434942df8cea 0x1ac478c86750d62 0x146e28d883886e3 0x146c16f85131071) (w 0x1ac41b883b10fda 0xb7c2a0859085bf 0x343c7628b3509fa 0xdc67a4861285bf)) (q (w 0x56a28dcbd500c9 0xc543eb81b10492 0x1ac435387410bba 0x9262588e0c8363) (w 0x368c35b82171751 0x20c4147890c8d1b 0x19447a8821e8ea3 0x3a1c207862d0c5e))) (q (q (w 0xdfc007421f890e 0x19e475d440f86fa 0x100436383ad0f62 0x177c0e5462f8806) (w 0x1c14f808f04de 0x340434e85a48397 0x8645ae82a11bce 0x319c0f98b868bbf)) (q (w 0x19e66e483a7149e 0x3cba11ec23d11b1 0x11ec73246ad8d5a 0x1a923ebc9a91796) (w 0x1a964a089d9190e 0x1b3a418ce3b0d11 0x18242ec46cf9c56 0x17ac1e98b8908b2))))))) (q (q (q (q (q (q (w 0x2ac241cce870786 0x20e44d28be50b96 0x25ac248874d0b26 0x2ee403981e30f6a) (w 0x25842488a070b26 0x78e472827313b2 0x172e2a584ad102d 0x444369858f0aed)) (q (w 0x1cc0b3816501ee 0x6a42dd83cb089e 0x11b42e587610f62 0x247c20088c308ce) (w 0x2854291846312be 0x2dc44ef87a1188e 0x119e4bc89d916ae 0x6f22c7c31111c9))) (q (q (w 0x86428d45cb8042 0x205e0e28e468a37 0x4c40c8485d8432 0x33842d2885d10d3) (w 0x21a242ec2190696 0x3d04670834b102e 0x146c2d282191c3a 0x21c6096876490d3)) (q (w 0x230e04d80950ec9 0x2ac616a80dd15fd 0x2ac41b982e90745 0x2d765a688e49563) (w 0x266a5d4c6e30169 0x7ec0014bd58a0a 0xb2413c873104b6 0xc0c06580170d8a)))) (q (q (q (w 0xb742f3810b021e 0x56c39586f50e82 0x14343538b4d07d6 0xcac4af891f1156) (w 0x216447283171196 0x216447280fd12ea 0x5e08689750d62 0x32e0b7881310f5)) (q (w 0x3aba0fdc55512f1 0x1ccc5a682c906da 0x14b425980490d8e 0x2d4c3d08a810a56) (w 0x276448f88ab13be 0x25040098c8712f2 0x4d4098876510f6 0x5944f28cb30222))) (q (q (w 0x1cc42c832b11ca 0x22d41d34017802e 0xabc24a87a70122 0x289c2a389788593) (w 0x27e216ec941129e 0x3ccc5c483d30c1a 0x1cc3da8be712d6 0x19945dc827303c6)) (q (w 0x258424885930b2a 0x5c63388e51196 0x253c06582dc86db 0x32e42c8ab106da) (w 0xe8c1398ed90d9d 0x331436942dd874a 0x321c351861b0a1a 0xd441bb8f4112f2))))) (q (q (q (q (w 0xb721b6c8e501fa 0x28e4532836d1916 0x32c4988b531502 0x32e00b88591196) (w 0x331216ecf4117f9 0x7ec4d4436d8c1a 0x7ee086894f1b36 0xb741e9c2ab156d)) (q (w 0x25842ae80171562 0x32c4b08c3d0ab6 0x37ec0fd887a802f 0x276400b80cb1562) (w 0x8e43d88ea6802f 0x2d841608b270d8e 0x1cc03a81650222 0x3d6412d81b3035a))) (q (q (w 0x257c48f88ab17de 0x1b54395820311ca 0x32e5ab8b710d4e 0x2bc40fdc3511825) (w 0x96c12e8e790e3e 0xc0a16ec6a70e56 0xe9c1a883070e3e 0xb74139855d874a)) (q (w 0x120c16ec6a70e82 0x120e472895f123e 0x14bc21885e50f0d 0xa1432086430a5a) (w 0x1244230897507fa 0x1d94599803308c6 0x1d44f2816709ce 0x120c0398e2b00ee)))) (q (q (q (w 0x20d44a0895f1156 0x2b444ef87a111f6 0xc2c0ca407796ae 0x6cc0d68af11df2) (w 0x96c12e81f90666 0xc0a185c6a70e56 0xe9c1838af1068a 0xc2c139827d04ee)) (q (w 0x58c03980f710b2 0x1dc088811b0cd6 0x247c45586a70e82 0x20d44a088e512be) (w 0x232c00b88fb13b2 0xd4438f87fe80ef 0x3c1442c8b59062e 0x23944af891f03c6))) (q (q (w 0x1dc43d81171196 0x1d044a0801711f6 0xe1a0f1c9d90d4e 0xa144ba8491191a) (w 0x3dc0b3807304ba 0xd44183871f0606 0x247c1d28a4f074e 0x21ec08b88e512be)) (q (w 0x1d04395894111f6 0x3e240f1427d8d4e 0x5c4ec883504fa 0x3ce20f1c0771196) (w 0xb7407b8163181e 0x21ec08b81e31c56 0x23944af891f00ee 0x5c4ec894111f6)))))) (q (q (q (q (q (w 0xb5c59440779196 0x8040fc81b3035a 0xa9412d825d14e2 0x247c45582730552) (w 0x1af20f1c8e512be 0xffc03486df0202 0x7e464387b70296 0xe941a889d10402)) (q (w 0x4ec03980c903c6 0x3dc0b1816700ae 0x294472891f1156 0x1a9c39589df0dfa) (w 0x250447d887b022e 0x1d042ae4069821a 0x1cc217427d8d4e 0x257c48f806905ba))) (q (q (w 0x23ec43d811711ca 0x3dc5e140699282 0xf436086da8617 0x43c2f285e70966) (w 0x2164183815b09ea 0x3a3464a810d09fa 0xabc154897514e2 0xb7413e807f00fa)) (q (w 0x25844af891f1156 0x311c37980a511ca 0xf64ef830b158e 0x3ac40f88e070b25) (w 0xe9452783a7064e 0x3a340b181e301ae 0x464335807315aa 0x1cac034803d0222)))) (q (q (q (w 0x250447d89610d4e 0xf42858930807b 0x5c465896100ee 0x1dfc4bc403d93b2) (w 0x250442c810d0a32 0x26ea01ec03d129e 0x1a6359810d1b5e 0xabc1d381f31909)) (q (w 0x1dc6418a7080ef 0x25d41578c8b149e 0x1a423184711b82 0x4946d440778886) (w 0x20c413987f50233 0x13f41f5867d0cf6 0x22ac2c9859108c6 0x25844ec8979123e))) (q (q (w 0x1dc4a7885911ca 0x78e4ba8017007a 0x56c0f081090605 0x19ec43089c3035a) (w 0x26b413986a10cfa 0xf7443d87f506c6 0x78c2a086d10abe 0x25e448f88ab12ea)) (q (w 0x2d4c54086a70e82 0xc5c4b088fb13b2 0x1dc4a7885911ca 0x4264658017007a) (w 0x3f45a681810d9d 0x157c3fa8273055e 0x1a9c3a0895f123e 0x239418b88fb13b2))))) (q (q (q (q (w 0x134636418190b2 0xb041f083cd0bd2 0x1c345fa844b05ba 0x56c07e873b169a) (w 0x118c27e88351c56 0x6042c985911d6a 0x22ac18b81090c6a 0x2854379895f123e)) (q (w 0x43447d89d913be 0x110c03b894f10b2 0x232c4728017007a 0x426667816280ef) (w 0x2743b28181825e 0x16942e887b916b6 0x24c400b896119ee 0x32a0f0c03d00ee))) (q (q (w 0x25c447d82850d62 0x26dc26584b683c7 0xc6cd872d0f1a 0xb0417c81b300ea) (w 0x22ac5ae84c704b6 0x23ec10188e5123e 0x2d5c5208a3914ca 0xe4b8894f0d66)) (q (w 0x2f2c18b80b1021d 0x28e43788d9b01fa 0x2394001894f0d66 0x9cc06540038a46) (w 0x16542c9866513b2 0x78c4ba80030922 0x7844b8810d11f6 0x24c401e80171196)))) (q (q (q (w 0x2b5c4bc400380ee 0x2d4c088887b1446 0x24435881651656 0x784164897512e2) (w 0xf400b88fb1196 0xc41a80771262 0x3a0c465400390b2 0x2444190817b0d6a)) (q (w 0x1ad458540178006 0xf94725403d8006 0x56c172823309a2 0x10ac3808c4b136e) (w 0x22ac01e85850b12 0xc840bd86b5123e 0x5c28c80031222 0x163c488401790b2))) (q (q (w 0x1d67af8a06807b 0x253c03bcd8b0b25 0xc01e40cb802e 0x1284065403d90b2) (w 0x312c41a897504e6 0x43401e8ae31d06 0x232c353875f1222 0x5c4a780030d6a)) (q (w 0xf2c28284f88007 0xf61fe87aa802f 0x2d1438086fd0469 0x32e2aa89df1832) (w 0x14ca0f0c5d30b49 0x3bcc57284610c1e 0x27c6b483d7038a 0x33d409688c483c7)))))))) (q (q (q (q (q (q (q (w 0x356211ac0030eca 0xc11a827d8136 0xb264b0868c846b 0x9f416442f98006) (w 0x1f2a164c2350006 0xb2402b8b5503c2 0xbe202bc003046a 0x36c69d41e18262)) (q (w 0x2c3a11ac1e10eca 0x186c75084631c0a 0x25c44ef8f25142a 0x39d44ec82c99262) (w 0x2e044a081f701b6 0x1cc0f0876500ae 0x278c11a800304c6 0x278a11ac1e10eca))) (q (q (w 0x7843b280030142 0x36b449841e1846a 0x59408881350d4a 0x144b880031966) (w 0x15c0f0802b0066 0xc4015853480af 0x1d920f0c003000a 0xc73a812f00ba)) (q (w 0x1d9406d8b6c846b 0x9cc3158a6685f3 0x11d4042823504da 0x23ec08680031c0a) (w 0x216498897900ae 0x239411ace410605 0x9cc6ce830b8356 0x2f3c56880030e42)))) (q (q (q (w 0x119c4a0432192e2 0xc842388085129e 0x25c4353874101ee 0x15c4bc81e11262) (w 0x5940398ea0810b 0xcc42a3894f08ce 0x25e45e78a111282 0x8d60d58234868b)) (q (w 0x1d9406d82f90689 0x23ec49881e1010a 0x34c2042c97100ae 0x9cc31f8c1d0bce) (w 0x300c0fb81ff04da 0x22ac22e83fd0c0a 0x2f3c5b88ad112be 0xec43fe861d13ee))) (q (q (w 0xa0f0c00312f2 0x8a469842f98142 0x9b40fb82250c06 0xc8413985e70bba) (w 0x7842318721138e 0x18744fb808505f2 0xc4af88ab12e2 0x2f3c5b88ad101ee)) (q (w 0x1d041d887fd12f2 0x21602b88fb0d4e 0x9cc0f0c30b04dd 0x8a600180f70c82) (w 0xc0f0c0f703c1 0x253c2a8880c8617 0x190c4e184c508aa 0x247c45584630452))))) (q (q (q (q (w 0xbe4353874112c2 0x105c4f187648453 0xb5c1148ddd08ba 0x9cc31589111bce) (w 0x4344b082f90616 0x1d044bc8bcf15a2 0x21402b88fb0d4e 0x144c1f540858006)) (q (w 0x17944e1886110b2 0x1e1416b86410bce 0x22ac5338de708ea 0x25e40018961123e) (w 0x9ba114c91111ca 0x18ac4728229046a 0x2f3c56880f7021a 0x23ec353874112f2))) (q (q (w 0x782114c00300ae 0x1a9c3a0822904e6 0x1c5c38841e18006 0x6f46a584b70453) (w 0xc0c5fa84f50cf6 0x39543a483c7079a 0x112c47283170a1a 0x38140648859133e)) (q (w 0x1cc04788c3106a 0x1d04042893103c2 0x284437787ed188e 0x2f3c1d889df0d4e) (w 0x9444af88ab12f2 0x21607b810d0006 0x78625b82290379 0x1c02042c6b10109)))) (q (q (q (w 0x25e41ac89d91ece 0x174c6b7422991f6 0x1140338208846b 0x52c19c852d045e) (w 0x11637d8a23154e 0x27420a5c50d1395 0x230c0b3420993b2 0x8be00180f1010a)) (q (w 0xa8414c897514e2 0xe9472b887b0526 0xc104835106c6 0xc2e2488d7a8413) (w 0x824488835913a1 0x3d9c625420993b2 0xd1610489788643 0x35d21ffc2a10749))) (q (q (w 0x112220bc19d03d2 0x13ac226442f8a4a 0x299c1508d1088bb 0x1172233c0031222) (w 0x23ea22ec6af08e2 0xc0fb82190412 0x120e53787cc8413 0x76a263c80111c9)) (q (w 0x194c4ba44e787ca 0x36bc34a87bb0bb6 0x1acc51c8997021a 0x131c139806908c6) (w 0x2afc4b544c79ece 0x117c0d583c50bae 0x24c441a8093196a 0x118c001847108fe)))))) (q (q (q (q (q (w 0x322c1268a7089d7 0x25d43288dc1149e 0x119c488893108e2 0x142e0348463098e) (w 0x194c285808f1b3d 0x24c46e0847112ea 0x131c23384630006 0x13ac4ba450b80d2)) (q (w 0x9bc22f85a70ca6 0x28e43e380030126 0x131c23384630d66 0x194a275c50b00d2) (w 0x20d423f89751776 0x131c233850b09d6 0x1a6001806908c6 0x119e4468be90c31))) (q (q (w 0x2442263c60b005d 0x2eb44a742298452 0x357a275cb3900d2 0x3a64032422f845e) (w 0xc3358c810412 0x2140b1406592f2 0x185410480858222 0x25e44ba806500b6)) (q (w 0x253c2ca87430a46 0x1145a9406580d2 0x45c79a8443008b 0xdf443d8c871abe) (w 0xa4c14c835114e2 0xe9c1d189a714ce 0x1ac4086800304a2 0x253c291838b12ea)))) (q (q (q (w 0xd8c022450b80d2 0xc128887b190e 0x110c2918979021a 0x260417c84f6808b) (w 0x253c4b0804500a6 0x8bc79a404580d2 0xbbc533829f008a 0x34745388a4f05da)) (q (w 0x25e435880030412 0x142c19485230716 0x13ac03285f711f6 0x214034894f12ea) (w 0x784181404592ea 0xf3416085e709ea 0x56c62387410cf6 0x1a9c4db870d15e2))) (q (q (w 0x24c407e831713be 0x258427e83f310b2 0x1ac42dd800304a2 0xa343c240659282) (w 0x19ec33e89c310c2 0x2b4454086a1135a 0x20d41b18bcf16a6 0x24c41ee849d10f6)) (q (w 0x2bd42a086d10abe 0x250403285910b2a 0x247c45588e5008a 0x23ec034894f12c2) (w 0x25e44ba86b109d6 0x1f32022c10d0452 0x21a448889d9021a 0xd4447280450006))))) (q (q (q (q (w 0xc022851b10ba 0x59c04d8870808b 0x19602b80031536 0x1b34042c23504d5) (w 0x1944628bdf14e2 0xc4b082190486 0xa5c0424065808a 0x18646d4805a83c3)) (q (w 0x307c2e986530706 0x1944b0826d04d6 0x1a44a780450006 0xdc1f387bc80b7) (w 0x14345fa810f0d2a 0x58c07b830310b2 0x16c1518229906a 0x296431a85bb04a2))) (q (q (w 0x1d6437889970eaa 0x4344728313072e 0x11448883510d6a 0x47c1c1405b8006) (w 0x3352117c0031186 0x175c6ca8b551442 0x8bc13881c50ba6 0x114001806500b6)) (q (w 0x7dc335834480b7 0x8be032805b11f6 0x444117808f0451 0x1bc402d81f7068a) (w 0x1d543ac8a59132e 0xc1288313072e 0x11431a85bb021a 0x1ad41a8806511f6)))) (q (q (q (w 0x131a02dc8e51222 0x34742f68cc51c2e 0x2abc1be8a71074e 0x16c1508069129e) (w 0xe1a114c0450006 0x782114c22900ca 0x293c11481e18422 0x114001805b0542)) (q (w 0x193c2e4861280b7 0x3dc5508c868453 0x2a0418186a31186 0xe5c3aa875714b2) (w 0x2394114861b067a 0x434135826d0356 0x23ec4bc836313b2 0x1941d2891110f6))) (q (q (w 0x8a6001805b008a 0x27fc36886651425 0x82408881171282 0x1144b089790452) (w 0x19447d8069129e 0x18ac4bc420990f6 0x82413982a11222 0x23ec022810d0006)) (q (w 0x19943bc420980ca 0x14c10880848453 0x16441de84dd0942 0x25841148c770b26) (w 0x1a44a780450006 0xc02042c20900b6 0x1bc40858a5f01ce 0x1d6407e850d14b2))))))) (q (q (q (q (q (q (w 0x239419283f50eaa 0x2444538835918a6 0x9cc150829d052e 0x4340018979010a) (w 0x216402d806511f6 0x10841814045808a 0x1ad40d586a70e82 0x250202dc33d0716)) (q (w 0x2840fb82c91aba 0x9ac03988c3011e 0x114001805b04de 0x16e472838b0d6a) (w 0x8fc112805715fd 0x9bc1358d9d1186 0x16c48883a5008a 0x365435240578006))) (q (q (w 0xc0c07b81630222 0x276449886a70e82 0x29c411f837f151e 0x15c0d581c3038a) (w 0xe941d38a4f060e 0x239402289710006 0x239202bc05b1222 0x2e8c2ec405b9c82)) (q (w 0x1c3435383c50e82 0x361407e850d0d62 0x23944ba805b10b2 0x1a44a782a10532) (w 0x15c022859f0006 0x9cc08683208007 0xc48886b500ae 0xc5c46040038d0e)))) (q (q (q (w 0x15e28687d8808b 0x206202dc6850005 0xd8c5e0406580f6 0x21633a8e6a80d3) (w 0xa8477a8dbd0875 0x4367458d3281cf 0x82635a83f51895 0xfd438042118506)) (q (w 0x8d6422822f8d6a 0x90e35583630e89 0x2f0461185270cbd 0xcd2146c6750586) (w 0x1d0436a8d0b1c52 0x47c0c642c98586 0x47c41e42f98242 0x16046a584488643))) (q (q (w 0xf2c39d84fb0a06 0xc964ef8c47142a 0xcf62be84e50a55 0xd164e8838f17dd) (w 0xeb403f83cd0899 0x160427f857d0a52 0x1514545437f8a06 0x33419e43838a86)) (q (w 0xf2c72d837f09f6 0x1b5c03f8324867b 0x1e8419e858109ca 0xcf64ef8a15188e) (w 0x352a1f3c42f0b05 0x11142278401036e 0x11942bf8a8b0e0e 0x283c4e083e708d6))))) (q (q (q (q (w 0x12c43cd8b570f42 0xc920dbc3cb095a 0x59c41e80f70026 0x374c73a808f023e) (w 0x3c2c35d884f1076 0xc960be884d0716 0x20fc3cd8a15036d 0x213c423883b064a)) (q (w 0x6de426838b0d76 0x6dc192833d107d 0x213435d884f1076 0x162c26e80f4836f) (w 0x1a1442940f58242 0x6de2588003036e 0x311c3d0837f09e9 0x20f44ef80c9142a))) (q (q (w 0x58c0b280f70112 0x39d441f884f1076 0x59a192ce7d0d76 0x135c623857d1862) (w 0x20f404486bb13be 0xc940888121023e 0x21341c58f0b036e 0x1b40f641b782fa)) (q (w 0x8da0f6c4890866 0x1a1427c88530792 0x1eac2fb80030afa 0x215c2628db50a5a) (w 0x125424783fd083e 0x7b4599846108c6 0x148c428884f108e 0x47c41e803301ee)))) (q (q (q (w 0x39f464d81670222 0x277c3e88c470f42 0x6dc42480910762 0x21341c58f0b0d76) (w 0x328c42541b782fa 0x5f41c58f0b036e 0x342c129833483db 0x1cec42942538586)) (q (w 0x3b4c59a80030d0a 0x212442086bb13b6 0x58c42d80f703da 0xe2c785884d024a) (w 0x8f20dbc1b71096 0x1f544a4894d0bba 0x3f447141ed959a 0x1acc2c4423d90ae))) (q (q (w 0x12c4286884a864b 0x37aa19ec4f909f6 0x22fa1bfc84d01fa 0xf264a6823d13ba) (w 0x28a1f3c6a912e5 0x58c0b28b250056 0x69c0d089d48843 0x11166aa86b4885f)) (q (w 0x319c4ea82ab15d9 0x7dc22286b509b6 0x131e15589d48913 0x12241d386dd09b6) (w 0x12260fb86b5088a 0x32ea26bc6a91265 0x12261f382030912 0xe82275c6a910b5)))))) (q (q (q (q (q (w 0xe8635a833f1a36 0xe8c1748b590d69 0xe9435a44fb8d6a 0xb5419f8a5c89ff) (w 0xdd416842d385a6 0x13ec17586b513aa 0x8a4250889885a3 0x38406c81a1189a)) (q (w 0xbac66083870016 0x229206cc6b5033a 0x13ec06c833f059e 0xbac16984db05a2) (w 0x91426340d989f6 0x13ec17586b501b2 0x2bb206cc38509b6 0xbb419380e18652))) (q (q (w 0x25b2168c6b5074e 0x124403a42d38d52 0xb4616884fe80eb 0x36412889fb1151) (w 0x1ad416882a70556 0x17c45f2859281b3 0xf2c227433f8922 0x118c36b44c78802)) (q (w 0xbdc63e44fb8b26 0x310c27d8f3b0da2 0xcfc26b807b098e 0xb4c4eb8729142a) (w 0x12241c282730556 0x313c153842f1eb6 0xf9c35a82d1055e 0x310c278857685ef)))) (q (q (q (w 0xcfe2a086d11586 0x1e2a1a1c343142d 0xcfc1a18c43175e 0x1ec12d8723154e) (w 0x10bc24482730886 0xb441578c4f054e 0x36465d83e70d6a 0x3661c282f7134a)) (q (w 0x135c248874d1d29 0x10bc17b89a501b2 0x1ad41c282d1054e 0xa9e62f830281b3) (w 0x1ad2168c13b02c9 0x114400142f79916 0xd0e6bf825a867f 0x136a168c9e505a1))) (q (q (w 0x1d0462440d981b2 0x1b721f3c6b50e56 0x13aa228c9d5064e 0x3f450c8f5b1662) (w 0x12267ad84eb0e4a 0x1cc03d830b09ad 0xabc627848904ba 0x69c35a8a4f04e6)) (q (w 0x2e2428f430b89b6 0x3a42244c5950e9a 0x15d43cc82c50dca 0x5ac07e850d084e) (w 0x310c2cb800310fa 0x30cc3df8ac300f6 0x124424d8aab1e76 0x18d42448463092e))))) (q (q (q (q (w 0x1aa44b1892101b2 0x122613984eb1eb6 0x1bcc12d820101d9 0x388439e873f1482) (w 0x293c2448c4e81db 0x122616b81a70d6a 0xb4c0d981ad0306 0x131e17b8f5b036a)) (q (w 0x310c0fb8343084d 0xd0e0d38c3d088a 0x3b439e80671751 0x5ac1a18cbb1c42) (w 0x137407e805310fa 0x125c5cd859109fa 0x24840d381a308c6 0x3d6c18b86a912c6))) (q (q (w 0x9cc0018c4f09d6 0x19e17b84ff0b26 0x18d403d8aab0b25 0x60c263806681db) (w 0x3d6c0da82d30d0a 0x1cf448a853680cf 0x3f41248e211886 0x134c27e84631556)) (q (w 0x18d463b85910b26 0x9267ad83170d52 0xbde35a82af1d09 0xdcc65d84890491) (w 0x6b40c181a700ce 0x1a1400184eb0366 0x1ad47ad81b505a6 0x2aac27b406785ee)))) (q (q (q (w 0x1ec076824989ae 0xbdc627806700e6 0x19e3548635034e 0x313c17bc2af1d35) (w 0x18d435a824900f6 0x3b4627424980e6 0x3b612485930942 0x19c35a8f7b0b25)) (q (w 0x191432380768493 0x16541f68f328687 0x1ad42ec8a4f0c92 0x32ec1b98346888b) (w 0x3d6c35a82b90586 0x8b423480388913 0x5ac03180e9016a 0x14fc12d887d0222))) (q (q (w 0x290437986fd0abe 0x1cf439f8c430dc6 0x15d425584b5095e 0x3f42448c150602) (w 0x9cc27e8c4f09ae 0x16543a68c851072 0xb5c0d386b500ee 0x24842758f5b01b2)) (q (w 0xe6001854112c6 0x182c01c8f7b0d69 0xd0c22285970c12 0x19c07682490d0a) (w 0x6ac0d386a9062e 0x6b427580d90306 0x3d6c0da82d30366 0x14dc62140398616))))))))) (q (q (q (q (q (q (q (q (w 0x164427e84d30aea 0xe426d406798ee 0xb14105403988a2 0xb4c342800316f6) (w 0x17dc1d583cd0796 0x9dc22681871eb6 0x112c12e825f009e 0x1ce43c18a411446)) (q (w 0x44418183e70e7a 0x3d6c128842101fa 0x118c1d3830709d6 0x1dc24884d700f6) (w 0x1ad41558e9b189e 0xd4406c84db0072 0x19842588c42816b 0xe842cb8b8b01b3))) (q (q (w 0x1a142ec8cbb0006 0xf2c08882d3066e 0x2c7c22683c50842 0x1ce40fb8a111446) (w 0x2d417f8b1d0e7a 0xc1c1a88f5b04a2 0x118c1d381f303ca 0x1dc24884d700f6)) (q (w 0x1ad41558e9b189e 0x36205ac4db0072 0x19c39c86d1163e 0x19e7ad84db0602) (w 0xcf206cc6a912c5 0x19a076c44d14ea 0x17641d68597058a 0xff407683c5078e)))) (q (q (q (w 0x36429184b10f9e 0x19e7ad84eb01fa 0x310c0928135070d 0x944210811100ce) (w 0x794183819d033e 0xe9c0f9849b08c6 0x1ec0d08b9b098a 0x313c03b849109ae)) (q (w 0xe435a82ab1d36 0xc0d9818309b6 0x2d40da82d30d0a 0x136c15584ff1eb6) (w 0x10ba01cc0390d6a 0xe41c24067834a 0xe9433c8ef48073 0x5450184da816b))) (q (q (w 0x55206cc6b50072 0x63417c822901e6 0x34ac68e809b0fea 0x1bc1378d6700ce) (w 0x36740ce80e71726 0x7cc32984a103ca 0xe400a82a101b2 0x19e1c284db0d6a)) (q (w 0x136c1508a4f08a1 0x19c35a8039002a 0x19e0998a8c8073 0x3bbc28d836f1809) (w 0xd441b988b11bfe 0xe4149829904e6 0x2846d98a0881b3 0x2f242318e230b26))))) (q (q (q (q (w 0x18a428d8c05130e 0x3b64588dff1dde 0x4c413e803315cd 0x284504881b02ce) (w 0xba45fe8d5f1e6a 0xa7c06c83a301da 0x36613982990526 0xf8453f8e131285)) (q (w 0x135419e86430c82 0x3b601c8c730006 0x1a14570883112d9 0x6b40da8c7301da) (w 0x311c4cb8ad10306 0x277c51c8b5717de 0x3b60fb83070072 0x234c473883111c5))) (q (q (w 0x13141a380ed1106 0x2ec0b380f71b56 0x2ff46af8f3308c6 0x3c141b983a305d2) (w 0x67c0d181a705ae 0xe406c801504e6 0x7ac09e832701db 0x3c1dd8f3281e7)) (q (w 0xaa405d80890206 0x4d4210816302ca 0x92628f8d448417 0x92213bcd5f0782) (w 0xe8c1ba820b1abe 0x4f407980d901da 0xaa4004881a8493 0x9243a68d930176)))) (q (q (q (w 0xe8c1ba820b04ee 0x4f407680d901e6 0xefc1e0856a81db 0x1a9a079cbb119ae) (w 0x9263a0820b8072 0x3945c54277860a 0x331c00142c595de 0x2434042890e85a7)) (q (w 0x21441b430b9226 0x56a1a1c28f0ea2 0x179423686430722 0xdbe01c83b10fa2) (w 0xc6c18f8a7f1ce5 0x1db46578039072a 0x60008294863f 0xa5607e81b71439))) (q (q (w 0x20f21c2c1b71089 0x13f427a43a182f2 0x187462e877a87cf 0x2592217c0391d42) (w 0xe44ef44458072 0x57421e805288a3 0xcf20aec2ef05da 0x378c4b74469878a)) (q (w 0x12c433a865a88db 0x188c5de44898072 0x112a263c0390a9a 0x254c1d644d798d6) (w 0xc2438c44db913e 0x5920ecc1d90586 0xc261d2827316ce 0x13ae01c80f715e1)))))) (q (q (q (q (q (w 0x4ac161825700a9 0x1ec71240558072 0x336c49744f1939e 0x44407b805489ff) (w 0x156039816502ce 0xa166c2cd0005 0x19c400145038d02 0x144e2d080028a17)) (q (w 0x167a28fc9ed0005 0x19bc00145298cae 0x14be33480028a57 0xe521cdc0390735) (w 0x195c16a43958072 0x14ce01c858485ab 0x1a5229bc0390d25 0xe434745438072))) (q (q (w 0x157601c86908a8b 0xa25cc4b90005 0x19b400144bf897e 0x15f601c86408aeb) (w 0x1a8a2c0c0390c79 0xe431f45858072 0x162e01c869e8b13 0x160a2c3c0390b0d)) (q (w 0xe435045838072 0xb3e16780028b1f 0x190a1cbc039072d 0x195c2d2459f8072) (w 0x169601c89a88b43 0x2d322d3c03915e1 0xe41d845c98072 0x175e01c89b68763)))) (q (q (q (w 0x28e22f6c0390e25 0xe45a945f18072 0x186601c8b568c17 0x2e32311c03916c1) (w 0x195c620463d8cae 0x190665c80028c7f 0x2052321c6570fb5 0x4a400146458072)) (q (w 0x191e62c80028253 0x33e21f8c65707e1 0x22e400146498cae 0x199601c87848cb7) (w 0x37f2334c0391729 0xe43a2466b8cae 0x17f601c85fc8cdb 0x263a337c03914a5))) (q (q (w 0xe426646718072 0x19e601c8bee899b 0x1ed2340c03914b5 0xe421646858072) (w 0x1a1e01c89d0885b 0x2faa1f4c03907d1 0xe4780468d8cae 0x1a4601c8c228d1f)) (q (w 0x13520dcc0390371 0x195c61244d58cae 0x1a5632b8c2a8d27 0x315234fc03913a5) (w 0xe462d46a18072 0x56e01c815a8d47 0x3182352c0391359 0x195c16c46a78072))))) (q (q (q (q (w 0x4e632b813885b3 0x31d2354c03912fd 0x195c7be46ab8cae 0x1ace01c87268d63) (w 0xa35ac0391371 0x294400146bb93c2 0x1b3e01c8da08d8b 0x130a110c6570441)) (q (w 0x195c68d44c38cae 0x1b6e01c8c4a8da7 0x345a0e9c03903a5 0x10400146dd8072) (w 0x4ae01c812a8083 0xa36fc0391dad 0xe439d44bd897a 0x1b9601c8a248dc7))) (q (q (w 0x2b7a378c0391e49 0x195c0af46f58072 0x1bee01c874a82bf 0x110237ec0391589) (w 0xe438644418072 0x1c4e01c8cf28e1b 0x33b238bc6571815 0xe432f47198072)) (q (w 0x108e21180028cbf 0x3462391c03919cd 0xe431d47258cae 0x1c0601c87008c77) (w 0xfaa28bc0390a2d 0xe466143eb8072 0x1ca601c89f28e4f 0x3b9a09bc1370005)))) (q (q (q (w 0x184400147318072 0x1a7634e80028c23 0x1c7a399c0391d51 0x10c001471f8072) (w 0x14c601c85308087 0x3da239dc0391595 0xe44f547458072 0x1d2e01c88308e93)) (q (w 0x18e23a8c657126d 0x20c00146398072 0x20e01c8ec28007 0xb72317c0390c5d) (w 0x195c76442dd8072 0x1d6601c8ee88eaf 0x1f5a065c0390195 0xe423747658072))) (q (q (w 0x120e01c848288df 0x3cda233c65708cd 0xe4086477b8072 0x1e0e01c8e72821b) (w 0xd12146c0390519 0xe474543458072 0xdfe32b837e8f0b 0x27d21e4c0390791)) (q (w 0x26c447c40398072 0x1e1e1ab87008caf 0x2f440c882a10a35 0x1e2e10c812d0262) (w 0x1adc70e85a10005 0x2f7c5ec85b31bfe 0x2d235bc2190f16 0x2b041a540b58542))))))) (q (q (q (q (q (q (w 0x37bc22847ab8cb6 0x2a9c30547b58a9e 0x1ef630d85848f6f 0x25423dfc3110e01) (w 0x24cc6cb88370ac6 0xd8c2fe83388ac7 0x327a2fec1170a9e 0x1f3600280950436)) (q (w 0x210a3e7c1211531 0x92418147d78622 0x1f6e16185a68fb3 0x39da378c6f111a9) (w 0x24d22ccc6190b32 0x1bc447048018a0a 0x20361d887548de3 0x105a40ac5dd1b71))) (q (q (w 0x3bfc467441783de 0x23aa418c8f711ea 0x20d647c88ef0d5e 0x175a41cc2c30a2d) (w 0x306241fc0410ce6 0xc744e1485982de 0x2cd42c585450aae 0x220c1b1867500d2)) (q (w 0x1fb443184fd11a6 0x217646783b10ffa 0x1a2434c6af11c5 0x15ec28e48718aaa) (w 0x22a66a1884090f7 0x238a455c8c911a1 0x387c2c988210942 0x162c2a0855700c6)))) (q (q (q (w 0x4441a88149028e 0xc7408281630746 0xfd407c80fb020e 0x234c44188db1082) (w 0x1be443180f7060e 0x1fb42a281dd0ffa 0x239c59a86750762 0x3e4c467406389fa)) (q (w 0x34a082c35106c6 0x17a411c83cf022a 0x210418e885d0d96 0x1db43b088cf0f82) (w 0x162c2a08559162e 0x220c46d8105167e 0x1b543fe886311a6 0x235c59a81dd0416))) (q (q (w 0x151438683e1084e 0x12ac33a83b10fda 0x236403184f5095e 0x239c2288c4710f6) (w 0x10f45bb406389fa 0x3ac467240d38786 0x34c1de84dd164a 0x2f1c2c9816502c6)) (q (w 0x1ba069c1250abe 0x58412580510172 0x2352028c15502ae 0xb846da8c69169e) (w 0x3dc07c80510222 0x1e8427984f5003e 0x137422884b1188e 0x220c46d83bd098a))))) (q (q (q (q (w 0x34c46b884109fa 0x7e031859311ba 0x109c028ca650be1 0x7e00f8ccc8173) (w 0x2f041838ae907e9 0x7c2a088e7166a 0xa6c786401f89fa 0x1e9419241078386)) (q (w 0x52646088de828f 0x5220abc5970a15 0x231c46c414980b6 0x92e3d2858283bb) (w 0x19f43fe89c30b09 0x153c2eb83b102b6 0xc1c58b835111ae 0x220c1d387f5074a))) (q (q (w 0x134c26288e711a6 0x38bc27e8eb511c6 0x5bc46c88dd0b22 0x1d2a14dc8631082) (w 0xa6c1398da705ae 0x164c26288e308c6 0x5bc46c8e2f1d6a 0x237446988831082)) (q (w 0x218c454886311ce 0x7760ee88628537 0x21842c2443d975e 0x2acc2eb87fd0bca) (w 0x128447184cf0762 0x220c2b5874d08c6 0xa6c2a088e711a6 0xd44183843d03ba)))) (q (q (q (w 0x293c19381cf074a 0x127426f44af874e 0x12bc26fc6d10ab6 0xe9c5278329064e) (w 0x10f40ee829b11ba 0x1d34231874a895f 0x234c441856b098a 0x10f40ee829b11ce)) (q (w 0xb5c15788e304e6 0x237a2abc4af1b4e 0x974352858f0fba 0xec452087fd00b6) (w 0x220c07688cf179e 0x4145e0827311a6 0x1cc04888e711c6 0x127412383f90182))) (q (q (w 0x1b4459b83dd087e 0xa6c2a088dd0aae 0x10f442081dd10c6 0x12bc14f88b3055e) (w 0x218c45588631152 0x77646e89c8820b 0x2e840fb8d7d0029 0x218432386f10106)) (q (w 0x1f4450a85e711be 0x11440ad88c10bae 0x106c46b836f0762 0x23441fa80f501a6) (w 0x13f447388d31106 0x235424c8463003e 0x237425088e30926 0x16c7044083820a)))))) (q (q (q (q (q (w 0x1284471801f074e 0x20e1d887ed0106 0x4140418bc703b9 0x91465983808107) (w 0x164c26e80bd0176 0x23740418da71c5e 0xd447314083820a 0x239c2e78395119e)) (q (w 0x314447140bd820a 0x9cc1c780790b0a 0x236c46883f5017a 0x3d647388d31106) (w 0x369c063815116b1 0xec43aa87fd01ea 0x26041ee83f707f2 0x237404185411586))) (q (q (w 0x1ff42c24083820a 0x238c1d885d710c2 0x159c26c83dd07a6 0x234c44185411586) (w 0x13f408288e711ba 0x16c3fc40f5839e 0x1b5c6b141518fda 0x7dc13588b300f6)) (q (w 0x1b5467281110672 0x11441058aa5142a 0x385c63b88d509ba 0x7cc0f2801f092e) (w 0x164c2318377119e 0x33641d3830701ea 0x237408283a506a2 0x2104410817711a2)))) (q (q (q (w 0x7c27e815081eb 0xc1c07a88e30762 0x20840bb88d1074e 0x21842c440f59082) (w 0x17741d8847d0fa2 0x16c46f89c50152 0x220c5ac8cd9039e 0x41400f84fd11a6)) (q (w 0x1ddc471827311ce 0x20840bb88d101ea 0x1082041c8410106 0x2d6466c814f0532) (w 0x2b0c0bb848b11a2 0x3a342c885951042 0x20c420810511ba 0x3d626781488153))) (q (q (w 0xd441d38bc1060e 0x20840bb88d1074a 0x16542a08ac3093a 0x41447388dd0b22) (w 0x2a605480831082 0x41446e87790b21 0x52405488e28293 0x9e439040838106)) (q (w 0x237c59a805a8153 0xc1c4ed88e71182 0x5e44108da7074e 0x20c46c817b11a2) (w 0x2a4c00c41499082 0x16c32988df08c6 0x175c50a8c470cf6 0x239c469888308a2))))) (q (q (q (q (w 0x3aac46a830713b6 0xe9c0f9814911c6 0x20846d38b5919b2 0x5ec468810502f2) (w 0x2cd4420808311b2 0x369c1d389db060e 0x5ec0bc88d11042 0x2104473808311b2)) (q (w 0x5ec52788d08033 0x2082041c0191082 0x293c46881771d1a 0x237404188d9003e) (w 0x52600c8841020a 0x208446c801f1d19 0x41446e817702f6 0xe646d5414f9082))) (q (q (w 0x23742c885950aca 0x4140a481a3033e 0x2cd20a4c01f0032 0xc1c0a488d90a32) (w 0x53c468837d0746 0x64420810511ce 0x2a4c59588d68293 0x41447384630176)) (q (w 0x20c42081791042 0x59c5728ce88177 0x338c46a88df02ca 0x151c5498a571182) (w 0x325418389db11ce 0xabc47181050032 0x5ec46881791042 0x236405d80831082)))) (q (q (q (w 0x2cac05b81528177 0x2ec46b40b7824a 0xdf464a82ef016e 0x5e404188d11042) (w 0x210408288d902f6 0x3d447140838032 0x32541838149055e 0x113a05bc1050032)) (q (w 0xf2c45086d7084a 0x161446a836100f6 0x233c304861b08b2 0x398c28588df0c9a) (w 0x285433d804100b6 0xec422885d70ffa 0xfdc1f684c102b6 0x2a746d58a1309fa))) (q (q (w 0x2b0c2b283991166 0x208407880530a82 0xbc41778d37016e 0xdf464a830705d2) (w 0x41446e88d31106 0x6416b81a3033e 0x14e47380830292 0xfd41d887550179)) (q (w 0x14e139805311a2 0x179418f854d00f1 0x2f41c7839311c6 0x1d543e887fd0cf6) (w 0xfd40ad83b10bae 0x23440bb8821099e 0x2374469888311b6 0x6416b8841020a)))))))) (q (q (q (q (q (q (w 0x14c47388d70106 0x46400c8053149e 0x66041810511ba 0x1fe42ee8ab307e9) (w 0x14e1d887ed11be 0x1284471801f00b6 0x237474684cf08c6 0x113c63f852c8107)) (q (w 0x12cc07b80fb075a 0x17541e586e3095a 0x2854420888311b6 0x237c22887a1188e) (w 0x2dc3d388d4816f 0x157c46b84cf00b6 0x150479983dd07da 0x3a3400f80830b26))) (q (q (w 0x1b7c468408391ba 0x196c3aa835106ee 0x221407b83b10172 0x48c505809d02c6) (w 0x2de22180191966 0x6446883f51789 0xb1c08d866c8177 0x3bc373872f0d7a)) (q (w 0x43c085867d006e 0x6446988830bae 0x1e0a01bc3b10dde 0x238c34483230c6e) (w 0xe9c64a82730eee 0x220c01b8307063a 0x1fb43e8813d11a6 0x42a01bc3b10ffa)))) (q (q (q (w 0x65418386ed01de 0xd441ae83610746 0x13d425684b3006e 0x220c46d80b917ea) (w 0xec4377813d0032 0xb8201bc451188e 0xdc07b8163169e 0x1d5426788410176)) (q (w 0x2dc46788e70762 0x2de26780831042 0x235c2af88dd1d79 0x13ec46a40b7816e) (w 0x113a05dc8df016e 0x59c72d80731a96 0x3dc07d8a15188e 0xf741e586e308a2))) (q (q (w 0x237444188db1586 0x2f646b84fd1082 0x237c05e87850175 0x2dc46a801f00b6) (w 0x2f61cc88b28177 0x2dc46a80bb00f6 0x237406980831042 0xdc24288d0816f)) (q (w 0x233c0b380f7099e 0x220c46d80731966 0x1504041882111a6 0x239c2af88d707ba) (w 0x2b0c2b28b9b11c6 0x21042ca88dd0b22 0x13d407c862e806f 0x1c8c0298d4b00b6))))) (q (q (q (q (w 0x220c46d84cf079a 0x112c623884111a6 0x20842288a15089a 0x235c1ee84630106) (w 0x2e6c47188e70abe 0x2b0c24588d50aca 0xdc2ca88dd0b22 0x14142d24037816e)) (q (w 0x20e300890480a7 0x175a05bc1110d21 0x5ec1c240bb8a0a 0x3d67ac894881a7) (w 0x186207cc4b10cbd 0x34d207dc5c31382 0x1c02082c19d041a 0x189c2c2413d8626))) (q (q (w 0x1dc438286d906c2 0x75c1f0802107a2 0xc0473682fe8043 0x53e28288c08293) (w 0x23ba0a8c1e31575 0x5e441641d79d4a 0x94a0eec94710a2 0x5ec7944247871e)) (q (w 0x94c4c1890484a7 0x38d47194253870a 0x18a40b98eec8537 0xb863e085ec858f) (w 0x1472174c4b116c5 0x3d74516401f803e 0x2132177c0950136 0x21a446c42f18f92)))) (q (q (q (w 0x2cd218ec01911aa 0x3f405c8943062e 0x2cd417d865e8647 0x216c25880b90cea) (w 0x38821c0c8411096 0x118c389439381fa 0xf4e098864887a3 0x1c00481c51941)) (q (w 0x10f6685884287f3 0x311c507853306fd 0x287476a823c86ff 0x2cba23ec5a7052a) (w 0x122e0968ce104ce 0x36d43b584011121 0x1edc088812d152e 0x126604d8ac0892f))) (q (q (w 0x17d2257c313072d 0xf5c2ec864b03de 0x2aec6b481c519fa 0x7be1e98529082a) (w 0x2e0c2e98a210a35 0x28410c87cb102e 0x1c7422841ef83de 0x13065928a9a87a7)) (q (w 0x1fec56989db0b05 0x1e940fb80d9153e 0x130424b83b1102e 0x4d409182a1053e) (w 0x9f43c540d982ca 0x7bc0b2816701b2 0x32646a7810281b3 0x36606c826f038a)))))) (q (q (q (q (q (w 0xffc6fb8e1d1e4d 0x356a1ffc2a11b92 0x7cc5328b8108d2 0xe9c2f880f70206) (w 0x70c649834102c6 0x24e2234c09b1c3a 0x19ac133842f058a 0xf640968c051ab6)) (q (w 0x16d444e851b08ea 0x22c43148eef0776 0x11a45c38e231bfe 0x26c03984c103de) (w 0xdcc1a883ff011e 0x11d44c38c04858b 0x37fc3148eef0a36 0x9cc14c87091c46))) (q (q (w 0x23c0f78373058a 0xe8a162c0d907fe 0x3641628d610da6 0x86424b8cea81b3) (w 0x25404d81ef04d6 0x283450f8d38858b 0xffe6558a97177e 0x98c04d834b19c2)) (q (w 0xb1606c82c504e6 0x10be1a78a5d0e2d 0x9cc217812d07fd 0xffe04d80d904d6) (w 0xc4c217c80d0729 0x176c1fa855c88d3 0x17c433a8d67132e 0x13661a889130616)))) (q (q (q (w 0x5f46e482291131 0x58c06b81c71f46 0xc4c23483430e02 0xd041cc849909b2) (w 0xd441ff821904c6 0x23c04a80d9058a 0x37247a28cf0858b 0x22c21a1c51b1e7e)) (q (w 0x2f7c7778c05010a 0xd441a184970876 0xd2c6a884968687 0x174c2e68343149a) (w 0x99c0e180950136 0x153c5e0426584ca 0x99e489890310ce 0x3640f782650589))) (q (q (w 0xb161fa842e84cb 0x4c41a0881719f5 0xe521a1c165025a 0x82c3af830b0626) (w 0x9bc01782730732 0x7bc13481c30a52 0x10bc4668eee805f 0x16dc40e8c05010a)) (q (w 0x22c46ff800d1dd6 0x592017c02f1836 0x9bc56481c5092e 0x2112162c2c504e6) (w 0x1241f143998f92 0xf94386844d0892 0x1e8c2f68545078e 0xc5473781950f86))))) (q (w 0x17c44cb86350732 0x241c44586191422 0x1884185867511fe 0x19d45e0858b0862) (w 0x24044688913121a 0x16ec3058a81058a 0x2c585ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103375628089504462939537415),(1,71031291772857637833588850),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(10,1425454),(11,1540287703919747094),(12,442401),(15,14563565622),(16,284361177711570094190534982157241524557111771856691234),(17,130868802688602808906743815),(18,7674746351356946292876),(23,4685712043942545137032327987093564),(27,15100780598),(28,123151745212466),(29,1058466322915647630),(30,12766061198457352970266),(31,954875282531164297),(32,1099006966033170546),(33,8670956108524597166144),(34,508963388647727129),(40,343),(41,6510313504),(42,517946396431998991),(43,105557814091798),(45,1892466),(48,128657894252640),(49,119307481538614),(50,648561780204961807),(51,14698274955),(52,563013181514407965),(58,132506252337328),(59,132506252345520),(60,517282369375238866231122870084985850134562),(65,8265006088930583773216),(66,563013182924087356),(67,1058472370161983627),(69,1040428282691068039),(70,1040445877024596103),(76,1035941726299480203),(84,111225787599529898594918445),(90,1085496166010282159),(91,698121168188039223),(92,63228026224662),(93,7785422904),(94,442414),(101,170157800777973702466754701344952490893338),(104,594278926303804251265594671151),(105,1008911876157349921),(108,69822587368226635855585326),(112,1085496165473321129),(113,120960977551507),(115,1085496168627577007),(116,3166841946425577600608726120151796729356886022),(117,126034796605192810220724249),(118,594279228535263710755290325017),(120,869294244422115472),(121,1013429776818602129),(122,6125857220424669676987534625079343),(124,63779392675890),(125,57181517660198),(130,1035930730445004973),(131,127005338443921),(132,1058466322848104595),(134,481935193277063238),(140,125359426855069),(148,990912325082046578),(149,517946396431958042),(155,9003069574291767058546),(156,986391132329042035),(158,35738154885152),(159,132502896615563),(162,32040297801453765893636102),(163,1855536378696826912),(164,767611684168065468537604784168),(165,188021186420761),(167,62129319977016),(168,8671010159968610566282),(171,1098993769745629283),(172,14698127495),(173,6980042808),(174,66498631651092863611281552),(175,1058448727105167475),(190,123154966519841),(192,129207314800787),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(212,194621209362531),(216,1612350795918270505),(219,123149664657432),(220,2515301075337719083077889469988896),(221,103375628089504463544025158),(222,10847144907794660253702),(223,411078048925822023393198867443441444667426),(227,85771571175457),(228,1035941725024346262),(229,1035934028912550033),(230,837755296960430113),(233,589385676195812714046778662438842814054414),(234,1504253408134668358),(235,1008908580776525857),(236,427413762655321143917864083924467887513646),(237,277330306866150144393750085666),(238,125909114945569),(240,1085496718316134573),(241,1058472919918043271),(243,8560329705973257412745),(246,1080990369439285295),(247,1040445325926850675),(250,15772434571),(253,12952510521),(258,17780452909913790132056418558895472646),(259,222108463186019),(260,105557478735904),(261,432),(263,12987070831177367224352),(264,864753255224565792),(270,129205234262155),(271,8892389103253648261258),(272,8634062610483520036979),(273,1053937981860438154),(274,1053944578930204810),(275,11142342363015744405542),(276,8892357587952934977693),(279,105557478834208),(282,105557143060504),(283,500916249433730844048614312445708524388418),(284,1414190210337841178),(285,128452353101016640017219596),(286,16107044887),(288,28723617905),(289,4612194957624229470234),(291,52178486666280936286480084231508058145),(292,311),(293,1855536378965327952),(295,12654984380961251581974),(297,123158188490785),(298,309519768837001462063827255318),(304,4766938248330156740082952647827598),(306,69822365953252904598921262),(307,8043645193035444650044),(308,1058448728514699406),(315,30239925518358),(318,1058448728514551943),(319,4237642543515028411062389326459038458808991778),(326,4612203982416341590071),(328,2271877479334687806636249575604240),(330,1008911873338515479),(333,123155772473377),(339,93698872310053182730715158),(344,777497073694557694128294322202),(345,1080969475833340078),(350,128108541304966),(354,38884604623416564343119995103796420668),(355,54408008319310177917214753),(356,1072109273214080734491128037431),(357,846779546430816403),(358,102816485367922),(359,102816350888050),(360,981886983818297482),(361,842266599142613106),(362,98968060182643),(364,1058470171944525939),(366,3914752661462082455042698206429198),(367,702630269064978460),(368,122115380255100112500097096),(369,1819518574713471015),(371,113809789468807),(372,846849518568709254457613467720),(375,8265006132367400755233),(376,13872960418473308848184),(377,1035913683047817277),(379,132506252222609),(380,94018781536390),(388,11142702718613079842858),(389,8855491103254223781948),(398,1080987069696376886),(399,284383376665048474258561667101079828694817563769995298),(400,707150362910441496),(401,981847946591395865),(402,1585320401054597152),(404,1515693),(407,1058452027854921882),(408,37783101309053563839307835),(413,1058459724771876928),(414,1540350927046230038),(415,579424855459297241115255177330),(417,1040435430322200718),(418,19647221496230696597069850),(431,960671695881713977011655163933),(435,119854620106842),(438,72846451641939178571522217),(439,4169360520861176045601),(440,1080993118353334442),(447,1062220261596053075775185149984),(448,119854485667864),(449,117269494288334069109948482),(450,123158187483160),(457,11437499272096421175321),(458,1441187618913452080),(459,1441187618913452064),(461,1441187618644951072),(463,869295894763380881),(464,5387070839945555091473),(468,14020088509202183315548),(470,2028466290842674116885172300431366),(472,413),(474,14794739153262386675778),(484,594278926746363992094032986144),(488,1585386929628389408),(489,5503500310),(490,132505044328583),(493,579425459663898580501503492230),(499,188031051644950),(500,12987435655186334097440),(501,63777580441625),(503,563009333223759931),(504,7121285479051029528691),(505,8670996655769617293516),(506,1572921),(508,72846304054463144421294215),(509,1049453074198962316),(514,132504104665233),(515,12175256455500821782538),(516,1058442131310518414),(517,11437382185103179309094),(518,1035951624051876045),(519,8412584596254762442899),(522,13892968595),(523,1053970418393014441),(528,113261375864976),(529,68312389427989571186147442),(531,1540294300586934294),(532,13577366650333038387277),(534,517249969260297448407461202620828797698114),(535,35738154893360),(537,113813212414094),(538,1026926830530494635),(539,1008869544892522551),(540,132506587996365),(541,1085496168627437740),(542,93698613726873928157413400),(543,123709555286161),(544,8080367511959618453526),(546,11806425149670160793647),(548,1504246261309063238),(549,1504246261309063182),(550,1504246261309030414),(551,1504245711217672206),(552,428),(554,1026944424327389391),(558,100949475338874791158538254),(563,71032029764229323174502515),(566,1080992568865276009),(567,18943649132875699966826963452874244130),(574,72543814182944690833604655),(576,123709689561244),(577,1012672734756945600986136985632),(578,2535581005131877314506286954930210),(580,68727195058267),(581,846779546028269715),(582,1085481323207401670),(583,1026937277300465809),(599,1441187618913443872),(603,12470512453668838203410),(604,120410819158130),(606,8634062628074497925234),(607,120410684416114),(608,12550791307),(609,70730241049186286936604787),(611,563013732679770189),(614,113652751979875015265288244),(615,729142),(618,1693485409005076536),(619,55497297290311080404762331935177588750),(621,4665206776114060220146751226658822),(623,37887561969266617583506743173179474065),(624,96718640870643109657436192),(625,1695883),(627,277330306866190676790396420130),(628,104580717454789896468922394),(629,83016886444082),(630,1261591),(632,8486430094597623701519),(633,188022394601542),(634,188022394601494),(635,8412728729037709107342),(636,188022394503190),(639,8855364976076176875535),(641,134704470073458),(645,1099002567986659442),(648,123314123386405014953541657),(649,129208120270962),(651,481917599077490714),(653,1080993118353318063),(655,842271545871089778),(656,68727195140188),(660,15705333875),(661,124808731189362),(662,1558296054712582170),(663,15235440754),(664,70730425516595134570651674),(665,1585320401323098144),(666,8633913992245169733770),(667,206715971371064),(673,206715166064696),(674,206715971502168),(676,56826525286097205055880275287808753670),(686,206715971502136),(688,1026942225773822109),(689,827014676668204722439343538190),(692,123160135155913),(695,563013731606028348),(696,940940819941187561208723243088),(697,1585320400450560032),(698,14161436786),(699,12765628834750780792858),(700,1053921484756230177),(702,1657386792527724592),(704,1657386792527921232),(705,1585320401323098192),(706,1711436585126035516),(707,1585320401323032608),(708,1657386792527921200),(709,1711436585663037500),(710,72846193360509895997751472),(711,1711436585662906428),(716,517973337956999210),(717,194620672491619),(718,194621209395299),(719,1657386792259289136),(720,15436898419),(721,15705358563),(722,53332488683552),(723,30790016974870),(732,16443482301),(739,8634062628076712738963),(740,3691397145),(741,10847144921538958262311),(743,11806479192865622130736),(746,1540357522304155727),(747,7785349176),(751,71032878431560200871075982),(752,120960977182803),(756,13282160193960348811304),(759,8892393607402762928297),(760,420),(761,128108541313192),(764,34155954748675222285967382),(765,123155772309537),(766,940939013525403961419945697309),(768,35737819283488),(773,416),(776,869297544567668850),(779,584378731273512068515273982090),(780,424),(785,32438948806682),(788,810742502202146832),(789,562985691509030944),(792,1008908578830680119),(793,131957301805228),(796,7708107968795989421022639869624376),(797,59489078611643519304379446552884011050),(798,70730278001253119375802483),(799,990912328773484659),(800,986399381619105906),(801,1058469622188712051),(802,517970588104065103),(804,842269347921617011),(811,8855301948774091194429),(813,846779544618819698),(815,63779392602162),(817,4612095886679368613917),(818,13577312602188029493265),(819,869298094256554152),(820,292766414593589277),(821,810742502201925747),(822,32989308665882),(823,481918149437308975),(824,35738154827808),(828,26391433527334),(831,1085494517279613073),(832,25233760344),(833,102266997989527),(834,463901001410535438),(835,32989308600346),(836,7464236253308889878523228207841314),(838,846779546363838579),(839,113647882516860699668856888),(840,517946946456313882),(841,1080990362124353592),(842,1080927140004429880),(846,869297544567799922),(847,508963937799495697),(848,72544035336753077767831608),(849,12987489725869653237792),(850,14020088505352482938909),(851,8855364982672240377944),(852,292764765259038737),(853,103371644007129452095668246),(854,563003285842821152),(855,508960090113040416),(856,581898014790542441863391010931),(857,463901001343385614),(858,175926222913568),(859,8670992137874325233798),(860,96722920871052581171224608),(861,68915708536074926610923634),(862,14351864145614343323654),(863,126457729998987),(864,14499438098204019736582),(865,14315123789751604543522),(866,70729060313450380912541810),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,8892357563211104788655),(871,63228093358106),(872,1026944424931451080),(874,3547451),(875,1504258905759932430),(876,14499591230488700059682),(877,35737886392352),(878,91282533493061170858680334),(879,11806564761258609205280),(881,56630755057686),(882,58830449360938),(884,3219733),(885,96768768565387),(889,3514649),(890,96722736381154319414001696),(891,3186971),(893,481941791085035599),(894,193520556802080),(896,35738154893344),(897,14647165183078376472610),(899,3187043),(901,3187015),(902,5906153494),(903,3186983),(905,1585386922112057376),(907,842266599142604915),(908,8264979062936450842656),(911,247607957346974727824092749850),(912,13577366650333239574576),(914,986399379404505203),(915,8276094665860160089353458796740640),(916,522480784800931865),(917,3547439),(918,1540284404378034201),(920,3800385095994014294027),(921,481918149437284378),(922,3318099),(923,8265127745504016564378),(925,12987543778957967622176),(928,3547447),(929,131957301846209),(930,3948067145969863876622),(931,981870486714064929),(932,4169401053807041175584),(934,15101239504),(935,129207382007947),(936,203424281813093),(937,1035908187906162790),(939,116010557792371),(940,37782879758955350617096239),(941,1053947873035296801),(942,1085481872358776937),(943,3547457),(944,14942313105852063088706),(945,1058472370229600461),(946,1010196855158147835432710717472),(947,1080944184179867760),(948,871556941150943524012352536608),(949,1053922586415644778),(950,15052993570294320398402),(951,34155733486843123370377230),(953,13577366650333038239821),(957,6510215200),(958,284754017687061764280986845209),(959,563003285842886688),(960,10884029392041627942946),(961,940945655644488539370343047216),(963,292766415130460189),(964,3187027),(967,15101239507),(969,1693417238075727897),(970,995409880751382726),(971,1612350795918622790),(973,3506368),(974,221199),(975,129204361674891),(976,3514715),(977,1824012830639751234),(979,114363102445713),(980,114363102011463),(981,6936818041062712983666),(982,911196413097301898448935321647),(983,8634058125577939419334),(986,4612167953620597448730),(988,14698537099),(989,4169401058205087760416),(990,1711498158918041660),(991,292766964819165209),(994,11208343687),(995,3449191),(997,1058448728514674830),(998,129208052736139),(999,96217804750987),(1001,8043645160598039691296),(1002,1035951066040360999),(1003,837705268711596087),(1004,30790016876566),(1005,517946396499173398),(1007,846820508149536170097108516886),(1008,11142315338119445266446),(1009,3449203),(1010,936862535436583047),(1011,1540294300586934342),(1013,747788327911460538984306098190),(1015,8633733831765856927850),(1016,106115355795602),(1017,4612203982416274448413),(1018,106115355771036),(1021,1080987069696835665),(1023,1396146674501730329),(1024,123159932780633),(1026,123709555286215),(1027,1035942277397692616),(1029,103916332499115),(1030,321),(1031,13892763793),(1032,869297544366366874),(1033,106115422896285),(1034,13208386732862775025702),(1035,127005338452103),(1037,1163398),(1039,8855419053355559501905),(1048,886435798775119739300476305455),(1050,72543814246066556087255072),(1052,4243233054552609906714),(1054,80273610948632),(1055,8634022080282003963960),(1068,563003285641076761),(1071,2329668603827925542803029412029136331589442111276283396130),(1072,309520375071023889232731373602),(1080,563013181849952285),(1087,37783175010446620269936672),(1088,522470889263398944),(1092,837749804301860922),(1094,113813011087535),(1096,927821796849270862),(1098,981883686357368922),(1100,68010194627865137105731722),(1104,259998541189180248672323338274),(1106,1261714),(1110,1053958323832209555),(1112,98967590600828),(1115,113647882516881595490533472),(1117,1062978718568669323),(1118,1932107468168052762),(1120,62129319903288),(1122,1058448728716075162),(1126,16175112241),(1163,1058469622188712090),(1166,8043428983966091452445),(1213,8855446057364291846193),(1214,1080969473349263407),(1218,869290946491195534),(1219,563012083009585200),(1220,12550643862),(1221,1035951067181686880),(1222,126458870415449),(1224,131956428636249),(1225,1058459725644046478),(1226,579421832554398342737652990090),(1227,3449209),(1228,3088705),(1229,12987070831177165439005),(1230,1058466322915647623),(1232,123158188392481),(1233,37783101309046414865981457),(1234,1085496168560730313),(1235,106115221545105),(1237,4280081522648351703072),(1239,13872933391926534291511),(1241,1693473319544586330),(1242,1085496717980688557),(1246,3383611),(1247,8855473062466563088465),(1248,3481959),(1249,309519165997612314212440637474),(1250,63779258556504),(1252,1026944424058880157),(1254,1540284403572727833),(1255,1035907082286850064),(1259,11142297321521979711530),(1261,1835097),(1262,8855419025868775497821),(1267,11806208971389616259089),(1268,11142315338119512449038),(1271,1013423728900579470),(1272,1396151622304153638),(1278,2629947),(1279,1026944424864342170),(1280,132502963167313),(1282,37783175050993862202327072),(1283,132506252411087),(1284,13892968602),(1287,3514721),(1288,3481935),(1290,3514703),(1292,3449143),(1293,12322934001327489499150),(1294,12885426199),(1297,3416379),(1300,80273610948732),(1301,13651153627726515494967),(1302,1008886590141939808),(1303,837755852756664378),(1304,851282596235452572),(1305,869296995013394588),(1306,103371201222221288081719318),(1307,8412728729038447321295),(1309,13892796551),(1310,911186135677808726171221499951),(1311,13577312604388730871887),(1312,3481903),(1313,1085496168560328873),(1314,1884275),(1315,1441220604597805088),(1316,123151745228855),(1317,106115288662184),(1319,12953493680),(1322,562985691509047338),(1323,508960090381549647),(1324,3383607),(1326,12013748371),(1328,132506520920271),(1329,1008911882129981473),(1330,3449175),(1332,3088727),(1333,13960339591),(1334,80273610948662),(1335,123617277192009961460531234),(1337,1085463728806281351),(1339,5756041752418271895585),(1340,68915892971990466314748043),(1341,106114617548957),(1342,15033114678),(1343,2535581007851665260734022372622370),(1344,3416445),(1345,123158187999289),(1346,113811198787734),(1347,117269494144196338226946082),(1348,13892796555),(1349,14315123807345938333762),(1350,11745312907),(1351,113811266068650),(1352,120409073827982),(1353,68725987041360),(1354,78624410157102),(1355,102814740168794),(1357,102816082477195),(1358,1080970026058891408),(1359,72544183262030423676157994),(1360,14698070163),(1361,3383631),(1363,3416411),(1364,1896072624640409638),(1366,123708951339183),(1367,132504104575133),(1369,15200986373594140049488),(1370,1035947768780996691),(1372,102265050898493),(1373,932341339932147846),(1374,1053928081825734717),(1375,1612350795918393382),(1376,842269349062525062),(1377,1026944424931295389),(1379,106114483200145),(1383,1053900591283511351),(1384,3481969),(1385,123159933321309),(1387,94905289007684416478355482),(1388,16443211961),(1389,8412584591307564245127),(1390,8892199940523017183388),(1392,1080990361922691111),(1395,70730204160225930346872970),(1397,53337808916823315892534613176368906272),(1399,8634062630277010899082),(1401,770200208474726534),(1403,37783211921949166198521888),(1404,1035947767102824487),(1405,563012083009781840),(1406,15033172025),(1408,10537320595),(1409,851282596570955932),(1410,13577312601639481630737),(1411,837768498281513018),(1412,113256207949902),(1414,113812742193233),(1416,105565598990393),(1417,102816753819802),(1418,122105197422654854925770786),(1419,120960977617083),(1420,1163287),(1421,11745280135),(1423,3416435),(1424,8633918497494601515146),(1425,8301971678660090011788),(1426,1237131),(1427,2028404386284037923462673126735878),(1429,14698127502),(1430,837748151007264784),(1431,846779544618819726),(1432,1396146123604959254),(1433,114363102060679),(1434,68727194976312),(1435,14698029195),(1437,1666400589322010674),(1438,13651153627725911515191),(1439,1711436585595797564),(1440,14161232019),(1441,10335928343),(1443,13355827335),(1444,13893189767),(1445,13208332681418425950255),(1447,13892763783),(1448,12953452601),(1450,129207784136843),(1452,12953551028),(1453,1058466322848465038),(1455,72846488503903778604712080),(1458,113254932619319),(1460,102266259734699),(1461,7084252354570109820987),(1463,1053900593430798365),(1465,103915594293390),(1466,96218677321870),(1467,990908476791406732),(1468,8633913992245169840270),(1469,11585073225236054728730),(1470,109411771653779054783848495),(1471,3416427),(1472,8634062628076712550547),(1474,11585118260682304167978),(1475,8412526042313250930856),(1476,1085497268072218825),(1477,120409074057386),(1479,1058466323049701515),(1480,8634062595088545005674),(1483,82469412519982),(1484,1058466323049865370),(1485,1085492869623087313),(1486,120410617757883),(1487,8634112112688173015079),(1489,1396207697464320022),(1490,14020088508102268911676),(1491,10335953035),(1493,13651572478436390092816),(1495,1843405),(1497,114363102478511),(1498,120410617782426),(1499,1085497268005109960),(1500,8412710712440176369806),(1503,102814740168732),(1504,68727195009084),(1506,11806479192865622130720),(1507,15101296841),(1509,53332220182560),(1510,53332488618016),(1511,28455182449),(1512,792729753094414482),(1513,12987016787981637378080),(1514,1585335794820972573),(1515,98967590600728),(1517,14161207430),(1518,119310837670022),(1519,102816485294234),(1520,4612203982416072876054),(1521,563012083009732650),(1522,1085496168627806416),(1523,1053937981860438159),(1526,4612194960923368480800),(1528,8671005645373866885254),(1529,508942495712141344),(1530,84628054184646193696653329),(1531,8892384607350803603625),(1532,508942496047685664),(1533,11806479192865420607517),(1534,120409141239986),(1535,8670992152169519997106),(1536,1085497268139204777),(1538,1053941280395296874),(1539,132505110650929),(1542,986394433816969373),(1543,981886983818403975),(1544,114363102093451),(1547,1085473624813813926),(1548,563003285641101341),(1549,864790096045736000),(1550,1657386792527913008),(1552,1585335794821406800),(1555,932341891634372743),(1556,221207),(1558,123708951314577),(1559,123708951306375),(1561,8707921672962785788108),(1562,132502896590993),(1563,103371644061172647422713878),(1564,12322888955985366736913),(1565,123709823844433),(1566,1026944424864342203),(1567,12953452605),(1570,12952510513),(1571,3514711),(1574,132505111371945),(1576,1085495067505197165),(1577,11806479192865622065184),(1579,235851150409750),(1585,1058449279075868826),(1586,99517547561103),(1587,132504104689837),(1591,120960977551547),(1592,16617195854583186365518839431452352518),(1595,1085492869623152852),(1596,11806479219254303875113),(1597,71032804604059206840533146),(1600,106114617548942),(1604,950353539753918598),(1605,132504104698001),(1606,132505111371949),(1607,2908499),(1608,12619077197076688879623),(1610,106115221594269),(1611,13097638680886774136866),(1613,13892796561),(1614,13892722715),(1615,1035924132972314758),(1618,896312544523829383),(1619,1035947225267167434),(1620,1085463728604979342),(1621,864793943195304000),(1622,1062978718636040331),(1623,123616834470152191827386402),(1624,93696068076206599713513494),(1625,12550643854),(1627,129206576603275),(1630,1085496168627699915),(1631,1080990368231456839),(1636,542281213413427157804422217866),(1637,1099006967375610034),(1639,1058466322848080019),(1640,16443449544),(1641,827016490278295039179135508494),(1642,8670987648019868237962),(1643,123709823770769),(1646,29922832695026112912244742),(1647,13355901074),(1653,12617998490),(1655,1950085030084952078),(1656,71031476294353117611524250),(1658,98416425255046),(1659,71032804635591001771557038),(1661,788210208669253766),(1662,127007553347719),(1663,72544220164525770350887084),(1665,8855274904080005603375),(1667,129204025663563),(1668,8486340029207381065789),(1669,11437499272096421175334),(1670,12987016787981905813536),(1673,96718677547955175890878481),(1674,120410684416142),(1679,842269349196808334),(1680,8633913997743332073614),(1681,1080977169931051089),(1682,119857237205085),(1683,1008891537675518010),(1684,1085495618402189489),(1686,8264979100320718872634),(1687,1035929630933377194),(1690,1035924683063902376),(1694,806229005225246854),(1695,1080993112984207494),(1699,1053968764360220726),(1700,53199082445646305766228104),(1701,247615513981987629636415406086),(1702,98416626581638),(1704,71032730812578761746538634),(1705,15100223569),(1707,1058470170803527855),(1710,128657558978707),(1711,123709689503900),(1712,869298093920968847),(1714,15101296729),(1717,1026944424327389329),(1718,96768768532615),(1720,1008923428546789520),(1721,13577312604388663500847),(1722,8633913992795529773222),(1723,1053944579802652841),(1724,106390084321065885076029457),(1728,4612212995665527406632),(1729,990912328639144093),(1730,131957033541800),(1731,206723219423348),(1732,8670983144970063831185),(1734,12482977850),(1735,80273610948697),(1736,8892366575357960495272),(1740,128657893703769),(1742,96768768655499),(1743,128104850071694),(1746,1008921775722152029),(1747,869293696008462390),(1750,8634058125027579388042),(1752,827000166606372321210824867887),(1754,1558308699096301594),(1755,579425458741466788581682282634),(1757,8670996655768945770638),(1759,927820696397815889),(1761,1693479911312261174),(1762,8892384612296458338472),(1763,13208337187767436369967),(1764,16175112368),(1765,126457662636103),(1766,131954281152569),(1767,15100256337),(1768,126452159619177),(1769,11745337483),(1770,114852565058373786857340957),(1771,8671005639326553186472),(1772,827011653689239581708784320526),(1773,11745280145),(1774,936862533691826311),(1775,6510313552),(1776,12618437690877605838903),(1778,8855283929978474725434),(1779,8412584591307564245134),(1780,1058472370161959051),(1782,93469629595694),(1784,13355924648408021327914),(1785,11806479192865622122528),(1786,1026919682631098536),(1788,103366643605651),(1791,124806650757288),(1792,981897974974750798),(1793,1026919682631073959),(1796,1693479916144566326),(1799,15033401433),(1800,7121285483450149871763),(1801,1540294300586418198),(1802,1080993118353236138),(1804,1040437628540108969),(1805,8671005662968268054728),(1808,11437499272096421175318),(1810,1035941169227751463),(1811,8265123242997524987979),(1814,1053944571010342955),(1816,1008905284121591904),(1818,85771571437601),(1819,1558308699163549722),(1820,1008911880117420065),(1822,1035926881885814886),(1823,128649974456375),(1825,1085495067438088337),(1826,108211921663782136115421257),(1830,1396148323769171987),(1831,777516413555760094553181634604),(1832,91282533492991351870316558),(1833,96722699510146236577939504),(1835,106115489980561),(1836,106115422855313),(1838,113262583201849),(1840,122408351372412926619615298),(1841,12617998493),(1843,1058470171944280203),(1844,508942495712018449),(1847,15089887043596923011106),(1848,113812004118673),(1850,11745312913),(1852,247607957310063223079140941863),(1853,1058466873409659027),(1854,10537279627),(1855,12953542813),(1856,986402130733948992),(1862,1026944424595398801),(1863,8634112174271025766570),(1865,123151812526112),(1867,1013427026764472460),(1869,132506252083345),(1870,981886983818403991),(1871,1693417239149862968),(1872,12322906976431257542670),(1873,96718677764131257345048623),(1877,1085495067438227601),(1878,911196412949700897872745807919),(1881,67133518563449852033142546417290903586),(1882,132506252443793),(1883,1085494517749522601),(1884,11585037196439035723823),(1888,981838050986737696),(1891,932341891634348167),(1893,13208332681419029930031),(1894,932341341542989959),(1895,842269349196734606),(1896,532537),(1898,508942495779250208),(1901,2312442300355490579888528234397719),(1902,2312442301262406305528384630046738),(1903,1693410641006043191),(1904,1612345298024783910),(1906,8855491110951476633678),(1909,810742502201499705),(1910,810742502202245148),(1911,1080962878159519856),(1912,13651108582384392953911),(1915,1053962166686457949),(1916,122407096840672632358789126),(1917,8043645193034236928064),(1918,1026919682966642856),(1921,8855491099955487432747),(1922,1080963428250927248),(1923,8855364976073895190575),(1924,1080969471202172961),(1927,1053944575707963435),(1928,6641602578040792817697),(1929,8322293849),(1930,102261091672122),(1931,927827291655610446),(1933,1080949679992873053),(1934,927827291655487521),(1935,869293696008462448),(1936,981863890114289697),(1937,1080949679992872993),(1941,8670987639219748421766),(1942,13892821131),(1944,8634112156672665083962),(1945,15101198536),(1946,1080987619453108368),(1950,15435874393),(1953,67706967192906584519057504),(1954,68915745429563624255717533),(1955,1228815),(1957,8486484144393913065499),(1958,123157785288762),(1959,8855473062466562695215),(1961,1414234198319259698),(1962,1008905284121591897),(1964,91277847448039477437923375),(1968,105559626555456),(1969,1932087675817869326),(1970,1080966725309087856),(1973,203417369329699),(1974,72846414743955678869184710),(1975,1085496718249025709),(1976,6862837367098044964922),(1977,1035941176878358592),(1979,8486430074260350001227),(1983,10335961222),(1986,16175112400),(1989,11437814574651831443511),(1991,15368396855),(1993,14698381499),(1999,13825155150),(2001,1080943082922844193),(2003,62871669594184056575180936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87424588170315 0xba10ec2190f96 0xd0c10e81ef058a 0x714245818a805f) (w 0x176c0ad418b8982 0x71638683c50bb2 0x87429483f513b6 0x17646948d8483df)) (q (w 0xae45fe833d078a 0x71427e84cf0b4e 0x7bc2f88a6507ea 0x9bc0cf821d0a52) (w 0x62e0c5816701ee 0x341b58cb310e5 0x65a0e2cc1b1162 0x85c0b38df90066))) (q (q (w 0x70c6cf8b750bb2 0x14a4017818b038a 0x3641328343043a 0x4cc444402f802a) (w 0xbd451940d9825e 0x2dac489418b8746 0x153c71b41c59572 0x1b3c34d865e83df)) (q (w 0x87616184b10d22 0x24a461986fb12b1 0x24e42db83bf0b66 0xb16286885084cb) (w 0xb1417ac3eb10a1 0x19ac1ccc8dd0687 0xf8e0d381a50342 0xffe4948c390029)))) (q (q (q (w 0xdac4798e6310e5 0x6840d28c1b07de 0xffa1f7c351034e 0x2984150882d08c6) (w 0x257478f8bb707ff 0xe8c1d283071182 0x69471e85b70776 0xb141f781a70342)) (q (w 0x22c41a883990d32 0x6840d2805b0a82 0x186450883e3034e 0xe54466895c8733) (w 0x16c71e8eeb1182 0xfbe0d381a1034a 0x2edc6e484a107fd 0x69471e85b70776))) (q (q (w 0x39121ffc1a70342 0x18947378a7f0f66 0x230430e89c30362 0xfbc48483ff12ba) (w 0x38f448d889b0b52 0x69c0d081a500b6 0x1f1c105875f11ba 0x161430c8a110be2)) (q (w 0x15042c7867b0cfa 0xe64162860b1502 0x69c0d081a51162 0x1ca4428439987c6) (w 0x69c335834287c7 0x217a1a1c1a50342 0x3a7c2808509061a 0x246c44d85a9138a))))) (q (q (q (q (w 0x182c54089970bba 0x1f1c0d8861915a2 0x118c55941b18be2 0xb147c788c087df) (w 0xd0c02d8e3d058b 0x23740d381a50342 0x306c18985ce8687 0x5463782a111e6)) (q (w 0x1b5c224807b07fa 0x6840d382650796 0x16d43268463034a 0x20b46e482730b6e) (w 0x2844105875f1252 0x98400a42658c32 0x1124039807b078a 0x18f41fe86130896))) (q (q (w 0xf041df85b30c7e 0x16c49484630b6e 0x9841f1893884c3 0x9944aa805b0cd6) (w 0x68445886191422 0x37241cc81a7034a 0x16d432684a1105a 0xd0c4ae8a610b6e)) (q (w 0x282400a426191ba 0x1814115878284cb 0x2a04568869b1cde 0x53c2d2876516fe) (w 0x187430586190362 0xff449c8e1b12b2 0x38f47aa88070efe 0x246c44d85a90776)))) (q (q (q (w 0x69c0d281a11162 0x3e144ae84711252 0x6c6130894708c6 0x19ac115cf5505e9) (w 0x68413081b100b6 0x6c646e81a7034a 0x251c5e5851910a1 0x21420d8c1b104c2)) (q (w 0x237217acc1b02f6 0x98402d866b0456 0x8ae0d381a50342 0x9846e482af03b9) (w 0xb1446e41dd8362 0x8ac71e81dd12ba 0xbd40d381a1034a 0x251c0d281a1034e))) (q (q (w 0x360a0d0c1b104c2 0x14143dd41a58abe 0x13d20d8c313034f 0x29a42a1405180a2) (w 0x71455c88e883bb 0x6843c78454838b 0x8ac5998bda8457 0x3dc4ed80508457)) (q (w 0x383a115c22b0956 0x9862ae85430cea 0xaac070862d1801 0x13c467742c583e6) (w 0x236217ac6790416 0xe0419180191d82 0xef4208863e8687 0xe660d083c28703)))))) (q (q (q (q (q (w 0x11521ddc1a113fd 0x6845cd43bf8342 0x3e0d0800e8783 0x31da004c1a10011) (w 0x6842b043c38342 0xffe0d08ada87c7 0x28da208c1a11ad5 0x6845c344318342)) (q (w 0x11560d08de68893 0x31ea234c1a11be9 0x68453c448b8342 0x12660d086ba892f) (w 0x2b0a260c1a10da1 0x68400644d98342 0x13c60d08e8c801b 0x2ee227dc1a11e89))) (q (q (w 0x68421a451d8342 0x155e0d08efc886b 0x380a247c1a1091d 0x68461e455f8342) (w 0x159e0d086cc8ac3 0x13da2d4c1a11b75 0x68420744f78342 0x16ce0d089c8881f)) (q (w 0x33da2dac1a10bbd 0x6841f945b78342 0xcfe0d0833e87e7 0x8a22c6c1a10b19) (w 0x68426f42298342 0x4660d0811889bf 0xf0a0d0c1a107f1 0xef61de83b709b2)))) (q (q (q (w 0x19e43ea843700b5 0x9cc15080150406 0xf0e47788d91296 0x19bc35e835b06bd) (w 0x20e416181150226 0x1f5402d81ad0366 0x23644a28919112e 0x3f45984115802a)) (q (w 0xd7e46c884d06b7 0xd441fcc1110e65 0x252c08a835e8b9b 0x38c208ac5f11432) (w 0x2abc52783a701c2 0x112208ac11510de 0xd7e52783a71aee 0x29243ff45df955e))) (q (q (w 0x9ac0d585f11432 0xf0c08a884d11b2 0x29243ec45e591de 0x367402c8b430356) (w 0x23642f282250dd6 0x1841e188ef022a 0x1866ae8e2680b3 0x26c0478dd9145a)) (q (w 0x114450a8073012a 0x89208ac9251296 0xc0a112c26d1902 0x28645bc81ab1632) (w 0x36b2136c8d90be2 0x2b4c2988b4f0066 0x4c409a8d27126a 0xf0e088832b0246))))) (q (q (q (q (w 0x9b44a680a10229 0x2532136c3c300b2 0x9b45048059022a 0x28540308dd8822b) (w 0x45405a8451129a 0x25404d808f145a 0x2824492894b00e6 0x186136816504da)) (q (w 0xe8c13983510f05 0x18204ac307074e 0xa647a1406195fa 0x45653d83a70746) (w 0x1132136c0e11b89 0x3f442343c389ae 0x2f140ec8c5289af 0xeac1e941d986b2))) (q (q (w 0x16da1d5c4d7075e 0xa7413743af8a26 0xeae1d588d2853b 0xa72165c3790595) (w 0x19dc0ed41c38386 0x5a214ec5430a6e 0x2a8c0a343798112 0x2f7c00641478896)) (q (w 0x9a610c82691a3e 0x375a1e9c23f08d1 0x11f447144d7833a 0x37cc47c447d9daa) (w 0x144e4bb890f11c6 0x14c61d887550d71 0x17964978e5d1da9 0x1af22f6c38b0421)))) (q (q (q (w 0x1f61d5807f00fa 0x97c0fb832d1bc9 0x33c16d8a8700fa 0xc0c17f86010572) (w 0x229c4718ae11b9a 0x28642f285ed12b6 0xd4430c8a410be2 0x1fd2067c38b0a62)) (q (w 0x150a16dc2a10232 0x3b8444f438b8bba 0xc922a1c1830312 0x141c19245f58a0a) (w 0x243c32b87008c27 0x1b8c02d89688c4b 0x2e6441f4627925e 0x143425f812f0c4e))) (q (q (w 0x37442b831710ae 0x189e097816301ee 0x18be43c816d10ad 0x17a2313c62711c5) (w 0x373434a45e98f86 0x18fe0978a5c8c7b 0x37c55046479642 0x2954184890e8c97)) (q (w 0xd4430c8a4112ee 0x192c5cc896f0cde 0x238c1618015025e 0x2e6431380151e06) (w 0xc2647c812f0c96 0x3dc29a81ab04ed 0x2e640058a850142 0xb0c184812f0c96))))))) (q (q (q (q (q (q (w 0x9de471862711f2 0x105413b800b0c8d 0x9de097864b1732 0xc26097863f0691) (w 0x96c2318273018d 0xfc0b280730896 0x7dc128892f0842 0x264442c403f9716)) (q (w 0x215c2ad8977129a 0x29042288a15007e 0x3bbc03888790c32 0x1efc487837306ee) (w 0xff411f88e310ae 0x2e7458b8b8b176a 0x9dc18483510016 0x2ed426f403f825e))) (q (q (w 0x5ac58b894d1066 0xddc77788791e46 0x112e42b837306ea 0x5b44a681a510f1) (w 0x215c225890f1e12 0xfe184812f007e 0x2c01f8cc90029 0x4bc5a0812f04ee)) (q (w 0x12ec1cc403f8c7e 0x9de1f1853b0702 0x215a123c391048d 0x23e447182c30b92) (w 0xf2201fc627007e 0x20cc0b5803f1322 0x1642184c87910ae 0x1cfc2a08c4707ce)))) (q (q (q (w 0xc5c2588e210efa 0xd6a1c0c8e3022e 0x105400a43c995c2 0x1d0442b83c907c7) (w 0xc221e4c8e30416 0xf24407805b0702 0xfc49f8879047a 0x2b82184cb0110ae)) (q (w 0x3884181838180b6 0xc5c105874111c6 0x238c42b8415002a 0x32fa184c30901ee) (w 0x311c21384f900b6 0x8f4286893f08a2 0xc26184803f10ae 0x20444bb8f090efd))) (q (q (w 0x277479185a48793 0x8f405c851f0792 0x2c003894d1322 0x23e4096803f127e) (w 0x6d41ad43c98612 0xd443df88e287cf 0x23e409688570692 0x1acc00a444b8612)) (q (w 0x16c66586b712d2 0xd442c786730a16 0x1c169865b03ee 0x37c0b2807311c6) (w 0x23e4096897702c6 0x311c70984bb8612 0x153c1d884510ffa 0x243c0b180f712ee))))) (q (q (q (q (w 0x215c01f893f0896 0x21e418488f9025a 0x4b400580071a9a 0x12ea225c30911f2) (w 0x1fb43fe830709aa 0x3b42a783b1074e 0x20cc06e809112ee 0x5ac0b28163121e)) (q (w 0xfc49f844b02da 0xc2447c812d10ae 0x24fa076c8790792 0x262407b88571c26) (w 0x23e40768451188e 0x521e4c03f0612 0xc0c7d18e750702 0xd4448783110f7e))) (q (q (w 0x1d041e4865b1022 0x3dc06e88e30416 0x23e409680ed1312 0x142a076c8570612) (w 0xe061d1830995b2 0x16542c88565077d 0x112e1ac89768793 0x1b1a25dc3ab0f45)) (q (w 0xeac36444d58756 0x8de1d5823689bf 0x1d821dac3ab0769 0xeac54545658756) (w 0x189e1d5876c8b1f 0x1b0231fc3ab0d79 0xeac03c46478756 0x192e1d58a7e80f3)))) (q (q (q (w 0x218232bc3ab1385 0xeac450465b8756 0x3a61d580e88cbf 0x2c9a335c3ab1cc1) (w 0xeac73c46778756 0x10b61d5842c8d2b 0x6e235bc3ab1df1 0xeac34441b98756)) (q (w 0x14461d585108d13 0x74a242c3ab0909 0xeac39341d38756 0x1aee1d5871e8d73) (w 0x32a16ec3ab05b9 0xeac1c140cb8756 0xc7e1d5831e8707 0x1f62010c3ab0041))) (q (q (w 0xeae471801515c2 0x2bda0aec1a302b9 0x37cc47b46bd8aaa 0x1b064b988e1121a) (w 0x2b72363c4631799 0x39ec79546c981c2 0x38c3dc81910f72 0x1b36357897681c7)) (q (w 0x520a3c07b028d 0x32b410f45358a6a 0x1c0210fc4870c5a 0x3c4c5e5448786a2) (w 0x10c42ca462d88e6 0x196462b44318b22 0x3f41f585a708a2 0x32c429b4659862e)))))) (q (q (q (q (q (w 0x12c19b46d18626 0x5e442946d3866a 0x29ac0cd46eb905e 0x42254c5690952) (w 0x293c22440118742 0x194c0f983268743 0x3142224c3a7149e 0xd44193858503e6)) (q (w 0xabc1d383a5149e 0x160c23184731032 0x11441d88a0f0ffa 0x15ec1c28a5710ae) (w 0x194e42d884b0a8e 0x1bb64ce841301c5 0x2aea224c2a10891 0xc469f46ef8f8a))) (q (q (w 0x54620a81508de3 0x1b54710838d0669 0xb0c2f8820b1432 0xdac06586708e0b) (w 0xf2c7b184508197 0x152608085488e13 0xcd40b283511ac1 0x7dc09582c30222)) (q (w 0x215c65f814a8e1b 0x16f62de865c8e3b 0x1c7e5bd89fd095d 0x1692391c1db0ab9) (w 0xabc3fa47278a1e 0x1d2e4d380148e5f 0xb0c34881fb0b4d 0x1644d1894c83f7)))) (q (q (q (w 0xb723b0c8ef1296 0x3c14518476580f6 0x19da3b6ca9d0fea 0xcdc34381f90402) (w 0x388219bc20b0daa 0xa7c3fa468781ee 0x1dde3ea83028ee3 0xb7e43e82df10f1)) (q (w 0x10d2125c3b10495 0x5ac43347799016 0x155a0b5c1c7104a 0x7ae137827103d6) (w 0x6640cb816d17ad 0x71434842718336 0x208c0bb88e88aaf 0x1e0e61a80148efb))) (q (q (w 0x1f6a3c2c0ed0ecd 0x24123c5c691071a 0x1e3e2ee8a3d1ae6 0x1e8e03986850029) (w 0x1572151c2a30029 0x2aa42f846398c72 0x8cc2c2446f88de 0x16042c481950afe)) (q (w 0x19ec214865b0aca 0x377c34b85808aff 0xc342a2857f08f6 0x2a043e887ed062a) (w 0x141430583b102b6 0x16065b788768aff 0x26522c4c1591721 0x236002808d07ae))))) (q (q (q (q (w 0x58a1ebc02b0fdd 0x295c2a0815501ae 0x15ec6cc840512de 0x1d6c08f8c9b125a) (w 0x290c52b896e8d2f 0x554207839d0a82 0x1a5c0b180d702a6 0x326c49686e312ce)) (q (w 0x3f42bd8d99023e 0x35e42a875b11c2 0x54e0b183d702c9 0x3042318ef70b05) (w 0x30401381668183 0x54c090876b0112 0x35c2c48451141e 0x24b2060c57b1b32))) (q (q (w 0x160c52b846308b6 0x36642028ef712de 0x27341e28a0f0af6 0x107c4708451188e) (w 0x224036875b0b12 0x2154060806b0ed6 0x16fc52b802081af 0x25bc4b98ef70576)) (q (w 0x48c64588f702b6 0x54c2d38303029a 0x24f425680d7060e 0x36644ab88a30b12) (w 0x182c54080fd0af6 0x1cb44e6820b0e82 0x1d6c4708451188e 0x20fa010c0c110aa)))) (q (q (q (w 0xc1c2d382b90cb2 0x3bda06bc8e101fa 0x25bc52b85410a72 0x24b420e80d7080a) (w 0x1b4010811f1936 0x1cb425580c100d6 0x21546cc8451188e 0x15e43ad88e10af6)) (q (w 0x8ac0b340218b02 0x56a036c0a100d7 0x25ca060cbcb1402 0x215428c80210efe) (w 0x19d4094810281af 0x1fb429987930a82 0x58c4b983b10f4a 0x35c49e812502b2))) (q (q (w 0x215428c88e10042 0x30644b940d790ee 0x215406b85190042 0x12c02686e481af) (w 0x48610680148097 0x237a0a9cd1f0029 0x55646a88d70c8a 0x6fa106c35910fd)) (q (w 0x9a400a41bf86aa 0xe762df894884d3 0x216a1ebc4490029 0x1b4427a440f8efe) (w 0x10764cb8a1914ca 0x169a22dc3b10f49 0x1bd400a451987ea 0xba438583828a73)))))))) (q (q (q (q (q (q (q (w 0x2f2c62387e707be 0x163a174c4510b4a 0x154423581bb0f12 0x2f2c5328a1103aa) (w 0x7562f886190b4a 0x16921efc0fd0dc5 0x2e43ef446b95a6 0x5542f880fd14ca)) (q (w 0x135e14984d682ab 0x2f2a2a8c6e310e9 0x355c00a457988c6 0x16060ea885a8af7) (w 0x28d205bc351016d 0xb2a20eca65083a 0x1dfc47e4127824e 0x1dfa165c8ed1e9a))) (q (q (w 0xa5c08245898a0a 0xa5e23d8bca820b 0x288c1d8875503b1 0x97a0eccbed0c16) (w 0x15fa12fc1850306 0x236c0ea447b8bba 0x1e040a4464591aa 0x167426f87b28d2f)) (q (w 0x1b461b4872289bf 0x24ca37ac3590e3d 0x240447588d51be6 0x2c4459a88fc8e17) (w 0x1d6e39488428e47 0x83a3c0c7950f5d 0x15123c4c8ef1e9a 0x9cc2ed8c531332)))) (q (q (q (w 0x1e4e33a86510c9a 0x265c6298c070a89 0x162c40488030ebe 0x19d41ac87930c36) (w 0x1e4e1f2829c8c37 0x218a3cac3590e01 0x21123c3c0370f0e 0x154c2c347af8296)) (q (w 0x144435c446588ca 0x119418c86cb0a23 0x18ac30088e68633 0x14541b286d08b0f) (w 0xec439187010fda 0x23f433a8b11110e 0xb8633582e08da3 0x1c023dbcf610d5d))) (q (q (w 0xdc43183571da2 0x1f0637e88ee8f77 0x23bc46786d10c01 0x16b42d78a3e8da3) (w 0x189c28786b88f87 0x1cca313c4650ae6 0x11140de46b986a2 0x1b0c3c8870f0002)) (q (w 0x10bc143828b195e 0x114462383b10eaa 0x60c11388a68003 0x1f262318b328f23) (w 0x9fa3e5c3330609 0x21447e47dd86c2 0x8da3efc8f711f2 0x1abc68685730a1e))))) (q (q (q (q (w 0x10b23e1c7c308e2 0x1ab43bf85730a1e 0x23b447586750a8e 0x1ff43d288f111fa) (w 0x145421647ef8762 0x151c356877f0a1e 0x180a216c3b10ffa 0x13c20ffc1ff0c42)) (q (w 0xa240ad883709fa 0x1fa426642898bc6 0xfd43c344f18d96 0x5c5e989688c07) (w 0x118c37647878a0a 0x1bf42fa85410ff3 0x16c42d7858a8fff 0x14b468385848b17))) (q (q (w 0xecc21582368a5b 0xdbe284836e846f 0xc6e18d867d0c71 0x23f21d9c28b0735) (w 0xeca284c8ed0d5a 0x2f8c457430f861e 0xece0c281891146 0x10fe2c8843f0981)) (q (w 0xc96192820f103d 0x210a2d7c0610029 0xd9c32e463986b6 0x23b47a680b886cf) (w 0x201e32c88429007 0x129e2c98bc7094d 0x23f2010c0211295 0x35c4a54809974a)))) (q (q (q (w 0x3d640da82a681af 0x11846528c9e854f 0x11dc11b8bcc9017 0x6260c484de846f) (w 0x1aca14bc515052d 0x19ba23bc1b50f96 0x83a15fc2bf06ba 0x11ec47e420f931a)) (q (w 0xec43e8823686bb 0x137e304850a846f 0x24ac5b28f9f0715 0x1e8c27b438b925e) (w 0x1dc2c9844904e6 0x10341f944498922 0x6d431c45158862 0x3ccc1fb8be48c13))) (q (q (w 0x18e624884310b26 0x23d447c80451085 0x1e8e1768326808b 0x3ad41d383a517ee) (w 0x329a3e5c4a1055e 0x164c3c084f708ae 0x1b8222bc491140e 0x3bc2040c0810c8e)) (q (w 0x8920a2c101028a 0x2d6a112c093053e 0xcc69f46478122 0x333c01d8b5b092a) (w 0x1b863dc880f0122 0x1d2c52781e50019 0x24c14f826f0812 0x804095440984a2)))))) (q (q (q (q (q (w 0x3254043813a8f03 0xe9c15482a5160e 0x23d40da8303060e 0x326c40780db01ee) (w 0x16a408c409002a 0x82c3a088111006 0x204640780f70dc2 0x207657c835b1095)) (q (w 0x1cee39d87c90ea5 0x10141548dff06e1 0xc1c1d383a3192a 0x1cec0da83030f93) (w 0x21c09d8ac716d2 0x5440881fb00b6 0x1d042288a0f0812 0x3dc3708c9d0416))) (q (q (w 0x1b8664d880f01b6 0x1e9a165c2cb11dd 0xcc78a871908c6 0xe0238cc8ef01b2) (w 0x1c6441c873306a2 0x89400a80d70b46 0x1fc4407822b0f72 0x15e21c0cc9b025e)) (q (w 0x36467e85799e2a 0xe0402d883911de 0x1ee411280151936 0xe0637080d7193a) (w 0x395c6bb82ed092d 0x543a58093044a 0x325469688088127 0xa941a888f9160e)))) (q (q (q (w 0xe9c1d182af0552 0x304469686c6844b 0x23d40468889145e 0x8941838303036a) (w 0x82c3a088ef11da 0x24c06b83b10ffa 0x326c06d80f70122 0x8e464b408d901e)) (q (w 0x1b9430285ab0352 0x6c04081ad0092 0xa9c13989e90cf2 0xaec1608351074a) (w 0x80c28b8733030e 0x203c07b808d1072 0x1cac22183810126 0x2dfc10586d50e82))) (q (q (w 0x35c64e80a50c16 0x337c446408d8dc2 0x110c00a8b97082a 0x27466f8b5a8127) (w 0x16dc0c08191169e 0x148c209809304a2 0x1bbc5bc40938f72 0x89650480a1082a)) (q (w 0xcc4218b0d0c25 0x36606c8b4f013a 0x1cc0358505107d 0xe8c139830713d2) (w 0x3643998351074a 0x82c3958451141e 0x1ee40498225002a 0x1ae09787f10222))))) (q (q (q (q (w 0x23bc02c897b01e9 0x3dc78a844081eb 0x114450780d902c6 0x58c7c583a28473) (w 0x20e475c811106a2 0x8e447742a58586 0x82c36a8741054a 0x24c112801501ae)) (q (w 0x3d3422042398f72 0x283c06c816301ee 0x1acc4c640d988a2 0x3dc0398441054f) (w 0x80c035816302ca 0x89400a80d701b2 0x8e4049805b0f72 0x5411c805b01ea))) (q (q (w 0x1ee404980d7044a 0x1ae046820b0e56 0x3dc0fd80f71005 0x2824050811102ce) (w 0x8e633a842c81b3 0x208c28488fd08fe 0xe062fb88f111da 0x10b64a18675135d)) (q (w 0x273c5708d7912d9 0x2dc0b1447f836a 0xc1418380f70746 0x8e205bc2c31a16) (w 0x283c216847f0c6a 0x25b41d887ed08a2 0x1d0405b81b512a6 0x17dc00a83810416)))) (q (q (q (w 0xec43f6842c8703 0x258c70782e8885b 0x14c2dd84430a8e 0x1ac06c8381085a) (w 0x1adc1034381811a 0x6d40d9821d1de2 0x225c49a8951016e 0x1d042fb838111de)) (q (w 0x542f887e30416 0x3db2103c06b01b2 0x23d440a88f90af2 0x23d45a585bf078a) (w 0x17c43e38f311062 0x1d0436a8015054a 0x110c174421d8416 0x16ec47688ef11e2))) (q (q (w 0xa94477821d1e2a 0x1b5406c801501ae 0x116206cc20b0e82 0x2d2c2ed83c5197a) (w 0x876798883111ea 0x366035820701b1 0x30744eb823108dd 0x8c61f3884c840f)) (q (w 0x59c67d83d11bb9 0xba605084150f9a 0xe06476878911f9 0x1d0428283e7081d) (w 0x1dfc4b6440f8416 0x5440e8505081e 0x1d042288a0f05d2 0x10cc25442e98416))))))) (q (q (q (q (q (q (w 0xcc08a82a102ba 0x4ec6ee8d6d07fe 0x10543e6816719f6 0x5208aca090142) (w 0xba44a481150462 0x234105874100b6 0x89208ac0d900d6 0x8920aeca090d7e)) (q (w 0x1765048e8f00ba 0xb2c08886b91539 0x11fc3f5807302ca 0x1cac2288a0f1d5a) (w 0x35c1d887d10416 0xca413642e9802a 0xca67ac8273074e 0xca44b6820f1275))) (q (q (w 0x114450782e90596 0x5406b820b0e56 0x3d406b420f80ba 0x17410780f5802a) (w 0xe92107c20b0e56 0x1cc13981650b9a 0x82c39587e10cf2 0x16c10742cb8406)) (q (w 0x23403580d9022a 0x236053823a80d7 0x29e20a87cd1575 0x2aec65b87431175) (w 0x59a06cc41503c6 0x28405382a11ada 0xce40fb852c822b 0x24ec47a8d091e96)))) (q (q (q (w 0x32040e183a083c7 0x39420e1c0a10542 0x1340248733188a 0x1c0c30f8775080e) (w 0xafc2cc81ff0c0e 0x1cac44188db1a8e 0x237c3058b7f0416 0x5640948a6c809b)) (q (w 0x1bf45ea854110c6 0x237c0d788e7009a 0xb2c71685230886 0x233c3dc8225002a) (w 0x1360498451141e 0x6be0b180f70881 0x33f453681ff825e 0x13453e85f508c6))) (q (q (w 0x24c06b8451141e 0x13603588d90f72 0x236453e877f11cd 0x136035804d11ae) (w 0x1aba035c1b5016d 0x1fb401f838b13b6 0x68c5b4403f8762 0x3c5441a420f8ef2)) (q (w 0xafe04789848477 0x3a4a174c20f19a9 0x3c5a194c2bf0ff6 0x1cc0fd8f1b08ba) (w 0x58c0b38111024a 0x26421d0c451142a 0x1cc1fe8b091436 0x4440b2853d0882))))) (q (q (q (q (w 0x28541d080f703f6 0x114450786fd0a82 0x34fc04483e88743 0x58c0b3812f024a) (w 0x1341d0823a880f 0x19d417043a18c62 0x23f43e08f4d0ae6 0x114450788f111d6)) (q (w 0xe92170c3b10fda 0x103e1508c171ea6 0x28a43b485e11675 0x276c2d2854103fe) (w 0x17c43f18451141e 0x56439783e883ff 0x4cc20c8724882b 0x10540ff41338016))) (q (q (w 0x11441708a0f0586 0x103c00a41ff8c6a 0x13409981fe85c3 0x18c452283a10b76) (w 0xba60fa82e883ff 0x380428283250d99 0xe8622d83258dfa 0x3e220cc04d03fe)) (q (w 0x2544216c2c30cea 0x1064219c8ef126a 0x3bc41b3441983fe 0x7d466a43678586) (w 0x165c20782e888b3 0xb0c05b81ab06ce 0x1d0436a87e305d3 0x17dc10585f10fde)))) (q (q (q (w 0x10640ff804d0c6a 0x520ffc1ff0866 0x6ac194440f854a 0x1d0415280b7002a) (w 0x35c11d820b0daa 0x103a11dc1ff009a 0x1b5411d88ef00c2 0x7fc06b820b0e82)) (q (w 0xd7e150835e8477 0x103e1508d2f074d 0x103c52783d30749 0x3d3440343d38542) (w 0xe9411f826a8833 0x540d582a106be 0x1b5420c82a5016e 0x7fc06b820b0e82))) (q (q (w 0x1bc420341ff8476 0x283c026803f0652 0x283c19287cd08a2 0x163a01fc04d08a2) (w 0xa5c0dc850f046e 0x19ac39385648373 0x1ec438381b90852 0x540da85c30b3a)) (q (w 0x24bc14b85dd007e 0x7fc026892b124e 0x1f1c1d887d10bee 0x1abc11e403f8be2) (w 0x283c62385050f0e 0xfe01f81b988a2 0xf2c11bc14b1099 0xfc11dc949124a)))))) (q (q (q (q (q (w 0xfe0268451188e 0xa5e3cc874107cd 0xfe0ff805b007d 0x3c5c3a781291121) (w 0x1602194c6fd0a82 0x1fb429189db0d02 0x311c1e589cd0762 0x4a43a9440788a2)) (q (w 0x2f542a088750e9e 0xca4203896d0dfa 0x16c2288a0f082a 0x4a602681ff007e) (w 0x11441e58c47046d 0x4a44a48329924a 0x4a602681ff00b6 0x1162203ce010df9))) (q (q (w 0x541078ecb0b2e 0xf461e88c4c8833 0x10644b685891275 0x283c20383d107a6) (w 0x8ec2f887c708a2 0x16c0948451188e 0xfe0ff804d007e 0x24cc78b86a510d5)) (q (w 0x1dec59b87fa8253 0x3b9409481591122 0x1346ae88eb1266 0x3c6c0ac876683ff) (w 0x1dec3fd8471166e 0x1ff46ae81ff0dfa 0x13422883b1141e 0x3c1c4f441ff807e)))) (q (q (q (w 0x1cc4488b37152a 0x3b940948b2b02b2 0x82c39588eb1266 0x3dfa094c3b10ffa) (w 0x7fc1d0423b824a 0x44456b41ff809a 0x82c43781650daa 0x2cdc51681590112)) (q (w 0x20ac54f88ef1aba 0x254400a87610406 0x7fc4778061124a 0x18601f80d7009a) (w 0x540ffc1b50595 0x23ac71282ca8743 0xbb40cc838687a3 0x322c1578b37074e))) (q (q (w 0x13420a823b07d2 0x1646ae8451141e 0x8ee026803f00c2 0x1ccc2ea852715f1) (w 0xc9c00a8eb70596 0x16941a882ed0bbe 0x322c157840508c6 0x101c351871313b6)) (q (w 0x11446238a0f0702 0x14a176c05901ae 0xbb602c82ed1a4a 0xfa61c38c8b0c51) (w 0xfc030823b05d9 0x29f418e403f809a 0x752030c03f009a 0x101441041d58efe))))) (q (q (q (q (w 0x2cd45e5830708e6 0x236447380610a0a 0x186026803f11aa 0xf2c0eac50503a9) (w 0x236446d805b11be 0xfc03088e711aa 0xc5c1c9403f809a 0x276c59a404d9096)) (q (w 0x8ee5d9801480c3 0x2f2c2a087f915a5 0xbb62288a0f0a66 0xc7639685d51091) (w 0x5415086c91a69 0x56a1c9c1f70406 0x52c1ad84058b7e 0x342c2de855c882b))) (q (q (w 0x1962214c2c30cea 0x303c50444338a1a 0x15243714459814e 0xf742ca84fd0d02) (w 0x3cd423184250806 0x23c36b8cd30e12 0xf2c3e682d100e6 0x2afc38e42d18716)) (q (w 0xf2c1688015036a 0x1fb43e3838b0a86 0xec42f88a15188e 0x2e7c05b42d188a2) (w 0x82c36a8741054a 0x23d42ee88308807 0x17c43e3840311f2 0x1166c680448807)))) (q (q (q (w 0x371a212c14b10a9 0x23e447a88eb0bba 0x19940a5881888b7 0x11761e5871d0bba) (w 0x1dc43fa838b04e6 0x1f442288c470232 0x11fe04983b10fda 0x3c1c0c4820105e9)) (q (w 0x2afc6e380fb079e 0x39342f887c70bba 0x3ee1058741036a 0x62405881010045) (w 0x1cc476586d70d0a 0x24bc65f84ff1066 0x3ec3a081b51c9a 0x1f1c2288a150416))) (q (q (w 0x4040c440238be2 0x2c63988ecb0dc6 0x8c21f838b09fa 0x11fc00a81b51c9a) (w 0x1fb410587410bee 0x1142f887c70762 0x196a07dc093148a 0x3f41f5857d17ea)) (q (w 0x3cf423a83dd04e6 0x20bc79a87f510a6 0x114437981190ee2 0x227c4b483b10fa2) (w 0x3ec4b680931256 0x111c344447f807e 0xaec34a867b04b6 0x17240a5835b07d6))))))))) (q (q (q (q (q (q (q (q (w 0x1fd44298f3d04e6 0x24ac4b6847f002a 0x3ec4b4889f12a6 0x1cac3a087d1008a) (w 0x114410583b1188e 0x111e01f80930232 0x1bc1cc837d1d2d 0x30bc5a78d6d07fe)) (q (w 0x135c3e68aad08b2 0x13da204c409014e 0x11fe2498cd70122 0x23e468185dd040d) (w 0x82c39588f1110e 0x81e0da83b10fa2 0x170c1f385dd10ad 0x1f1c1058741036a))) (q (q (w 0x2ac12d44938be2 0xaec34a867b0d12 0x14341ad85d7021e 0x25b418b85c901fa) (w 0x214c4b4889f12a6 0x124c4178f4f008a 0x11fc54e83710b2e 0x1bcc39587410fa2)) (q (w 0x83c228820b0762 0x111c01f8409002a 0x167c6a9815a8157 0xec43e885dd062e) (w 0x2ad459e896c892f 0x106c30a44a991ea 0x2ebc38684ff8c66 0x1b5426b87cd008a)))) (q (q (q (w 0x1ac22d45098416 0x1d042548509002a 0x17c43f187c70416 0x14262ee871c80d7) (w 0x1c42287c3cb0b82 0x198c0de80ef0dd2 0xf342568d4b03be 0x43c085815b078e)) (q (w 0x52c5c285d50582 0x3f42e4831706b6 0x254c49d896d1e7a 0x18540fb850f10a6) (w 0x18cc20d85430b2e 0x1145d7838b19fe 0x1bcc12884d70f9a 0x1b543a08451188e))) (q (q (w 0x1f1c1d887ed0416 0xfc22380ab0be2 0x165c3198616821f 0xb447658ac71cfa) (w 0x1f1c22d85f70046 0x1fb41c58baf0be2 0x46c16e40238762 0x3bc373863f00fa)) (q (w 0x6cc1e384db0cc6 0x12b433e86950216 0xc5c1ad814b0966 0x17541f580fd0b92) (w 0x24ec4b68f3d10a6 0xe2c2a1802312a6 0x43c00a820f08b6 0x1d043f687c700d6))))) (q (q (q (q (w 0xec42f886f3188e 0xfc05584510416 0x125c42a4023888e 0x1ae0da82cb12de) (w 0x25b468483f902c9 0x1b74035807312ce 0x5402287f504e6 0x82c395815d0232)) (q (w 0x3be079876c8157 0x25bc236827908dd 0x6d4165806b1146 0x261c04689e88217) (w 0xd4430e820304fe 0x259c4b68f4f105e 0x42c54e8969113e 0x2ebc340841f185a))) (q (q (w 0xf2479684fd008a 0x17400a840301de 0x82c39586190156 0xec43fe87ed0fa2) (w 0x52046c60b16fe 0x117403580ab853e 0xe2c08c87f504e6 0x1f442288c47008a)) (q (w 0x1ae04683b10fda 0x42e04281191a11 0x1fc441f84ab0ba9 0xc5c0858d5d1e7a) (w 0x24ac4b3896d10a6 0x1144623806b12d2 0x28ac49e406b811a 0x432085c8f712e6)))) (q (q (q (w 0x24cc6e5894308ea 0x374c43c410d906e 0x24fc4bb87670bfa 0x1e8a087c0ed11f2) (w 0x269c72b808f1a42 0x29ec6e98db68237 0x3cd422e8d5f04e6 0xe2c03587d10236)) (q (w 0x311c1d887ed011a 0xf2c21283a108a2 0xe2c0228451188e 0x46e1d887ed011a) (w 0x181464883c70409 0x18740a585d50a9a 0x214c79e83310802 0x254c49d896712da))) (q (q (w 0xe2c2a1811b12d2 0x2854046806b008a 0xec43f68451188e 0x182c5bf85f10f8e) (w 0x8e01f802300d7 0x5407e81110ec9 0x2d44710408d8842 0x43608689768237)) (q (w 0x21520aec0fd1085 0x3c43a941bd87ce 0x11242b5809d1c7a 0x164c3b1851d0556) (w 0x1d46468cb70e9a 0xbdc0498491140e 0xf9c032884883bf 0x9cc342820b0e82)))))) (q (q (q (q (q (w 0x46416d87f5002a 0x137444c406585ee 0x136404d859105f2 0xf040f28b0304de) (w 0x1dc1d383a50936 0x103c1e984d70f9a 0x2122102c2f70542 0xa7e00a841907ce)) (q (w 0x82c2f887410f8e 0x19610281df00ca 0xb4607e811105b9 0x20bc03d88530842) (w 0x19447a89531256 0xbdc0ef8205002a 0x115a198c023007e 0xe4c42143a18c72))) (q (q (w 0x3dc1818e3f062e 0x1b74039825702ce 0x1fd4397827305ea 0x1cac16d8119002a) (w 0xe4e1d0820b0e82 0x23dc2bb879d0e89 0xb2c0de43f991da 0x82c3a081b50c12)) (q (w 0xf4c20b80e6837b 0x10060de80e7802a 0x2abc417835f0119 0x17f442988750f96) (w 0x24ac4b3896d1276 0xe4c20088f512a6 0xec43d086d50ffa 0xcc41d084510416)))) (q (q (q (w 0x1d6a011c023007e 0x23647e88ed0cea 0x1341a886b70d21 0x6cc2cd87b1153a) (w 0x23405b83670306 0x82c2f887410fc6 0x24c23f80d9002a 0x23602d85f70b76)) (q (w 0xeea06ccd8d100d 0x1a412185410222 0xb0c2e4885710b6 0x16c08c82df01b2) (w 0x2cd417d84268487 0x3e42cd87b10976 0x23b433a8489098e 0x114462388f911fa))) (q (q (w 0xd7e386820e8663 0xd9c2cb81f519aa 0x1b543f187510662 0x17dc2dd820b0be2) (w 0x90e02d8243011a 0x5210dc21b0029 0x27c00a42198432 0x7060e08014813f)) (q (w 0x28a04dc09b0029 0x9ac00a40a384a2 0x9be137801484d7 0x88a150c2a10029) (w 0x85c00a422384a2 0xa6614c8014842f 0x52047c08f0029 0x98c00a40a18142))))) (q (q (q (q (w 0xa4e149801484c7 0x5215ac2510569 0x223400a433196f2 0x105e5b980148777) (w 0x5220cc79f0029 0x944456444796ea 0x115e64f80148893 0x5222ecdad0029)) (q (w 0xffc00a446d8c92 0x1226690801487ff 0x5225dcbd10029 0x367400a44c79aa2) (w 0x115622a801489b3 0x5226dca850029 0x319400a44dd9ada 0x14f66ed80148a2f))) (q (q (w 0x522a4cd890029 0x3b3c00a45779d9a 0x160653d80148af3 0x16da2c7c25117cd) (w 0x2a3400a459584a2 0x16de12886b08b33 0x522dece670029 0x2a6c00a45bf9ede)) (q (w 0x126624c80148b83 0x2c822e1ce570029 0x94436245cd84a2 0x22e04580148bb7) (w 0x522efc67f0029 0x94411045e19cea 0x3600680148443 0x52303cc630029)))) (q (q (q (w 0x2b9c00a4613918a 0x4fe09f80148c2f 0x5230fca8f0029 0x9442e344fb89f6) (w 0xace12882b28b8f 0x52314ca730029 0x309c00a46319902 0x192674080148c73)) (q (w 0x5219dc33b0029 0x78400a45678ace 0x72e0e5801483c3 0x5232ccca90029) (w 0x26400a40038006 0x196e6e980148133 0x5228dc51b0029 0x33c400a45b58b6a))) (q (q (w 0x19fe76380148ccb 0x2a7213ec27d0029 0x119c00a46a384a2 0xb26164801488cf) (w 0x52210c2510841 0x41c00a46af9582 0x4160828014820f 0x52358c7ab0029)) (q (w 0x68400a46b98f9a 0x1afe40b80148343 0x52362cabb0029 0xbbc00a46c78f9e) (w 0x2d605a801485df 0x52364cd750029 0xb6c00a46cd97e2 0xeae12883aa85b7))))))) (q (q (q (q (q (q (w 0x520f5c1eb0029 0x2c6c00a46dd9c32 0x5460a880148dc3 0x5226bc4d70029) (w 0x9441d7406d80da 0x70e0e18014875f 0x3d2107c251041d 0x103c00a40f584a2)) (q (w 0xafe15f8014881f 0x52112c2250029 0x202c00a40a7814e 0x17602e80148dcf) (w 0x5208ac1150029 0x19c00a43d387a6 0x116622c801480cf 0x3ba204c4090029))) (q (q (w 0x43c00a40ef84a2 0x561028014821f 0x972102c251053d 0xaf2128c0b3015e) (w 0xc22014c0c50052 0xdf43f88c95148a 0x2d6c23084590c1e 0x13740198ded08aa)) (q (w 0x1b405381670062 0x22036c0a107c6 0xe7c1d38c950552 0xc0c69f813b060e) (w 0x203c04380f701b6 0x37a2043c0931936 0x6d42544097812e 0x165c24940c5816e)))) (q (q (q (w 0x6d404386a306e2 0x1b41058741041e 0xcc08f86a080db 0x1e9c64d880f012a) (w 0x118c4df863703c6 0x1414549857f0a8e 0x25244b4893b12da 0x2a9c036889f12a6)) (q (w 0x182c3e887fd0daa 0x24c04b83b10416 0xd7447c406d807e 0x21e478888711de) (w 0x59c07b89db0dc5 0x1fec04bc6d700e6 0x78e375894881b7 0x39344ed80b10715))) (q (q (w 0x1d043e3845b016e 0xec410585f10fda 0x1f1469f40b1836a 0x2c40e582bf011e) (w 0x2c603685f7166e 0x1fb450a80970715 0x2c43fd83b108a2 0x37c3a9409780da)) (q (w 0x4940ac81630a76 0x15042aa874f10ea 0x25b4495850514ae 0x1b404b894912d2) (w 0x7941be800c812f 0x23c2e1874b0276 0x135c2f081cb057e 0x11ec49940b18d72))))) (q (q (q (q (w 0x4ee493892f111e 0x40403f847705b9 0x1cc476585ab0312 0x6d472685f10f8e) (w 0x249203fc20b0e82 0x31403f413b8276 0x17c43f1820b0e82 0x31405880da818b)) (q (w 0x28542fb80870276 0x1b401f809708a2 0x4ee2388a9281b7 0x25a449d896d1256) (w 0x1b404b80db1292 0x9340a6838680db 0x322c52780c30ca2 0x24464d8495055e))) (q (q (w 0x9441f38818812f 0x6d44ed8f210b06 0x1cac1d887a5012e 0x24c08a820b0e82) (w 0x1d04118803f00da 0x78c03681150416 0x25e036803f012e 0x18340b18c890a7d)) (q (w 0xafc5af812502b2 0xe940f282c51606 0x1ae420783d3074e 0xfa2061c2a10b7e) (w 0x4bc09281970332 0x2940b381630112 0x36e1578a4f166e 0xc1c06d80f70fb1)))) (q (q (q (w 0x36c208ac2af074e 0x5362288a1500fe 0x1d040a6835b1091 0x24920a6c1b50416) (w 0x4540a688ef00fe 0x17dc52280c3036a 0x81203fc09700da 0x82c2f887410f8e)) (q (w 0x30e03f80970162 0x35c417c856916ed 0xf5c037809b094a 0x2c0c0f282c503d6) (w 0xf4c1d383a5149e 0xa842df86b9081e 0x5361288a92822b 0x72e41389231266))) (q (q (w 0x6d40e580c51b61 0x114450a820b0e56 0x23bc06289248397 0x1fc06181150396) (w 0x25c03685f7007e 0x193c26f853e80ff 0x4940f984ab0ce6 0xc9c2ea868307d6)) (q (w 0x36c52788530fea 0x17c453282af074e 0x24ac0368a450dd6 0x1fc4a48505012e) (w 0x118c3ae40c3807e 0xe9c1838a9302b6 0x2a4a08ac505055e 0x24ec08a882f08e6)))))) (q (q (q (q (q (w 0x25244b6892b0186 0x1b6036809700fe 0x1b5c0398b2b1c69 0xf2c4e6884280ff) (w 0x89204bc8ef11d6 0x23d202ec05d0f72 0x12241934097812e 0x2ac047874b149e)) (q (w 0x114450a807e8187 0x4a406187fb0dd6 0x16bc06b80e71aba 0x1fe01f806d00ba) (w 0x224c49d847b127d 0x30c08687fb1526 0x16bc06b85050d02 0x17403f83b10fda))) (q (q (w 0x1fe01f806d01ce 0x1f52061c721021d 0x62c18383030176 0x1fc10587410ce6) (w 0x100c24a821c8177 0x1fc405d850b1072 0x44409780f70456 0x24464d880f1656)) (q (w 0x1fc2f887c70b46 0x9fa05dc06d01ae 0x2b844b684710152 0x100c16581ff0faa) (w 0xec43fe87d1012e 0x150c3058b7f14ca 0x17c43e380bb07a2 0x25e03680d700fe)))) (q (q (q (w 0xe9c13680e11b21 0x1b404b82af1916 0x2a67a782f4812f 0x1fc01f81ff010d) (w 0x1baa043c06d01ae 0x82c39580f5037a 0x1b403f803f012e 0x1d0415280d8812f)) (q (w 0x1cca05dc20b0daa 0x23d444f896d0fba 0x1f44201808712d2 0x182c5bf83b10ffa) (w 0x38603680d700fe 0x3aac7b68b330579 0x203c08880e1092a 0x38604b806d1936))) (q (q (w 0x25244b6813b1275 0x21e04b808712d2 0x23b447e854707f1 0x4363058aa703fe) (w 0x6b46f886211b01 0xb2c1018b7d0ade 0x43447a896d1276 0x21c02c8c8b06a2)) (q (w 0x182c5bf80e107a2 0x1b406b807f012e 0x23f40a6882280b3 0x1cac0da81ff11da) (w 0x2bc72840878416 0x24ec4178a930166 0x3d404388f512da 0x25c105872b00b2))))) (q (q (q (q (w 0x1b406b807f007e 0x293c318855e80b3 0x41c055808f057e 0x1fe0c88cd480db) (w 0x58c29d80df0021 0x160c09281590a82 0xb843fd89db1c6a 0x194c42440118832)) (q (w 0x2eac0bc89db010f 0xec43d282c30022 0x5442f887e30daa 0x1d0405b81ab0832) (w 0x1b40eb805b0416 0xb0c01c803f00b2 0x16c01f806d03ae 0x494261401180b2))) (q (q (w 0x16c1128d5d1c6a 0x158a01cc06d00ce 0x1cc04d82730186 0x89429a86c91a46) (w 0xb8416f865b0b02 0x2dc5d581ab02e6 0xec43fe87d10586 0x1f8c10586d50e82)) (q (w 0x28543058aa70be2 0x1b40eb803908a2 0x16400880d70b5e 0x4602c805b007e) (w 0xe60a181410cd9 0x164036c0d900b5 0x2b1c3e487da812f 0x5640b180a301ee)))) (q (q (q (w 0x1a1a057cb2b024a 0x135432e816305c6 0x165c088811303f2 0xdc433683350da6) (w 0x82c36a874106a2 0x60c16185f10fc6 0x139435340b38366 0xe9470a85970cc2)) (q (w 0xc1c71085f10fc6 0xb7c01c80b30746 0x82c3a080b70586 0xabc07b811a8073) (w 0x1d0401c8e3501b6 0x24c09980af0416 0x4404b8437041e 0xe601f805900b6))) (q (q (w 0x2cd421382fb01f1 0x3d3447e88ed0cea 0xe9204bc5f114ca 0x1e02057c3711c2a) (w 0x3fc0b184d50222 0xaac44a40b381ee 0x1f6c18383a7192a 0x30e02d80af155e)) (q (w 0x250c061887110d9 0x2cc0fd86b7126a 0x6cc2cb859b0f62 0x25c05b83670306) (w 0x82c2f887410fc6 0x17dc008820f0b76 0xe602c805b0072 0x4401c80bb01ad)))))))) (q (q (q (q (q (q (w 0x1a9a008c05900b6 0x6401f403993b6 0x38fc59a40118022 0x25cc21884fd007f) (w 0x109c17e8b3480b3 0x114462388fd11da 0x135425a84f4812f 0x8042cd87b10166)) (q (w 0x96c0d9809706ce 0x1474039825f04ba 0x70c2c984fd04e6 0x25e2488a0700ea) (w 0xa94050833104c9 0x1f8c05b81ab0216 0x82c2f887410daa 0x149c32b85848177))) (q (q (w 0xaec0ad84cb0d76 0xc5c1f5835b09ea 0x25a442980fd0b92 0x124c44f896d1276) (w 0xd4427e85970d02 0x3bc35183c9015e 0x1fb423f81df008a 0x114462383b10ffa)) (q (w 0x1024107820b0e82 0x232057c0110126 0x114462385f7012e 0x17c43f1820b0e56) (w 0x2bc02d85bb0126 0xe84035408d8022 0x23403680978022 0x8941528058815f)))) (q (q (q (w 0x1b543a087b900b6 0x23404b80110416 0x16404680ba80b3 0x23404b805b015e) (w 0x1a942ac83b480b3 0x179c25b864b0f1a 0xaec0ad84cb078e 0xc5c1f5814b0582)) (q (w 0x3cf442985d50b92 0x25b4495896910ea 0x11408c889f12a6 0x1642918a4501f6) (w 0x311c1d887fd0022 0x2b42be408d88a2 0x12b40ad83c30cae 0x175418b84750966))) (q (q (w 0x3cf4429882f170a 0x254c4b6893b12d2 0x165c30a850f03ee 0x2c420d8cff0c66) (w 0x28543e886b909ae 0x82c36a8451188e 0xe2c2a18011175e 0x1f1c1d887ed00b2)) (q (w 0x13fa011c0230be2 0x21d40548e7d158e 0xf3434a83ad0cc6 0xd6c25984ad078e) (w 0x214c2ea85c90296 0x254c4b6893b1e7a 0x150c011820f018a 0x2340228baf0716))))) (q (q (q (q (w 0x1fb462387410f8e 0xec4228820b0be2 0x8e00885f700b2 0x1ec42982d10841) (w 0x23d44a9892b105e 0x8c00a806505ee 0x3aca00ac01100b2 0x8b407e80b3109e)) (q (w 0x4ac0fd81b3035a 0xb0c05b825f0d22 0x108406c80550222 0x16ec2fb805905b6) (w 0x82c3a0872b05ee 0x16c12185f10fc6 0x52011c0150022 0xa84135405580da))) (q (q (w 0x8c174805480cb 0x17c43a086d50fc6 0x54121805b0416 0xfaa00ac01100b2) (w 0x214c310850d1b02 0xb2c5be8df1035a 0x24ac49d896d0406 0x100407388f512ce)) (q (w 0x2dfc02c806b0726 0x8e00880150c16 0x148459a85411ac9 0x1ff404a805b00ab) (w 0x23e430e83b10fa2 0x5401188fd11ee 0x2f74402406b8022 0x1afc6c285d907b2)))) (q (q (q (w 0x3ac32b408d8dba 0x1a402a84c90aba 0x46416f88551c7e 0x60c1d887ed0c16) (w 0x1f8c1618b3b12de 0xa944b986750be2 0x14a405b81ab011a 0x15610587410daa)) (q (w 0x25cc02a842d1279 0x2dc0d5808d054a 0x1d0402c852906be 0x54011820b0daa) (w 0x8c02d806b0022 0x166036802280ab 0x2dc15281ab00c9 0x82c36a874106be))) (q (q (w 0x13f401f897280cb 0x130402d859100ca 0x540088055134a 0x16a01fc0590046) (w 0xfc49e8973085a 0x5600a802300b2 0x1ec0d5833102c9 0x216c750835b00e6)) (q (w 0xfe4a188371266 0x16400a806500b5 0x239a00ac02300aa 0x18c2c8854100d2) (w 0x15601b88630047 0xdc04980ef0811 0x55a02cc011002a 0x62c3cb84ab05d6)))))) (q (q (q (q (q (w 0xf2c2ea8da70746 0x10fc27e87f51c12 0x311c5e789c1006e 0xec43f688e70482) (w 0x15405e869f1042 0x16446a8011119e 0x5446f88e30bba 0x45c2a7852c80ab)) (q (w 0x2f4107805511ae 0x9041d887a10ffa 0x233c47188e706c6 0x54008803710c6) (w 0x218c01188ce80ab 0x357c3a683988047 0xdc049821f0922 0x1ef202cc011002a))) (q (q (w 0xff42c986150a82 0x1ec36b870908c6 0x1ff450a805911aa 0x239c1b183b108a2) (w 0xbdc41080bd041e 0xdc43188cf00aa 0x15600a88df0022 0xd8c57d8dcf1749)) (q (w 0x233c47185dd11ce 0x237c008803710c6 0x1541d887fd11c2 0x1cbc2104059802a) (w 0x239c07382b10222 0x82c36a80590742 0x54008803700aa 0x154011805a80ab)))) (q (q (q (w 0x460088015006e 0xe6c13984dd02cd 0x9cc13740158eaa 0x1d0468586db0356) (w 0x3c5446040238416 0x2c4447c88f511de 0x9e412c40558022 0x82c237872b03f2)) (q (w 0x1b1202cc1b50bba 0xec40d880ed002a 0x13c2031c0a10626 0x1fb4145828706a6) (w 0xc4c1d886010e02 0x1a60bd81b680cb 0x5604d83b10029 0x1f1c72681891d95))) (q (q (w 0x1ae10585f10e82 0x1f4a03dc2950dc5 0x24e324808d9ec2 0x1e9c48184630d59) (w 0x171441283c50c8e 0x270404981b5160a 0x244c5e785dd15a2 0x444858905121e)) (q (w 0x18e35c8063012f 0x18c054c79512a1 0x18e04b831300aa 0x1545f9844b0a61) (w 0x18e04b80630022 0x4448281b91201 0x1f0c4b6409780c6 0x1f444bb89511266))))) (w 0x1c041d883590f4a 0x18c04b831300aa 0x638bee 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10414459296938223151711434244769917063313506975766),(1,71031291678273249297186862),(4,98967590600839),(6,810742502202130478),(7,98967590600851),(8,1581242),(10,608021687581392928),(11,1540287703919747094),(12,442401),(15,14563565622),(16,128657893703713),(17,351609730172704391410397593632),(18,7674746351356946292876),(20,70428415431684191532753038),(23,1040434329803448366),(27,15100780598),(28,8855446074957283205212),(29,1058466322915647630),(30,12766061198457352970266),(31,454668754537834104055305350591286707093559),(32,1099006966033170546),(33,8670956108524597166144),(34,1080990366888837175),(37,58830448975883),(38,11437963173646647648311),(40,5906251798),(41,6510313504),(42,1080990369440022586),(43,105557814091798),(44,2312474501305503623731373167468578),(45,1892466),(46,1053968770534948910),(48,123153691861048),(49,72544220182543466051854368),(50,20605346409166896959884843063710072864),(51,14697979950),(52,123151812403233),(53,18943649130392564820633439091357204486),(54,127006075732023),(58,132506252337328),(59,132506252345520),(60,63144820480375838162978865977103974434),(61,67706929912062683684200481),(62,14351922699557398528015),(63,71032435610610592904200326),(64,23575307942155871548686342),(65,8265006088930583773216),(66,563013182924087356),(67,8043708210992822624280),(69,1040428280677720110),(70,981890278393118752),(71,9731956782),(73,7637816790974818795552),(74,114861530536291476970504249),(76,1035941726299185198),(77,9597673518),(79,113809051148334),(80,13892706350),(81,7600707155339020124207),(83,1058472370161893422),(84,8264573726324194476064),(85,106114751537198),(90,1085496166010282030),(92,63228026224662),(94,442414),(96,8892123330394641072160),(101,309515236545796537423426199578),(103,8855473096548940111904),(104,594278926303804251265594671151),(105,1008911876157349921),(108,102262299377719),(113,8670960626971927199878),(116,386577386038263654373985481628865725079558),(118,16107331696),(120,869294244422115472),(121,1013429776818602129),(130,1085493966584258606),(131,127004935594030),(132,1058466322848104595),(140,15101288605),(144,102815948431406),(147,102816485187731),(149,517946396431958042),(153,129207314243699),(155,9003069574291767058546),(156,986391132329042035),(158,35738154885152),(159,132502762119214),(162,503637012845616319351798053490180738924554),(163,240186966941230172021448769553),(164,767611684168065468537604784168),(165,188021186420761),(167,62129319977016),(168,1058472919917740078),(169,842268248410013742),(170,8486484171882576412697),(173,6980042808),(174,102258474147863),(175,1058448727105167475),(181,864776900026048537),(190,123154966519841),(192,129207314800787),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(208,8892371074009248358446),(210,1013430326775996573),(211,508960088569348128),(212,194621209362531),(215,986372987299758112),(216,508960088569339936),(219,123149664657432),(221,103375628089504463544025158),(223,27586980878749665626088987342541916282733447168034),(224,92919940833326),(226,105565599793213),(227,85771571175457),(228,1035941725024346262),(230,837755296960430113),(233,71946493673768975580257750110984880142),(234,37783138171019261840506912),(236,2535585960821560004709234644541472),(237,277330306866150144393750085666),(238,188573224206392),(240,1085496718316118062),(243,8560329705973257412745),(246,1080990369439285295),(247,12765709912188456771610),(250,15772434571),(259,4868238862096550904423248092913711),(260,105557478735904),(261,432),(262,37783175010446620202827808),(264,864753255224565792),(267,102815813951534),(268,129205167022126),(269,129204093018158),(272,8634062609383940841519),(273,1053936882281431087),(274,1053956124741550126),(275,11142342363015744405542),(276,1085491220086915229),(277,14161666199),(279,105557478834208),(282,105557143060504),(283,1540354224306044983),(284,309519770571207098367086387232),(285,114363102478382),(286,16107044887),(291,6369444173129997105282663248683041),(292,311),(293,53332488683600),(295,12654984380961251581974),(296,11142198237931459846161),(297,123158188490785),(298,309519768837001462063827255318),(303,166029410197518),(304,1693476612911988792),(305,97318255845422),(306,13892796462),(307,8043645193035444650044),(308,1058448727105191982),(309,96768433111086),(310,8892384612297062351020),(311,96768164479022),(312,5387070839943407607837),(315,71032472477069996270444659),(318,1058448726903808046),(324,557120472592097434679187480617),(326,4612203982416341590071),(328,2271877479334687806636249575604240),(329,106114751766574),(330,1008911873338515479),(331,1544791300728283161),(332,106114751733806),(333,123155772473377),(334,62476048556324865623854287324098953250),(337,132503030603822),(339,69521499170036805984927758),(345,1080969475833339951),(346,8855234387083904811055),(355,54408008319310177917214753),(356,1072109271000223747116519317550),(358,102816485367922),(359,102816350888050),(361,842266599142613106),(362,98968060182643),(364,1058470171944525939),(367,131951865258012),(371,113809789468807),(374,71032656976035377176051744),(375,8265006116424280031265),(376,13872960418473308848184),(377,1035913683047817277),(378,8486430094597690875946),(380,94018781536390),(389,8855491103254223781948),(391,11806425149669825126432),(396,3925101312742167678799194081404364583195639833),(397,940948080690412003320060674101),(398,103371644007119556289642551),(399,34714767659307675080390828503549783775672755716130),(400,707150362910441496),(401,981847946591395865),(402,12987588811662685904928),(404,1008919573141651511),(407,1058452027854921882),(408,8633913987296629211182),(411,247606143921333798935885725702),(413,1058459724770967598),(414,1540350927046230038),(415,70730462468694406227099762),(417,123159932985432),(418,19647221496230696597069850),(429,170427993604121),(438,72846451641939178571522217),(439,508950193501642785),(440,1080993118353334442),(444,84672462856327),(447,1062220261596053075775185149984),(448,12987516754067305480224),(449,14315123814493904920648),(450,123158187483160),(453,13873032533797813993527),(458,1441187618913452080),(459,1441187618913452064),(460,14228750536),(462,8486511137953728225319),(464,1085496168493621455),(468,14020088509202183315548),(469,8855473044871289626646),(471,71032915284523648157630511),(472,413),(473,15704399907),(477,113813011087406),(478,132506252320925),(479,123709286916303),(480,132506252378321),(481,6774572423133676807221961864396814),(490,132505044328583),(493,579425459663898580501503492230),(495,463919145432834073),(499,1396172513025056793),(503,15201058475169247199320),(504,7121285479051029528691),(505,1058466323519627468),(506,1572921),(509,1049453074198962316),(511,869293696008380462),(514,463919144895971367),(515,12987489725866498965536),(517,11437382185103179309094),(518,1035951624051876045),(520,123709286916241),(522,103374595022295638248710169),(523,103915459821614),(524,129203757473838),(526,127247486159610214282092566),(528,113260033605679),(529,68312389427989571186147442),(530,1540359722535272503),(532,7627102180298462484930366219419703),(535,35738154893360),(537,7717969945),(538,106115490021547),(540,132506587996365),(541,1085496168627437740),(542,93698613726873928157413400),(544,8080367511959618453526),(546,11806425149670160793647),(547,93469830922286),(548,1053958323831988271),(550,1504246261309030414),(551,1504245711217672206),(552,428),(555,1035921382314131502),(557,886437612163939272266361528367),(558,8634058125027579084846),(562,12987070831176561827872),(563,71032029764226574193680430),(564,98967590625448),(565,8265123215509063139360),(566,842257802042695726),(573,309519165776228874475876401185),(574,594278925786723440255291482144),(575,15101190289),(576,123709689561244),(577,1012672734756945600986136985632),(578,309519165665512367493376073762),(579,103908211359776),(581,8670956116774760267930),(582,1085481323207401670),(583,116562259992721),(587,8301543796555731304473),(588,6936818037214422122542),(595,8855450586256848289936),(599,1441187618913443872),(603,12470512453668838203410),(604,120410819158130),(605,792727003308638254),(606,8634062628074497925234),(607,120410684416114),(608,123709890977992),(609,70730241049186286936604787),(611,71032730812578761746235438),(614,113652751979875015265288244),(615,729142),(618,1823976541990764550),(620,96768164454446),(621,113809789468718),(622,96767157788718),(624,96718640870643109657436192),(625,1695883),(627,277330306866190676790396420130),(628,104580717454789896468922394),(629,83016886444082),(630,1261591),(633,188022394601542),(635,1013431426153570446),(636,188022394503190),(637,6973711529760827613230),(641,134704470073458),(644,103372013050147346062303287),(645,1099002567986659442),(648,8276094665860160089348510792810521),(649,11806997176650281386016),(650,1058472371370549455),(651,99515601379374),(652,105556807663638),(653,1080993118353317934),(655,842271545871089778),(661,124808731189362),(663,15235440754),(664,8855301882247194730528),(665,1585320401323098144),(667,206715971371064),(668,96722736381093845670412320),(670,10067517486),(673,196828017057827),(674,206715971502168),(676,8670983144970063585326),(680,8486204883832076992534),(683,58035302232922388087365658),(688,123709823869115),(690,1824012830304206920),(691,1085466478256726062),(695,563013731606028348),(696,940940819941187561208723243088),(697,1585320400450560032),(698,14161436786),(699,932338592495231022),(700,842268247806033966),(701,1058470170803527726),(707,35738087718944),(708,68725987041312),(709,208915598712892),(710,8892344074404670046384),(711,1053936882281472047),(714,8670987648569691291695),(716,10335903790),(718,194621209395299),(719,1657386792259289136),(720,15436898419),(721,15705358563),(722,53332488683552),(723,30790016974870),(724,1058466322848104590),(727,1053965471059804206),(729,123709018407069),(730,8671005648673207074862),(731,581898014790542424270735040559),(732,16443482301),(734,1058470171943985198),(735,1085496718249009198),(736,102814404665390),(739,8634062628076712517679),(740,3691397145),(741,10847144921538958262311),(742,8633918497493259206703),(743,11806479192865622130736),(747,7785349176),(749,70729060223369592003510319),(751,1085494517279367214),(752,10335952942),(754,72543150100170132588716064),(756,15053047625036465766440),(758,62126769430560),(759,8892393607402762928297),(760,420),(761,128108541313192),(762,193520556703776),(764,34155954748675222285967382),(765,123155772309537),(766,940939013525403961419945697309),(768,35737819283488),(769,8301899560035841130528),(771,1058449279075696686),(772,11437819051859354509359),(773,416),(776,869297544567668850),(777,1058448728715903022),(779,70730204160225928132247598),(780,424),(781,596749967690377233985872289824),(783,113811266027566),(785,32438948806682),(786,72542633564357355064721440),(787,123323420671525002857275424),(788,1085460428459401262),(789,562985691509030944),(790,558499685409751057),(791,1080949679992610849),(796,932341891231440942),(797,59489078611643519304379446552884011050),(798,1080969471403622488),(799,1751918947952836614),(800,986399381619105906),(801,1058469622188712051),(802,4178485897820030385141439351144480),(804,986402130733039662),(812,1085458779393343534),(813,10537230382),(815,31738103172507353634668578),(818,71031476294351467270324270),(819,869298094256554152),(820,292766414593589277),(821,14942425704640249831496),(822,32989308665882),(823,481918149437308975),(824,35738154827808),(827,247605841542286926641138581510),(828,26391433527334),(831,932341891030114350),(832,25233760344),(834,463901001410535438),(836,911161652015245346498477948962),(838,846779546363838579),(839,113647882516860699668856888),(841,1080990362124353592),(843,421967084667289578646179748031015021772834),(846,869297544567799922),(849,1080970026058645551),(852,292764765259038737),(853,103371644007129452095668246),(855,842267148361449518),(856,6936818029516498550830),(857,463901001343385614),(858,175926222913568),(860,129208052441134),(862,309520072249075010235386822685),(863,127005002620974),(864,11806970155052517113888),(865,14315123789751604543522),(867,86321730248750),(869,15089887040847405711394),(870,8671005645371652227118),(871,63228093358106),(872,4543735176412353628666193093541920),(873,1414163272303001611),(874,3547451),(875,1504258905759932430),(876,14499591230488700059682),(877,35737886392352),(878,1040437628204556334),(879,11806564761258609205280),(880,10067435566),(881,56630755057686),(882,58830449360938),(883,8486434630091343511598),(886,1058466873409667279),(890,37783174906860529969791002),(891,3186971),(893,481941791085035599),(894,193520556802080),(896,35738154893344),(898,34759015656392788417978390),(899,3187043),(901,11806844054262950510624),(903,3186983),(907,842266599142604915),(910,12618653936785564762167),(911,34759015660898587941011482),(913,864793390754758714),(914,986399379404505203),(916,522480784800931865),(917,3547439),(920,3800385095994014294027),(921,481918149437284378),(922,3318099),(923,8265127745504016564378),(928,3547447),(929,131957301846209),(931,981870486714064929),(932,4169401053807041175584),(934,15101239504),(936,203424281813093),(937,1035908187906162790),(939,116010557792371),(940,37782879758955350617096239),(943,3547457),(947,1080944184179867760),(949,1053922586415644778),(951,34155733486843123370377230),(953,13577366650333038239821),(955,767592345856137332991126265878),(957,6510215200),(958,7084387473003888517145),(961,132502560841774),(962,131950657454192),(965,34759015656392787813941270),(967,911191576360861613185984946223),(968,11142914320168420458531),(969,511803789773420731062680811096068147478562),(970,562985691509096480),(973,3506368),(976,3514715),(979,114363102445713),(980,114363102011463),(982,911196413097301898448935321647),(983,1540336630375120951),(986,4612167953620597448730),(987,7084058684393976758304),(988,14698537099),(989,1013345654246129696),(991,292766964819165209),(995,3449191),(1001,8043645160598039691296),(1002,1035951066040360999),(1003,837705268711596087),(1007,8855491099955688865850),(1009,3449203),(1010,936862535436583047),(1011,1540294300586934342),(1017,4612203982416274448413),(1023,12987566294214371975200),(1024,123159932780633),(1030,321),(1031,13892763793),(1033,106115422896285),(1037,1163398),(1038,11438017273467024891951),(1052,4243233054552609906714),(1054,80273610948632),(1087,37783175010446620269936672),(1088,522470889263398944),(1096,927821796849270862),(1098,981883686357368922),(1106,1261714),(1112,98967590600828),(1115,113647882516881595490533472),(1118,1932107468168052762),(1120,62129319903288),(1163,1058469622188712090),(1166,8043428983966091452445),(1214,1080969473349263407),(1219,563012083009585200),(1220,12550643862),(1221,1035951067181686880),(1224,131956428636249),(1225,1058459725644046478),(1229,12987070831177165439005),(1232,123158188392481),(1234,1085496168560730313),(1237,4280081522648351703072),(1241,1693473319544586330),(1242,1085496717980688557),(1246,3383611),(1248,3481959),(1255,1035907082286850064),(1259,11142297321521979711530),(1261,1835097),(1262,8855419025868775497821),(1267,11806208971389616259089),(1268,11142315338119512449038),(1271,1013423728900579470),(1272,1396151622304153638),(1282,37783175050993862202327072),(1283,132506252411087),(1287,3514721),(1288,3481935),(1290,3514703),(1292,3449143),(1294,12885426199),(1300,80273610948732),(1301,13651153627726515494967),(1302,1008886590141939808),(1303,837755852756664378),(1306,103371201222221288081719318),(1309,13892796551),(1312,3481903),(1314,1884275),(1315,1441220604597805088),(1316,123151745228855),(1317,106115288662184),(1322,562985691509047338),(1324,3383607),(1329,1008911882129981473),(1330,3449175),(1335,123617277192009961460531234),(1339,5756041752418271895585),(1342,15033114678),(1345,123158187999289),(1347,117269494144196338226946082),(1348,13892796555),(1352,120409073827982),(1353,68725987041360),(1355,102814740168794),(1374,1053928081825734717),(1375,1612350795918393382),(1383,1053900591283511351),(1385,123159933321309),(1397,53337808916823315892534613176368906272),(1399,8634062630277010899082),(1401,770200208474726534),(1404,1035947767102824487),(1405,563012083009781840),(1416,105565598990393),(1417,102816753819802),(1418,122105197422654854925770786),(1419,120960977617083),(1423,3416435),(1425,8301971678660090011788),(1426,1237131),(1430,837748151007264784),(1431,846779544618819726),(1433,114363102060679),(1434,68727194976312),(1437,1666400589322010674),(1439,1711436585595797564),(1443,13355827335),(1444,13893189767),(1445,13208332681418425950255),(1447,13892763783),(1450,129207784136843),(1452,12953551028),(1471,3416427),(1472,8634062628076712550547),(1474,11585118260682304167978),(1476,1085497268072218825),(1477,120409074057386),(1479,1058466323049701515),(1486,120410617757883),(1489,1396207697464320022),(1491,10335953035),(1495,1843405),(1498,120410617782426),(1503,102814740168732),(1504,68727195009084),(1506,11806479192865622130720),(1507,15101296841),(1509,53332220182560),(1514,1585335794820972573),(1519,102816485294234),(1520,4612203982416072876054),(1529,508942495712141344),(1532,508942496047685664),(1533,11806479192865420607517),(1534,120409141239986),(1535,8670992152169519997106),(1538,1053941280395296874),(1542,986394433816969373),(1548,563003285641101341),(1552,1585335794821406800),(1556,221207),(1563,103371644061172647422713878),(1565,123709823844433),(1567,12953452605),(1571,3514711),(1574,132505111371945),(1587,132504104689837),(1592,16617195854583186365518839431452352518),(1596,11806479219254303875113),(1607,2908499),(1613,13892796561),(1621,864793943195304000),(1637,1099006967375610034),(1640,16443449544),(1642,8670987648019868237962),(1646,29922832695026112912244742),(1647,13355901074),(1653,12617998490),(1658,98416425255046),(1662,127007553347719),(1669,11437499272096421175334),(1673,96718677547955175890878481),(1674,120410684416142),(1683,1008891537675518010),(1694,806229005225246854),(1695,1080993112984207494),(1700,53199082445646305766228104),(1710,128657558978707),(1711,123709689503900),(1731,206723219423348),(1734,12482977850),(1735,80273610948697),(1746,1008921775722152029),(1754,1558308699096301594),(1759,927820696397815889),(1761,1693479911312261174),(1762,8892384612296458338472),(1763,13208337187767436369967),(1766,131954281152569),(1768,126452159619177),(1770,114852565058373786857340957),(1775,6510313552),(1776,12618437690877605838903),(1785,11806479192865622122528),(1788,103366643605651),(1799,15033401433),(1800,7121285483450149871763),(1801,1540294300586418198),(1808,11437499272096421175318),(1814,1053944571010342955),(1818,85771571437601),(1820,1008911880117420065),(1825,1085495067438088337),(1830,1396148323769171987),(1831,777516413555760094553181634604),(1833,96722699510146236577939504),(1836,106115422855313),(1841,12617998493),(1844,508942495712018449),(1848,113812004118673),(1855,12953542813),(1867,1013427026764472460),(1869,132506252083345),(1870,981886983818403991),(1871,1693417239149862968),(1873,96718677764131257345048623),(1882,132506252443793),(1888,981838050986737696),(1893,13208332681419029930031),(1898,508942495779250208),(1901,2312442300355490579888528234397719),(1902,2312442301262406305528384630046738),(1903,1693410641006043191),(1910,810742502202245148),(1912,13651108582384392953911),(1917,8043645193034236928064),(1921,8855491099955487432747),(1927,1053944575707963435),(1928,6641602578040792817697),(1929,8322293849),(1930,102261091672122),(1934,927827291655487521),(1942,13892821131),(1945,15101198536),(1946,1080987619453108368),(1950,15435874393),(1955,1228815),(1958,123157785288762),(1959,8855473062466562695215),(1964,91277847448039477437923375),(1970,1080966725309087856),(1973,203417369329699),(1976,6862837367098044964922),(1977,1035941176878358592),(1979,8486430074260350001227),(1983,10335961222),(1993,14698381499),(1999,13825155150),(2001,1080943082922844193),(2003,62871669594184056575180936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546963 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2414487847b1225 0x4444589071216 0x5ec1ce815a812f 0x6dc4ed830309f2) (w 0xc4c050816701ee 0x1144623820b0e82 0x1f546858058815f 0x225c4a28949129a)) (q (w 0x82c3a080af00d2 0x25c02a83130bee 0x1a404b40af80c6 0x19f418f40b180c6) (w 0x1dcc1ac867b0167 0x262c4a888b706de 0x225c4a2894d124a 0x1f443f687fd0162))) (q (q (w 0x4402a83b10eaa 0x1560578063012e 0x1f4a031c5951205 0xec43d285050ffe) (w 0x10a2057c011120a 0xec43f6890b07ea 0x17c43f1820b0e82 0x2c600888e91226)) (q (w 0x2c405bcf7303a9 0x24044898905120e 0x193a057c011015e 0x7041dd85f30c1a) (w 0x136c17c83d5006a 0x9bc0d5830301ee 0x9cc3a081c50c3e 0x44300820b0e02)))) (q (q (q (w 0x284057831300aa 0x28409285a88163 0x1ecc2ce8b4a8177 0x117c3658d0b078a) (w 0x9ec3a087c706a6 0x1c0424a809104ea 0x20dc300820b0be2 0x258c4b686a9036a)) (q (w 0x30e18988fd115e 0x12543d2803b0701 0x1aa44118b2d0762 0x2c406187950886) (w 0x2bc18980550bee 0x178c7a6815a8163 0xec43d286270906 0x23c447a88fd11d6))) (q (q (w 0xa42061c313110e 0xd4c3168edf0bc6 0xec438082330fda 0x258c499896d0c02) (w 0xc4c02a8635115e 0x1e5405780b10186 0x2bc05880c30626 0x27c40808676818b)) (q (w 0x25b439881b50606 0x1d041ac870b12c6 0x1c0413a827b0eaa 0x31430083b10416) (w 0x2bc18980110186 0x2a447740b18162 0x2be05783130162 0x242c19d807b1201))))) (q (q (q (q (w 0x58403986b280f7 0x5fa058c1110666 0x1b642b886ff08f2 0xd8c34c869b0cbe) (w 0x404058833706c2 0x178c33d867d01ee 0x56c2eb830305fe 0x1ff43d281b50a0a)) (q (w 0x82c3a083e70762 0x168414680628187 0x38e2031c01111d2 0xec2d48495024a) (w 0x1ea42e2403b8086 0x118c128868b104a 0xec4818a930ade 0x82c39581b500c6))) (q (q (w 0x4448585f10f8e 0x1a6c32f85448077 0x9446ef8c210aa6 0xd8c36c86ff02fe) (w 0x1fb43d2850506c2 0x10e105872b0762 0xbec66e81f90669 0x3b2c37187310202)) (q (w 0xc34021803b1202 0xf9c72680c3062a 0x17c43a086d50f8e 0x244c03d81b50416) (w 0x23a444589071216 0x2bc28280550022 0x18e05883368077 0x27c418180f70202)))) (q (q (q (w 0x9ec1058741036a 0x316189807b885e 0xf9439a8a930375 0x227c0ed8b1507c2) (w 0x19ec33e8275018a 0x175c2178c470b5a 0x1414228815b166a 0x12da06bc3590626)) (q (w 0x167407f84cb191e 0x3b2c27c84f30a6e 0x29644e08c470fda 0xea06dc73d0e7e) (w 0x1e9a01dc0af00d2 0x9bc17c8495006a 0xa8c04785e1124a 0x94c4ed86e30f06))) (q (q (w 0x2524482829502fa 0x25244a88359018a 0xec4778905128a 0xee02a8011015e) (w 0x3dc080827b00c5 0x1d04181842f05fe 0x143442240558416 0xfd4034c8c100c7)) (q (w 0x386485890f015f 0x82c3a0840b02b5 0x1f1c2ee81b5157e 0x243c073c3f50be2) (w 0x4403440eb9216 0x1a6008890b07ea 0x14f42f084dd145d 0x23c01140ef9046)))))) (q (q (q (q (q (w 0x258c6e8883700ca 0x7140778bc5115e 0x18043808273051e 0x4428980690626) (w 0x1eba011c3b10eaa 0x4419d80699ee6 0x3a5a07ac451188e 0x8a42c680a500de)) (q (w 0x2961de80ef00df 0x25b4144806f0521 0x2f141a988af12c6 0x71411983bd014a) (w 0x1804380827306a2 0x18d42df80f50626 0xec00886b90046 0xc12011c3b10eaa))) (q (q (w 0x1d041618b3b09de 0x1f1c55f87e30416 0x39c485406f8be2 0x296011801117e6) (w 0x82c3a08a1d0605 0x242c0da83f50022 0x8a475a40e78022 0x20da07cc82301df)) (q (w 0x3e45e280ef81de 0x18043808273038a 0x144c07383130d52 0xec43aa8023014a) (w 0x164a011c03b0022 0x124405080a589ee 0x10e41f9856a81f7 0x124450385930e9a)))) (q (q (q (w 0x52c28681dc8217 0x44070410d8796 0x3ae00880ea81c3 0x1f8c79e842910b5) (w 0x1a4c2e487ed0e82 0xb0c1d8820b0be2 0x43e00883f5008a 0x2ee05d8549038d)) (q (w 0x216c1ac87730165 0x3a7c08685010b62 0x1d5418985091182 0xec43fe87ed0fa2) (w 0x150c2288c470e3a 0x2059c5f10f8e 0xd6407e835b0636 0x2cc4a9896d10a6))) (q (q (w 0xe2c38e836f0a86 0x1ff43a08c470f8e 0x11442f887550fda 0x11405d83b10416) (w 0xc4c011803b0a46 0x167a000c10f01c2 0x1f447d185cf1ba2 0x27bc23182730eaa)) (q (w 0x2ccc26e80450762 0x28405381670066 0x38418980230076 0x1c741b780b28177) (w 0x38401180450716 0x114462383b10fda 0x15342b240b38176 0xa1c03c81950a96))))) (q (q (q (q (w 0x31e42e7831b06de 0x25b449d892b06b2 0x23d444f895312d2 0x1d543f687fd0166) (w 0x8c00080bb0762 0x23aa000c0e10626 0x1e64218d8d07be 0x1d044248f9f0829)) (q (w 0x2ce2288c470416 0x128436b80ad1031 0x173c139807708c6 0x2cc1e5814b10b6) (w 0x1d5450a8c4700f2 0xc4c07d83b108a2 0x3ad4151822880f3 0x5dc0b6882f10ea))) (q (q (w 0x3d403cc07910a6 0x601d80230002 0x244c02c81b500dd 0x222c483890b121e) (w 0x1a3a02cc01111d2 0x25b2037c8fd0cea 0x38840da84e51676 0x1a4c0378d0b0586)) (q (w 0x82c3a083b10fda 0x962037c5f10fc6 0x25f4103842f065a 0x6d417f872b0022) (w 0x24ba059c20b0e82 0x804196806b088a 0x11fc22d80b1068a 0xc0c07b81010166)))) (q (q (q (w 0x1d5401d81b505fe 0x1f1c10587410762 0x164189806f0be2 0x1be01180010bee) (w 0x23d44b48ea312d9 0x1d5402c831300de 0x16600085f70762 0x10f2037c0e70001)) (q (w 0xf9c0da806f0626 0x2ce000820b0e82 0x216c13985cf0c11 0xc4c01d805900ea) (w 0x31203ac00107ce 0x804196806b124e 0x1d442180b1068a 0xc0c07b81010166))) (q (q (w 0x1d543a083e705fe 0x17dc0da83b10416 0x1bc18980010046 0x1dc250882e8047) (w 0x20ba035c2730502 0x10ba03ac85302ee 0x23d44b6835900d6 0x403783130046)) (q (w 0x3a6a000c03b00b2 0xd6431586df04e6 0x240c2588de08047 0x6ac0ae83028077) (w 0x1d0436d827304de 0x16ac32e40598416 0x2874710406f8b62 0xa3c04788228163))))))) (q (q (q (q (q (q (w 0x1f5c02cc6db00b2 0x2ee0088a628167 0x2682070c4e112ed 0x1edc48040f58122) (w 0x23a2086c905121e 0x23e40088b1100b2 0x44e2e4884480b3 0x60c34b41158586)) (q (w 0x342c1aa835303a2 0x82c3a087010db6 0xb0c2f887e300de 0x93c70941178626) (w 0x16408b81148237 0x16600880010b76 0x4a616185c9036d 0x17c10d84670831))) (q (q (w 0x44a02fc26502a2 0x4405d82c30252 0xbe403f412980b2 0x3dc27686e1023e) (w 0xb0c02f83130b4e 0x71a02fc1190cb6 0xc4c2d380f70a7a 0x408a805f0586)) (q (w 0x36409480590022 0x14f474e85e080b3 0x64c727405f838e 0x135438a871b0292) (w 0x23ac2f08f7080ff 0x118c47686ed024a 0x22044d585410a8e 0x4458888ef1e9a)))) (q (q (q (w 0x71435e8864823f 0x2c4447e8675023e 0x47e00888ef11d2 0x14dc3fb87410161) (w 0xfd448986750a0a 0x2c608f8011120a 0x45a094caeb0419 0x33403f41178b76)) (q (w 0x38843698183003a 0x1d5452c89bd1a16 0x200ec4af0e3e 0x1fe058811f022e) (w 0x1e0c2f0808b05f1 0x1fc12989a10546 0x1fe02c80010022 0x46433a872911d9))) (q (q (w 0x22e03f88fd1086 0x71447e8d8d10fd 0x444748b110116 0x21145f089028163) (w 0x47e1fa8a1d1226 0x216c4a180fd0235 0x1bd461482548237 0xfd408c811f0236)) (q (w 0x454189801c825f 0x42dd85f7038a 0x1fc058812f0586 0x22c0e6401d8022) (w 0x22e00e801111d2 0x92058c119023d 0x128408382a30bbe 0x784422807102d6))))) (q (q (q (q (w 0x1fcc48180670c86 0x9605888671226 0x3f40b186e10641 0x26ca058c65b01ee) (w 0xfd408d86751456 0x1ce452c8b1f0fda 0xfd408c80b11c42 0x46e48e886c820f)) (q (w 0x1d7c16482730729 0x177c2ad8398825f 0x71c02f8baf1d6a 0x740458025020e) (w 0x164008800100fe 0x23a45f988f8803b 0x166008801d004b 0x17e16180110225))) (q (q (w 0x4a4289407f80b2 0x741898bf312ee 0x1fc02c82c30022 0x4408a88e880b3) (w 0xe3c12b81d280ff 0x58c088866d0256 0x3fc685806f0306 0x169c3a087e301ee)) (q (w 0x22e161820b0be2 0x16400e831301b2 0x44368405980fe 0x41e31a80010b76) (w 0x383c13087930ef5 0x37cc13a8951115e 0x742dd83130c02 0xec43f687550c6a)))) (q (q (q (w 0x1fc02c8001020e 0x9cc07c81c4820f 0x2c4430086a90e02 0x1fc02c801d0022) (w 0x3bc0e240f9820e 0x12bc6f989e704e6 0xec43aa80110c02 0x16400e810701f2)) (q (w 0x2742db405980fe 0x1fc189808a81df 0x16c06c8059003a 0xec48240018002) (w 0x960088024803b 0x1e2a01dc77d1085 0x4942ab40598222 0x16207cc0110222))) (q (q (w 0x1660b3816501ee 0x41e71080f909d9 0x80c41c8c290e09 0x23e4059807e8227) (w 0x2ce087807f022e 0x51208ac08f1341 0x36d402780ff0bfe 0x11443d0812b0f16)) (q (w 0x1f8c2588f6b1de2 0x13b428c404f8be2 0x1d04026804f0222 0x72026c2c30416) (w 0x45402c816501f2 0x114462380110176 0x150461d8986803b 0x1c8c1d4838f09fa)))))) (q (q (q (q (q (w 0xec43fe80110fbe 0x23dc03f80b3003a 0x7647e88f90002 0x4418981070099) (w 0x82c3a0810f0b76 0x7600e80b300fe 0x72026c1850f21 0x13e02f8025804a)) (q (w 0x1bc4b781d912e5 0x1662f887e30586 0x1641018a5501c1 0x1d5401282c3009e) (w 0x96000801d0762 0x1d540088acf1ca5 0x36403f80010762 0x36403f80250226))) (q (q (w 0x1fc06c8247003a 0x82c3a086d5004a 0x2e8c198401d803a 0x16c022402581ee) (w 0x134432f4045803a 0x3dc00b404f8856 0x45402e81671202 0x44000890b120a)) (q (w 0x3141c78f5880b3 0x136407b8ba280bb 0x1d0413987670d8e 0x82c3008625002a) (w 0x440768dcd121e 0x17e00e805a802b 0x2f144b18dd100c9 0x144c1d9801d0626)))) (q (q (q (w 0x11400083b10eaa 0x24c48240658022 0x69c054406f8022 0x1140378313002a) (w 0x2f140d8895080df 0x543aa810d0626 0x44022806f0762 0x18141fe863a802b)) (q (w 0x177430e8afb0f1e 0x1f44032890b1226 0x17c43e3820b0e56 0x80c289860b16fe) (w 0x441d887550d82 0x16c00a80450002 0x940b24015803a 0xc4c037c11502ce))) (q (q (w 0x311c105874100b2 0x4008801508a2 0x1ba049c01d00b6 0x52037c0010022) (w 0x1d644b64097812e 0x25da054c14f0506 0xc4c02280a901ae 0x25344c587ac8153)) (q (w 0x5401080970152 0x404983b10fa2 0x5600e805b0022 0x242a049c1b30605) (w 0x74487805b015e 0x1c3c2e540978022 0x216c361835b0296 0x144c4578963061e))))) (q (q (q (q (w 0x311c1ac835306aa 0x114438087550e82 0x1942dd83b10416 0x11404b80110626) (w 0x2a632d822480cb 0x2fcc032805f01d5 0x441d887550a26 0x1bec413405f80ca)) (q (w 0x1bec43a4065905e 0x196032817110d6 0x14f42f0808f0049 0x96000820b0e82) (w 0x2be41b817710b5 0x129c1ee85410909 0xd642c58baf1e6a 0x940e380a9015e))) (q (q (w 0x1141d98313002a 0x17c1d887fd012e 0x947d140158002 0x17c04b8313002a) (w 0x169c0668622802b 0x1b9402486770c7e 0x1b2c36187b30352 0x27a4113801b035a)) (q (w 0xd544b18f0f1eb2 0x11142e78e5306a6 0x11400e80110506 0x1cac02683b10eaa) (w 0x25c00a80010416 0x19dc08080928037 0x2a1c38381a90096 0x314399827504f6)))) (q (q (q (w 0xd643ac8b8514aa 0x256c4bb896f1e06 0x11400e83130036 0x1cac02686d50e82) (w 0x25c00a80010416 0x1434202814a802b 0xfd44228a1d0606 0x82c2288741188e)) (q (w 0x4403f805b1216 0x125401487a68037 0xf9c485401d9c86 0x302012c20b0e82) (w 0x6c30082731e2a 0x23bc0088b11002a 0x76048801c8053 0x23d2022c08b00b5))) (q (q (w 0x9d44eb40498c12 0x8a42c8404d83fa 0x180427e81c504e6 0x540088723095e) (w 0xd642e4885a80bf 0x1bea03fc2c3027a 0x1dc47588ed08c6 0x71413980a90232)) (q (w 0x447b84af0c02 0xa400a801111d2 0x22e47a83b10eaa 0xc0c1b2827b1db5) (w 0x1d541cb86db05fe 0x24e10587410762 0x22c0da804d0fae 0x23dc47488f511fa)))))))) (q (q (q (q (q (q (q (w 0x2914008888711e2 0x136000820b0e56 0x23432480b71201 0x444898907148a) (w 0x1692045c011120a 0x361c0ad8bcb009e 0x12bc1aa83531e26 0x22bc4a8896d0626)) (q (w 0x1341d887ed0eaa 0xec43aa8df30116 0x1b8a027c08b009a 0x192448080fd0a1a) (w 0x1b8a045c0111216 0x2874054890100c6 0x22c48185fd10ce 0x1b54422890b121a))) (q (q (w 0x244c1d887fd0416 0x4400084510f42 0x118c250803e80c7 0x9cc0e280770232) (w 0x1d540088587095e 0x285410587410762 0x407d897308a2 0x54027804d00c6)) (q (w 0xec43aa80631be6 0xf9c422403f809a 0xfc485820b0e82 0xf9c42d404f8022) (w 0xfc105874112da 0xec43aa804f1be6 0xf3c040403f809a 0x11c17d801709f2)))) (q (q (q (w 0x10c05687330cde 0x2e143598e4d062a 0x6d406183e70a0a 0x1cac02c82031eb2) (w 0x311c10586d50e82 0xfc000802108a2 0x242c483888b11d2 0x5e00889051226)) (q (w 0x1ba021c0bb007d 0x7dc22b40478626 0x44419880310672 0x1bc0b28167071a) (w 0x1b543a08011022a 0x5c01f80010416 0x1744b6404d8086 0x3ddc08e404f92c6))) (q (q (w 0x5d400e804b0dca 0x1bdc4a4882f0352 0xb04543807b0e0e 0x9cc1c88281030e) (w 0x1d6452a8b850e66 0x80c02783590b16 0x8400b8043009a 0xec43fe8a45002a)) (q (w 0x410586d50e56 0x18c4744017807e 0xf2c21240438022 0x12e07d8967125a) (w 0x13625082a300ed 0xae46654059815e 0x16442d38cd109a6 0xf0424d82290162))))) (q (q (q (q (w 0x19408d405d80ee 0x18c1fa805c80c7 0x118c24d83c1067e 0x311c02580fb00ee) (w 0x10a025c04d08a2 0x5401f801700f2 0x12202ec0e70087 0x126021820b0e82)) (q (w 0x255c4b983590189 0xe442c5805480c7 0x18c0278f5906b2 0x1ac3ac404f836a) (w 0x1ff4027896712da 0x124105872b0762 0xfc000801500ba 0x16a00bc043002e))) (q (q (w 0x1d5400b802900be 0x16a01fc01b0762 0x5c00d803f022e 0xa403f801a8087) (w 0x133427385f48093 0xd4c13d86cb0fd2 0x22bc4b1895106aa 0xc4c6f984af0b0e)) (q (w 0x5c2dd80150c6a 0xec43f687a50eaa 0x6c02180290092 0x20dc25085b28053) (w 0x8c25789e7038a 0x6c01489a5007e 0x1d5400b80110086 0x600080150762)))) (q (q (q (w 0x8e008804d0075 0xd64189812f00b5 0x1d04023802300b2 0x5410580010036) (w 0x29bc2f44015802e 0x11403680168047 0x6c00a80010626 0x12447994001802e)) (q (w 0x5e25c853a802b 0x185a00dc0010179 0x1244052402987b6 0x6410888e28077) (w 0x6c008800111a2 0x161c139801c807f 0x208468988e6803b 0x233c1d88755003a))) (q (q (w 0x6c000801111a2 0x760008019007e 0x6fa01fc3591409 0x2fe476a872b06a6) (w 0xfa021c2830416 0x104c07188e70a82 0x44468801b01de 0x3b040008505119e)) (q (w 0x3b0201fc0010a0a 0x141400d803f075e 0x446c8001003a 0x118c30d88e6807f) (w 0x16ec0218bcb11c6 0x220c467801111a2 0x400e850511b6 0x38b400e805b0036)))))) (q (q (q (q (q (w 0xfc00d800111b2 0x12441398076803b 0xd5c5fc88e30cd2 0x2344467803710c6) (w 0x7400d80010022 0x1b3a00ec0010032 0x400c403f9df6 0x11623887488087)) (q (w 0x11e46887bb119d 0x1264918f9f0d55 0x1241e58f3d186d 0x440234049867a) (w 0x18bc48740478002 0x71c0b58844809f 0x2cfc3358b1480ab 0x1663158a4706b2))) (q (q (w 0x239a02ec4650a21 0x1e6c507857300b2 0x23541d887fd0eaa 0x234446c801b003a) (w 0x233c44188db0022 0x10e02180470002 0x12cc292807d089d 0xf2c37e84f30706)) (q (w 0x2844623857314fa 0xec430c84510f4a 0x235446d888311ae 0x11e00088d9003a) (w 0x29f447383cb0c89 0x235402180470a46 0x446c801b003a 0x4446888df0c06)))) (q (q (q (w 0x16a008c001119e 0x400c80110086 0x642008c32b0003 0x1b9c320857b013e) (w 0x410c80990826 0x4209857b0b42 0x761a8822e8037 0x2bba021cc0d0001)) (q (w 0x2f7c1a7846d0eae 0xb3400040478002 0x17e1b9800080b3 0x2031c2150001) (w 0x147c00040658432 0x1be09a800080db 0x203cc1310001 0x4b4000407b8246))) (q (q (w 0x1fe1bb800080fb 0x2040c3470001 0xd34000408b8696 0x25e1a48000811b) (w 0x2052c34f0001 0x85c00040a98242 0x2be1ba8000815b 0x2058c2cf0001)) (q (w 0xdec00040b38426 0x2ee1a08000816f 0x2060ca970001 0x2ffc00040c39626) (w 0x3364098000818b 0x206bcc670001 0xcbc00040d98892 0x38e548800081c3))))) (q (q (q (q (w 0x2073c2d30001 0x33ac00040eb87e2 0x3e60088d2681df 0x207dccab0001) (w 0x54c0004101898e 0x43e5c78000820f 0x2089ce110001 0x396400041178af2)) (q (w 0x47609c80008237 0x2090c5c10001 0x398c0004123977e 0x4a624c8000824b) (w 0x2095cf650001 0x1734000412d9cfe 0x4c62ed8000825f 0x209ac68d0001))) (q (q (w 0x184c00041398c0e 0x4f658b80008277 0x20a0cb810001 0x13ec00041439f26) (w 0x5262e38000828b 0x20a6cdf90001 0x57c000414f8a72 0x54e5ce800082a3)) (q (w 0x20abcb2f0001 0x26d400041598e2e 0x57e5fe800082bb 0x20b0c5610001) (w 0x4dc000416b8846 0x5c63088000826f 0x20b9c69d0001 0x26400040038006)))) (q (q (q (w 0x5d628d80008133 0x20bbc5b50001 0x9f400041798cca 0x5fe5ef800082fb) (w 0x20c1cb8b0001 0x41400041898d5e 0x62e3588000820b 0x20c9c1a50001)) (q (w 0xbc00041959ce2 0x6964c48000805f 0x205ac0b50001 0x1b340004127824e) (w 0x61348000834f 0x24a0d4c0111db9 0x111c00640118022 0x12fc0b5400d820e))) (q (q (w 0x18e4049c18900da 0x2a40b884690532 0x2f5443140ad815a 0xd430b410791ce) (w 0x3201ac09f0cfe 0x5fc052818f013e 0x2d54080400d81ce 0xc4c3af814e8313)) (q (w 0x239c489814f8416 0x53e0a789028357 0x26422e8b470051 0x26c00041b18142) (w 0x8220d9c6b90006 0x5ac03684dd04e6 0x136c056822b0c92 0x6cc2d187b9001a))))))) (q (q (q (q (q (q (w 0x60a056ca4500de 0x4842ba809b031a 0x150407b853b01c6 0x12f44ed85a50882) (w 0x1bc0d980ad00de 0x299411b40e3948a 0x24941e588d90be2 0x2b407181219292)) (q (w 0x66402182c6815b 0x145c0c68a2d032e 0x5946ae809b05de 0x2b403382650bc2) (w 0x10e522806f0366 0x5f422381c90aed 0x19e050806508ae 0x2b60a785890355))) (q (q (w 0x2b44828a830db5 0x6240c8809b02ee 0x1f425d827300ce 0x2f403286b90366) (w 0x8ea033c043148a 0x1e844008e0f007a 0x1dec22885a508c6 0x136c03d811115a6)) (q (w 0x117405080290066 0xce02180670132 0x2f401985af0105 0x264014803504e6) (w 0xa603380430142 0xae47b98487012d 0xfd407b84eb09f2 0x311c04d816913b6)))) (q (q (q (w 0x12bc3e9403388a2 0xcc0c583510a0a 0xc9405a8755148a 0x19c01483b10f4a) (w 0x276c2d240338086 0x2f4019807b15a6 0xa601481210086 0x45403680cd1c69)) (q (w 0x17840b285990136 0x29a019c029148a 0x69a01ac1b102fa 0x1ed4448403d82fa) (w 0x1e408881230182 0x196401c406780fa 0x1e8427480670062 0x1ec569811108a2))) (q (q (w 0xf4010808f02ce 0x38d40478167006a 0xa4021803300f6 0x28401a81668043) (w 0x844a483290063 0x8602180290032 0xa61df87e50731 0xa200bc55b002d)) (q (w 0x168c049840d013e 0x5c3dc801b001a 0x14bc2de400d8042 0x14ac0c94017821e) (w 0x9142b3817902ea 0xc016826b07fe 0x4ec09c817f002e 0x601080650002))))) (q (q (q (q (w 0x10ec6e281e904dd 0x239c04288e28007 0x39a440c401791c2 0x370c11e80fd143a) (w 0x6e1d887ed047a 0x58c0b2809b0205 0x400684bd0053 0xc4000c06f148a)) (q (w 0x26c0be8166801b 0x40403e802d8322 0x452286b90366 0x357c79a4033801a) (w 0x10201ac5e1025a 0x2c406f8bc70b72 0x3bc0b180291e6a 0x370c47140298bc2))) (q (q (w 0x8d47b9814a807b 0x25c1a88041872e 0x6c01e83010572 0x1d7c3a087ed07ea) (w 0x114410583b1188e 0x401080350bc2 0x311c020401b801a 0xfd4105875f08a2)) (q (w 0x4a404d8628806b 0x3401a40418316 0xd4401980b5017a 0x6e522801b0082) (w 0x2ac6a480271035 0x3cd4047853d0236 0xf7c3a940359abe 0x2112020c83d1b1e)))) (q (q (q (w 0x1ad4485890f092e 0x1d7c37084dd04e6 0x1fb41fa803d0416 0xf41c580410762) (w 0xec43f6803507ea 0x1ec00680010042 0x600d807d00f2 0xa01ec0411121)) (q (w 0x26c03486db04e6 0x1e42288c47007a 0xfd405e810500fa 0xcc00d8001016a) (w 0x12c0344001801a 0x39c0148263016a 0x311c45281410092 0x26c67a813b08a2))) (q (q (w 0x16640b1816501ee 0x400c802104ca 0x3601681008007 0x10bc55e86fb05e5) (w 0x13747d3827308c6 0x1a43a381c7175e 0x8401a838b07ea 0x26c1d887ed00f6)) (q (w 0x6401e86e1004e 0x1f40068451188e 0x1bc000803100f2 0x71c034401b8006) (w 0x311c00d80b5009a 0x1ec00c802108a2 0xc403c807d001a 0x6000800300de)))))) (q (q (q (q (q (w 0xe05782930749 0x360a280b7056d 0x5a00dc4c10a75 0x22c1a8830b095e) (w 0x8608388d8802f 0x16a014c05b0001 0x4054802d805e 0xa4c05786668063)) (q (w 0xc436e8029005e 0xbc0b840298002 0xa600080290346 0x6742f0800d0115) (w 0x28420b808a801b 0x9142e9826a8067 0xc40178175026a 0x1d5400b40358002))) (q (q (w 0xc401480350762 0x4ec0e3830a802f 0x16640458cf506a2 0x3400b85e102c6) (w 0xc435f8029005e 0x36000805b0002 0x400681a30059 0x2a435f8198801b)) (q (w 0x5e03e80790002 0x36000800d005a 0xba014c08f022d 0x1c04133402d83c2) (w 0xfd40458351016e 0x2a4019802d008e 0x71c133402d805e 0x33d41a880b70306)))) (q (q (q (w 0xc01681630116 0x4fc00b80290342 0xbc0d1819d0152 0x402d800d0002) (w 0x1acc7a7825a8003 0x22546ea8eec8007 0x19e2006cc051162 0x290412d4017836a)) (q (w 0x30c1d140298c32 0x1cc014402d80be 0x6143c8888a805f 0x240c2c489048063) (w 0x250c709885a8067 0xc645378396806b 0x10602e827504f6 0x2112019c0331225))) (q (q (w 0x2cc11040438866 0x1261568654808f 0x28a025c18d02b1 0x1360b281630056) (w 0x17600080a31a79 0x22c0ab81f7005d 0x134000402f86a2 0x1b60fb82f480cb)) (q (w 0x88a032c15100c9 0x4bc0ac82d50346 0x2240b24083800e 0xbe0178670810b) (w 0x22e0c6818f0119 0xfe482803f1205 0x2a0a046c07b04a5 0x1162f28ed5008a))))) (q (q (q (q (w 0x1b6c13a89910539 0x1144a68dcd0ae6 0x43406785e50b76 0xec43f68451141e) (w 0x4105872b0062 0x10e02188d08063 0x2a2404585ed01d9 0x4021853106a2)) (q (w 0x110451a40458062 0x23e2288c47120a 0xd4449f82b902bd 0x23c2988ed508fa) (w 0x3dc4ed83f50172 0x4018804505ce 0x27744c885a48063 0x1ec01f85ed129a))) (q (q (w 0x4018811100de 0x1dbc5e089508063 0x4f41fe854101a2 0x12c06f89db02a6) (w 0x40a1811d06a2 0x58c0b2802b00e6 0x1072022c031011a 0x3dc02285f113b6)) (q (w 0xc4046801902c6 0x1144c8863c808b 0xc4046816501ea 0x1160a8804a8063) (w 0x23e0ac8af30095 0x4f41a880e502bd 0x1d7c2a08a1d072e 0xfd410585a50882)))) (q (q (q (w 0x276c1a1808f13b6 0xc74255813c811f 0x10cc42640938a82 0x1102047c08f11b2) (w 0x2661bc80f713b6 0x24cc41b8dbf028d 0xfd4030409b9c1e 0x1c941fe80990136)) (q (w 0x2660478001000e 0x26404fc9db0685 0x2a0c03089508133 0x740a640618132) (w 0x20dc11c8828803b 0x5a414080911056 0x1d44019801d005e 0x11408485f10fc6))) (q (q (w 0x18401886350002 0x760308a3b0bee 0x4ba017ccf5025d 0x2e081800b01ba) (w 0x7404780050105 0x32c436401d8002 0x1b3c49a88931286 0x17c43f1875115a6)) (q (w 0x1bc03d8111007e 0x124234401d803a 0x9dc093849f0bd6 0x94c0a980630c1a) (w 0x13467a80df0306 0xc40008133008a 0x740b181650056 0x127c2f74033813e))))))))) (q (q (q (q (q (q (q (w 0xab40a982770c1a 0xfc1538154807f 0x94c1c2812708d2 0x7dc0c6801901be) (w 0x7d40268cf5014a 0x401985a102ba 0x59401580730062 0x130a018c01d02c6)) (q (w 0xce04f8149023a 0x23400081650062 0x3d40b24031803a 0x74018803f811a) (w 0xfec0f380c6803b 0xaa41dc83d90946 0x31400780710ada 0x37402f8bb5027a))) (q (q (w 0x3840b180ef01be 0x26c4a84031825a 0x36940a983fd1782 0x28c04b8d1506a2) (w 0x4b40a8803100ba 0x740008045013e 0x54c1b680a48063 0xb406f80dd001e)) (q (w 0x27c01880e102c6 0xb6522801d008a 0xc61578a4b074d 0x407580470095) (w 0xb400e809f008f 0x1240a4809e8093 0x132016c001005a 0x40168005010a)))) (q (q (q (w 0x14037809e800b 0x3cb403f808a800b 0x122c2e885a0805b 0x104c39b83b705b2) (w 0xbb41bf88d88093 0x1244ed8ad308a2 0x12600e812d000a 0xb456980531459)) (q (w 0x145448049008e 0xbc44a8402d803a 0x276c01085a51492 0x1e9409680d91b4a) (w 0x12400083b10fda 0x2a24041801d005a 0x1600280010092 0x21b442585071335))) (q (q (w 0x1b3c3d289351286 0x1bc03d8ad30762 0x17ea002c0050222 0x37c1a88da51782) (w 0xac022812d01de 0x1400e816302ca 0x860b280010066 0x1fc07884350225)) (q (w 0x326c67a88a50536 0x594015802109c6 0x76002801d02c6 0x1ec03c8a7701f1) (w 0x5bc425402180fa 0x24d2016c6cf10da 0x2b4c088802d0d9e 0x1400e806f00f6))))) (q (q (q (q (w 0x2e241598b22800b 0xa200eca45033e 0x10cc425402d92fa 0xf0c7cf403391ae) (w 0x97c3a880330172 0x17c450a872b0fc6 0x6c26284510416 0x31c231849d0822)) (q (w 0xe9c5d781f100e2 0x3dc0008c9b0552 0x324096815100e6 0x3bc02f800f01be) (w 0x594015804501c2 0x2062023c00502c6 0x11441428c471c26 0x124407680330052))) (q (q (w 0x10840c08d5f1e66 0x37405281f7008e 0x3dc0008045025a 0x58c0b2802b00e6) (w 0xac000800b000a 0x72005c16302ca 0x1c41c4860d093a 0x245c08c853f0036)) (q (w 0x29403180ef0002 0x37c0028ba719ea 0x58c0b2802b114a 0xa0c014401b8016) (w 0x49c240401d8f0a 0x128403b82ad001e 0x18c00d811f003a 0x405288a503ee)))) (q (q (q (w 0x145d38cf500e6 0x2c0b181650056 0x45d38cf5025e 0x3e0b181650056) (w 0x1834326401b80ca 0x3ccc1f683f7091a 0x7dc0168491140e 0x6c2718cf5014a)) (q (w 0xac03980050002 0x3c005816302ca 0xac59280a28017 0x40b2800f02c6) (w 0x594015802e801f 0x2c00784e302c6 0xe24040400b8002 0x63c0cc818d0336))) (q (q (w 0x2c03e807b00f2 0x6440c68cd4801f 0x2c037807d00f2 0x48c13880fa8037) (w 0x10a00ec07d00f2 0x1ec02a897d0db6 0x19c514402987ea 0xb603e80790ed6)) (q (w 0x2122017c1ef0069 0xc8c05c87e718e2 0x15042c884fd003e 0x12c46da86cf1ed6) (w 0x1e843f187510066 0x131422885f1188e 0x4c00fcbaf0732 0x146af81110036)))))) (q (q (q (q (q (w 0x6e005807b00de 0x146af8111003d 0x6c016801300f6 0x30fa00dc00b00de) (w 0x65c095800d056a 0x1f403d80790332 0x1bc00083b10ffa 0x11fc014401f8016)) (q (w 0x6c00580050002 0x3c67e8a448053 0x6c00280290922 0x114445e8032801f) (w 0x16842e8846107fa 0x34fc05d8371013a 0x1e408880010d46 0x1ec03780f300fa))) (q (q (w 0x14007801b0016 0x357c00a801a8053 0x2c03d806f000a 0x3dc0178032802b) (w 0x11445a78c470f42 0x1a8c014805f003e 0x3c079801505be 0x1ec08880050002)) (q (w 0x1600d800b00de 0x2364420804111cd 0x2fec431400b91b6 0x1a2007c8e7006e) (w 0x56422890b052e 0x6e3df83690021 0x4c200fc00500b5 0x1ec5d388a5000e)))) (q (q (q (w 0x1400082531342 0x402d8014800f 0x200ac8d1000a 0x96002805b004a) (w 0x1f544a883110035 0x225c4a2884d11b2 0x4200dc0050002 0x464298369036a)) (q (w 0x1c04427883b10b6 0xf9c1e580da8053 0x442689251292 0x24c299402f800a) (w 0xfd400a802f01a6 0xec43d285f713b6 0x148c00f8451188e 0x235400586da805f))) (q (q (w 0x5401780191106 0xec43d2875507ea 0x197c4b6400b8002 0x134434d82e50a86) (w 0x1bf413a84070856 0x6c3bd85d702b6 0xec43d287010db6 0x6e00085f10f8e)) (q (w 0xe1414a817b0eed 0x276c1fa80150036 0x400f820b0e82 0x6400d402f8016) (w 0x5400f800b005e 0x50a005c9db07ea 0x2c003870106a2 0x6a017c01507ea))))) (q (q (q (q (w 0x2c003802f00b6 0x5400283f513b6 0x2e0428f7e800f 0xc0c09281b505e5) (w 0x82c380874106a2 0x8d200dc00101fa 0x213c41d885b0022 0x14000805b0036)) (q (w 0x17e2008c3f5002a 0x3f443a886b0796 0x11141a8812502da 0x3f41d883ab0eaa) (w 0x1f1c6e3401b8002 0x215c42985f10bba 0xfd400a801b1092 0x8c217401b8002))) (q (q (w 0x25b4035815b07c2 0x6d428680570d02 0x1d040c38303035a 0xec410585a70fda) (w 0xfd4003801501fa 0x6e00d86350002 0x59c0e380890039 0xc0c07b81a502c6)) (q (w 0x214c10581b50e82 0x4008805b0036 0x461fa8015000a 0x4400c880d001d) (w 0x1e003801507ea 0x3b4027807b1149 0x59411f858e801f 0x46037818302be)))) (q (q (q (w 0x211200ac24907cd 0x6a200dc8d1004a 0x254c44f805101aa 0x5407e850d0b92) (w 0x9ec01480050002 0xfd438086db04ea 0x7c000801b000a 0xdac0ca8862803b)) (q (w 0x239c35487011042 0x41fa801b003a 0x11fc0e3401d800e 0xa0c2178351024a) (w 0xfc00d8001001e 0x3e00383f5003a 0x244139868500e9 0xec248807700e6))) (q (q (w 0x6c00c8001001e 0x7c003801d007e 0x4405888a4800f 0x3e002800100de) (w 0x10842dc81370015 0x1bc0b085150286 0x46002805b0002 0x5642680151291)) (q (w 0x54235806f035d 0x4b400089db003e 0xac098401b800e 0x40b18165164a) (w 0xaa46a4401d800a 0xf0c36b89528047 0x128412f80c90716 0x108440e80730016))))))) (q (q (q (q (q (w 0x25b2005c46302ca 0xc1c00b83ab0d12 0x17c0b983a303ee 0x9cc154800905ae) (w 0x59c07b80271a92 0xe2c08d80890a86 0x118c002812d1e6a 0x2ebc1cc84c51e66)) (q (w 0xec43f687d1000e 0x7c00085f10f8e 0x5cc139806c802f 0x140008b59074a) (w 0x153c0744025800e 0x214c4a9887512da 0x61c0da8029939e 0x3dc40e84eb0606))) (q (q (w 0x17c450c83b10df2 0xa457c402b8026 0xf0c4254029836a 0x3f407f884f1092) (w 0x1cc12f80290606 0xe9c183802b02ce 0x17c00481cf0556 0x35c250802506a2)) (q (w 0x1f401e8013002e 0x2844005811100f2 0x1be43f68a191482 0x41d885f10c32) (w 0x13147998463003e 0x4b40088d5f0732 0xa005c007175e 0x1cc229861503ee)))) (q (q (q (w 0x1a2442b40038002 0xc5c186883b10b6 0xac18383a704e6 0x206c0888009039e) (w 0x2904001816502ce 0xd4402f80af0fa2 0x1d0c35183b10c32 0x1314005810b01e6)) (q (w 0x357c799839908c6 0x2ebc09680010022 0xe9a001c01f000e 0x5cc00482ab04da) (w 0xb400b80d70446 0x357c03c801f0002 0x4b4001801d00de 0x32005c007000a))) (q (q (w 0x1bc03c812b032e 0x2bc006cb4900fa 0x3cc351835100be 0x107c3fe800b0742) (w 0x7403c806f0762 0x6c5d7801f0006 0x4e003812d0002 0x236447385071831)) (q (w 0x4b400988631082 0x3d1c2264017800e 0x1b8c2318a1101ee 0xf2c6af8f330c32) (w 0x4400e401b899e 0x4b446a801b00de 0x1c00988df002e 0xec41f7401b803e))))) (q (q (q (q (w 0x357c4718f330bba 0x5c09680110216 0x133c00d801f11be 0x2302008c013000e) (w 0x1f443fe861d012a 0x23841d083b111c6 0x239c00d84cf0022 0x4c00b801f11be)) (q (w 0x3140b54011800e 0x22940b180b101be 0x2b4c01c401380de 0x140c307850a802f) (w 0xaa4788805902e6 0x9c230848f017e 0x8466f8b3300e2 0x326c115899300fa))) (q (q (w 0x5c271880f0122 0x40f68e350236 0x1c0088013025a 0x5200bc01f000a) (w 0xc462684630496 0x2b4c00f80190002 0x276c002812d0026 0x4e00380170022)) (q (w 0x40098e350029 0x1c008812d0032 0x4400c8003003e 0x8a007c00f0007) (w 0x840b98009004e 0x203c0488c9b0446 0xa6c001800109c6 0x440038005025a)))) (q (q (w 0x3f40b78550800b 0x540028f1d010e 0x64000811b13b6 0x4b414d801f001e) (w 0x32002c011000e 0xd4402f80af0ffa 0xe8420f86a30762 0x745d784e301e6)) (q (w 0x3c002800b003e 0x4400c812d0006 0x1000e 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h43 h55 h59 h60 h61 h76 h79 h80 h91 h95 h97 h107 h111 h123 h124 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546963 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1037,Z1866,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R Z322 u15 15),Z3982,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1190,Z2032,Z3001⟩,⟨⟨(R u43 Z532 43),Z4067,(R u43 Z532 43),(R u43 Z532 43)⟩,(R (R Z1364 u31 31) u59 59),(R u60 (R u43 Z2226 43) 60),Z3471⟩,⟨(R Z801 u15 15),(R Z1548 u126 126),Z2453,Z3686⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3901 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1071,(R Z1904 u97 97),Z2762⟩,⟨⟨(R u79 Z346 79),Z4006,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1217,Z2057,(R Z3200 u61 61)⟩,⟨⟨(R u79 Z646 79),(R Z4101 u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u60 Z1413 60),(R (R (R Z2274 u76 76) u107 107) u124 124),Z3536⟩,⟨(R u82 Z909 82),(R (R Z1654 u95 95) u128 128),Z2525,Z3739⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z3923 u76 76) u91 91),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1108 82),(R u98 Z1949 98),(R Z2883 u55 55)⟩,⟨⟨(R Z401 u80 80),Z4026,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1247,(R (R Z2112 u97 97) u107 107),Z3319⟩,⟨⟨Z675,Z4130,Z675,Z675⟩,Z1481,Z2329,Z3579⟩,⟨Z949,(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3943,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1156,(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),(R Z4045 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1302 18),(R u98 Z2163 98),Z3384⟩,⟨⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z4148,(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,Z1509,Z2362,Z3620⟩,⟨Z995,(R u34 Z1802 34),(R u60 Z2655 60),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1046,Z1875,Z2732⟩,⟨⟨(R u79 Z331 79),Z3986,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1199,Z2041,(R u60 Z3085 60)⟩,⟨⟨Z574,Z4072,Z574,Z574⟩,Z1395,(R u60 (R u43 Z2231 43) 60),Z3493⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1552 u126 126),Z2460,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3908,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u34 Z1911 34),Z2776⟩,⟨⟨Z359,Z4010,Z359,Z359⟩,Z1225,Z2063,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨Z651,Z4107,Z651,Z651⟩,(R (R (R Z1445 u76 76) u91 91) u124 124),(R Z2297 u61 61),Z3542⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1658 u80 80) u128 128),Z2541,Z3760⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3928 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),(R Z1979 u55 55),Z2901⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,Z1260,(R u34 Z2122 34),Z3327⟩,⟨⟨Z694,Z4135,Z694,Z694⟩,(R (R Z1496 u95 95) u125 125),Z2333,Z3594⟩,⟨Z966,(R u43 Z1754 43),Z2624,Z3806⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3947,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1176 u95 95),Z2015,(R u123 Z2952 123)⟩,⟨⟨Z460,Z4050,Z460,Z460⟩,(R u82 Z1316 82),(R u43 Z2177 43),Z3413⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z4154,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,Z1515,(R Z2376 u126 126),Z3637⟩,⟨(R u82 Z1000 82),Z1824,Z2670,Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3883,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1053,Z1886,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u79 Z335 79),Z3994,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1205,Z2045,(R u60 (R Z3093 u59 59) 60)⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,Z1400,Z2236,Z3500⟩,⟨(R u82 (R u65 Z866 65) 82),Z1623,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),(R u34 Z1922 34),(R Z2804 u126 126)⟩,⟨⟨Z372,(R Z4016 u126 126),Z372,Z372⟩,Z1229,(R u43 Z2076 43),(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨(R u79 Z658 79),Z4111,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1455,Z2307,Z3559⟩,⟨Z926,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3773⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3933 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1129,Z1985,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4035 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1282 u91 91),(R u34 Z2134 34),Z3335⟩,⟨⟨Z717,(R Z4140 u126 126),Z717,Z717⟩,Z1500,Z2341,Z3604⟩,⟨(R u18 Z971 18),Z1769,(R u123 Z2634 123),Z3826⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3953,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2019,(R Z2963 u125 125)⟩,⟨⟨Z491,Z4057,Z491,Z491⟩,(R u82 Z1329 82),(R u43 Z2188 43),Z3434⟩,⟨⟨Z791,Z4159,Z791,Z791⟩,Z1521,(R u63 (R u43 Z2388 43) 63),Z3644⟩,⟨(R u82 Z1010 82),(R u98 Z1829 98),(R Z2695 u124 124),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3895 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,Z1898,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z342,Z4000,Z342,Z342⟩,Z1213,Z2052,Z3195⟩,⟨⟨Z637,Z4085,Z637,Z637⟩,Z1406,(R u60 Z2242 60),Z3521⟩,⟨(R u82 Z902 82),(R Z1630 u31 31),Z2499,Z3724⟩⟩,⟨⟨⟨Z158,(R Z3918 u76 76),Z158,Z158⟩,(R u18 Z1094 18),(R u98 Z1942 98),Z2872⟩,⟨⟨Z383,Z4020,Z383,Z383⟩,Z1235,Z2096,(R u63 Z3273 63)⟩,⟨⟨Z664,Z4126,Z664,Z664⟩,(R (R Z1471 u31 31) u61 61),(R Z2324 u111 111),Z3574⟩,⟨Z937,(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3789⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3937 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),Z2922⟩,⟨⟨(R u65 Z440 65),(R Z4041 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1290 18),(R u98 Z2154 98),Z3349⟩,⟨⟨(R Z721 u80 80),Z4144,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1504,Z2349,Z3616⟩,⟨(R u18 Z981 18),(R (R Z1794 u97 97) u107 107),(R Z2643 u119 119),Z3830⟩⟩,⟨⟨⟨Z307,Z3957,Z307,Z307⟩,Z1186,Z2026,Z2971⟩,⟨⟨(R u43 Z516 43),Z4061,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1343,(R (R u43 Z2195 43) u59 59),Z3451⟩,⟨⟨Z795,(R Z4166 u126 126),Z795,Z795⟩,Z1532,(R u63 (R u43 Z2399 43) 63),Z3680⟩,⟨Z1025,(R u98 Z1840 98),Z2706,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3876,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,Z1867,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u79 Z328 79),(R Z3983 u91 91),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1191,Z2033,(R (R Z3017 u124 124) u126 126)⟩,⟨⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z4069,(R (R (R Z562 u76 76) u91 91) u107 107),(R (R (R Z562 u76 76) u91 91) u107 107)⟩,(R (R Z1366 u31 31) u59 59),(R u43 Z2228 43),Z3488⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1549 u126 126),Z2456,Z3688⟩⟩,⟨⟨⟨Z113,Z3902,Z113,Z113⟩,Z1072,Z1905,Z2767⟩,⟨⟨Z349,Z4007,Z349,Z349⟩,Z1218,Z2058,(R Z3201 u61 61)⟩,⟨⟨(R u79 Z647 79),Z4104,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u60 Z1414 60),Z2276,Z3538⟩,⟨(R u82 Z910 82),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2537 u97 97),Z3756⟩⟩,⟨⟨⟨Z194,(R Z3924 u76 76),Z194,Z194⟩,(R u82 Z1109 82),Z1958,(R Z2884 u55 55)⟩,⟨⟨(R Z403 u80 80),Z4027,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1248,(R (R Z2114 u97 97) u107 107),Z3323⟩,⟨⟨Z687,(R Z4132 u126 126),Z687,Z687⟩,Z1490,Z2330,Z3589⟩,⟨Z950,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨Z249,(R Z3944 u91 91),Z249,Z249⟩,Z1158,Z2011,(R u123 Z2940 123)⟩,⟨⟨(R u65 Z450 65),(R Z4046 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1303 18),(R u43 Z2171 43),Z3395⟩,⟨⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z4151 u126 126),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,Z1510,Z2364,Z3632⟩,⟨(R u82 Z997 82),(R u34 Z1810 34),(R u60 Z2656 60),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1048,Z1877,Z2733⟩,⟨⟨Z332,Z3987,Z332,Z332⟩,Z1200,Z2042,(R u60 Z3086 60)⟩,⟨⟨Z588,Z4073,Z588,Z588⟩,Z1397,(R u43 Z2232 43),Z3495⟩,⟨(R u82 (R u65 Z859 65) 82),Z1606,Z2472,Z3699⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3909,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1077 18),(R u34 Z1916 34),Z2778⟩,⟨⟨Z360,Z4011,Z360,Z360⟩,Z1226,Z2064,(R u63 Z3266 63)⟩,⟨⟨Z654,Z4108,Z654,Z654⟩,Z1447,(R Z2299 u61 61),Z3543⟩,⟨Z917,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3762⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3930 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),(R Z1982 u55 55),Z2904⟩,⟨⟨(R u1 Z414 1),Z4031,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1267,(R u34 Z2125 34),Z3328⟩,⟨⟨Z695,Z4136,Z695,Z695⟩,(R (R Z1497 u95 95) u125 125),Z2335,Z3595⟩,⟨(R Z967 u91 91),(R u43 Z1763 43),(R u123 Z2628 123),Z3813⟩⟩,⟨⟨⟨Z275,Z3949,Z275,Z275⟩,(R (R Z1177 u95 95) u119 119),Z2016,(R u123 Z2953 123)⟩,⟨⟨Z471,Z4053,Z471,Z471⟩,(R u82 Z1319 82),(R u43 Z2179 43),Z3415⟩,⟨⟨Z788,Z4155,Z788,Z788⟩,Z1516,(R Z2380 u126 126),Z3639⟩,⟨(R u82 Z1007 82),(R u98 Z1826 98),Z2679,Z3854⟩⟩⟩,⟨⟨⟨⟨Z88,Z3884,Z88,Z88⟩,Z1057,Z1892,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z336,Z3997,Z336,Z336⟩,Z1210,Z2046,(R u60 (R Z3094 u59 59) 60)⟩,⟨⟨Z624,(R Z4078 u126 126),Z624,Z624⟩,(R u60 Z1401 60),(R u60 Z2239 60),Z3503⟩,⟨(R u18 Z890 18),Z1626,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3914,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),(R u98 Z1932 98),(R Z2805 u126 126)⟩,⟨⟨Z373,(R Z4017 u91 91),Z373,Z373⟩,Z1230,(R u43 Z2077 43),(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨(R u79 Z659 79),(R Z4113 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1464,Z2311,Z3560⟩,⟨Z934,(R u34 Z1719 34),(R u98 (R u82 Z2577 82) 98),Z3774⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3934 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1130,Z1988,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4036 u91 91),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1283 u91 91),(R u98 Z2145 98),Z3337⟩,⟨⟨(R Z718 u80 80),Z4141,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1501,Z2343,Z3613⟩,⟨(R u18 Z972 18),Z1778,(R u123 Z2635 123),Z3827⟩⟩,⟨⟨⟨Z300,Z3954,Z300,Z300⟩,Z1182,Z2020,Z2965⟩,⟨⟨Z492,Z4058,Z492,Z492⟩,(R u82 Z1331 82),(R (R u43 Z2191 43) u59 59),Z3437⟩,⟨⟨Z792,(R Z4161 u126 126),Z792,Z792⟩,Z1527,(R u63 Z2390 63),Z3654⟩,⟨(R u82 Z1011 82),(R u98 Z1836 98),(R Z2697 u124 124),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3896,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,(R Z1900 u97 97),Z2753⟩,⟨⟨(R u79 Z343 79),Z4002,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1214,Z2054,Z3196⟩,⟨⟨Z638,Z4088,Z638,Z638⟩,(R u60 Z1407 60),(R u60 Z2243 60),Z3524⟩,⟨(R u82 Z903 82),(R Z1631 u31 31),Z2511,Z3733⟩⟩,⟨⟨⟨Z159,(R Z3920 u76 76),Z159,Z159⟩,Z1100,(R u98 Z1943 98),Z2878⟩,⟨⟨Z389,Z4022,Z389,Z389⟩,Z1236,Z2097,(R u63 Z3274 63)⟩,⟨⟨Z669,Z4127,Z669,Z669⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨Z938,(R u98 Z1737 98),Z2594,Z3791⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3939 u76 76) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2006 u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),(R Z4042 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),(R u98 Z2157 98),Z3352⟩,⟨⟨Z722,Z4145,Z722,Z722⟩,Z1506,Z2356,Z3617⟩,⟨(R u18 Z983 18),(R (R Z1796 u97 97) u107 107),Z2647,Z3831⟩⟩,⟨⟨⟨Z310,Z3958,Z310,Z310⟩,Z1187,Z2028,(R u60 Z2977 60)⟩,⟨⟨(R u43 Z521 43),Z4062,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1344,(R (R u43 Z2196 43) u59 59),Z3452⟩,⟨Z796,Z1534,Z2435,Z3682⟩,⟨Z1026,(R u98 Z1841 98),Z2707,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,Z1868,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z329,(R Z3984 u91 91),Z329,Z329⟩,Z1192,Z2039,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z568,Z4070,Z568,Z568⟩,(R (R Z1367 u31 31) u59 59),(R u60 (R u43 Z2229 43) 60),Z3489⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1550 u126 126),Z2458,Z3690⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3903,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1074,(R u34 Z1906 34),Z2768⟩,⟨⟨Z353,Z4008,Z353,Z353⟩,Z1222,Z2059,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z648 79),Z4105,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R (R Z1443 u76 76) u91 91) u124 124),Z2281,Z3539⟩,⟨(R u82 Z912 82),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2538 u97 97),Z3758⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3925 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1113 82),Z1962,Z2897⟩,⟨⟨(R Z404 u80 80),Z4028,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1251,Z2117,Z3324⟩,⟨⟨Z689,Z4133,Z689,Z689⟩,(R Z1494 u95 95),Z2331,Z3591⟩,⟨Z962,Z1746,(R (R Z2619 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨Z261,Z3945,Z261,Z261⟩,Z1161,Z2013,(R u123 Z2941 123)⟩,⟨⟨(R u65 Z452 65),(R Z4047 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1306 18),(R u43 Z2174 43),Z3399⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z4152 u126 126),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,Z1513,Z2368,Z3633⟩,⟨(R u82 Z998 82),(R u34 Z1811 34),(R u60 Z2664 60),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,Z1880,Z2736⟩,⟨⟨Z333,Z3988,Z333,Z333⟩,Z1201,Z2043,(R u60 Z3091 60)⟩,⟨⟨Z589,Z4074,Z589,Z589⟩,(R u60 Z1398 60),(R u60 (R u43 Z2233 43) 60),Z3496⟩,⟨(R u82 (R u65 Z862 65) 82),Z1618,(R (R Z2482 u111 111) u128 128),Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),(R u34 Z1917 34),Z2782⟩,⟨⟨Z361,Z4012,Z361,Z361⟩,Z1227,(R u43 Z2065 43),(R u63 Z3267 63)⟩,⟨⟨(R u79 Z656 79),Z4109,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1452,(R Z2300 u61 61),Z3546⟩,⟨Z922,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3763⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3931 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),(R Z1983 u55 55),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),(R Z4033 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,(R u34 Z2131 34),Z3331⟩,⟨⟨Z705,Z4137,Z705,Z705⟩,(R Z1498 u125 125),Z2337,Z3596⟩,⟨(R Z969 u91 91),(R u43 Z1764 43),(R u123 Z2629 123),Z3816⟩⟩,⟨⟨⟨Z288,Z3951,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),Z2017,(R u123 Z2954 123)⟩,⟨⟨Z472,Z4055,Z472,Z472⟩,(R u82 Z1325 82),(R u43 Z2183 43),Z3418⟩,⟨⟨Z789,(R Z4157 u126 126),Z789,Z789⟩,Z1519,(R Z2381 u126 126),Z3641⟩,⟨(R u82 Z1008 82),(R u98 Z1827 98),Z2680,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1058,Z1893,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u79 Z340 79),Z3998,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1211,Z2047,(R u60 (R Z3096 u59 59) 60)⟩,⟨⟨Z626,Z4079,Z626,Z626⟩,(R u60 Z1403 60),(R u60 Z2240 60),Z3505⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1628 u31 31),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3915,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1088 18),(R u98 Z1936 98),Z2859⟩,⟨⟨Z377,Z4018,Z377,Z377⟩,Z1231,(R u43 Z2080 43),(R u63 (R u60 Z3271 60) 63)⟩,⟨⟨(R u79 Z660 79),Z4124,(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z1469 u31 31) u61 61),Z2320,Z3564⟩,⟨Z935,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3784⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3935 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1135,Z1991,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4038 u91 91),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1285 u91 91),(R u98 Z2148 98),Z3339⟩,⟨⟨(R Z719 u80 80),Z4142,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1502,Z2345,Z3614⟩,⟨(R u18 Z973 18),Z1779,Z2636,Z3828⟩⟩,⟨⟨⟨Z303,Z3955,Z303,Z303⟩,Z1184,Z2021,(R u60 Z2966 60)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4059,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u82 Z1332 82),(R (R u43 Z2193 43) u59 59),Z3439⟩,⟨⟨Z793,Z4162,Z793,Z793⟩,Z1528,(R u63 (R u43 Z2394 43) 63),Z3665⟩,⟨(R u82 Z1012 82),(R u98 Z1837 98),(R Z2699 u124 124),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3899,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,(R Z1901 u97 97),Z2755⟩,⟨⟨(R u79 Z344 79),Z4004,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1215,Z2055,(R Z3198 u61 61)⟩,⟨⟨(R Z640 u15 15),Z4091,(R Z640 u15 15),(R Z640 u15 15)⟩,(R u60 Z1410 60),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3525⟩,⟨(R u82 Z906 82),Z1643,Z2512,Z3735⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3921 u76 76),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1103 82),(R u98 Z1944 98),(R Z2880 u55 55)⟩,⟨⟨Z395,Z4024,Z395,Z395⟩,Z1239,Z2100,Z3317⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,Z1478,(R (R Z2326 u111 111) u125 125),Z3577⟩,⟨Z940,(R u98 Z1739 98),Z2598,Z3793⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3941,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),(R Z4043 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),(R u98 Z2158 98),Z3353⟩,⟨⟨(R Z723 u80 80),Z4146,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1507,Z2357,Z3618⟩,⟨(R u18 Z985 18),Z1799,(R u60 Z2652 60),Z3832⟩⟩,⟨⟨⟨Z316,(R Z3960 u126 126),Z316,Z316⟩,Z1188,Z2030,(R u60 Z2978 60)⟩,⟨⟨(R u43 Z522 43),(R Z4064 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1349,Z2223,Z3456⟩,⟨Z797,Z1538,Z2448,Z3683⟩,⟨Z1027,Z1852,Z2710,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1044,Z1874,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z330,Z3985,Z330,Z330⟩,Z1197,Z2040,(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124)⟩,⟨⟨Z571,Z4071,Z571,Z571⟩,Z1394,(R u43 Z2230 43),Z3491⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1551 u126 126),Z2459,Z3691⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3906,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1075,(R u34 Z1910 34),Z2773⟩,⟨⟨Z357,Z4009,Z357,Z357⟩,Z1223,Z2060,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z650,Z4106,Z650,Z650⟩,(R (R (R Z1444 u76 76) u91 91) u124 124),Z2283,Z3540⟩,⟨(R u82 Z914 82),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2539 u97 97),Z3759⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3926 u76 76),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),Z1965,Z2898⟩,⟨⟨(R Z405 u80 80),Z4029,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1259,(R u34 Z2119 34),Z3325⟩,⟨⟨Z692,Z4134,Z692,Z692⟩,(R (R Z1495 u95 95) u125 125),Z2332,Z3593⟩,⟨(R Z964 u91 91),(R u43 Z1751 43),(R (R Z2620 u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨Z262,Z3946,Z262,Z262⟩,Z1167,Z2014,(R u123 Z2942 123)⟩,⟨⟨Z459,(R (R Z4049 u91 91) u126 126),Z459,Z459⟩,Z1311,(R u43 Z2175 43),Z3412⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z4153,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,Z1514,Z2370,Z3635⟩,⟨(R u82 Z999 82),(R u34 Z1815 34),(R u60 Z2665 60),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1052,Z1881,Z2745⟩,⟨⟨(R u79 Z334 79),Z3993,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1202,Z2044,(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨Z590,Z4075,Z590,Z590⟩,Z1399,(R u60 Z2235 60),Z3498⟩,⟨(R u82 (R u65 Z864 65) 82),Z1620,(R (R Z2483 u80 80) u111 111),Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3912,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1082 18),(R u34 Z1918 34),Z2783⟩,⟨⟨Z362,(R Z4015 u126 126),Z362,Z362⟩,Z1228,(R u43 Z2067 43),(R u63 Z3268 63)⟩,⟨⟨(R u79 Z657 79),Z4110,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1453,(R Z2302 u61 61),Z3553⟩,⟨Z924,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3765⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3932 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,(R Z1984 u55 55),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4034 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,(R u34 Z2132 34),Z3333⟩,⟨⟨Z707,Z4138,Z707,Z707⟩,(R (R Z1499 u95 95) u125 125),Z2339,Z3601⟩,⟨Z970,(R u43 Z1766 43),Z2630,Z3823⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3952,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2018,Z2958⟩,⟨⟨(R Z484 u2 2),Z4056,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1328 82),(R u43 Z2185 43),Z3432⟩,⟨⟨Z790,Z4158,Z790,Z790⟩,Z1520,(R u63 Z2385 63),Z3642⟩,⟨(R u82 Z1009 82),(R u98 Z1828 98),Z2692,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1063,Z1894,(R Z2751 u125 125)⟩,⟨⟨(R u79 Z341 79),Z3999,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1212,Z2051,Z3194⟩,⟨⟨Z628,Z4083,Z628,Z628⟩,(R u60 Z1404 60),Z2241,Z3515⟩,⟨(R u82 Z901 82),(R Z1629 u31 31),Z2488,Z3722⟩⟩,⟨⟨⟨Z146,(R Z3917 u126 126),Z146,Z146⟩,(R u18 Z1089 18),(R u98 Z1937 98),Z2871⟩,⟨⟨Z382,Z4019,Z382,Z382⟩,Z1234,Z2089,(R u63 Z3272 63)⟩,⟨⟨Z663,Z4125,Z663,Z663⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨Z936,(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3787⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3936 u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1141,Z1997,Z2912⟩,⟨⟨(R u65 Z434 65),(R Z4040 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u98 Z2152 98),Z3341⟩,⟨⟨(R Z720 u80 80),Z4143,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1503,Z2348,Z3615⟩,⟨(R u18 Z974 18),Z1791,(R u123 Z2640 123),Z3829⟩⟩,⟨⟨⟨Z306,Z3956,Z306,Z306⟩,Z1185,Z2025,(R u60 Z2969 60)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1337,(R (R u43 Z2194 43) u59 59),Z3441⟩,⟨⟨Z794,(R Z4164 u126 126),Z794,Z794⟩,Z1529,(R u63 Z2396 63),Z3670⟩,⟨Z1023,(R u98 Z1839 98),Z2700,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3900,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1070,(R Z1903 u97 97),Z2761⟩,⟨⟨Z345,Z4005,Z345,Z345⟩,Z1216,Z2056,(R Z3199 u61 61)⟩,⟨⟨(R u79 Z645 79),Z4097,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u60 Z1412 60),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3531⟩,⟨(R u82 Z907 82),(R (R Z1653 u80 80) u95 95),Z2513,Z3737⟩⟩,⟨⟨⟨Z186,(R Z3922 u76 76),Z186,Z186⟩,(R u82 Z1107 82),(R u98 Z1948 98),(R Z2881 u55 55)⟩,⟨⟨(R Z400 u80 80),Z4025,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1242,Z2109,Z3318⟩,⟨⟨Z674,Z4129,Z674,Z674⟩,Z1479,(R (R Z2328 u111 111) u125 125),Z3578⟩,⟨Z941,(R u98 Z1740 98),Z2604,Z3794⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3942,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),(R Z4044 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1299 18),(R u98 Z2160 98),Z3372⟩,⟨⟨(R u79 Z761 79),Z4147,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1508,Z2359,Z3619⟩,⟨(R u18 Z986 18),(R u34 Z1800 34),Z2653,Z3833⟩⟩,⟨⟨⟨Z319,Z3981,Z319,Z319⟩,Z1189,Z2031,Z2990⟩,⟨⟨(R u43 Z528 43),Z4065,(R u43 Z528 43),(R u43 Z528 43)⟩,(R (R Z1363 u31 31) u59 59),(R u43 Z2224 43),Z3470⟩,⟨(R Z798 u15 15),Z1540,Z2450,Z3684⟩,⟨Z1032,Z1854,Z2719,Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
