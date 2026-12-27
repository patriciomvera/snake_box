import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2082559 : Store4 := (node (node (node (node (node (lf 286731) (lf 3288703019) (lf 1744981) (lf 3277107)) (node (lf 3154239499) (lf 4094107701) (lf 16980353181) (lf 95667712540696)) (node (lf 1253401) (lf 68723570860077) (lf 15168258218) (lf 133052584837166)) (node (lf 434221) (lf 7047094345) (lf 136905641074869) (lf 16242221170))) (node (node (lf 4764917767) (lf 25841409253391) (lf 48934106488855) (lf 3162451)) (node (lf 360314359609655304) (lf 30790016974886) (lf 860261) (lf 100066027552796)) (node (lf 1946378259) (lf 139100906021037) (lf 9298240007367613317292) (lf 12482797626)) (node (lf 56628540203047) (lf 1663115) (lf 16712106216) (lf 56628540203047))) (node (node (lf 900812294115631238) (lf 62125695688745) (lf 53332287332377) (lf 3195245)) (node (lf 5570224147) (lf 66524279136297) (lf 1044962122311188646) (lf 12215148598)) (node (lf 51131384569883) (lf 35738222010417) (lf 1990771) (lf 131954281152576)) (node (lf 8486322024707362447522) (lf 14832738445) (lf 139104597409980) (lf 8486322024707362447522))) (node (node (lf 13624500363) (lf 102816619602099) (lf 1728715) (lf 100065222246416)) (node (lf 1237015) (lf 32989308600346) (lf 136904835915977) (lf 16241279011)) (node (lf 1745010702) (lf 1745097) (lf 68727597867123) (lf 16107044950)) (node (lf 1400875) (lf 62128917192781) (lf 3277077) (lf 1400875)))) (node (node (node (lf 1204359) (lf 7315267629) (lf 6241853525) (lf 3326265)) (node (lf 385039) (lf 12685058227) (lf 53332555800657) (lf 10201251864)) (node (lf 88520954929301) (lf 35738221912093) (lf 13429734148748914294828) (lf 105565330604086)) (node (lf 1482915) (lf 3837319128084159971336) (lf 9298262528114529304756) (lf 16913309820))) (node (node (lf 13355835527) (lf 26391433494542) (lf 47834259308566) (lf 3211609)) (node (lf 114909770817679) (lf 100617327796375) (lf 1908965) (lf 10469687324)) (node (lf 3959644179) (lf 106115557073053) (lf 62129454063665) (lf 15369453626)) (node (lf 88859811120682653817520134) (lf 7315497035) (lf 2072701) (lf 88859811120682653817520134))) (node (node (lf 2885804043) (lf 62126769446957) (lf 103972048106303450790821912) (lf 3285391)) (node (lf 14161191059) (lf 35737953443865) (lf 66528037642343) (lf 12886237248)) (node (lf 103914386186389) (lf 4362534960) (lf 63779392733234) (lf 704579)) (node (lf 3288670247) (lf 5436399631) (lf 1139544861982818492) (lf 3288670247))) (node (node (lf 95118293082253) (lf 133603213615283) (lf 1810525) (lf 9664380944)) (node (lf 3691192343) (lf 103916399583387) (lf 136904835670185) (lf 16912449571)) (node (lf 106113677861009) (lf 125358554317000) (lf 68727597867061) (lf 827488)) (node (lf 10994520700901422022666) (lf 132505178546321) (lf 3195173) (lf 10994520700901422022666)))) (node (node (node (lf 1335443) (lf 15906218155) (lf 14832836821) (lf 3195205)) (node (lf 95667176464522) (lf 16443220149) (lf 6510280784) (lf 126454038577176)) (node (lf 119307280490633) (lf 95509714830349899516968988) (lf 16175177901) (lf 12214640694)) (node (lf 1482925) (lf 13490512009) (lf 66528305946681) (lf 138553901154406))) (node (node (lf 7305658333200028598407) (lf 11745444006) (lf 48934106603545) (lf 3260771)) (node (lf 936828446616682632) (lf 12282282134) (lf 57731273482279) (lf 126454307012636)) (node (lf 10537361555) (lf 139100905906333) (lf 62129386946608) (lf 136351925076026)) (node (lf 100616656707719) (lf 14027432139) (lf 68727262249052) (lf 100616656707719))) (node (node (lf 10403029131) (lf 1466419) (lf 119311240331416) (lf 3252619)) (node (lf 14161240211) (lf 94300641436780481642561560) (lf 66528037642313) (lf 786467)) (node (lf 8117414157133615939732) (lf 12953551008) (lf 134706483716275) (lf 16107044931)) (node (lf 3825606697) (lf 4966629390) (lf 3227907) (lf 3825606697))) (node (node (lf 918828892453707914) (lf 133602945163411) (lf 53332555702301) (lf 126453501706256)) (node (lf 5838659603) (lf 103366643761306) (lf 15906660555) (lf 105564793733166)) (node (lf 319523) (lf 6912925767) (lf 139104933028083) (lf 16241279072)) (node (lf 12550774955) (lf 63227757764691) (lf 3326245) (lf 12550774955)))) (node (node (node (lf 4764803079) (lf 1433647) (lf 14832803989) (lf 3342661)) (node (lf 216182128902242312) (lf 31339772796967) (lf 16309346531) (lf 138548666662936)) (node (lf 972861642219094152) (lf 139101174472891) (lf 139104396091597) (lf 133053121708086)) (node (lf 1368103) (lf 15638012041) (lf 66528238829624) (lf 138554706460786))) (node (node (lf 110511187370119) (lf 35737416622125) (lf 66526426882121) (lf 3211625)) (node (lf 1204243) (lf 35737953558569) (lf 56631426072614) (lf 138548935098396)) (node (lf 12550627475) (lf 9298023808194401632412) (lf 132506990739664) (lf 12885688384)) (node (lf 127005875364007) (lf 14832771277) (lf 139104664527037) (lf 127005875364007))) (node (node (lf 11476787339) (lf 63225878470707) (lf 1810635) (lf 85771570872336)) (node (lf 86321931657363) (lf 33539064422427) (lf 108807751488355205353373736) (lf 15435874339)) (node (lf 1812127759) (lf 680003) (lf 134156727894194) (lf 786518)) (node (lf 11342766217) (lf 6510223433) (lf 3350935) (lf 11342766217))) (node (node (lf 139279) (lf 8929043885775664726162) (lf 16980353237) (lf 138548129792016)) (node (lf 100615582834835) (lf 35738222026797) (lf 15839543498) (lf 11677769774)) (node (lf 1368227) (lf 1646665) (lf 139104664576181) (lf 15436914790)) (node (lf 11745452171) (lf 16309199059) (lf 3326247) (lf 11745452171))))) (node (node (node (node (lf 286739) (lf 4094009387) (lf 5973385299) (lf 3326259)) (node (lf 3154239495) (lf 7852204085) (lf 139103053717661) (lf 100065759117336)) (node (lf 396330512580509704) (lf 68723570860061) (lf 1941613) (lf 136351119769646)) (node (lf 10773348927599370633250) (lf 5436416009) (lf 139104664330421) (lf 16643981413))) (node (node (lf 11208302727) (lf 216198623455920142) (lf 48384350765126) (lf 3277139)) (node (lf 79724190736521) (lf 30790016974870) (lf 893029) (lf 102265050841116)) (node (lf 1946378251) (lf 139100906021021) (lf 1974385) (lf 12482953274)) (node (lf 56628540137479) (lf 1679437) (lf 16712106200) (lf 56628540137479))) (node (node (lf 1138699) (lf 35737416622097) (lf 66526963769417) (lf 3244397)) (node (lf 3422773267) (lf 66524279136281) (lf 127558852591782) (lf 12482723875)) (node (lf 88521223397525) (lf 35738154893360) (lf 64329148555315) (lf 133053792796736)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 139104597278908) (lf 8486285992611741450374))) (node (node (lf 7453250302387237781643) (lf 100617462112403) (lf 1728667) (lf 102264245534736)) (node (lf 1677910035) (lf 32438948806682) (lf 136904835915945) (lf 16241680498)) (node (lf 88521223381137) (lf 1876169) (lf 66528306159701) (lf 16241279062)) (node (lf 32438747504683) (lf 62128917192777) (lf 3244315) (lf 32438747504683)))) (node (node (node (lf 1335431) (lf 7315365933) (lf 7852499029) (lf 3277117)) (node (lf 96216999387275) (lf 12148170901) (lf 53332488683600) (lf 10201333784)) (node (lf 119307280507029) (lf 68723839311917) (lf 13429788191944442740780) (lf 12214362166)) (node (lf 1417385) (lf 14027399367) (lf 9298276040562678857908) (lf 131956831289446))) (node (node (lf 11208417415) (lf 25841342136334) (lf 1777753) (lf 3244381)) (node (lf 114909770817677) (lf 100617260679318) (lf 1941733) (lf 10469769244)) (node (lf 3959644171) (lf 139101174472877) (lf 62129655578704) (lf 126456320278586)) (node (lf 100617059377319) (lf 6241787981) (lf 68727329366109) (lf 100617059377319))) (node (node (lf 5033287691) (lf 35737416572945) (lf 136903762026649) (lf 3178869)) (node (lf 10403111059) (lf 66524816023593) (lf 62129454243881) (lf 1335363)) (node (lf 121508719763613) (lf 12953551008) (lf 63779392602162) (lf 786499)) (node (lf 3825541159) (lf 5369315398) (lf 3162371) (lf 3825541159))) (node (node (lf 112710479126669) (lf 133602810945683) (lf 68725987057749) (lf 9664462864)) (node (lf 5838675991) (lf 102816351084699) (lf 8855486620552901755048) (lf 16912769148)) (node (lf 88521156264080) (lf 1630279) (lf 112434528969722038816768052) (lf 1876064)) (node (lf 102816082665643) (lf 131955422757064) (lf 3227941) (lf 102816082665643)))) (node (node (node (lf 89070240874630) (lf 15906349229) (lf 16443449557) (lf 3227973)) (node (lf 95667176464518) (lf 16443154581) (lf 1859683) (lf 131951596797976)) (node (lf 720660063086346376) (lf 106115557187765) (lf 16980484301) (lf 15369420854)) (node (lf 1876141) (lf 14564335817) (lf 66527500640313) (lf 133057014022256))) (node (node (lf 9740205152083120300038) (lf 11745443982) (lf 53332287348809) (lf 3309923)) (node (lf 936836693155233932) (lf 100617260679318) (lf 57181517660230) (lf 131951865233436)) (node (lf 102814874558603) (lf 7084401006900703232156) (lf 132507057856721) (lf 138550948364346)) (node (lf 127005875314855) (lf 14832738507) (lf 68727262249020) (lf 127005875314855))) (node (node (lf 11476770955) (lf 32439284441139) (lf 136354006204568) (lf 3187075)) (node (lf 14161436819) (lf 1531963) (lf 66528037642281) (lf 1335392)) (node (lf 8117414157133615939724) (lf 1581216) (lf 134706483585203) (lf 16241279043)) (node (lf 3288670217) (lf 1712209) (lf 3260675) (lf 3288670217))) (node (node (lf 1171471) (lf 133603213598867) (lf 68725987057693) (lf 131951059927056)) (node (lf 3691175943) (lf 102816283967642) (lf 15906660523) (lf 11677491246)) (node (lf 352291) (lf 5839052807) (lf 136905641320661) (lf 16643981408)) (node (lf 11611234443) (lf 63227757748243) (lf 3162407) (lf 11611234443)))) (node (node (node (lf 1543626759) (lf 26941189349415) (lf 16443416725) (lf 3162443)) (node (lf 360297316978098184) (lf 31339772796951) (lf 1089997568963535010) (lf 10469269532)) (node (lf 972865490711134344) (lf 103916399665309) (lf 139104396091565) (lf 136351656640566)) (node (lf 30239724216359) (lf 1663051) (lf 66527433523256) (lf 138555109113976))) (node (node (lf 92919001391241) (lf 26941189365777) (lf 48934106505241) (lf 3309929)) (node (lf 1812111379) (lf 35737953558553) (lf 128108608643239) (lf 11677319203)) (node (lf 12550627467) (lf 9298010295745849426076) (lf 16175169744) (lf 12885729344)) (node (lf 127005338427527) (lf 15906513101) (lf 139104664395965) (lf 127005338427527))) (node (node (lf 13624270987) (lf 63225610002451) (lf 1810587) (lf 9663963152)) (node (lf 99516339658901) (lf 32439015923739) (lf 136905372803303) (lf 15436374118)) (node (lf 213014) (lf 811075) (lf 134156727763122) (lf 827478)) (node (lf 15637749927) (lf 7584096337) (lf 3211529) (lf 15637749927))) (node (node (lf 3154255887) (lf 8929061900174174208146) (lf 14832803997) (lf 85772107743256)) (node (lf 100615582834823) (lf 35738222026781) (lf 15839543466) (lf 15369355310)) (node (lf 1400995) (lf 5436416071) (lf 134706483601589) (lf 16107044965)) (node (lf 12550758539) (lf 14295916691) (lf 3244331) (lf 12550758539))))) (node (node (node (node (lf 9518817198302440800262) (lf 7315234859) (lf 6241820755) (lf 3211577)) (node (lf 122887) (lf 4094074901) (lf 139103053652125) (lf 102264782405656)) (node (lf 396347555212083220) (lf 35738221977629) (lf 68727060930637) (lf 138550143057966)) (node (lf 1384611) (lf 7047159881) (lf 9298276040563618513076) (lf 16644874360))) (node (node (lf 10134610055) (lf 26391433527334) (lf 48384350765078) (lf 3293523)) (node (lf 114908697059469) (lf 30790016876566) (lf 958565) (lf 105563585773596)) (node (lf 3959660571) (lf 106115557138589) (lf 62129722695729) (lf 12483035194)) (node (lf 88858040197222780681601030) (lf 5436448843) (lf 16712007896) (lf 88858040197222780681601030))) (node (node (lf 1812045835) (lf 62126769446959) (lf 53332287234073) (lf 3309933)) (node (lf 5570256915) (lf 35737953542169) (lf 127008761233574) (lf 12483584058)) (node (lf 103914654638235) (lf 4362567736) (lf 64329148424243) (lf 136352327729216)) (node (lf 8486322021408760414342) (lf 8707854109071898132620) (lf 139104060407996) (lf 8486322021408760414342))) (node (node (lf 86321394720907) (lf 133602945179827) (lf 1663131) (lf 105562780467216)) (node (lf 30238247673875) (lf 103916399648939) (lf 136905372803273) (lf 16643981347)) (node (lf 106113677893785) (lf 1745101) (lf 66528306159669) (lf 16643981398)) (node (lf 32438747488267) (lf 62128917192721) (lf 3326235) (lf 32438747488267)))) (node (node (node (lf 1204363) (lf 12684992683) (lf 14564368595) (lf 3350935)) (node (lf 96216999387271) (lf 16443154611) (lf 6510313560) (lf 10201374744)) (node (lf 119307817394327) (lf 68723839311901) (lf 16980517101) (lf 12214517814)) (node (lf 1482921) (lf 14564270279) (lf 2039929) (lf 133056342933606))) (node (node (lf 13355901063) (lf 96218744414351) (lf 53332287348821) (lf 3318163)) (node (lf 720655664502898824) (lf 12282380454) (lf 2007269) (lf 10469810204)) (node (lf 10404224881745549475850) (lf 139101174472861) (lf 62129655578672) (lf 131953878499386)) (node (lf 96218610196615) (lf 7315628109) (lf 68727329235005) (lf 96218610196615))) (node (node (lf 2885902347) (lf 62126769446953) (lf 136903761928345) (lf 3277173)) (node (lf 12013723795) (lf 66524816023577) (lf 66527500755017) (lf 704547)) (node (lf 6936696433977169445004) (lf 1581244) (lf 63228495937586) (lf 1876035)) (node (lf 2751782921) (lf 5369315342) (lf 3187075) (lf 2751782921))) (node (node (lf 112711552966797) (lf 102816619585683) (lf 53332555767837) (lf 9664503824)) (node (lf 47832447000599) (lf 103366643826858) (lf 9150634525732254580904) (lf 100067235512366)) (node (lf 105563922071696) (lf 5839069255) (lf 112434676543674628493180980) (lf 15435874400)) (node (lf 11745468587) (lf 114912656949392) (lf 3260709) (lf 11745468587)))) (node (node (node (lf 1105927) (lf 15906218125) (lf 14564368533) (lf 3260741)) (node (lf 95667109314694) (lf 1098981675319574676) (lf 13060754226330580041762) (lf 133051108442136)) (node (lf 7969714099905612644488) (lf 106115557187757) (lf 16980484269) (lf 126456051843126)) (node (lf 1876149) (lf 15638077641) (lf 66528238960728) (lf 136355548954736))) (node (node (lf 9740205152083657170950) (lf 11745411214) (lf 66526963769431) (lf 3342691)) (node (lf 936836693155233928) (lf 35737953558581) (lf 57181517660198) (lf 133051376877596)) (node (lf 10537361547) (lf 9298023808194401697964) (lf 132506990739664) (lf 12885450816)) (node (lf 127004935774343) (lf 15906480331) (lf 68727262117948) (lf 127004935774343))) (node (node (lf 13624254603) (lf 63225878454323) (lf 136354006106264) (lf 3219847)) (node (lf 7748434236364146507923) (lf 33539064487979) (lf 108807456308923179341512744) (lf 1876003)) (node (lf 8117414155484147122316) (lf 581699) (lf 133605898215603) (lf 16643981379)) (node (lf 7046832169) (lf 6510223437) (lf 3293443) (lf 7046832169))) (node (node (lf 1140973575) (lf 6863008549520194945170) (lf 68725718556701) (lf 133050571571216)) (node (lf 5838659591) (lf 1548349) (lf 15906463915) (lf 11677646894)) (node (lf 417827) (lf 15436677319) (lf 136905641320629) (lf 16912449632)) (node (lf 102816082649227) (lf 12470386349580669698066) (lf 3260711) (lf 102816082649227)))) (node (node (node (lf 4764852231) (lf 26941189349391) (lf 9003002018649834406036) (lf 3244363)) (node (lf 360314359609671692) (lf 31339772698647) (lf 1876069) (lf 10940022812)) (node (lf 972865490711117960) (lf 139100906021045) (lf 132507057627309) (lf 138550679928886)) (node (lf 56628540153895) (lf 1486229663507824650) (lf 136905641238745) (lf 56628540153895))) (node (node (lf 110511187435657) (lf 62125695688749) (lf 66526426882073) (lf 3342697)) (node (lf 1812127763) (lf 66524816023607) (lf 127558852821190) (lf 11678277678)) (node (lf 837755303000948874) (lf 9298023808193998979228) (lf 16175136976) (lf 15369502784)) (node (lf 127005875298439) (lf 14027432077) (lf 139104127525053) (lf 127005875298439))) (node (node (lf 11476885643) (lf 92487031301390908245950482) (lf 14832787659) (lf 10939924496)) (node (lf 117108525703317) (lf 32989308665898) (lf 132506789404873) (lf 16107044899)) (node (lf 213006) (lf 11953940565911115726914) (lf 133605831098546) (lf 1876054)) (node (lf 15637749897) (lf 6510223377) (lf 3293449) (lf 15637749897))) (node (node (lf 3154239499) (lf 8929061901273685835922) (lf 16980353229) (lf 10200834072)) (node (lf 83573018345606) (lf 68723839311931) (lf 15839346858) (lf 126455514972206)) (node (lf 1466531) (lf 5973286983) (lf 139104933028053) (lf 16108003440)) (node (lf 6862972516324592599178) (lf 16309182611) (lf 3309867) (lf 6862972516324592599178))))) (node (node (node (node (lf 1138823) (lf 4094042157) (lf 7852433491) (lf 3277113)) (node (lf 3154239495) (lf 7852236853) (lf 1135028616360984732) (lf 105563317338136)) (node (lf 396347555212083208) (lf 68723839311925) (lf 68727060930605) (lf 102266795671606)) (node (lf 1417379) (lf 5973286921) (lf 9150688575524852891828) (lf 16912449637))) (node (node (lf 11208351879) (lf 26391433527310) (lf 48384350666774) (lf 3342675)) (node (lf 88520417992841) (lf 30239925518358) (lf 1876195) (lf 10469531676)) (node (lf 32437539397651) (lf 139101174472885) (lf 62129722499121) (lf 12483076154)) (node (lf 88859811084653856798556166) (lf 6241755211) (lf 136905574121688) (lf 88859811084653856798556166))) (node (node (lf 1812062219) (lf 62125695688721) (lf 66526963769369) (lf 3342701)) (node (lf 12013707411) (lf 66524816023605) (lf 1908841) (lf 12885426211)) (node (lf 121506840682651) (lf 4362567728) (lf 63779392733266) (lf 138551351017536)) (node (lf 1384489) (lf 5436432399) (lf 1139544861982818492) (lf 1384489))) (node (node (lf 112710479093899) (lf 102816485367955) (lf 120960373571738) (lf 9664225296)) (node (lf 1677910023) (lf 103916399648923) (lf 136905372803241) (lf 16644333688)) (node (lf 106113677893777) (lf 1876173) (lf 68727329415221) (lf 16912449622)) (node (lf 10994466657705893576714) (lf 132505178579089) (lf 3178789) (lf 10994466657705893576714)))) (node (node (node (lf 1335435) (lf 11611234445) (lf 16443416787) (lf 3178821)) (node (lf 79174434898054) (lf 12685058197) (lf 6510313552) (lf 15369175064)) (node (lf 119307817394325) (lf 95509714816837451367415836) (lf 16175177933) (lf 12214599734)) (node (lf 1876137) (lf 15638012103) (lf 66528306077753) (lf 136354877866086))) (node (node (lf 13356032135) (lf 96218677297294) (lf 66526426882133) (lf 3162467)) (node (lf 7674566190327676371080) (lf 12282380438) (lf 1892455) (lf 15369207836)) (node (lf 102814874558611) (lf 139100905971869) (lf 62129655382064) (lf 133053390143546)) (node (lf 127005338443943) (lf 6241755149) (lf 68726792364093) (lf 127005338443943))) (node (node (lf 5033385995) (lf 62126769446929) (lf 136354006204616) (lf 3342709)) (node (lf 12013756563) (lf 94300641405253634983526424) (lf 66527500754985) (lf 1335382)) (node (lf 8117288054694580748428) (lf 12953551008) (lf 134706483716307) (lf 15435874371)) (node (lf 7046766631) (lf 5369282574) (lf 3195139) (lf 7046766631))) (node (node (lf 918828891648401546) (lf 133603213631667) (lf 68725987057741) (lf 15369109520)) (node (lf 3691175955) (lf 103366643826842) (lf 9150666052578913616040) (lf 102266258800686)) (node (lf 1335331) (lf 6912811079) (lf 112434676557187076642734132) (lf 16107044960)) (node (lf 102815948431499) (lf 1728595) (lf 3309861) (lf 102815948431499)))) (node (node (node (lf 1006706695) (lf 1062952877763674252) (lf 16443482325) (lf 3293509)) (node (lf 1187857) (lf 1499191) (lf 13060808269526108487714) (lf 136349643374616)) (node (lf 972865490711134356) (lf 106115557187741) (lf 15906480301) (lf 131953610063926)) (node (lf 1026919682631073954) (lf 15638143177) (lf 66528238960696) (lf 138554572243056))) (node (node (lf 84122371432583) (lf 96218677297294) (lf 53332287348761) (lf 3178857)) (node (lf 936836693155217544) (lf 66524279136309) (lf 57181517430822) (lf 136349911810076)) (node (lf 12550643867) (lf 9298023808194401697948) (lf 16175169768) (lf 12885606464)) (node (lf 100617059360903) (lf 13758980237) (lf 68726725247036) (lf 100617059360903))) (node (node (lf 10403045515) (lf 32439284424723) (lf 1810643) (lf 83572547584016)) (node (lf 10182981059645553156114) (lf 33539064487963) (lf 108807751456828358694338600) (lf 1335397)) (node (lf 8117414157133615890572) (lf 614467) (lf 134156727894226) (lf 16912449603)) (node (lf 7046897705) (lf 7583965261) (lf 3326211) (lf 7046897705))) (node (node (lf 3154255887) (lf 8929061901273753084066) (lf 12839492372788570325020) (lf 136349106503696)) (node (lf 5838921751) (lf 35738222026805) (lf 15235375275) (lf 11677728814)) (node (lf 811043) (lf 13423403142) (lf 139104664576213) (lf 15435874405)) (node (lf 12550791339) (lf 12470512450370236071954) (lf 3309863) (lf 12550791339)))) (node (node (node (lf 2617434119) (lf 26941189316623) (lf 48934106587207) (lf 3342667)) (node (lf 360314359609671688) (lf 30239992635415) (lf 827491) (lf 95667980976156)) (node (lf 1269787) (lf 103916399599773) (lf 139104127393965) (lf 105565599039546)) (node (lf 30239724199943) (lf 1679563) (lf 136905574121688) (lf 30239724199943))) (node (node (lf 110512261177481) (lf 35737416622121) (lf 66526963769429) (lf 3178861)) (node (lf 3422740499) (lf 31339772715033) (lf 127558852821158) (lf 12214255651)) (node (lf 1286173) (lf 1581121) (lf 132506990739664) (lf 126456722931776)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 139104597410012) (lf 6715398561535624495238))) (node (node (lf 13624369291) (lf 92487031319405306755432466) (lf 14832722075) (lf 95667175669776)) (node (lf 954862087519248530) (lf 32989308665882) (lf 132506789404841) (lf 16107462768)) (node (lf 180238) (lf 1679561) (lf 2007157) (lf 15435874390)) (node (lf 127554691580040) (lf 7583965201) (lf 3326217) (lf 127554691580040))) (node (node (lf 122891) (lf 1482805) (lf 14832738461) (lf 10939990040)) (node (lf 100065692762246) (lf 68723570860085) (lf 129757540335786) (lf 131953073193006)) (node (lf 1859747) (lf 7047028807) (lf 139104933028021) (lf 16241279077)) (node (lf 1417261) (lf 133055135768722) (lf 3326251) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7633582470ded 0x1bc23cfc4a30a15 0x19923d0c247049e 0x1e863d0865f048a) (w 0xda23d1c3db0795 0x13243b947a58726 0x47c17747a78eda 0x1eae24c84bc8f53)) (q (w 0x13ba3d6c4c90b29 0xec43d247af83b6 0x190e32886428f63 0x184a3d9c50b0bd6) (w 0x142e1ae850b0c86 0xbc2321c1f7046d 0x6dc15847b583c2 0x153c27c47b781f6))) (q (q (w 0x1eee12283488f73 0x108a3dec2fb0d65 0x3e415747bf86d6 0x12442c985308f83) (w 0x9cc00947c38692 0xaf415047c582fa 0x1f2617e83428f8f 0x1f2e119805b09f9)) (q (w 0x1ea23e6c1ed0a22 0x3a40af47a985ea 0x1f4628685348f9f 0x156a3e9c1b9097d) (w 0x143427c47d58ae2 0x1f6636780128faf 0x4a3edc2db054d 0x4a3eec131026a)))) (q (q (q (w 0x1b2400947df8dd6 0x1b4e36980128d93 0x1862362c6c50025 0x1f862f8835d0bb2) (w 0x16fa3f1c25105bd 0x3fa3f2c4ab095a 0x1b0400947e78196 0x1c3415e87648d83)) (q (w 0x11f41b447e98e6e 0x1c3421a871a8fd7 0x76c0cb47ed8e1e 0x1ce415e87728fdf) (w 0x19542f447f18e1e 0x65a2f4c1830c0a 0xd72302c75d0d9e 0x12b42e046cf8c1e))) (q (q (w 0x1bac0cb47f38956 0x17642f846eb8f12 0x15c42d145d98306 0x1fd609d82f08be3) (w 0x1fba3fbc3150699 0x168c2d284ad0aea 0x12b42ac47ef82f2 0x17417647f9894e)) (q (w 0x1b4a3fec2ef0ff7 0x8c23ffc6f703ea 0x7dc27e480183ee 0x1ece3d981829007) (w 0x1e5a402c49909f5 0x1d7a403c79109b6 0xab2404c76109b6 0x6e411b480b8512))))) (q (q (q (q (w 0xbf417d86b8901b 0x20461868346901f 0xb3a409c4c9096d 0x4a2f4c7830bd2) (w 0xa2c06f48158d7a 0x206623f814e902f 0x206e25384ad0aad 0x70a40ec1f50465)) (q (w 0x76c29e41c382f2 0x14dc1ca84ec903f 0x6ac11a48218a76 0x1cac09286b09047) (w 0xc4c13082ec904b 0x12a425685a0904f 0x3e413682ae9053 0xe4c1cb853c9057))) (q (q (w 0x1bd421a8702905b 0x83410984fc905f 0x20ce12183489063 0x20d602980590159) (w 0x179c41bc6530b95 0x165a41cc183000a 0x111c2cc483b898e 0x20fe17a85b2907b)) (q (w 0x172e2e685cb0009 0x1a5a2e6c55f0b65 0x702420c2bb057a 0xbd43da41c182f2) (w 0x210e0d0822a8f6b 0x126a41ec2c31079 0x140224dc17f094e 0x13ea02fc05d00be)))) (q (q (q (w 0x16cc0f088458a06 0x16402d8500908f 0x212e15e83489093 0xd12426c50d09f5) (w 0x7dc119484f85f6 0x157c17a85c290a3 0x215628685be90a7 0x179a3f5c4790fd5)) (q (w 0x215e0c186210ca6 0x11a442cc55f0b85 0x171414885be90b7 0x217e106823290bb) (w 0xffa430c25905bd 0x140c2e24863881e 0x219e20b85c490cb 0x12ca310c6530c41))) (q (q (w 0x194c30d4869898e 0x21b62be85c290d7 0x21be37f82430ce5 0x21ba438c219048a) (w 0x19fc009486f8f42 0x1441b860e8cff 0x95c41c483786ba 0xa442c5487384a6)) (q (w 0x61400948758b76 0x21de1ca8368830b 0xbca43cc26f0565 0x1f840c1487b84de) (w 0x21f617a85c48fc3 0xcf243fc4130b7d 0xda2440c5bb0522 0xdda01fc18f007e)))))) (q (q (q (q (q (w 0x9bc1574883871a 0x221e075815a910b 0xaba444c26f0ab9 0x15842cc488b84c6) (w 0x223e24c8556911b 0x16fa448c125110d 0xc341a248938426 0xa342a98586912b)) (q (w 0x226626d853c912f 0x14f21a7c165069d 0x22762cd889b898e 0xa44176489f859a) (w 0x1e40ae48a1851a 0x2296092815a9147 0x229e26484470b35 0x13e2454c08902b9))) (q (q (w 0x9bc2ac48ab8a26 0x65c28884ee915b 0x14aa457c57b0ae6 0xe8428048b187b6) (w 0x9d245ac4991167 0x155c2ae81fb0af6 0x3435e8499116a 0x22e612882a2916f)) (q (w 0x57a45dc2f505e1 0x3b434048bd80f2 0x22fe1b884270896 0x15cc2d1842b0dea) (w 0x109a460c6fd0dda 0xdc441788c381ee 0x230437a86f7118b 0x22de37688b70dfa)))) (q (q (q (w 0x47c460c0f702b5 0x23260fd887a918f 0x6cc465c4df097d 0x15ec2bb81970a42) (w 0x126445a855703e6 0x7ce1b286fb0d7a 0x1bfa45ac3d90921 0x119a466c49107b6)) (q (w 0x233e2b985a30822 0x119c468c4690919 0x235637b882f11a7 0x221c34048cf919e) (w 0x15cc2d1844b11af 0xfdc21148d9823e 0x142eb860d0c4e 0x1aec37980f501e2))) (q (q (w 0xdc408f804302b6 0x150437b882f0dea 0x23640f986fd0802 0x7ce45b86f5119e) (w 0x7ca45bc1550d3d 0xdc421341f38742 0x1bf421588be919f 0x155c37a84990b46)) (q (w 0x11cc24648bf8ae6 0x1f7446dc69f11b3 0x1c1437b86bd105e 0x2354067855b0aee) (w 0x22fc35e81f30026 0x119c09888da8fbb 0x105c38286f7105e 0x9c42ad85730aee))))) (q (q (q (q (w 0x7cc00987dd0dda 0x231437a47dd8d7a 0x4c13886ed0dfa 0x15742b986f70d7a) (w 0x7cc3ee84f10aae 0x13140ed88ae83e7 0x155c0f98377097a 0x1bec35e87dd09e2)) (q (w 0x119c08f888683e7 0x112c20886810dea 0xac23eec5730b46 0xc5c1a748bf8362) (w 0x15ec4188196918b 0x13cc2ad81b105da 0x21e6444826f10f2 0xab230cc61906b9))) (q (q (w 0x9bc43c88d58056 0x14440d8819690f3 0x109c37f80e10562 0x1af42af857b0f5a) (w 0x8540ab48db8df6 0x3740b181971062 0x1a0432f80fb117e 0x4f422d88871146)) (q (w 0x1bec35e88d3023e 0x156c1328009000e 0x1af4376887911b6 0x4f637a83710df6) (w 0x4f243cc11f02b5 0xdc4381882f1186 0x7cc3ee86f70dea 0x236c381413d8dfa)))) (q (q (q (w 0x1bb23eec5570ae6 0xdc441787dd1186 0x155c2b986f50dee 0x7cc37e813d09e2) (w 0x14840da88ca827b 0xbc25f47dd832e 0x1f740c588af097a 0x12642ab857b0aee)) (q (w 0x1af40f9813d06ca 0x1cc0af413d8df6 0x1f761e9848e83e7 0x168a457c4c91161) (w 0x7ec3e248cb8856 0x9d400681fc91a7 0x3b416182a291b7 0x237e457870291bb))) (q (q (w 0x1692470c2eb03f9 0xf6c29748e38856 0x239e1ed848e91cb 0xab4157802b0385) (w 0xab40cc84b891d3 0x140402e88e091d7 0x21a42d048e18aba 0x23b624986fd0aa2)) (q (w 0x23be2d284c70a55 0x23b447588c70dd9 0x238424988af0e06 0x119c37a86f706e2) (w 0xefc1da85030d7a 0x143c37e86ff0a2e 0x238637d813d06d2 0xbc0d988d311b5))))))) (q (q (q (q (q (q (w 0x162c27184bd097e 0x1574280828d032e 0x145c47084990aae 0x4f41b483b50a26) (w 0x108a09ec6fb0d7a 0x10ac47748db86e2 0x140c1ed83710846 0x1bfc37e813d07de)) (q (w 0x1bec1fc83690a1e 0x237c37b813d0dea 0xfe41b4850f0dfe 0x4f428186fb0dee) (w 0x138c2d248df8dfa 0xda428b819691c3 0x168c475c40f0aea 0x6cc25f48ef91c2))) (q (q (w 0x9942ac48f189c6 0x10342d148f38aea 0x23d6289857106d2 0x23ba309c61306b9) (w 0xa2445b48ef8856 0x65c23985590516 0x12f4271848d11d6 0x12641f7842306d6)) (q (w 0x4f447a870511be 0xf0c47786bd0df6 0x1bd41b486f70a2e 0x1af423183f908ae) (w 0x22de46f813d0df6 0xdda475c3db0915 0x12f4477c4bf005e 0x12f43d784c491eb)))) (q (q (q (w 0x1bd441784228f5f 0x1ebc1b5813d07de 0x1bec46f8499116e 0xfe41b447af8dee) (w 0x4f437d87af0a1e 0x1ebe2b885be827b 0x11a445bc42b0919 0x13aa47bc5a311bf)) (q (w 0x9942ad48f983b6 0x124c25948fb8aea 0x186c025839c91fb 0x183c32987a3079e) (w 0x230c219842d06ba 0x1bfc37c86f307b6 0xab2307c6fd06e2 0x1bb425c88ed0332))) (q (q (w 0x13e424983710c1e 0xda41d1839f0dee 0x1bf409e86f50df6 0x185e30b835c8c1f) (w 0x12cc2af84930aad 0x162a30dc4c90f5a 0x23b62ab855d051a 0xdc437f861b0df9)) (q (w 0x1c0c37e882f0c37 0x82428548ff8dea 0x183c47f86f68a17 0x23fe1b884b28c1f) (w 0x12cc25c81cf09b1 0x24062ba85a2839f 0x14d2481c3d30a75 0x1e41e7490590d2))))) (q (q (q (q (w 0x24141e983e70cbe 0x13e424986f506e2 0x1bec1b4860f073e 0x109a307c6fd027a) (w 0x112c340890581d6 0x3dc15149078856 0x242e434859e9213 0x124c37a8371120e)) (q (w 0x183c37e85730aae 0x24361e98490920f 0x11e42df490f8a76 0x22bc2d587ac88f3) (w 0x186c37e47ad891a 0x1bf443485368c37 0xdc437b882f0c36 0x124c37a87030dfa))) (q (q (w 0x186e09e89070aae 0x1bf43d6890f0dfd 0x15dc38286f7105e 0x4f430787030c36) (w 0x11a4247460f920e 0x1eb618b82ee8c37 0x1e8a434c4c70a6d 0x8340fe47a386e2)) (q (w 0x131c2ca48af85ca 0x15cc38188f5105e 0x12642ab855f0dee 0xbf416e49078c1e) (w 0xd3437786f11223 0x1af4271819703e2 0xa3412881e10df6 0x171438288ed11ea)))) (q (q (q (w 0x157403088af0aae 0xda41d986bd100a 0x126427c86fb120e 0x14d2307c60f027a) (w 0xaec1a446bd89b6 0x235646a82ae8ddf 0x9ea40bc0c7102d 0x5e40df427b82fa)) (q (w 0x161e2568586837f 0x9e22c4c4ad0b11 0x5ec0fe427982fa 0x7160bc81c483fb) (w 0x161213ec17d04f9 0x5f413b4585895a 0x9d60be827484ef 0x13aa2c5c4ad0b15))) (q (q (w 0x12a427744eb8952 0x1486255852089df 0x21ba276c4a909d9 0x12b444b486f867e) (w 0x21d620b8874912f 0x79a457c17d115d 0x128426a41e782e6 0x15b6252856c89ab)) (q (w 0x7a21cec3570739 0x128426b41e982e6 0x136625084d889af 0x15aa2b7c4a50add) (w 0x5d412f456b894a 0x9760ba825c84bf 0x14220d2c1710349 0xd641fb45098946)))))) (q (q (q (q (q (w 0xfd61ac83f487ef 0x69a0d4c1710351 0x5dc24a41a782e2 0x125e0bb8496892b) (w 0x17a245fc0fb117d 0x175400245e98dca 0x175e2eb80048bab 0x122e7c5cf0009)) (q (w 0x174c00245d18ba2 0x174e2f38182800b 0x60a2f3c5eb0305 0x17bc0c145eb8bda) (w 0x17b6308835c8307 0x18ba1aec61506b9 0x194c2f945ef8ca6 0x184632a86408be7))) (q (q (w 0x17b22e7c6550b9d 0x19442e845ed8caa 0x179e32885e68ba3 0x18c2309c6510c25) (w 0x19242fa46158c92 0x1632480048beb 0xd722f5c6490bd5 0x18b42ee435d8c92)) (q (w 0x189631686248bbb 0x185a2eac62d0ba9 0x18342ef46178c5a 0x179630685e48bbf) (w 0x17fa2fcc60d0bf1 0x183430145ff8c1a 0x182630686088c07 0x4a2ebc60d0bad)))) (q (q (q (w 0x624009417982f2 0x5fe0bf80128313 0x4a0b7c16f0025 0x5f4009417b82f6) (w 0x61e0c3801282fb 0x4a306c6cb0025 0x1b6c009462d8dae 0x18c637180128c5f)) (q (w 0x4a320c6df0025 0x1b9c00946498d3a 0x4e32e80128ca3 0x65a005c00b032d) (w 0x440cb400f801e 0x65e1ad84948023 0x65a24ac35b092d 0x127c24a4197893e))) (q (q (w 0x125e2078896892b 0x185a329c4ad10e9 0x5f232ac439085e 0x60a32ec00f0016) (w 0x103c2ae469d8caa 0x3c42eb440f8ab2 0x1762365c15f01ea 0xdb441b46d78616)) (q (w 0xfbc3df46db86e6 0x1b8e2eb86268dbf 0x1b9e2d084bb0559 0x56a3dfc0f702bd) (w 0xc5c1a8487581d2 0x241e28184f8912f 0x244e28082110a41 0x18ea48ac02702f1))))) (q (q (q (q (w 0x14143f049178c2e 0xdc41e747e18a0e 0x246e2be85a29233 0x14da48ec57d0b7d) (w 0x157c2d1491f8a22 0x248e14885c49243 0x16fc2e282910b0d 0x249e26f8536924b)) (q (w 0x1352494c085106d 0x1664495c59503ae 0x120c2428368925b 0x21fe208887e8907) (w 0x134c29881d10b2d 0x16d41058508925f 0x137425e49318b62 0x24d614682ee9267))) (q (q (w 0x1bfa49bc50d121d 0xe2c29a493991ce 0xe5429b493b871e 0x1264476493d8a76) (w 0x109c00d83d091db 0x126427c493f86e6 0x12441e9853e9283 0x250e3d586fc8a7f)) (q (w 0x9944a2c5790ab1 0x5c14e81a4928f 0xf3c25b859b039a 0xd741ec84cd0712) (w 0x69637986f90bea 0xd3c0e6c0eb0d01 0x185c0c1830b0de2 0x75c26682f50502)))) (q (q (q (w 0x158444685950b66 0x1a7c0d2862307ee 0x1434382847308de 0x1aec37986f90a06) (w 0x108c21380c1080a 0xe9c1e5438986e2 0x21a42ca45f58756 0x1c0c2df855f0d03)) (q (w 0x12c00d85d68d3f 0x240c434c3cf0796 0x20bc21384230182 0x1bcc35d86f506e2) (w 0x15842ca84cd0c32 0x188c1fb869f0e0a 0x3041c485f5034a 0xdc42118427080a))) (q (q (w 0x11a438186f30df2 0x1eaa0d2c82f0dea 0xd8426e88ed0dbe 0x109c06083f68713) (w 0xe2409e44cd8846 0xe2637e86fb0e02 0xe242b0892b1119 0x1c1423585ed0c72)) (q (w 0x1be41ec83d50a1a 0x20bc37a87030de6 0x189a0d2c1a50a46 0x109c06083f710d2) (w 0x69424843898846 0x20bc48741a5905e 0xde41ae41a5834a 0x13341f786230c1e)))))))) (q (q (q (q (q (q (q (w 0x1c0437986f90846 0xda41fc860e86bb 0xf6c24843798df6 0x20bc0d288cc8c47) (w 0x184c3158476834b 0x143c1cf84f888ef 0x1a7e0b383528c57 0xf3c1e5804b0739)) (q (w 0x14c41d6850a8dbf 0x1c0e264850b8a56 0xde20d2c1a50919 0x20bc0d24903873e) (w 0x4ec1d08466834b 0x24ae1cd83cc905f 0x4f4108835f0a41 0x252624c89410a02))) (q (q (w 0xe3e262838f097d 0x21524a5c50d0b89 0x20da3dcc50d0f72 0xa2413c494d80fe) (w 0x1f424a7c2f305e2 0x15624a8c393072e 0xbc24a9c57904d2 0x255e0fd89558266)) (q (w 0xd1a06ac0d901a9 0x16442da495985fa 0x256e0f882f08b23 0x1414295495d862a) (w 0x9bc15643d787ae 0x1f4626e87d092bf 0x214e2cc88530689 0x123a0d2c1a50ded)))) (q (q (q (w 0x11ec1b4496188e6 0x17ec0f3496388fe 0x24f41b449658bce 0x215427c857d073e) (w 0x1b3a4b3c6fb0a1a 0xe9c4b4c6df10d6 0xf6c3d1843306e2 0x245c26b496b8812)) (q (w 0x7541c2846b08de 0x14ac297848f0922 0x12f401781be89af 0x232c246402f897e) (w 0x25b627285a4922f 0x12341ed842b0dfe 0x25be0d28469091e 0x25c61f980f10851))) (q (q (w 0x25324b9c4e506d1 0xf441f883d907aa 0x24fc4b884230796 0x10ac248493f86e2) (w 0x1b7c20f8546929b 0x1b3c2f7886b032e 0x123c21684330b56 0xf6c26b85050922)) (q (w 0x135e08f88d6883f 0x122a2d5c4db0b49 0x1bfa435c46b085a 0x1bcc37c85ab083e) (w 0x12bc38286f70b1a 0x107e38086f5034a 0x235e25e838d11e9 0x10ac37b84f10a7d))))) (q (q (q (q (w 0x1134225836892eb 0x112c26b846692ef 0xa342c444d7881a 0x1bb42d082af12f3) (w 0x119a376c0e101ee 0xfbc212497b90f2 0x1bb44bdc97b12fb 0x136c21586f509ae)) (q (w 0x69426d88d712ea 0x1bdc20f842b119a 0x10b403f8928883f 0xdc44b8893f07a2) (w 0xe7226bc3d507b2 0x57402786cb0c3e 0x1be41ea84d7078e 0xf1e37a86bb0de6))) (q (q (w 0x187436f846f091d 0xf3c03f80850ba2 0x25c435d86f3078e 0xf1e37e86f506e2) (w 0x1c1437b8701083e 0x135e45b85a4883f 0x1bb60d284db08d2 0x1e9620883b90f49)) (q (w 0xf1c23486ed1271 0x1bdc3808705083e 0x145441885c4878f 0x142c26385a4883f) (w 0x123c24884090866 0x1bd42d486f30df2 0x16ac285c6ff07b6 0x10ac31146ed834a)))) (q (q (q (w 0x143426d853e919b 0x233437f453f8856 0x14fe0d286ed0a7e 0x23340d289670a15) (w 0x14fc24d89670dfe 0x142e1e386f7034a 0xf1c285896f0fd5 0xd121e3c6f70df6)) (q (w 0x3c4434450b85fa 0x15fc2d0453f8842 0x1bee1cf88aa8ddb 0x22ae28a83210b89) (w 0x24a62bf831d0b85 0x24e617880cf04f1 0x149c2db493f85da 0x25be2eb861e92cf))) (q (q (w 0xf3c36f807f010a 0x241a4bac37112e2 0xc7c4ad49078736 0xc6c13082ee92ff) (w 0x260e14885889303 0x261628a83310b89 0x14ea4c3c4e70b49 0xb444149898762)) (q (w 0x262e24c88d6805b 0x263613781f105d9 0x240e27089031291 0x1bf24a4c3fd0ab9) (w 0xfbc1cf894111b6 0xe5c307813d06f2 0x263e37a83c70856 0xdc4475846b0711)))))) (q (q (q (q (q (w 0x11340e6438987b6 0x108c21383ef0c1e 0x9a42ad41cd8856 0xdc40e6460f8aea) (w 0xf1c0d2898b0dfa 0x14ea0e6c98f0dea 0x23f431543b98772 0x139437e837906e2)) (q (w 0x1bf21bcc4c709b6 0x187436f83711206 0xf5c43584330c26 0xde437f83db11d6) (w 0x1bdc0d286f30df2 0x131c37a83c70e0a 0xdac1b8894291fb 0x16c428289689287))) (q (q (w 0x21ac219859f0abe 0x1bcc37c83db11d6 0x1c140e686f7034a 0xf1c37a88fd1286) (w 0x140c3ee85348a0b 0x1bfc2cf855f0b62 0x73437b81a50a0a 0xe22282c8fd0e0a)) (q (w 0x148c48186fd12d6 0x150435d86f30df2 0x141437a87050dee 0x1bd21c4c3c7034a) (w 0xe2437f83c706f2 0x10cc3094379834a 0x250c36f835d0c3a 0xe262a086f30df2)))) (q (q (q (w 0x250c1c4848906b9 0x11bc37a83790a82 0x1bdc282870508d6 0x25bc1ce435d878e) (w 0xe2603480ac86f3 0xd72282c51b0b81 0x6941e381cd0be2 0x73613788e8834b)) (q (w 0x7f21aec50f06d1 0x16042d143c78422 0x139c26d81c28c27 0x1aee2be83688c3b) (w 0xda237cc5110a75 0x1b2a37ec7eb123a 0xbba37fc15d0246 0x113a3eec28d0522))) (q (q (w 0x21ae286895110fe 0x176247ec5610b69 0x12d2481c249049a 0x155a0cec4cf033a) (w 0x21fc1b444cf8ae6 0xbca43fc50d12a2 0x10d4248491d84e6 0xd9428c89249287)) (q (w 0x166c2948348924b 0x15fc2d145298922 0x16fc3d2859e92a3 0x25be07482a292d7) (w 0xffa4c5c5790b81 0x167429a498f81a6 0x16224c8c5190b7e 0x26562d089938826))))) (q (q (q (q (w 0x16d21dbc3b700dd 0x7ec17849219242 0x26660fa82f0932f 0x1c6a4cdc1e1044d) (w 0x7dc179499d859a 0x268624c8500933f 0x1f824d1c1e10465 0x8ca268c4d109a6)) (q (w 0x3a269c08b03f2 0x4ac2eb49a58636 0xc1c1a249a78252 0xa0c2da49a9858e) (w 0x174a4d5c307068a 0xd124d6c239047e 0x60a162c2f7058a 0xbca4d7c239047e))) (q (q (w 0x1b024d8c2f10512 0x26ce3898011001e 0xbc24dac2cb0bb1 0x2c4d949b7826e) (w 0x104c20685569367 0x26ee0ed82309373 0xbc24dec08d0469 0x126c28049bf83ee)) (q (w 0x270e24c89b89383 0x11524e2c0eb02bd 0x26ca229c45306c2 0x9cc17744558e26) (w 0x271e0ed81c49367 0x244e4a084991225 0x235c4e4c39706d1 0x15624e1c4991386)))) (q (q (q (w 0x8c24e5c2690aea 0x33c17649cd835e 0x66411449cf85e2 0x274e12c854893a3) (w 0xfb24eac18b1041 0xa2419e43b18762 0x2766066817c93af 0x15742ab828d04e9)) (q (w 0x2776101883893b7 0x1c8a4efc1b90561 0x278617a82fd05de 0x278e0bd8179046d) (w 0x12f426281db037d 0x27961df8520837f 0xf1e28083c709f1 0x12d24f3c8290f09))) (q (q (w 0x96415049e9898e 0xd6c24f883893d7 0x16ee2dd8982893f 0x13124c1c2130a41) (w 0x14b24f6c0270052 0x91411349ef898e 0x94c17f82dc93e3 0xd76416835c93e7)) (q (w 0x6544e4c9c90b41 0xb9413a49f584ea 0x17041d9828909fe 0x13fa1d9c5130b7e) (w 0x16fc2e0845d05ca 0x34c1d989c888bb 0x26e42b885590aae 0x12ac22e82748767))))))) (q (q (q (q (q (q (w 0x155c06983b3032a 0x15c42d185710ab2 0x13ec1da85008767 0x27c44588738876b) (w 0x1c5c421878a88bb 0x13fe058807308ba 0x2726339807b02bd 0x3844e4808908b9)) (q (w 0xdd427f80910062 0x13e428183c3027a 0x23e44dc8369098e 0xe5c27581dd0952) (w 0x7761ed8530827b 0xb941a6839f0279 0x7840fb81fb11a6 0x9d425489b906d2))) (q (q (w 0x34c1cb84eb031a 0x57a09ec5590aae 0xd4c19e445d8112 0x9141a344ff829e) (w 0xe5c1da836891a7 0x10924e4c4a91372 0x4f44e449f181ee 0x272604487be827b)) (q (w 0x188c38749f7834a 0x4f42d049f98e2e 0x1c44181be827b 0x494359488383fa) (w 0x230c3ac49fb8e5a 0x22c44f8880893fb 0x1c3a4fec4c713fa 0xdac4fe87171162)))) (q (q (q (w 0x7e40be81bb098a 0x138c32e82691106 0x12ac2818517098e 0x2504489850111ae) (w 0xfbc1d984af08c2 0x10ac2ac855701a6 0x13e41dd83ea9107 0x4f41c9855708c2)) (q (w 0x13a42d0413d9106 0x7c4255865d06d2 0x27d427c85011396 0x26e409e862b08c2) (w 0x4f62ac855701a6 0x692441c51109f5 0x38422e491388ba 0xf324fec1a513eb))) (q (q (w 0xdc41e849ff87b6 0x4f609e85a29403 0xed427d898305e1 0x3c00586309307) (w 0x2c3624a038f02 0x8c2362c729001e 0x3c005817b02f2 0x8c402b8914940b)) (q (w 0x4436240578466 0x24564e780568d8b 0xbc2502c0111409 0x281e0f58915922a) (w 0x28262e084170b0d 0x443644a0b8b8a 0x283639e800b001e 0x283e0db80fb0565))))) (q (q (q (q (w 0xbba508c3dd091d 0xdda509c2f3041a 0x12642624a15871e 0x1cfc1b88736942f) (w 0x286e24c84be9433 0xc8428a8a091155 0x2876190893e9413 0x8da433c8670b0d)) (q (w 0x146c4ea4a1f83da 0x288e28a84fa9443 0x217c1784a2583da 0x219c2c24a2783d6) (w 0x219e28685368b0b 0x1702514c3dd0921 0x7dc2804a2b8ae2 0xd8c25488f4945b))) (q (q (w 0x27b40dd8234945f 0x28ce0d689bc9463 0x8ba51ac33d05e1 0x14cc1f54a37811a) (w 0x8d21ddc3bb072a 0x276451cc0250056 0x28f615882ad1477 0x126c51fc1ed1105)) (q (w 0x290613882630022 0x16842d1839711f1 0xd8447c85a49487 0x291652185890826) (w 0xbba523c36507d9 0xa3414888a100ba 0x292e10882309493 0x126a526c4c90a59)))) (q (q (q (w 0xc8c4db4a4f8aa2 0x294618c834c936f 0xf3c1c380190069 0x661ee809f0922) (w 0x27e286892310a9 0x14da1c3c7eb0b89 0xc742e0492389b6 0x14342e04a538afe)) (q (w 0x295e29985be94ab 0x170a52cc3e906d1 0x138c25f4a5b865e 0x297e23485c494bb) (w 0xce2530c4e106d1 0x279a19bc3370322 0x1a2a19cc76b086a 0x1dca531c435087a))) (q (q (w 0x29965318697086e 0x299e3ac84470d11 0xa342a980d304f5 0x299453387648aa7) (w 0x29a61cc80b094cb 0x29ae34a84370ee1 0x8c2536c32b0699 0x33413d4a6f80b2)) (q (w 0xa8a538c2b1055a 0x1f2a539c2b704a6 0x29bc11a47cb83f2 0x29d61e1806e94df) (w 0x5440ab85c500a2 0x1684209835c80a3 0x76c11a41578b4a 0x10ac2d28a6486bb)))))) (q (q (q (q (q (w 0x11a4432852e94ef 0x29e61ed871690cb 0x47253dc58106d1 0x160c1b44a7d81b6) (w 0x29fe17d83468b07 0x1142540c97714f9 0x16ea541c35f06ca 0x1541db45bb882e)) (q (w 0xede25488f880ab 0x11e247cca6314cd 0x4432e44798aee 0x28860c98a208cbb) (w 0x282224fc177093d 0x10dc4824a098322 0x290e4148a42920b 0x1f82531c1951501))) (q (q (w 0x128426847e18946 0x244003809289a3 0x24e0c989d48123 0x1b1244bc167112d) (w 0x162c2ac46c58e52 0xc342da49d5881e 0x1eac24c88ee94cf 0x2a061ee867891df)) (q (w 0x12da542c3dd0cb1 0x66411a4a8786e2 0x18d424a4a8980e6 0x2a3614482ae9517) (w 0x2a3e13d80090385 0x2a4625484ab0a6d 0x2082549c3710f21 0xac254ac1b90356)))) (q (q (q (w 0x6e45214a97804a 0x15a54dc2b11533 0xe3c2774a9d80ba 0x7b411844ef897e) (w 0x13e403081fc953f 0xf7c3354aa189f6 0x168414682ae87bf 0x15d454c82ac9547)) (q (w 0xed42904a9984ca 0x444f14aa589f6 0x3c0088650954f 0x1312554c7850016) (w 0x15843b34a15942a 0x7dc48a4aab8ec6 0x2abe1e18070955b 0x2ac618a83131409))) (q (q (w 0xbba559c5110125 0x13cc29b4ab58196 0x2ae628d85c4956f 0x161628d85850a09) (w 0x1e2255dc21105d9 0x2af63c287810ac2 0x2c007801102fd 0x98432e4abf894e)) (q (w 0x2b0e00881789583 0x1c6a562c5eb0c15 0x13242cb4ac78ac2 0x48c09085d69593) (w 0x2b3624d84fa9597 0xbcc178831f1581 0xbb2568c1ab159f 0x32c1794ad384de))))) (q (q (q (q (w 0x257c01582ae95ab 0x2b04157495f84de 0x2b6601581b115af 0x2a5a56dc0fb0231) (w 0xe4c2d24a97804e 0x9842c44395872a 0x6dc11b458984de 0x2b7e13682ec95bb)) (q (w 0x2b02570c1b90559 0x2b8e15782b10366 0x1692572c4f708cd 0x2ba62738ae7932a) (w 0x12e2575c13900ad 0x11cc4734aed86e2 0x2bc62718ae695df 0x1652579c1f71399))) (q (q (w 0x13463f084d10872 0xbba57ac2590545 0x4433f4af7863a 0x1a3c005868f001e) (w 0x224e44985c28cff 0x273a57cc1ab0561 0x2c0bd4afb83d6 0x14641f64afd8022)) (q (w 0x219a57fc5370a7a 0x14641c34b0189ce 0xab2581c57d06d2 0x136c0174b0584c6) (w 0x2c0bd884c960f 0x279c55f8011001e 0xd34193832b0b1a 0x15c42d04b019602)))) (q (q (q (w 0x2c2e1f383689613 0x1702586c31905d9 0x3a43444b0f8632 0x111c2464b1181ee) (w 0x4400586d2888f 0x3ac3914b13801e 0x3ac3864b158d0a 0x4a588cb110d06)) (q (w 0x1dac5894b17801e 0x44005862e9627 0x280a317c779001e 0x6841144a038022) (w 0x2c6e12183469633 0xf4258ec7390cd6 0x2c861b88b1f8112 0x2772591c0f70549))) (q (q (w 0x12611482250092 0x21d24eec2d902b9 0x7c45114b25824a 0x2c9e0f082249447) (w 0x13f2594c0890451 0xaec1a24b2b873e 0x2cbe56c82b0965b 0x2cc605e8257054d)) (q (w 0xb7416f804d03cd 0x2cce1e1852083cf 0x2cd63ba85790ee1 0xa445248ab502f1) (w 0xa3415682af0056 0x2ce62ba8770966f 0xa3459dc9f5055d 0x1fc41514b3d8dee))))))))) (q (q (q (q (q (q (q (q (w 0x3a43454b3f8e1e 0x4940af86ab069e 0x47c17787250112 0x1c3c37b828d1152) (w 0x2ce25a0c291167a 0xe1426a4b4384b2 0x1dcc3f885990b2e 0x248c26d815689ab)) (q (w 0x1dbc3b6863d09aa 0x8e412281a10bb2 0x1dac113822b0392 0x157c13f86d10ed2) (w 0x1c3c5a087390dee 0x2d0c3f844d5967a 0x18f638782a5054e 0x65c59f85491671))) (q (q (w 0x17642ea863504ae 0x1d2c0f281e30306 0x157c13f86d10ed2 0x18f40d0819f0336) (w 0x9644884b398e1e 0x15d43ba8771167f 0x1f2459a4b438afe 0x87c5a187f115ea)) (q (w 0x1bdc31e8b3909aa 0x2d0439c8b3d0e1e 0xa9410f83488c7b 0x1c3c37b87f109aa) (w 0x7845a08739167a 0x1f2631e87251142 0x60c59ac07d0ba9 0x67c10f83430616)))) (q (q (q (w 0xa8c152825b0336 0xd0e36887690e96 0x131c2ec85070a59 0x2c1c25f86350ede) (w 0x1db42a48493032e 0x8940cc81a10532 0x9fc0c686d10ed2 0x1422283c70f0dee)) (q (w 0x16cc3238509875a 0x9141a085d90b6a 0xd0c15c85070472 0x15d43ba877109aa) (w 0x22840f087c90afe 0x1b443b4863d0e4a 0x1c3c37b855f04fe 0xd0e5a08739167a))) (q (q (w 0xd0c26ac0f70eb1 0x27aa1a1cb3d0e1e 0x170a258c5970962 0x1d9c35485078902) (w 0x12342af88ca8c7b 0x232e23987c98b6a 0x49416f4b078eb2 0x12b4254859e9673)) (q (w 0x21c43d087408b3f 0x21c60d682348f43 0x1b5a59ec46b0c2d 0x3ec59746d7860e) (w 0xf84381848e965f 0x1c0e21f84430c32 0x18624b3c967091d 0x2a925a0c46f08d6))))) (q (q (q (q (w 0x110c45a4b4383c2 0x2cf62378b3c968b 0x2d1e0de80fb0561 0x16525a4c54114e1) (w 0x3741ff43818702 0x2d3613382ee9697 0x14b41f082050f3d 0xf6c3e142058a62)) (q (w 0xbe417b89b4969f 0x26d612283470f76 0x2d4625f835d09dd 0x2d4e16082b70bb1) (w 0x1f625aac089044d 0xe6c4ff4b578742 0x1f625adc07316b3 0x1940a64b5d825e))) (q (q (w 0x2d8628188e496bf 0x274a5b1c38f06d1 0x1fd24e9c7631556 0x3ec08b47f583f6) (w 0x174c2f981a696cb 0x13144f6837696cf 0x22c40e4b69871e 0x22c448389fe903b)) (q (w 0x215e42b83f4920f 0x12325b5c4730d51 0x17645a085918b22 0x2db64d48345168a) (w 0x156a2c8c5910689 0xa644f44b6f87fa 0x1d7c48883450a6e 0x156424984f30932)))) (q (q (q (w 0x1c343b081e105fa 0x4ac2e549e98e6e 0x95c17085d316e3 0x25644888249049a) (w 0xbf4366875b0e92 0x7844f487370e1a 0x2dbc4f4c7d9002a 0x136c2d04b6f83f2)) (q (w 0x9fc5b7872296e7 0x8342d483350522 0x964488873696df 0x1c8c5b7870d0ec6) (w 0x3244f44b6f83c2 0x156c0fc827f052a 0x2dd6311876093d3 0x16842d184e70856))) (q (q (w 0x27a4302850b0fd2 0xd124f4c73703da 0x1cdc17e8b778fd2 0x29760d78a5c96f3) (w 0x21441c4b7b8932 0xb840af82090256 0x256412b829b0b66 0x1b343ad87491222)) (q (w 0x78428582b505fa 0x2de42ba8605038e 0x1cdc38689e90abe 0x2cfc3b149e983da) (w 0x78439b870d13d2 0x2cfe5bd860493d3 0x1aa24f4c9e90eb1 0x2dbc4f44b7b824a)))))) (q (q (q (q (q (w 0x143c59549e98e46 0x2dbe3ae89771657 0xda4288898909f9 0x15cc27384e50c0a) (w 0x2dbc2d185a50aea 0x1d7428582bb0d12 0x10ac31187589313 0x12541be84b296df)) (q (w 0x149c31a8b410922 0x25642d985b51206 0x1b343ad87490eb2 0x16942af84c705fa) (w 0x142c15a8b6f0b46 0x15043af89890ec2 0x140c2e6813c8a4f 0x149c2e6c8050932))) (q (q (w 0x1cdc17e870d16f2 0x262628587368a4f 0x8042f385fb03cd 0x1b343ad891112b2) (w 0x179e15c82b505fa 0x1d8c12c87371312 0x27a410c85270e1a 0xa6c0ad45278e46)) (q (w 0x11cc508429b85be 0xa9a4c4c6a90bf7 0x1cc4d149e98332 0x8d25bcc15d05c2) (w 0xc941a74b7d80e6 0x2dfe0b28352869f 0x2e0603c869f0cd1 0x1aa45bf8b1102be)))) (q (q (q (w 0x2e0e2938723024a 0x2de25c2c8a30cd1 0x5725c3c7231706 0x1aa42938b831702) (w 0x149e5c387230606 0x1cc117c199045d 0x29942cc4b81854e 0x2e1e4d386189707)) (q (w 0xd125c4c0f30b95 0xbf410c870d0bce 0x1c8c29382510e6e 0x2e2e1818b388bcf) (w 0xb7415381e1045d 0x2c44386815f00e6 0x179c5c586a916fe 0x8be391852704a2))) (q (q (w 0x11c03a81291071 0xa8c0af815b057e 0x19a4117830105fe 0x2c44344870d0d3e) (w 0x9445c586a916fe 0x1d6c36687230a4e 0xd32117c5e70e92 0xcc430242bf8512)) (q (w 0x137c4334527865e 0x171449e84828bcf 0x157c41d4b8d8a36 0x8bc4a587669077) (w 0x2e3e286893c9297 0x1d9c3ae894b0906 0xf943ac494b845e 0x1ebc5bb4b918a5e))))) (q (q (q (q (w 0x2e4e39b822f0ece 0x25da5cacb770e6d 0x2e545cbc5a30a26 0x1d745c985b9172b) (w 0x1204117876705ea 0xe3a5c9c22f0ece 0x2b243af81af0932 0x15dc3ae851306d2)) (q (w 0x15c43b285150c0a 0x15e43b085c50abe 0x1fa411787670b86 0x8bc3b385c30ae2) (w 0x1d9c5c9894b0902 0x11a404f494b845e 0x1d745ca85be9727 0x1aa417d822f0ece))) (q (q (w 0x2dda2dfc7370e46 0x8bc3b38b958ae2 0x1cdc39186a905f6 0x2e6e28a86049733) (w 0x21524e3c027138d 0x168c4bb850d0772 0xd143ae87e90ae2 0x1aa417d822f0ece)) (q (w 0x156a1dcc7370e46 0x11a44734b9d88ae 0xee43b08b990b7e 0xd121dcc94b0eb2) (w 0x252e39b85bf85ea 0x157c2b88b830ec9 0x8bc3b3894b0a0e 0x1c3439b86890576)))) (q (q (q (w 0x252e16b82a28a0f 0x1aa2283c3b90a0d 0xee43448507164a 0x1d821dcc70d0e46) (w 0x101c2b7450790ce 0x2e0e2bf86048adf 0x2bd400f81c916cd 0xbdc17c82590f8e)) (q (w 0x68c07982a6803f 0x27342e9875f0b96 0x4ac16e81e10402 0xd1416f82b50252) (w 0x1b343ad8749068e 0x7260e3876304b2 0x2d9e0e485270b85 0x127c52580f313d1))) (q (q (w 0x15fc2e282010c0a 0x4ac29382dd0a92 0x1fa415c82b50252 0xd1c1a282df0392) (w 0x1c343b182590e6e 0x1d9c39b8b670abe 0x726391870d045e 0x1fa442584b1003d)) (q (w 0x1cdc366875b0eca 0x1c343b182590a92 0x2d9e4bb85a4803f 0x2e7e28c8b9989ce) (w 0xf6c26388e30921 0x18145cf87611162 0x1d64281875d0a2a 0x171410c801f0afe))))))) (q (q (q (q (q (q (w 0x1d9c17a85c30abe 0xee40e48723045e 0x72610885c4803f 0x1c343b182591671) (w 0x7c354873705f6 0x29d200fc7230772 0x5440aa85c902c6 0x33c0638191051a)) (q (w 0x9f613e8277001a 0x5540b1821514e9 0x3406780c702a2 0x17142a8855313b6) (w 0x1d8a13ec27d0b86 0x1c3439182590772 0x2c4415d82a28773 0x1cdc386801f0d12))) (q (q (w 0x2ce4354401f8772 0x120435445c98902 0x7c39b85c905f6 0x8bc3b387230772) (w 0xee62b885c2803f 0xd322e4c1251145 0x8bc3b388e3865a 0x5a45c2422f803e)) (q (w 0x29d6391812506a6 0x1aa453a8b250d11 0x1c8c00f870d045e 0x20c079815e803f) (w 0x26b4094812b0b96 0x8be1a283470536 0x8be11782b50689 0x1d8440481571245)))) (q (q (q (w 0x256214dc75f0eba 0x1d241174a75848a 0x1c34117c6cd0eb6 0x1d9c39b82fd0dea) (w 0x1362592c01f0e46 0xdfe25a84b906fe 0x136612b8b3105bd 0x174c31984950339)) (q (w 0xda2598c5cb0baa 0xefe29d882d077e 0x594354812505c1 0xa7614e815e9673) (w 0xd2a5c2c2c11071 0x12642ac89d50522 0x2ce412881a10ebe 0x2cc259cc2dd0456))) (q (q (w 0x94c16d816101e6 0x3cc15b8b849663 0x136459882a70542 0x2cc60f181e50342) (w 0x6fc0ae8015134d 0x16dc1bd836b1682 0xe6c28183cd07a2 0x1d7c24c89a1100a)) (q (w 0x1a2459c81e11662 0x1d6c3a480890f9e 0x1d9437a870d0d9a 0x2cc62a087670eb2) (w 0xa8259ccb7f1649 0x1a225c2c2c10336 0x1aa404487cf1672 0x1bd43868b310606))))) (q (q (q (q (w 0x1c8c3b38b25003e 0x4a412b82e29663 0x8ac0ac82a69673 0x67c0cd849e9743) (w 0xb7409583011742 0x2e8e4f98b3905c6 0x127a422c8450b65 0xa9c16080ef01e6)) (q (w 0x12c612c81a10962 0x2d4c2ec819b13d5 0xbfc25881970c6a 0x124c366875b108a) (w 0x2e8c0f181e503c2 0x1d8c55589d304b2 0x1bd438687651662 0xbfe3b38723003e))) (q (q (w 0x172c2e9823d0535 0x8ac0d0819f0336 0x1d240958089044e 0x582258c6cd0eb6) (w 0xb8c044822b053e 0x2ce400f86f50962 0x1c8c3b3870d13e6 0x12c60948b70853f)) (q (w 0xdfa4e9c2db02b9 0x12542d984b50a4a 0x18dc2e986330506 0x3cc0e885cb0baa) (w 0x8a44e982a70542 0x1634366875b0e92 0x68426c81e303ca 0x1c342e6875f0112)))) (q (q (q (w 0x22a21bfc1e10a82 0x1d9c1bf85cd85b2 0x7c37a8723053e 0xdfe25885d2853f) (w 0x2e84180819f0336 0xc0617182dd13e6 0x21840928b7f0d51 0x173404487cf0d12)) (q (w 0xa7c3b182590602 0x1b343ad874905fe 0x1d9c00f86f50e1a 0x2e2214fcb250e46) (w 0x2a2c0ce40ef81de 0x67612b88730bae 0x8be386822f0e6d 0x131c25a84930765))) (q (q (w 0x68417fc5710b42 0x8bc39143018e1a 0xeca117c01f0dea 0x18de3af85cd8932) (w 0x65c2a4856f0a99 0x17642f7856f8c9e 0xae415a864f8ba6 0x27ce2e6876293a7)) (q (w 0x8fc545c07d10e5 0xb5411582250036 0x6843e3c7c7054a 0x1d243e34b2585f2) (w 0x1f1e17c86cd0eb6 0x12642ac883b097d 0x166c13e8a649077 0x12fc1c784c70906)))))) (q (q (q (q (q (w 0xbd43ae84991076 0x1c8c11782fb0d52 0xa7c3f487650e6e 0x2c943af87c70332) (w 0x1cdc11787650fd2 0x1c8c386801f0dea 0x9f63a4875b0d9a 0x15342b180c107e9)) (q (w 0x65c3e3c6250a92 0x2e140c185d30bde 0x9f43b182590546 0x1b343ad8749164a) (w 0xbe400f86f50e1a 0x1cdc391822f05ee 0xee213ec7e90eca 0x157c31e45ef8902))) (q (q (w 0x6c2ea80c10a96 0x60c112822903ca 0x27ac15382b90682 0x6842f7876304b2) (w 0x16a4366875b0e92 0x1aa417b82f905ea 0x274c150463d85f6 0x193a4e9c25905f2)) (q (w 0x1d8c12c89d30336 0x1b343ad863d0bde 0xbdc17c82f50b52 0x9f42c682fb0d52) (w 0x1c343918737045e 0x8be14f801f0dea 0x2dea13ec32d16f5 0x9f613e834b02ca)))) (q (q (q (w 0x56415282c30d12 0x17be0d082e10456 0x141e26384c90a0d 0x12d2010c021096e) (w 0x18d431ec4950a0e 0x67401082a516a6 0x1d242f781e503c6 0x6760d086cd0eb6)) (q (w 0x78c15b80211071 0x2e1415082a703ca 0x1b343ad874905ba 0x9640ce40218342) (w 0x860d084d90042 0x2d5a0cec27d05c1 0x18141c781b507fa 0x26841da851506d2))) (q (q (w 0x1a240ce81e1100a 0x1564207855f107a 0x1d7412889450aba 0x676010875f0932) (w 0x6d615b80ef0ba5 0xa8415381e503c6 0x1d240ce82dd170a 0x20ea0cec6cd0eb6)) (q (w 0x6643af82510532 0x131c296876084fb 0x201425f884d0a06 0xb740f0821b0932) (w 0x1d7c0ce819904fa 0x6d4153419d8042 0x1b343ad874913d6 0x15220dac259170a))))) (q (q (q (q (w 0x18cc0c181970aca 0x9f409485d484fb 0x7940f181b5033e 0x96443082dd170a) (w 0x1d24010819d0ec6 0x1c3439186cd0eb6 0x8bc14f801f0dea 0x2c2a010c7590eca)) (q (w 0x143429d893d08f2 0x8f411d87610cd2 0x19342b6419d8eba 0x166c24a843f0c2a) (w 0x1bd20dac4b50b2e 0x8940ce8a8b0106 0x1b343ad87490456 0x7c37a870d0e46))) (q (q (w 0x2d64280419d853e 0xb74153815903c2 0x1d8c24d825910c2 0x1c3425781a10602) (w 0x18dc11dcb010ec2 0x1bd414f8759045e 0x8f60108723003e 0x1534141840710ad)) (q (w 0x2d6428084930a92 0xa9c0ac82290482 0x1b343ad89eb09b2 0xb740f181e105be) (w 0x131c2d0424184b2 0x3142ea8645040a 0x124c2a4854d0abe 0x1d842d486cd0e92)))) (q (q (q (w 0x140c4f742059602 0x86c10284fb097e 0x7941208199033e 0x96416f82dd03c2) (w 0x8ec3af823d0ec6 0x7c37a870d0e46 0xa7c0108b010ec2 0x2cd2010c759045e)) (q (w 0x81c5a940838106 0x94c16a81b5044a 0x68425a84950c6a 0x81c0f18224836b) (w 0x1d6c28381b4840b 0x6d62a085a90d9a 0x1d2416080830305 0x1d9210dc6cd0eb6))) (q (q (w 0x18f20dac759036a 0x564115423b8a82 0x18d411d423d85c6 0x8140da82a116a6) (w 0x684366875b0eca 0x8ee0698274836b 0xa7c39182ff0369 0x1bd438681a10042)) (q (w 0x79407741b5803e 0x2e1415b85d3047a 0x8144f58241854e 0x1b343ad87490eca) (w 0x394168429984b2 0x132c2f580490c0e 0x684114801b03ba 0x8744ee401b8502)))))))) (q (q (q (q (q (q (q (w 0x27ac153823d0036 0x16345808761040a 0x6d43b182590532 0x1b343ad87490342) (w 0x7c37a870d0e46 0x8bc19f8759053e 0x7540ce401b8042 0x12642ac855f0b2e)) (q (w 0x7c37a822504a2 0x95c16a822b0436 0x1d8c3b2820504a6 0x8400d875f0532) (w 0x1c8c386801f0dea 0x12412082a08093 0x1b343ad8749040a 0x8400f86f50e1a))) (q (q (w 0x170a024c7230eca 0x1bec3f583690aee 0xbd43ae8499071e 0x1752072c1990ebe) (w 0x89c103827d0256 0x1d6c3a48159017a 0x67612c82e30d9a 0xfd20dac20716a9)) (q (w 0x15242a681270ac6 0x18d430581970622 0x9f45a985eb0c4a 0x6744a58a73036a) (w 0xcfc2d486cd0eb6 0x49e3b1825905c6 0x152c31a85650bb1 0x9f43e380c1032e)))) (q (q (q (w 0x88413e85d502c2 0x49c0f281e305b2 0x66c072876304b2 0x1d243b28049033e) (w 0x1c3439186cd0eb6 0x8bc14f801f0dea 0x27ca024c01b0042 0xa7a072c70d04b2)) (q (w 0x6c3af80490b9a 0x67631a856e824f 0x17640e881d703b9 0x8141508281033a) (w 0xd2a0dac6cd0eb6 0x91c3348b1102d2 0x269a0eac159044e 0xa040ce86cd0e92))) (q (q (w 0x1c3417181d51296 0x1d842c682f50b52 0x6763af80e51602 0x175c14080c115e9) (w 0x15242a581970c6a 0x7940f1864f050e 0x6d40cf819b033a 0x1d2407281270ec6)) (q (w 0x1c3439186cd0eb6 0x16343af80210b52 0x1d8400f86f50036 0x8bc14f80491602) (w 0x143429d401b8eb2 0x12642bb8b62803f 0x12620883be8043 0x269a060c50b0e45))))) (q (q (q (q (w 0x3960ad815f010a 0x2852060c0c10ecd 0x180c12e41278932 0x2de44888b410252) (w 0x25645b68201168a 0x1d6c3a482fd0b22 0xb2c39182970d9a 0x6c2a08765058e)) (q (w 0x8e45b6419b8eb2 0x1d240cec2fd12b2 0x1bd416586cd0eb6 0x1d6439187650336) (w 0x12420cdc7670182 0x17645a084430702 0x23f44ac85b30412 0x1b343ad874905fa))) (q (q (w 0x1d8c3b287230eb2 0xb2c163819b1556 0x3063b387650182 0x66e1198b5b09f9) (w 0x66c0f687ef1479 0xfe447d419b8f96 0x139c27283690c0a 0x14ec29e85110a1e)) (q (w 0x7b427e41b58eba 0xda4302839f03ab 0x16942b984e70a66 0xe543ae89010b46) (w 0x6c0da83d3129a 0x11220eec0c10eb2 0x66a0f1c5ed0c52 0x1694263852b0a06)))) (q (q (q (w 0x30400d84910856 0x1d640ee876107b6 0x14f428e89728337 0xf9c52c41dd8a76) (w 0x1d82102c1dd03cb 0x25342d1421b91a6 0x19a41f383690ae6 0xf4c1ca83470486)) (q (w 0x66c37a875d036a 0x1d643b382fd0182 0x1bd410d87230036 0x1c8c3b382fd0336) (w 0x6d613288e88337 0xe741b783d90795 0x79a10dc61f0c32 0xabc16782510302))) (q (q (w 0x3944d380e101ce 0x11ac10d85ff0c12 0x2de409587c908de 0xd144ac81d10536) (w 0xa5c366875b0e92 0x1c8c3b382fd0eb2 0x6c37a80c10b1a 0x25643b340e58a46)) (q (w 0x9540f340e78e46 0x11ac10d85ff1206 0x2de44b3812b08de 0x1d64366875b0e92) (w 0x92437a876305fa 0x2c1451c87d88303 0x6e44ef8a7114de 0x1d9c07381810ebe)))))) (q (q (q (q (q (w 0x6c37a819b0e46 0x28ea072c0e50ec2 0x6e44ef82ad14de 0xb742b3884681cf) (w 0xabc10d82510bb2 0x57c0ae80e10256 0x1b343ad87490112 0x11bc23587230036)) (q (w 0x25640e882390f92 0xa6c257849b068a 0x1c8c3b382fd0eb2 0x3940cd87630182) (w 0x29d43b340c18e6e 0x1cdc07280c10e46 0x290c1468a448183 0x2a543e58a3c81cb))) (q (q (w 0x6c3ae850d0303 0x79e5378a3c8337 0xe1a0cdc19b0ec1 0x66c060421b927a) (w 0x886070815a8337 0x2904092822f855e 0x6dc29387d90d52 0x24f42738a3d070e)) (q (w 0x143407388670f96 0x1d8400d87230eba 0x1c0a0cdc0c10336 0x93412482f70bb2) (w 0x1f6211ec3450b36 0xb2c3d9424181f2 0xbdc1a48a4d07c2 0x94e1a387c305f2)))) (q (q (q (w 0x95639186cd0eb6 0x188a11ec4c90479 0x8f416389030e06 0x1d94366875b0e92) (w 0x1c8c3af82550ebe 0x1bd43ac80e70eca 0x30439b85a90036 0x1eba11ec6f50336)) (q (w 0x14540f684fd08b2 0xf6c432848e84ab 0x120a12ec34705ea 0x17c458483b9072e) (w 0x290c0f68b8284fb 0xa0611a82330356 0x8b42bf8b9b09f5 0x212451e81ab1486))) (q (q (w 0x290c0f3422d8502 0x148c116849b0ae2 0x95459f422d8036 0x1fac2e142559532) (w 0x15fc14484e10503 0x2b8412a8a710dda 0x148c3ae822d0372 0x1bd40cd823d0036)) (q (w 0xbd41a3419b8182 0x1d740c68820845b 0x1cda11ec0c10a1a 0xf9c3348243045a) (w 0x120c42a857706d2 0x24f40c583870666 0x1cdc3ae801f1042 0x8f40cd80c10a1a))))) (q (q (q (q (w 0x7f4106858484ab 0x126c42684f900c2 0x66c10c823d04aa 0x251a11ec0c10a1a) (w 0x29fc35442558932 0x22a214cc75d0906 0x149c354829b824a 0x8f42f3893d070e)) (q (w 0x66c391875d0a1a 0x914129423d8182 0x1c8c3ad86cd0b52 0x3043b087650ebe) (w 0x8f40cd87370eb2 0xa7e0cc84b684a7 0x17142e185130041 0xbd417d86a90906))) (q (q (w 0x18140d9838f068e 0x126412287230eba 0x2c9a010c01b04aa 0x145427788050332) (w 0x91424c80210316 0x101424640218ec2 0x65c2b1843f0a8e 0xf841f186350c32)) (q (w 0x843b187c3136a 0x1d841228253095e 0x1b343ad8749047a 0x30439b87590e46) (w 0x14f2010c7650336 0x28aa0cbc4dd07d2 0x1aa211ec50d045a 0xbd417d81fd171a)))) (q (q (q (w 0x213427c834700c2 0x1c8c3ae823d0936 0xf9c37e40618a1a 0x90c00f893d0cd2) (w 0x8643ae850d00c2 0x8f63d884fc80c3 0x18603084db10cd 0x8b2129c20d1009)) (q (w 0x66c0308761048a 0x95601087370182 0x9f424d8b611541 0x1d741a382fb0d52) (w 0x1692160c7590e46 0x89c334807314d2 0x83c1e983e50856 0x13ec247848d03c2))) (q (q (w 0x171424d84690532 0x1c8c16085151456 0x1d8412282190eb2 0xe3426142c180c2) (w 0x13840d988e105a3 0x17142bf82990c0a 0xb56391801b0b82 0x25dc0d982d108a1)) (q (w 0x16842d286050afa 0x21b2168c75d0dda 0xb4427083690906 0xbec35482d50a26) (w 0x6c391875d068e 0xa6427084d685a3 0xb4428a85c508d2 0x1d6439182550582))))))) (q (q (q (q (q (q (w 0x840308761048a 0x860cd87370182 0x186270844d0b49 0x3063b0824504b9) (w 0xac20cdc1ab14e1 0x8ac0af819901c2 0x97606d833484ab 0x820abc1570a6d)) (q (w 0xaf41a2429986a6 0xb463a3871d0583 0x46216ac0790f7d 0x90c42542ff8046) (w 0xd1c3da82268603 0xd2e08f815c8623 0xe0651482d50fd9 0xac40f081990445))) (q (q (w 0xbd408f80e105e2 0x88e1a3815d02be 0x6dc0f343878486 0x4cc5688a6e871b) (w 0x25521cec1f5071f 0x3840af43bf83ea 0x7d40998ace87c3 0xe340f386510356)) (q (w 0x90c03b822287cb 0xce41f281a507eb 0x28a421a8745086a 0xce60b683811056) (w 0x9441c0c5bf05dd 0x3dc46082a3023e 0xf963328661057a 0x19bc1c6839d0025)))) (q (q (q (w 0x101e1f082b0873b 0x2b0400989a505dd 0x76c567821115b2 0x19cc29d853d080e) (w 0x19bc24883d307b6 0xe7432f81370112 0x1126415816d073b 0xce433b843507ca)) (q (w 0x120e21a8a288673 0xaca1f2c3e50ced 0x44005800f02f2 0x83c0aa42b39582) (w 0x1b02265c31f159e 0x236435044d98116 0x142e21a82bd0a0f 0x190a28ec8950d41))) (q (q (w 0x1efc59180730332 0xcf2285c50b0a3a 0x147617782f3041a 0x47c17782f505a1) (w 0x3dc151825102b6 0xb46285871d057a 0x1efc285c07310a1 0x14ae46c879a8a4f)) (q (w 0x6340c5833d1559 0x276406381188a67 0x23404580a70ca2 0x58c28e8aa9144e) (w 0xb44293871a8ac7 0x23622b2c33902c6 0x1d1c3a286a5086a 0x141e21a85068acf))))) (q (q (q (q (w 0x15b62e885e30259 0x1a6c0cf807d0186 0xa8c0af815b0d4e 0xaf407b88d91646) (w 0x1c7203ec4350a0e 0xb4c03e819f9392 0x15be4e4871a8a0f 0x159c2b281a50a0e)) (q (w 0x8ca2b2c33902c6 0x207432445918116 0xabc17582328ba3 0x56c0ae80e100e6) (w 0x23642e845e3823e 0x1f7a2f6c7b71056 0x20ac21a85ed103a 0x207432845ed8f6e))) (q (q (w 0x17b641587b70bda 0x22fc19e89970c91 0x2b022f7c18d0316 0xf8415745ff83e2) (w 0xd141658b6c8c07 0x22341a082228c13 0x2b0435a81ff0c12 0x17bc044860304de)) (q (w 0x1ab435381a51056 0x22a22f7c6af0d36 0x6942f7860b823e 0x10d446c84350bda) (w 0x189610882f08bdf 0x2b040de88210426 0x18a607d88bf0562 0xbc419e83a11061)))) (q (q (q (w 0x1bfc30c463383f6 0x11b42388089168a 0x10d42f681a5091a 0x1ae437487870eae) (w 0x7ec0bc45ef8bde 0xab415782f301f6 0x18a43ca46359056 0x18a63c28811048a)) (q (w 0x98431486330ca1 0x17b40d2882b0c6a 0x58c2f7879b0d6e 0x47c137822e8bdb) (w 0x88608f82208c53 0x19440de84651381 0xabc15882eb0276 0x17bc2f686290442))) (q (q (w 0xbae2b3882b02c6 0xce40b185658aca 0x3dc45c83808673 0x1ce438787f1026e) (w 0x20ac0fd86d28703 0xc7c58985ed917e 0x17be17982ef0636 0x26404e83830069)) (q (w 0x3d407885d5008a 0x1162ee815d02be 0x69404cc7b70ffd 0xbc40c1804500ee) (w 0xe0e17a830b0682 0x1b443b4810111fa 0x9bc3b8826d0e96 0x18a616582c70bde)))))) (q (q (q (q (w 0x14940d281810edd 0x16cc58e83470a06 0x4041c187390ed6 0x9b43a586d10ed2) (w 0x17bc13787710ac2 0x1ce416582c70cd6 0x15842cc85950ee6 0x1dcc2f7826f0ee2)) (q (w 0xeb4104869c8303 0xe0e4d485b3068e 0xebc03a80350141 0x177432a80450756) (w 0xe0c18583410306 0x1da408082cb0c52 0x26a421c874b0da2 0x17bc13787710ac2))) (q (q (w 0x69404c82f0808b 0x1141a2883305ea 0x1dcc0c085ef04da 0xe0409b87390cd6) (w 0x2252022c3390eea 0x1140b640758fe2 0x1ce403a86aa808b 0x7ec0c440758eea)) (q (w 0x147417982af01f6 0x1a043b740999056 0x11d428184d10706 0x26a42da85b30596) (w 0x9bc3b88561112a 0x1b443b480990143 0x1ce4355830d0e96 0x47c11741818eea)))) (w 0x1b443b480a10707 0x1dd4355830d0e96 0x1140b180750302 0x11619c87390ee6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,79792682979110599140712462),(13,12483739734),(15,16980517072),(16,12886425686),(22,14564253847),(23,8560329705972183711912),(31,954875282531164297),(34,76171477085576141542203479),(36,1085492869354692816),(40,626464157735231702525732356240),(42,111611974123661),(43,96218677207186),(47,15167873163),(48,136904701452441),(58,9298276011422533255264),(62,3691784822940257467724164655169583),(65,14942159963120948363279),(72,11678122127),(73,1117025214578606253),(76,623979815139079700915730727065),(79,139104395952309),(96,9335133418539687878703),(106,63475173277808086433841299),(114,623997044361407791260415451303),(115,15503646895),(119,14351864157160289263626),(147,133606166282374),(158,1121530463943147702),(171,136905372795108),(183,80273610948643),(188,91819019944070),(189,94018043199622),(190,98416089710726),(191,124804368777350),(192,41874576552913639922248701828848681047),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,132506654941329),(205,8929061901823508865193),(206,20771641853318679109707976815784820770),(207,1135007169977704495),(210,1425454),(211,10847144907794660253702),(212,10847144912192706764806),(218,8966153548354599370920),(223,8523413684433464967302),(224,1035927981531660455),(225,1035923583082487942),(226,1035927981128999046),(228,1139531664621674667),(230,8966153550553756844200),(231,891353100192596835057327996998),(234,129755929501869),(238,9187564041576107344045),(241,2434136767347830231678982132613144),(242,1085492868750647441),(243,12282355878),(244,1342104577746755594),(249,1171478),(254,837765199746654346),(258,9187564041576107057297),(269,1139543212715442364),(272,1269911),(273,6899906478036530618382),(278,12684107824),(279,12282380314),(285,950361788171845811),(286,8707890142817189241002),(288,6752197464743073595478),(297,1094504467326804141),(298,100608468402190),(302,623979815212880184710983262357),(303,11289920815357093109778),(314,837769598330101906),(315,1089973376620331187),(316,1089971177462849682),(317,1089973376486105234),(318,9335174031210213507229),(320,1139544861445783740),(332,12483559510),(333,3959808029),(334,31339772698638),(335,91816201084998),(345,68915671624575129729958038),(351,12953493683),(352,66524816048183),(354,35738087759897),(360,41874576552913338391779062577975976001),(362,5838921745),(373,343045835818860992353251877537459026534487),(383,7969745625103004237959),(384,544971292731105297),(392,6899775873647336873998),(411,1135012671898730652),(417,134702322532448),(421,1269774),(423,106115020071065),(430,128104850071694),(444,22972357881545279064326150),(447,2028404386283927211470834052063238),(448,74960485208104509712891991),(449,12282380443),(451,6899906478036463263758),(452,6383294111765278867592),(454,12282355847),(455,68915671624572380816580747),(458,16711819465),(462,463044888841914835958758047760),(472,114912589840528),(473,1139547611231699126),(474,15168282794),(475,1080992019110232231),(476,1139547611231649980),(477,15906709713),(479,846779546028187787),(483,1017924578943811722),(491,68727060889677),(495,79172421288017),(496,1237006),(498,74960485208104508840402960),(506,842273739994685457),(507,1522279351851835410),(515,12282281998),(519,133605831123122),(527,139102986518701),(547,66526963793945),(548,3894685688790110241711618072969232),(553,16644776088),(554,819754099772031030),(558,385046),(571,307039356319737415769300418588),(572,139104530301141),(577,66526963752977),(586,23757471843),(587,136355885244595),(589,16242229475),(591,29922832695026112912244742),(600,14351864159359312551942),(613,4624934139773900778510925570457748),(614,12470512452569527910470),(615,1121529913046376658),(617,11745239179),(618,6442901527),(619,136904767709276),(620,55012581810496695578968118),(629,1080992019110232232),(630,1117020816129196200),(631,9150666051479267508390),(639,5111711970865893093520534056108172),(642,1139544862318100653),(643,5111630264706794400663031490551855),(644,1639371844329644076),(645,12550791183),(654,76169411027718040785748122),(656,1135039063399170220),(659,102816081961015),(660,4464621025927824416824),(661,9298275971834409844765),(665,9298023807094151782556),(671,123615948967898105889701911),(681,134704335896755),(689,23021416374402209043823564151361163637007290867832),(690,41875712380232053918942308191047524439),(691,76171477085559094816464960),(693,13724918087124272185396),(694,163425615864559321056148537350),(695,1116992771199787055),(705,9335156008563756302517),(706,76473708765689468830515373),(707,1117027414004367540),(708,9298262511619103187123),(709,1135043461982617780),(712,96218677125259),(719,16711983320),(725,136905372786904),(733,134706416558269),(735,12684107832),(740,3959660561),(741,14351864145614343323654),(742,1139547611231740086),(743,14499438098204019736582),(744,56523739130051528211087388),(745,14315123789751604543522),(746,14942159955973048975366),(747,15089733908562725388294),(748,15089887040847405711394),(751,3350793),(753,102816619552923),(754,3350811),(755,139104396042409),(756,614054529363309102598229131288),(757,14794739135668052885538),(758,6899906536318767931488),(760,139104933011672),(761,3186983),(762,6241755206),(764,3350823),(765,68725986533393),(767,8412557571359201648808),(769,12282380302),(770,98967590600790),(772,2535600812172690321009274580729890),(773,1269807),(774,80273610948675),(775,1121529911972421813),(776,3219821),(777,136903694917813),(778,3285347),(779,14942313105852063088706),(780,15052993570294320398402),(781,14831853648),(782,9187564044322335940742),(784,3187027),(785,7584096344),(786,1067456478330593434),(789,16175087821),(790,80273610948709),(791,1035926881885814886),(792,1089951383434608754),(793,76169411027718039309336715),(800,1080944184179867760),(801,102816082608270),(804,702641815480746012),(808,1116972981198831736),(809,136355885326525),(814,1026919683100868776),(831,810742502202212376),(847,12953297041),(861,9335174032309725266120),(862,1121528814205984976),(864,819735405792378934),(866,837768498281513018),(868,864771402066083904),(869,15089828501748159987722),(871,14315123807345938333762),(873,80273610948704),(875,123617277192009961460531234),(877,2028456387322249135360833805762570),(879,181424787914822),(881,12507189738243388162054),(883,9187577554025263325362),(885,1135006073687965820),(886,139104932921525),(887,35737819283481),(892,16174940333),(893,16980394189),(894,9335174027361922941128),(895,15089828501748160110606),(974,783705507583754289),(975,1639378441399271468),(976,8855301942176215605295),(977,508963389251969098),(978,125359158403281),(979,1117019159009239136),(980,102816283074587),(981,133606233923782),(982,869297544366366874),(983,1139547611231781084),(984,1026940026280878283),(987,100617059246215),(988,9335147008512400974026),(989,62126769504303),(990,8855139778499468304443),(991,5838921742),(992,100617260572819),(994,1094477525801844870),(996,1121465033202303036),(997,15839125643),(998,132502896615563),(999,3691192334),(1000,1139543212379734217),(1001,1044962122311065775),(1002,1139547611231568050),(1003,139104396001482),(1004,80273610948694),(1005,2176963522319282823190),(1006,134702725243034),(1007,1134987379708313724),(1008,2535581007851665260734022372622370),(1009,98410317701146),(1010,16980418780),(1011,100065961238662),(1012,1116998272918667321),(1013,139103523545288),(1014,136351656386614),(1015,1121529912374952103),(1016,1116998272918749241),(1017,16980418748),(1018,12617998475),(1019,12953542829),(1020,16309330098),(1021,846779546229497995),(1022,103366643826827),(1023,6899852479376994861102),(1024,12550791334),(1025,129755929600175),(1026,133606502359210),(1027,9298280537558256320614),(1028,1121524407836917846),(1029,103916131229862),(1030,1040432130981970062),(1031,1134992872366907451),(1032,68723839205405),(1033,544997684231585830),(1034,783706608773414958),(1035,116560246309013),(1036,7563885732483294199948),(1037,16309330130),(1038,102816082436235),(1039,132505111175335),(1040,9150670557827942875304),(1041,100617059377294),(1042,1035930179346415643),(1043,869297544702107818),(1044,2040037),(1045,102816619372691),(1046,16175014089),(1047,120960373448843),(1048,13557538989),(1049,35737886384145),(1050,770203506942501000),(1051,2028448957264014187361744988487686),(1052,2028404384168011861222355525255174),(1055,103912238383212),(1056,1116976274834137143),(1057,463901001343385614),(1058,1017906982663651388),(1060,15167774859),(1061,66524816007216),(1062,139104396001450),(1063,35738087784477),(1064,12550791310),(1065,9335043359741414219832),(1066,139104597450972),(1068,139102986403957),(1069,139100838338653),(1070,139104060407989),(1071,103915594293390),(1073,134706416476306),(1075,16980517096),(1076,123615616849935886723506194),(1077,139104865886425),(1079,1080959577744744497),(1080,96218609991815),(1081,16616688732438838669006218255830958086),(1082,3691200537),(1083,1049464071731683532),(1084,1269782),(1085,1094477526070542490),(1086,139104060407869),(1087,1139543212178481356),(1088,9039899997201130422428),(1089,132506319167658),(1090,133603213631638),(1091,5838684185),(1092,1094498968359362743),(1093,100617461874835),(1094,563016481593032760),(1095,134156727935186),(1096,47832715468825),(1097,139104597278893),(1098,68723839270941),(1099,106115422724241),(1100,136905372786896),(1101,16174940265),(1102,1085481867526471736),(1103,8892267458776856535065),(1104,134702725243050),(1105,213009),(1106,3959660566),(1107,4464621029226963206169),(1108,385050),(1109,139102986395821),(1110,1099011914909311159),(1111,851278747542053002),(1112,62129655578721),(1113,15167996043),(1114,6510280777),(1115,14563418204),(1117,102815746965565),(1118,180241),(1119,100616656593031),(1120,5838921754),(1121,48384350666807),(1122,106115422724249),(1123,10402586679),(1124,1094477526070411403),(1125,1121465033202040861),(1126,14563549281),(1127,56630755123222),(1128,14831853656),(1129,62126769537071),(1130,12282380423),(1131,127558852821209),(1132,68725987016733),(1133,56630755123282),(1134,544983387359035417),(1135,14832836705),(1136,136904701575337),(1137,16980123805),(1138,62129655521328),(1139,7584096348),(1140,1035928531555958952),(1141,62128917282904),(1142,76171477315283916290687186),(1143,133606233923784),(1144,1121523315976364201),(1145,1121529913046130869),(1146,127558852821192),(1147,136905574031457),(1148,10201538649),(1149,1121529911972389045),(1150,563016481593065532),(1151,57181517660247),(1152,136905506881717),(1153,123616834470152191827386402),(1154,53332152991769),(1155,1017875645172817934),(1156,47832514355250),(1157,9187577545770603921478),(1158,14026547288),(1159,132506989633624),(1160,562985691509047338),(1161,1425430),(1162,103366643802282),(1163,136905573015644),(1164,56630687957006),(1165,139104932790485),(1166,1094477525197996179),(1167,16175136941),(1168,1121515062860415036),(1169,136905372827879),(1170,9335169527061703000269),(1171,132506990731433),(1172,1139547609687875765),(1173,13623754766),(1174,108807788399861599707005000),(1175,544999334170198057),(1176,13429792699393166245964),(1177,1085494518957547718),(1178,1103485275349622938),(1179,139104394944600),(1180,73146948904729977818603690),(1181,132506990485703),(1182,16175169737),(1183,8929070911221921120426),(1184,133606502359242),(1185,66526963753040),(1187,1139544311555612853),(1188,133605830836371),(1189,2250768520160596942870),(1191,8929066404872709161106),(1192,139104932790453),(1193,1139544311555645621),(1195,103366643654795),(1196,68723839295536),(1197,103366643785882),(1198,106115422855322),(1199,133603213631623),(1200,68725986951197),(1201,125359158263965),(1202,247603725590029681966163705866),(1204,30226244903699869036232770),(1205,76473745668182069678473425),(1206,136905372664009),(1207,30790016974873),(1208,63227757641747),(1210,34760417735056926087594018),(1211,1121521666105114777),(1212,1135041812513849523),(1213,990902974602207254),(1214,116004383023126),(1215,102815948316826),(1216,842273747780214938),(1217,9298240001317547622554),(1218,139102986281117),(1219,136905372663977),(1220,702630267856797713),(1221,1139544312226742453),(1222,1094478076094898349),(1223,133055135768755),(1224,76473745654662473696542925),(1225,1135041812513890484),(1226,9298280542513307263156),(1228,846779546028163211),(1229,94011465785358),(1230,9150404751430072582169),(1231,102816284008602),(1232,133606166577322),(1233,11745214507),(1235,15089733922307694616582),(1236,68727597441077),(1237,68725651284021),(1238,117269494144196338226946082),(1239,122105197422654854925770786),(1240,102816485294234),(1241,1094478076094660755),(1243,139100771664029),(1244,133605831155925),(1245,128104850079913),(1246,96218408689799),(1247,103366643802266),(1249,1094501718346637516),(1250,5838675982),(1251,1049465169229701263),(1252,5838921775),(1253,1121529913046163637),(1254,127005338452137),(1255,103366643761299),(1256,91812442529806),(1258,9298276039463032750258),(1259,9298023808193931870364),(1260,98416425255046),(1261,8966135548799832473746),(1263,127005875363990),(1264,6567734513308464062525),(1265,788210208669253766),(1266,1135039063399309484),(1267,1876088),(1268,91812912316438),(1269,517946396499173414),(1270,127008760782983),(1272,48384350765111),(1274,1237039),(1275,11677655095),(1276,131953609867318),(1277,1080966175620202523),(1278,1425559),(1279,62128917135374),(1280,56630687907854),(1281,8929251051358054056050),(1282,1026919682832433320),(1283,103366643802285),(1284,1139547061408456877),(1285,9335169527061367193780),(1286,864790096045736000),(1287,824256600088977543),(1288,6510313489),(1289,102816283992218),(1290,127008760971398),(1291,133606166544550),(1292,126456722677824),(1293,133606233923750),(1294,76473487157030168680571050),(1295,96218878623886),(1296,1139547061341700269),(1297,139103389049005),(1298,139103388950701),(1299,842269349196808334),(1300,6510280721),(1301,1139547611231781052),(1302,124258371461295),(1303,15504023778),(1304,127008761045127),(1305,96218610016391),(1306,623979815139066186819253272730),(1307,788223404419457159),(1311,132506319184045),(1313,1121530463741853863),(1314,623997044361407791260415459495),(1315,117112015749264),(1316,134702725243019),(1317,130303873360038),(1319,134705611301043),(1320,16980123835),(1321,1139547610761617589),(1322,139104597450940),(1323,9335151512112900833489),(1325,1139544860908757149),(1326,1121523315976298665),(1327,139104060145757),(1328,9187528014429429596364),(1329,75263159357832243644145800),(1330,16644243545),(1331,563013731270271005),(1332,8597119597581794656396),(1333,1089954680358510679),(1334,16980123821),(1335,11745411211),(1336,1089973376687440038),(1338,563012080190840879),(1339,15570501721),(1340,1080963972637270070),(1341,9187582055974079889589),(1342,7969808679346547925128),(1344,1134986279256858705),(1345,14564303000),(1346,702640713217220636),(1347,57181517570086),(1348,11744370703),(1350,103916131229846),(1351,599232499111751435999570624679),(1352,1974501),(1353,1135033558256771143),(1355,12282093703),(1357,9187577558970112794774),(1358,96217670500491),(1359,11745468582),(1360,1062973769357050028),(1361,1121523862846480534),(1362,1135039062660710570),(1363,564555066033151200969620537478),(1364,1116991675178483832),(1365,1135040155125456982),(1366,12617998511),(1367,1067447680156934282),(1368,8412584596256037658792),(1369,136355616964781),(1370,846779546229465235),(1371,132506722263211),(1372,1139543211641372845),(1373,1067456478330634413),(1374,1135043461781430389),(1375,124806650757288),(1376,8412557571359201657000),(1377,68915413320611904489603206),(1378,11695686131284848214050),(1379,9150404784419448447030),(1380,544999334170386488),(1381,15089733908563463725062),(1382,133056746537130),(1383,68915671624569631903293594),(1385,1094478076094898346),(1386,842270998262898835),(1387,8412557571358731862166),(1388,8412557571358731853959),(1389,7969817682696907849863),(1390,824254950485901447),(1391,846779546565165203),(1393,8523422685585472848022),(1394,1022438075786420378),(1395,1135044011537268916),(1396,9298280542513910939817),(1397,102816082641051),(1398,56631426211878),(1399,68727060832285),(1400,9298280542513239851177),(1401,127006143799465),(1402,517946396499173398),(1403,1139513522210095258),(1404,100617059377302),(1405,846779546028318867),(1406,8412526040113959207050),(1407,1139543212446777488),(1408,139104932995265),(1409,76473745672688417816248508),(1411,1121465032463843357),(1412,139104933011688),(1413,8892357580805304287377),(1414,1139516821147631786),(1415,1139544861982597307),(1416,12215058455),(1417,98967590600800),(1418,102264782405655),(1419,564555065922452710034360025104),(1420,463901001410535438),(1421,35738154819601),(1423,4966629423),(1424,56630687907887),(1425,47832514355238),(1428,3221610534),(1429,16174915754),(1430,35738154885145),(1431,8412557571358731739271),(1433,1135039063398908045),(1435,134702725259445),(1437,12282380335),(1438,122408351372412926619615298),(1440,123315045737123898500644930),(1441,1135039062660710443),(1442,8120967241),(1443,127005875183751),(1444,837770148085809267),(1445,8929174477518729814162),(1446,846779546430816403),(1447,544997683828891696),(1448,74962256293718159898493070),(1450,3221610538),(1454,6899789433930282745942),(1455,56825417187140972093513867),(1458,7969817686545534189703),(1459,1121523865866567833),(1460,127008760971407),(1461,702630267856855126),(1462,20771641853318679109707977365339308066),(1463,14563549270),(1465,136905574195431),(1466,131947905613910),(1467,9150449851749722759228),(1469,85767678812187),(1470,11745411087),(1471,12953297049),(1472,6457126067974921437199),(1475,2028448957264014187375489957715974),(1477,68723436568605),(1478,9335137994164172857501),(1479,16980517065),(1480,508966137292521489),(1481,139104395632733),(1482,626471715550836226148534853692),(1483,9335174031760573628569),(1484,9187564041575570153625),(1486,134156727853234),(1487,76473745654671820283256985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082559,get4 s2082559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28622a84e70e2d 0xfdc09685e50c4d 0xf743304339818a 0x11c19c89f0875b) (w 0x12441d687bf1182 0x198412780a08873 0xe001812c88eb 0x2cf430c81830bca)) (q (w 0x11c19c842906aa 0x3dc15a87bf1182 0x16cc251820908ea 0x10cc2d185a50abe) (w 0x11bc23584390856 0x4b61a381d10f92 0x60c2f280010005 0x11ac2378b3d0c32))) (q (q (w 0xd541ac84288003 0x1efc1e488c28007 0x151a19cc491075a 0x2304000835b06b2) (w 0x11d42518209056a 0x157c1a385b303a2 0x10ac21985a30b4a 0xd1409687c90672)) (q (w 0x4b60fb81a48003 0x66410f82350349 0x224096421f80e6 0xc6c18f80008673) (w 0x4fc16982ef05ea 0x11d6273853c8873 0x2251c1f10cb9 0x58c09f82d312fe)))) (q (q (q (w 0x112c1ff84668003 0x99c0aa85a300aa 0xc6c06d8269051a 0x58c21c80010322) (w 0xce43df4001808a 0x134617a82f10673 0x20cc09645258002 0x71c2f58607059e)) (q (w 0x1afc388858d0202 0x10ac1d68490825b 0x168c14684a2859f 0x1494330812d059e) (w 0xbd4185830705e2 0x20a40b184390002 0x92c1a44001808a 0x4dc000424b8572))) (q (q (w 0xb3e0f884548003 0x19e2187cac5061d 0x1c740b1843985aa 0x178c0d240018002) (w 0x149608f815d00ee 0x3ec21582ff0561 0x20ac29280130892 0x50e0b181330286)) (q (w 0x22fc00581f1159d 0x76c2658ac085ff 0x1684086810f0562 0x2a087c8290b46) (w 0x5522a3c8bf0996 0xd1a029c2f100a6 0x76c273823110de 0xbd418f82e51582))))) (q (q (q (q (w 0x16942a3817d00a6 0x43c2c4899301ba 0x20a40b1826f04c2 0x3c0bd40539056) (w 0x43407d85a503b6 0xabc156831b063e 0x50c02982f305de 0x4022882b1052)) (q (w 0x14e24c83b48003 0x56c23980f70d41 0x145e28b84fc8287 0x1a842eec30d0f91) (w 0x55a0a1c1431182 0x178e12287170142 0x50a2f2c4e702ad 0x50e0008045023e))) (q (q (w 0x8140d282450f2d 0x50c463871c8bd7 0x17be0fa86488287 0x174a303c575122d) (w 0xa3448b4629856a 0x18de43886488c6b 0x69451381f50cba 0xbc43df80730112)) (q (w 0x69231ec82905ea 0x19160398089144e 0x18f62ee863d0f91 0x69451381f71469) (w 0x19363df80730112 0x1932327c21309f5 0x2142b646078c0e 0x2e40af865580fe)))) (q (q (q (w 0x3dc169851d04f2 0x245a32fc69b0d4e 0x197c31a82ef0522 0xbca2eec5dd1182) (w 0x197e0fb82f113ae 0x18da303c6070bb9 0xcf432e82f103ea 0x1cc04481a5144e)) (q (w 0x18de28e82730f7e 0x168c1f7842b0849 0x20a431b85750c1e 0x1314358460f81ee) (w 0xdac1b884930332 0x96c4b8854d054e 0x56c0af8655018a 0x3dc169860f0d6a))) (q (q (w 0x28da2a6c69b0d4e 0x11cc2a6460f83ee 0x11400081430c0e 0x181e18688ca8a9b) (w 0x1142a686378d42 0xa244df454d8002 0x1a0627485a48cab 0x56a34ec2131245)) (q (w 0xce417947038282 0x109a326c64d0c6a 0xd1a3d9c36d0866 0x1ed60fb81a5135e) (w 0x60c0ff833d05e2 0x13441a282b9056a 0x23020c1c6e90f0e 0xe7c4bb44d18282)))))) (q (q (q (q (q (w 0x168c22583ff08ce 0x1e24134828d04ce 0x1f0c3da82f28f87 0x185c0c1827f09a2) (w 0x193423684710f66 0x1ae437487870eae 0x153438e818381ee 0x50e02280010286)) (q (w 0x19243db88a90349 0x47c09d86071056 0x20ac3db85ee89a3 0x5f401b8ada8a9b) (w 0x20ac2d185890836 0xa4408685a28bdf 0x1ed628e82ef055e 0x15340d2808904a9))) (q (q (w 0xbd418682f103c2 0x289c57c8ac084ab 0x20ac3db85d08a9b 0x664026822a8ba3) (w 0x3c4158856d0f87 0x57c0ae80e101ea 0x1a6c2e881a50112 0x5b43e484730d4e)) (q (w 0x95626882d304aa 0xeda268c8b70bdd 0xac42d081bd040a 0x2c226844b1326) (w 0x1f7c2f780fb117e 0x20a413782610276 0x9540b683831056 0x139c3228ac0837b)))) (q (q (q (w 0x18643cb85a50dfe 0xf541ed842b085a 0x20a4247848d07b2 0x1ae437487870eae) (w 0x2242a687048ba3 0x1c0c0ae80e100e6 0x17ac560454d8282 0x17bc45f87b70896)) (q (w 0x17ae41588290fbe 0x1864322c4331169 0x20740d280890d96 0x15341a385eb0086) (w 0x5b42e8846d08e2 0x1ba43c387571052 0x9540de87b50d72 0x602280010286))) (q (q (w 0x1c220a1c1f10a2d 0x6f60b1866505aa 0x10b441b425582da 0x484042851787aa) (w 0x57c247848d0246 0x1b1c39d87b302b6 0x1d1c35284730e6a 0x47c4cf412181ee)) (q (w 0x1c240de81208a9b 0x132c50641bd8002 0x1b240ed81331492 0x42407d85a50b46) (w 0x1cf415782ad021a 0x20bc36444cb9056 0x162443180dd0a8e 0x20ac39e8137021e))))) (q (q (q (q (w 0x5b4265826f04c2 0x43e00081bd008a 0x3d407883d90a2d 0x2074489848f091a) (w 0x1b1c39d84d10086 0x58c35284730e6a 0x8843da44cb8e8e 0x43c0b184cb055e)) (q (w 0x60228001037a 0x3dc022c8bd0cd5 0x142c0af410f8e1e 0x3dc4e481bd834a) (w 0x4265c70f0443 0x79e0d581e689a3 0x1edc36987ff071d 0x1dac39c83f5034a))) (q (q (w 0x5b4268882b0002 0x7a21c7c0010cd6 0x48c11585d50bfa 0x8e4158815d0332) (w 0xd1c07080f501e2 0x1b44169808908ba 0x1b4a091c30d0e96 0x48c0d287b7103a)) (q (w 0x1aac091c82b0eea 0xe3c0f4c73902c6 0x2582000c4d10002 0x57c07b86a1075a) (w 0xe3e0d28089033e 0x16d4268c2f50699 0x123421585a30abe 0x1efc54482a68a2f)))) (q (q (q (w 0x145a2a3c25101ee 0x151c350871d08e6 0x145e0b48165071e 0x19da2a3c2e50461) (w 0x1746508848d086a 0x17ae35b8a851285 0x11cc3cd8a811285 0x5942e8c5d10bd6)) (q (w 0x230228bc51702d2 0xeb4247454d8a9a 0x19622a6c1690a9a 0x1c722f5c6a105aa) (w 0x15342f584730872 0x145c0b48165071e 0xf741ed8672871f 0x145e50886788873))) (q (q (w 0x15363fb84e71581 0x292400745eb8b4a 0x10e421585ea8bfb 0x20a40b4848f091a) (w 0x2d0429f815e8bd7 0x1a6c35686a70866 0x2a1403c849108e6 0x5942f584730cb2)) (q (w 0x10841e7453f82d2 0x1c0e248815f0bd7 0x19e4540870580f2 0x5e229fc1690a7e) (w 0x16942d181db0bfa 0xab43fb810d01f6 0x20a4415853f055e 0x281229fc001071e))))))) (q (q (q (q (q (q (w 0x1dc0d287f71046 0x14fc2e845fd80e6 0x14fe000816902ca 0x2b040d585470699) (w 0x1c3a2a3c7f71052 0x14fc08747c785aa 0x1dba41dc00102d2 0x25741238ac10bca)) (q (w 0xac40cc85250452 0x1dac2fe845d01c2 0x14962a386f704c2 0x151e4ae811f1145) (w 0xd3417a82e51089 0x3842a38ae30936 0x14943b9856102be 0x1dd4130876b0bfa))) (q (q (w 0xbca292c26f0ee2 0x3ec369838303f6 0x20ec292882b055e 0x40b4853f0cd6) (w 0x1dc12182268003 0xd7426b407783c2 0xc1c096438380e6 0x4b63e487bf0616)) (q (w 0x4b2183c4e30985 0x197403b81a50706 0x1de0f8882904d2 0x22dc2d1841712f1) (w 0x198203bc46900ee 0x95428b80770672 0x52c0a382f108d2 0x284203bc00102da)))) (q (q (q (w 0xa8a096c00108d2 0x1e6c12ac0f7057a 0xf92185c7470e3a 0x18f203bc077025a) (w 0x4842ee826904e6 0x18dc384412182c6 0x116c23481630242 0x1c72090c00100ee)) (q (w 0x116c23481210c9a 0x486000807702c6 0x14ac21586550ac5 0x116c16886b70a66) (w 0x48403b81630ace 0x4b607b89130002 0xb4c03e82d10349 0x4b438d407d8ace))) (q (q (w 0x58c090830b00fa 0xbba03bc25100ee 0x23da090c14b028e 0x14740c882ef1102) (w 0x403b812108b6 0x1f419c871a825b 0xb4428381a480fb 0x4b42b3807d0f36)) (q (w 0x1dc090845b05e6 0x105c2c440778002 0xac40ed85fe80fb 0x279c2d185a1021a) (w 0xbc403b807d0b1a 0x4b600081470296 0xefc00984830ca1 0xfd433b42738f6e))))) (q (q (q (q (w 0x28a422442d1886a 0x1d12185c16300ee 0x694185843505a2 0x1dc0a5816304e6) (w 0x10d424642738002 0x9b4096827285a3 0x50c560412d80ee 0x168408682b103b6)) (q (w 0x1044243858d13ce 0x116403b807d0b46 0x5b20a1c001025a 0x4b60a1812d0aca) (w 0x5b422d87b505d5 0x1dc000812d0242 0xac457183b680ef 0x20a4086844d0a9a))) (q (q (w 0x1f42e885a30b42 0x59422d895d02d2 0x4b603b838f0002 0x17443f785bb0b45) (w 0xabc15682ef021a 0xe3c22d895d025a 0x403b816502d2 0x6940db87fe80ef)) (q (w 0x51c1fa82b105e2 0x5b4335810d0296 0x9b403e81e90b46 0x1dc39c82210e1e) (w 0xe0403a407d8002 0x255c369407580ee 0x52c0a3876b05fe 0x4b422d8180825b)))) (q (q (q (w 0x1dcc03a826d04c2 0x1d6000807700fa 0x48422d80990995 0x1d6000807700ea) (w 0x1f63358525021d 0xc5458985ed0f8d 0x1f417982ef0626 0x1d40b4866b08b6)) (q (w 0x8ca000c00100ee 0xe54534407583d6 0x1f6588845c80ef 0x124204cc6230e2d) (w 0x26743414121886e 0x7c4441412d9082 0x8ac11f81a88287 0x13c0268b21044e))) (q (q (w 0x57430c856d0bf2 0x1244235846f07b2 0x22407a80f1091a 0x3ac489414788ba) (w 0x9ce075845c83d3 0x1ba175c00f15f9 0x3406c81550a26 0xee42e282790422)) (q (w 0x205c066811880df 0x168c2f8857d04f2 0x11da17fc9510076 0xbfc32e430b880a) (w 0x46219cc59f12a2 0x91438b43818076 0xc8418e8b128707 0x80e1018226871f)))))) (q (q (q (q (q (w 0x2aea1dbc50d0f29 0x206c3c043bf8642 0x24a403782ee87cb 0x26dc2408323026e) (w 0x84449c406f82da 0x25dc19c44118322 0x58c25585150a26 0x206c4bb44498002)) (q (w 0xc8422b847d0672 0x256a241ca2b0f5e 0xe7c23344878642 0x20a44bb87eb0997) (w 0x34c2438339089a 0x294c24182790272 0x403781630892 0x941dd80b081a7))) (q (q (w 0xec1c085a50fce 0xbac2be80df12ee 0x4e455789290b86 0xbb417787fd08b6) (w 0x9e628983bf0956 0x234c19cc9c90e2d 0x58c286827905ea 0x34c00081a500de)) (q (w 0x171422d82ee80df 0x15c45ce87ae84f3 0x112627385368703 0x13ea241c7811405) (w 0x1f9226bcabf05d6 0x2afc26b84f908b2 0xc8446983390892 0x1bc529827905ea)))) (q (q (q (w 0x1be00081a501a6 0x34e04487bf0e11 0x1c3a037c1a500de 0xc8431243399392) (w 0x145e1e9801e8a0f 0x147619085070435 0x1122292c3211571 0x116c292452b973e)) (q (w 0x1faa29fc51d0a67 0x151e4948951089a 0x153633b82bd0cc1 0x125c2b1c4f508cd) (w 0x4dc2e182ef0b8a 0x125e4db84810646 0x166424882bd14f1 0x1c5a2b2c56f086a))) (q (q (w 0xb0617a82c111a6 0x116c2b2855f0b86 0x1c5c1228b4e8acb 0xb04177825104aa) (w 0xb062b782558aca 0x15962cc885b0919 0xb060d2850d0581 0x239c1a3846910f9)) (q (w 0x95612a8795048a 0x9542b78435121d 0x69406981a50582 0x694000806f0672) (w 0x1714431856280df 0xc8c09b85c30772 0x2392069c9b70902 0x7ec3204255848a))))) (q (q (q (q (w 0x197445f82c184aa 0x182c17882ef04c2 0x1454281882b1052 0x158e0d283238a1a) (w 0x43415881db0565 0xc742dc85a30b42 0x158e41485630642 0x2b0407d81ef13b1)) (q (w 0x169401e84e90232 0x37c414897706d2 0x116c23e841705e2 0x159e2e285c104f2) (w 0x15be529882b01a6 0x19042c4c3a109f9 0x180c172865d117e 0x16ee41588290112))) (q (q (w 0x3c2e8c1790559 0x112456085dd8016 0xbd419088d30b76 0x20a42b18a530ade) (w 0x2cba224c1a51056 0x1fd436445639052 0x17b641585150ac6 0x14ac26388b10e81)) (q (w 0xc742dc8a0d0b42 0x20a428185ed0642 0x180c17285888bdb 0x15bc19085630d92) (w 0x20ac22480890bda 0x1fd43694449834a 0x158e41585630bdb 0x158c0c885150acd)))) (q (q (q (w 0x234c3b745639056 0x158c17a838f0a56 0x5b441484490e72 0x694037882b01a6) (w 0x141c50544498002 0x1fcc177865d04de 0xdc54b80b08a0f 0x161c1b083eb02fa)) (q (w 0xefc10a851f15a6 0x20ac0c882110a4a 0x6121f5c5c50b86 0xac4130865d15b2) (w 0x14343204525855e 0xfac29280fb04aa 0x116c09d85c50a06 0xb0212ac7f31056))) (q (q (w 0xb062868a0b0a06 0x9845058507117e 0x95417882ef04de 0x140212ac82b034a) (w 0xba417388d502fe 0x2cea174c13b08ca 0x126c459452584de 0x12ac27d456795c6)) (q (w 0x5f2159c2b3157e 0x6cc24d85010742 0x20ac15882b3117e 0x27d4172831d0642) (w 0x149459d80010567 0x17e600081a504aa 0x98456085151415 0x1b2445f88d512be)))))))) (q (q (q (q (q (q (q (w 0x17f639e882b0fea 0xd8426383770985 0x126c1ff88b10366 0x143428084670e82) (w 0x16241d085030b7a 0x149445f82e50d92 0xc741748a0d1676 0x6942fc85fd0642)) (q (w 0x4224849702da 0xfaa174c06f1056 0x62c283845b0276 0x22fc2f643eb8322) (w 0x42414a445b9626 0x116c1308343055e 0x159a084c82b07d6 0x14342c442958ed6))) (q (q (w 0xb941a382450ede 0xe3c45f8b3b0da6 0xba439c810905ea 0x5b403781a51056) (w 0x1be0008449092e 0x205a084c60b0349 0x10e424742e98836 0xe3e44a86a88687)) (q (w 0x24d21f5c7370ece 0xbac17944498636 0xa74114445b8cba 0x19a414ec2431066) (w 0x1bc39b85078e1a 0x2c1a2b3c1a50112 0x1cdc3548767061a 0x1bc2b381630b7b)))) (q (q (q (w 0x19a4044829c8bdb 0x17e639b829d8e1a 0xe3a2fec3d5106d 0x17fe39b87670fd2) (w 0x1bc2f685f902c6 0x14fc30245ed834a 0x17e63ae85470a56 0xd1c473814102b9)) (q (w 0x1d840a0c2450112 0x189639b86a90bf2 0x86a31ec75902c6 0x5043b086558a1a) (w 0x18620a0c1a50eba 0x50237bc47108da 0x1cdc3f486a90b7e 0xc142ec41418eb2))) (q (q (w 0x58c31e81408f6b 0x1bc0d285ed0ace 0x1cdc1fa86688acf 0x17b60d2856700de) (w 0x1aa439b86070ecd 0x17e4060463d82c6 0x6943ac87370c7a 0xac2060c5ed00de)) (q (w 0x14943b145f993a2 0x1d9c186847311fa 0x88a292c1a50eca 0x1d7432a42238112) (w 0x694122863d8ec2 0x2a41d080628f8f 0x180c172801f0156 0x22fc41587d90276))))) (q (q (q (q (w 0x14fc3e3831d0c0a 0x1d7411182450ec2 0x1aa429281a50112 0x1d6439b85ed02c6) (w 0x1be060806f0ace 0x2ae0f081990455 0x2c6a060c81f0561 0x1efc383452585fa)) (q (w 0x1984292871c8acf 0x8404485671392 0x27241d687028a4b 0x17b619c85678112) (w 0x1f1e03781a50042 0x5723f3c9c90e0d 0xa6c35047f5824a 0x1ffe0d287e71392))) (q (q (w 0x1bc01087c702c6 0x57c07085f88f8f 0xf7438180208bf3 0x1bc0d2866300f6) (w 0x914102872c9037 0x6640ed86c51652 0x17c44a8857d14e2 0x69421585a50b46)) (q (w 0xf6437b481f9052 0x20ee37f8491091a 0x1b0c3038733103e 0x58c35187270e42) (w 0x8440d81a50112 0x1972303c7c700de 0x136c4748b030662 0x168c4a884e509ce)))) (q (q (q (w 0x1c0a40dc8290b4a 0x2241a382fd1502 0xf645c3815c903f 0x1c0c235846f01ea) (w 0x1f2617e87c902be 0x199c32d866d0cf2 0x22440f8243107b 0x1a6c3e486b8903f)) (q (w 0x57409286a70d5a 0x207c0b188418112 0x2242fc481f834a 0x224c197865c908b) (w 0x2bfc273859d0b86 0x206c086844d055e 0x5b4240884510de 0x181c40f81a51052))) (q (q (w 0x43603780210f8e 0x1c0a0b6c9fb02b9 0x914044816d0a2e 0x4340b1816d908a) (w 0x1bc01081a5103e 0x17e2086c6070f8e 0x181e33585178486 0x58c40dc7f50d55)) (q (w 0x694303c0890c0e 0x1bc08687250f8e 0x207e5148662821b 0xb2c2ec86f70919) (w 0xd1c1a483050612 0x10d4044883a860b 0x58c41d86a28613 0x1c9c21a8089103e)))))) (q (q (q (q (q (w 0x8439886c30e42 0x211e1ee8702903f 0xb1c0ae84b11359 0x215e22e834501ea) (w 0x10d40ce89370cf1 0x199c32d866d0cee 0x2114121823f10de 0x1f1c086881f0042)) (q (w 0x89a333c06f034a 0xd1c044815d05b2 0x1adc21a8564844f 0xbd440782fb0682) (w 0x216e3fa86b685b3 0x1a9c356869b10ad 0x1652430c15d024a 0x216a250c4a50942))) (q (q (w 0x89c16c808910c2 0x69440f866702c6 0x436086806f0042 0x69408686070e49) (w 0x1992086c7c700de 0x1a9216cc739108e 0x22416c81630fea 0x43438f8021034a)) (q (w 0x24f41d8406f80de 0x43628684fd003e 0xb6616382f70689 0x47c15880ab05e1) (w 0x297a055c15d01c2 0x1fb438b848d0a1a 0xbb41df82ea894b 0xefc208865c877f)))) (q (q (q (w 0x10461dc85c50fe6 0x168a101c203061d 0xf044bb46078892 0x11240a8814d0b46) (w 0x264a1e0c0db0636 0x2dcc2d2844d11de 0x7bc178444989b6 0x2d723e3c3210ccf)) (q (w 0x1a40a941338266 0x44c20a8816903f 0x3ec46a84158236 0x2b0457b4817806e) (w 0xf4c05b4847801e 0x2a5c1c4800a90b7 0x21864c08037117e 0x258c1a1839503b9))) (q (q (w 0x83c0a9846908f6 0xf04005831f05e2 0x6921a1c829026e 0x83c0a648638ace) (w 0x199a107c31f05e2 0x218c14e4865863e 0x1efc330429d834a 0x21b61ca80b690c7)) (q (w 0xc7c034815312c6 0x20a409b80370016 0x4dc4bf845a90e3 0x20a41e0487d9052) (w 0x178e41485e29103 0x224e2f1899b05e1 0x224c17a85e3068d 0x220443e818b0f7e))))) (q (q (q (q (w 0x61a2f1c1370112 0x21c4107886501b2 0x20a409b83c10c0a 0x9142f2876090e3) (w 0x7845aa487d9052 0x21f4188488185e2 0x69404485e310e2 0x4dc4bf4311826e)) (q (w 0x21c645b8a7c8bc7 0xdc22780ff022d 0x11a423d8871007a 0x36c177815104ce) (w 0x51a438c1370636 0x1afc385871d0fda 0x69416989c90e22 0x21f61888497027e))) (q (q (w 0x46c06e882d089d 0xa8c3b080e10226 0xbbc1a48251048a 0x1fa4302803b0b7e) (w 0x21c42f1887d0e1a 0xa741888137034a 0x145c009429d80de 0x6941a18ac110ca)) (q (w 0x20ac2c689e7026e 0x90c4ab80128623 0x22418888bf0446 0xc460d28b3b1056) (w 0x234c56085e50ce5 0xc4417a831f1636 0x69459d858d13ce 0xd0e1c386688623)))) (q (q (q (w 0x17bc04a81110159 0x2b04034820f10ca 0x83e2c689e710c2 0x19042f784e71329) (w 0xbc41118245106a 0xec59d826f1056 0x13fc5a58466870f 0x2dc02d839512c6)) (q (w 0x26040c28065015a 0x2cec137882b01a6 0x16344f3813710c2 0x83c1c3803b0316) (w 0x2cec069831110c2 0x6942c689e71056 0xe72188c1371302 0x17e41218677086a))) (q (q (w 0xe1e0d280891056 0xd0a1cec6d71681 0xc440d28089070e 0x1df21a1c06f053a) (w 0x7c456083879522 0x113e59d8845048a 0x113c1228387159d 0xe1e09b81a5108a)) (q (w 0x5bc3168435028d 0xb4c41a86510c1a 0x255c3ef444f852e 0x113e09f82f1089e) (w 0x145e032885b0e05 0x18b430445ef8ca2 0x1c0a0b7c60d02de 0x145c0b7460987a6))))))) (q (q (q (q (q (q (w 0x5be11c80890bde 0x258c1b480dd09fd 0x19405b83e707d2 0x9140b787df0f2e) (w 0x20ac22782f5068e 0x62c0c7803b117e 0x4dc4c081a5070e 0x22ec5b6416f892e)) (q (w 0xec2fc8239106a 0x1f64432800f038e 0x2604044882b10c2 0x1b343ae875b0e92) (w 0xd0c0b787650ece 0x4dc14e8311092e 0x10420b7c1a500de 0x4458b429d9252))) (q (q (w 0x43443743118016 0xe1e12188628687 0x4241c3822d1101 0x22428381a50112) (w 0x272431b422d834a 0x60c234864c870f 0xbc425182ee8307 0x60c14e84690c6a)) (q (w 0xbc214ec2ef1052 0xa7438e8547059e 0x10ac41d429d9052 0x1c2c350871d05fe) (w 0x2243df87110d7e 0x116a14ec29d05de 0x1c72167c31d0642 0x28443341838306)))) (q (q (q (w 0xc843df88d30e2e 0xa7417a8183063a 0x6940448109070e 0x16f2050c22d02de) (w 0x5bc0d280a10c4a 0x60e146865c8143 0x1c2c35087ed1075 0x2244fb87110d7e)) (q (w 0x8b6050816f034a 0x28411681410bfd 0x8c20a40a182de 0x50607d88d50562) (w 0x4c116c30d1635 0x98431940138c92 0x694044834b1676 0x4e00987de853b))) (q (q (w 0xbfe49e83b10a75 0x4e0d2829d0025 0x694111852b10dd 0x2cec2438ac11052) (w 0xd2c0098829034a 0x50441581a50112 0x4e037816f0142 0x7bc007803b1069)) (q (w 0x182429d42239052 0x18cc0be429d8d66 0x2cec130882b070f 0x104604481410696) (w 0xc8e0d283230add 0x14ac2dd85b9172d 0xbd419082cf11a6 0x2cec13084110646))))) (q (q (q (q (w 0x1bc41480130696 0x2840b781a50112 0x2cec13083868027 0x694037882b0282) (w 0xc8e0b780a10212 0x20ac17882c11415 0x2cec130826f0282 0xd0c1a342c1834a)) (q (w 0x2cec16082f505ca 0xacc12a42c1834a 0x69459d826f0582 0x1bc00981090646) (w 0x168a009c0a102de 0x298c4bb803d14f6 0x28424285c28143 0x3fa0b7c57f065e))) (q (q (w 0x95608d80af004a 0x13a408d800b01fd 0x168c2be8369007a 0x207a159c9770b4a) (w 0x25b41b442c18662 0x143c1e2432392ee 0xe1e4e487128687 0xbd41a387bf0705)) (q (w 0x9521c1c06902a6 0x258c4bb803d072a 0x374102425588fe 0x1a412a814f0706) (w 0x258c03b85a484ab 0x25440c814f12ee 0x954004800d01b2 0x1d443e4407780d2)))) (q (q (q (w 0x1e5c396877b0dba 0xe1c0448076812b 0x9740a74077834a 0x914298425582a6) (w 0x374191809507b6 0xcd42d28151098e 0x95403580a112ee 0x239c04a425d8112)) (q (w 0x11a423f847b0646 0x42403b808904ba 0x6940378525070e 0x2da03bc0130042) (w 0x17c41c083bb0222 0xffc26541119612 0xd9403588190222 0x1f940b782750566))) (q (q (w 0x472088c4810582 0x53c01d806b12ee 0x5bc08880d90022 0x42424082c10fca) (w 0x69403780770bda 0x47203bc0130042 0xc8c1b080dd0082 0x261c020c82912ee)) (q (w 0x2d92084c82912ee 0x25dc191804101ba 0x10608488bf1052 0x184274865d11d1) (w 0x105c0a841099052 0x168c084836901ba 0x2844bb83350b4a 0x3740a740a19052)))))) (q (q (q (q (q (w 0x36c089411188f6 0x23a4154811a84bb 0x15f41b480610732 0x20a44bb85a50b46) (w 0x121428f85c484eb 0x42435d42b38662 0x25dc4a885a50b46 0x76c53841099052)) (q (w 0x142160c5a50be2 0x5e2028c0db065e 0xb04538800f0016 0x1772197c8290be2) (w 0x76c58443358cba 0x42c15782b104f6 0x22fc0c28067029e 0x1214414832f066a))) (q (q (w 0xac40ec81128217 0x42c06c80f90022 0x9d413e8a708217 0x6440c583310566) (w 0x1e842fc427d9052 0x1060d280890082 0xbd458d883d0cc5 0x54a159c1a50112)) (q (w 0x104305847f00da 0x21b2036c2b3034a 0x1a44148369007a 0x234c10280948567) (w 0xacc23f815305ea 0x224414834b0222 0x1b60368069034a 0xac4005802304b9)))) (q (q (q (w 0x1742011c0fb117e 0x4d4098809582fa 0x3640c2833484bb 0xd1c17a815101b6) (w 0xf0c1de853b0f42 0x10423f825500ce 0x1b4011825d034a 0x11fc12a40419052)) (q (w 0x97402080a100d6 0x106414806d0046 0x142033c8290215 0x8c12e806702de) (w 0x1204414827d0212 0x1bc03b80410047 0x82020c0130042 0x14602080130ffe))) (q (q (w 0x1ccc331822d0d45 0x2c6c3fa865880cf 0x6940448067101e 0x18742b98a7080cf) (w 0x81422585a50b46 0x23a2036c8290322 0x139c26d86c50c6a 0x234c396806d02ae)) (q (w 0x1ccc351830d08e6 0x19c42081a51052 0x1440a0816d034a 0x840d2806f0082) (w 0x25640cf40418026 0x1c6c0ce871c80a3 0x272438886bf0e16 0x6943f38051047e))))) (q (q (q (q (w 0xf6c25240518042 0x1fb41a3849105ea 0xbd41a0856480cf 0x1c6c033808910ae) (w 0x1c4435f870b0fda 0x840d287e71392 0x269c5a0405180a2 0xa5c46c814680cf)) (q (w 0xc14101406d886a 0x1b0c1a482c70596 0xd1c04487270e42 0x1c9c0368b45086a) (w 0x166203bc6c30e42 0xc241a0830f050e 0x10d439387210d86 0x1752050c23f0472))) (q (q (w 0x3d407882b10f86 0x26bc0ae815f01c2 0x2841a28089058e 0x1c9c398806d00ee) (w 0x692036c6c30e42 0xedc10d4077844e 0x1e1417a82fd0f36 0x2860d282450f2a)) (q (w 0x17a40ae80671355 0x1c0c1a280f507b2 0x1b943c1875508ba 0x146c32e40678112) (w 0x30429d82af04fe 0xd1407083d30bd2 0x19c3cd845d0e06 0x1e1414b81010142)))) (q (q (q (w 0x1e5411f82390112 0x1b403b81a5048a 0x30c0414067834a 0xf5420584768107) (w 0x10d4381848d0b32 0x15943ab8787168a 0xbd417d82fd0682 0xf42050c089086a)) (q (w 0x5cc42b835506ae 0xabc250825105ba 0x22421a845d01c2 0x1b403380770142) (w 0x4c010804100a2 0x137c29e4013834a 0x224055815e8083 0x1d6419c81a480a3))) (q (q (w 0x27d414a40678026 0x62c369822300db 0x2cec107886104de 0x1dac09b80d30782) (w 0x1b203bc1a51056 0x9bc2b187c705ca 0x1b4c09d8b3b0246 0x19ac03b86ab102e)) (q (w 0x694415875907ea 0x4c3b9806f00ce 0x1b6122884a80cf 0x2c844d685f30351) (w 0x13402789a90456 0x4fc24b856d0eea 0xb4c3a586d10ed2 0x69411f80890b1a))))))))) (q (q (q (q (q (q (q (q (w 0xb9414a86d280ef 0x2cec028814104de 0x1dc0c0853f1056 0x211408f82450ede) (w 0x3d4078870f02ba 0x22422e80e109aa 0x19c3b581a500de 0x16ca028c0130eb2)) (q (w 0x174c14189ab0a12 0xd140ae84b10c7e 0x29d411c823f01ea 0x1dd4422845d05fa) (w 0x2243a586d10ed2 0x12c416c85d280cf 0x8e411f80f502ba 0x1da43b9884508ba))) (q (q (w 0x1de044874b0da2 0x19c03b80231035 0x14439283390112 0x1bc0d280130eb2) (w 0x8e46b85aa8027 0x14615e84350b35 0x1812033c7a5029d 0x20a42f240778636)) (q (w 0x2c00886408143 0x136c55140ab801e 0x83455040c38892 0x8ec2ac40d389f6) (w 0x136c011410b8aae 0xe6c4ff87408047 0x119a091c501109a 0xf34245839b08d2)))) (q (q (q (w 0x51e46b85a48283 0x1bc404487bf0e6d 0x20da0b6c0130e12 0x224378416f87e2) (w 0xc8c3098a0c8303 0x144428780a112ee 0xe6c1ed84f90e82 0xdc439e8b21079e)) (q (w 0x4c3788739033b 0x4c39f81810e6e 0x10c1e341818936 0x144406085d715ae) (w 0xfc427c87410c32 0xf541ec80e101ea 0x108c1cd83d307b6 0x2c841e78971084e))) (q (q (w 0x1cd4363873b0e7a 0x10d404483710de2 0x126c3a1873f0de2 0x1ce40c087370e8a) (w 0x16820c0c01302da 0x66426382ad0aa2 0x67424984b90966 0x22439b873906e2)) (q (w 0x6760b680130de2 0x1be406081b51419 0xf4c1ed80e10e82 0x1cfc1b88919084e) (w 0x8ac0f081228183 0x34c22c85c48247 0x10d4060419f89f2 0x67404487450e72))))) (q (q (q (q (w 0x1bc40b6873f0302 0x30600987370026 0x1bec47882751429 0xa242e24181968e) (w 0x107c0848a0d0a26 0xab427189d90742 0x1fac5a384c30562 0x2832084c73d00c2)) (q (w 0x12ec1cf86ed083e 0x60408481b304ea 0x18439e83770fd6 0x131c4834109968e) (w 0x8e01181470e82 0x1c7c0b082db0455 0x2cdc07081990a92 0x112406184c30abe))) (q (q (w 0xddc37884db16e6 0x1c0a030cb4700c2 0x1843a080c387b6 0x1cdc3a180230926) (w 0x8a030c6f10112 0x22408480610932 0x1bc00986f10e72 0x250a011c16d0182)) (q (w 0x219c3a0873907b6 0xac40cc81230976 0x1ce43a2873713fa 0x5b406086f10112) (w 0x502030c0230026 0xdb408f804d0bfa 0xfbc1f983f106e6 0x109421381610456)))) (q (q (q (w 0xabc15680e10332 0xaa41c8811a8213 0x285425e88f511ae 0x42412885490926) (w 0x1d1c2b08595098e 0x1b1c39d806f00c2 0x1cdc21a87430e6a 0x22439c80230e8a)) (q (w 0x3045a380130de2 0x9c40be402382da 0x11841d0855d00c3 0x22411581e11342) (w 0x28540cc80130de2 0x8c24c816d168e 0x26243b340138182 0xc9c55f40238cd2))) (q (q (w 0xefc13c406f8656 0xa442ac40c18fe6 0x4419a41098512 0x5060b483528247) (w 0x51e0b285c90d55 0xbaa0b6c4ab01a5 0x2afc0698aa50956 0x6061a9801281a7)) (q (w 0x249402e854f08cd 0x1fac1f681fd10aa 0xd3449e84f7041a 0x129c580810d003e) (w 0x20c202ec50d033e 0x159a086c51105fe 0x4c00d81a502d2 0x24ac418419d8302)))))) (q (q (q (q (q (w 0x1c940a3866a8353 0x4c0c08169033a 0x1aac2e4866a828f 0x17ec3ac41818e4a) (w 0x1ec334419d8cd2 0xd4c0008022836b 0x8e18c8141118a 0x51c011810f0eb1)) (q (w 0x4c1a680130282 0x2a4408681228047 0x27f4157410d8512 0x4c0118141021a) (w 0x67c2558122821b 0x43e195832700de 0x69404482890c05 0x235407c8178828f))) (q (q (w 0x19620cfc2af055a 0x27ec1238663024a 0x51c0d480d283fb 0x5a4044810d0872) (w 0x8c08781a506a6 0x1e742fc40d38026 0x22408680d30ede 0x4c011835302d2)) (q (w 0x2dec39140d3834a 0x4c069834c821b 0x13ec17288e881a7 0xd8c25484ab11ea) (w 0xc4c18a8123157e 0x4c01180d3069a 0x43e1d0818481a7 0x5720a3c089080d)))) (q (q (q (w 0x664114808903fa 0x50402e8089028e 0x8c0d28b7f0676 0x34c0c6818b0026) (w 0x1d8a02ec013069a 0x4ec3b288c911fa 0x1d643ec85e508e6 0xd4c00086a90ece)) (q (w 0x231441588bf031e 0x18a000c31905ea 0x4ec0fd85891666 0x62c18c8001030a) (w 0xd3445f882b021e 0x34c0a0809100ba 0x29c2000c0130046 0x4e0d984e31612))) (q (q (w 0x1a12011c77d0155 0x176139867b0536 0x22a2031c2190002 0xd3418c8063021a) (w 0x2461b8878a80c7 0x1cda031c8e300c5 0x18c055c68704e6 0x2c32031c2190002)) (q (w 0x19bc18840d385d6 0x268410889408353 0x80e139869883fb 0x1234107cb6b0ecd) (w 0x11cc139867a8437 0x88e10c80010406 0x1232113c4730d6d 0x1aca111c21b0446))))) (q (q (q (q (w 0x1242114c79708e6 0x10dc3b3422b8872 0x89c3cd422d8d32 0xd942908aa0844f) (w 0x12ec5b984e108a2 0x202c47485a30b42 0x91e0c882890522 0x864000805d0435)) (q (w 0x19ec577869280bb 0x1d8410788e68437 0x86e116821b086e 0x123c10784730539) (w 0x86c291853b07a6 0x8640008089045a 0xd34109832900ba 0x441482470246))) (q (q (w 0x88a02ec34d0432 0x91e10c800114ca 0x5b212ac34d064a 0x5b610c8123157e) (w 0x9540b68329048d 0x111a02ec34d00ba 0x19fc35789e708e6 0xc5c18a81230dd6)) (q (w 0x864000805d0626 0xf4c23a405d869a 0x17434f84910456 0x10e4495846682db) (w 0xab40a581450aa6 0x16940ed84e706a6 0xc5c0b6842b0b46 0x17434f8089069a)))) (q (q (q (w 0x14f40ed81468297 0x299424883d300ba 0x8ac10c80010296 0x40a58a650d3e) (w 0x11d411441478432 0x123424883db07a6 0x86a0a5c05d028e 0x40a58a7709ce)) (q (w 0x17602e81470432 0x88a019c0330205 0x8640008a65028e 0x10dc348405d80ba) (w 0x86400080aa8207 0xcfc02ec06300ba 0x2ae0b3829880c7 0x14020a3c3dd0ce9))) (q (q (w 0x2c561414b83f6 0x3e4445416d801e 0x20a45228a708437 0x23a45478a708447) (w 0x1a4c21b87608453 0x1a1421b87228457 0x19ec21b86a8848f 0x976194835084ab)) (q (w 0x2ad2055c0ab0041 0x6345784275819a 0x9f6548882084f3 0x1472141c1910b09) (w 0x5d443942878326 0x7760c981dc852b 0x2912102c1930409 0x20a407242999052))))))) (q (q (q (q (q (q (w 0xa6e0c98b8c81cb 0xb020abca9102ad 0x634009429d831a 0x12654880488027) (w 0x246214dc3310535 0xd8452342b387ba 0x84610882ea8583 0x1eb2069c65d01a5)) (q (w 0x84c55242c7826e 0xb66136817c8597 0xb6e39184350e49 0xbae3ba84350ecd) (w 0x66a17fc1ed0465 0xca41a6419b831a 0x2aa421a8b12860b 0x10d43b743098c0a))) (q (q (w 0x1cc2186c7950ec2 0x2294358431185b6 0xbc419088468637 0xc8c0f788468647) (w 0xbbc136817a83df 0x58c089432385e2 0x7e4459411381b2 0xcbe0b1814c8653)) (q (w 0xcd60fb826d05e5 0x252219cc03b0225 0x5f4179433b84e2 0x8c219ac33503ee) (w 0x2664191434b8356 0xc2e1ac830a86c3 0x34606780d10ab9 0x444059803d1615)))) (q (q (q (w 0x1644032808b106a 0x4461f9816e8167 0x14d20b7c1f505e5 0x19621b2c4a90956) (w 0x3a4347438180f2 0x1e433c40e98e26 0xe1e0448b188707 0x12d21c8c6470f3d)) (q (w 0x21d434543998926 0xefe3de87408777 0xd221e0c8eb0ef9 0x7ac32e412d825a) (w 0xf0e17882ef04d2 0xc1a1e2c1bb1379 0xbd448a4307835e 0x1e9402443c7868a))) (q (q (w 0xfbe18c8aac8093 0x2b721facaf915ad 0x8cc0d243ff804a 0x105601381c48823) (w 0x105e11889c70465 0x108e22084450c31 0x175a220c21502a9 0x123c1e68b41009e)) (q (w 0x112609b8ace888f 0x3f6003800d01f9 0x113e20280c5106d 0x299a22dc51b0a75) (w 0x2ec0ad447588e6 0x2da05dc0e3020a 0x2a7223dc1150f4a 0x9b456a447f801a))))) (q (q (q (q (w 0x17602e8738890b 0x2302245c4e70b41 0x2c5534497824a 0x128e17f800f801e) (w 0xa9a252c2590e59 0x295c2d344cb84b2 0x6241fd841c89ab 0x213c355428f851e)) (q (w 0x23d41c584bc87f7 0x2da41ae84be883b 0x1ea444344bd89de 0x13842d244e9868a) (w 0xa44144855a89ff 0x14260f6864e8a0f 0x22f228bc3130699 0x169228ec67b01d6))) (q (q (w 0x8c2016c2b1005a 0x247c302451f8976 0x7dc11889cd0976 0x23401b80b48a43) (w 0x1f640998b4c8a4b 0x4dc5bf80208267 0x14fe039815c8a57 0x19a03bc31f00ed)) (q (w 0xf8408a4067814a 0x3fc08d40a580e6 0x58c01d80a501b2 0x294012811a814b) (w 0x2da052c03b02c6 0x79218fc06b07ce 0x22740b1806701ba 0xc7c4bb87650fd2)))) (q (q (q (w 0x231401d81630eba 0x294215852b0036 0x1d943f4852880cf 0x1d643ae806b12ee) (w 0x10ac00d88c50e6e 0x19e0338761014a 0x58c033890d016d 0x294215803b0eb2)) (q (w 0x58c48680b480cf 0x296033803b0eb2 0x10ac01d81630239 0x1ac43b40b7814a) (w 0x3fc01580ad03be 0xec0b1875d0236 0x374052842b00ce 0x19c05a80b701b2))) (q (q (w 0x26fa033c03b02c6 0x14ac00d806700ee 0x36433387d8814b 0x19c03b8069029a) (w 0x2b60b1852b0036 0x36c0a680650265 0x1dc0b1852b0c0a 0x2b6056801b00ce)) (q (w 0x294070845d0de9 0x7944738760814b 0x1a40a980af08d2 0x1d7406e80db0c0a) (w 0x237c08a40af82c6 0xdc05280af02a2 0x19c03b8759015a 0x2b60b1852b0036)))))) (q (q (q (q (q (w 0x11a405188b70229 0x1d640b18151029a 0x2b400d806700ee 0x216c24740a5814a) (w 0x16417840af806e 0x54c23480af0fb2 0x36406d860500d2 0x1dc056852b014a)) (q (w 0x6c0b1875900ce 0x19e20c80de80b3 0x2432052c0590d11 0xa41bb40ad8856) (w 0xc4c18a8604815f 0x3760008450816f 0x138c08ac8d711c1 0x6c24c89ca8237))) (q (q (w 0x181410982528267 0x53609984990236 0x298208dc4990235 0x4f401780530ae6) (w 0x1d7400d849903e2 0xbe099811b0c0a 0xf0c57d81eb00ad 0x53408d8605005e)) (q (w 0xbe00d875d0266 0x25bc029c0010d11 0x294424c89d504a2 0xbbc231855c8237) (w 0x46c099c2690212 0x1b43b2411b8932 0x46c39b870d0dea 0x1b600d802f0e1a)))) (q (q (q (w 0x1c3403682c300a5 0x2ab2017c02f0eca 0x2734302406d8426 0xbc0fb880500da) (w 0xbe00d84990266 0xfbc39b87e9078d 0x6c0fb8aa50766 0x8c208dc18b0a46)) (q (w 0x7ac0a6c233082a 0x6c099811b0c0a 0x2bac4cf411b805e 0x290c2a881f702a7) (w 0x148c25a84c90eca 0x8c40cc84930ebe 0xbc00d811b03ee 0x1aa415d80a4805f))) (q (q (w 0x29638688110692 0x1bd403ec00100f9 0x77e0fb83c68237 0x94e08d802f0ec5) (w 0x9a6289839f1005 0x23842d188a10c09 0x1692178caa50936 0x8c40a684fb0976)) (q (w 0x6440c5893f0426 0x46c29181f705e2 0x94c2a087e90036 0x240c1c8425396de) (w 0xe1445885310412 0x11c41ed849103c6 0x1d24366875b08da 0x94c2d482b5057a))))) (q (q (q (q (w 0x239c39b870d0576 0x2e420f1c6a90eb2 0x93c1a3830f0416 0x78c09f80590cd2) (w 0xad434482530b52 0x1b343ad82bb0572 0x1cdc00d82d30e1a 0x6c08d873703be)) (q (w 0xbe017811a83bf 0x2dc5528af30935 0x2ab43fb81f70632 0x6c291811b005e) (w 0x22842e0402f83be 0x7dc426411b863a 0x13041c580ae83bf 0x137c0d78041046a))) (q (q (w 0x1d840ef801a8083 0x22845b940af805e 0x297451f81f70c0a 0x6c01787610eca) (w 0xbc29e876083c7 0x94e3f485968417 0x6c2638915016e 0x107410542f18b1a)) (q (w 0x6c0fb89cd05e2 0x94e2c682528417 0x2bc0f18aab0415 0x14041e9892a815f) (w 0x105c119853d00e6 0x6c0fb802f0ec2 0xa240a940af815e 0x126c2908153922a)))) (q (q (q (w 0x2bc0fb802f0ec2 0x179c30240af8036 0x6c24d811b143a 0x46e01787610a1a) (w 0x181418e802f0c79 0x1d842f381e38036 0x46c0f8849b005e 0xb0c2cc411b8036)) (q (w 0xbc63448a650417 0x1af43b28aab0002 0xbc3b080af0e1a 0x1522187c11b0936) (w 0x2dcc12887651556 0x1d8427982ed1142 0x126c2498763005e 0xbc218ac01b0236))) (q (q (w 0x1d6423986a9069e 0x2aac3ac848f0b1a 0x372178c3d30ece 0xe542d085ab0b02) (w 0xc3c178876509b6 0x1d84057870d062a 0xbc608d849b005e 0x7c427989270c09)) (q (w 0xbc3b082f1127e 0x16ca178c01b0936 0x9e428187651556 0xbc417a80b7124e) (w 0x126c01787610036 0x16aa178c11b0ece 0x19a2187cb731326 0x23e402c83018602)))))))) (q (q (q (q (q (q (w 0xaf405786f50b32 0x2aac17887370e1a 0x1d6423a86a90236 0x2aac17887370ece) (w 0x136c0ab411b8236 0x55c08d876482af 0x46e01787610936 0xaec21186d70689)) (q (w 0x11cc35480590d12 0x1d24366875b08de 0x15f426a41578e1a 0x1aa43da86f685e3) (w 0x29945a2834500b2 0x1d9c17887650fd2 0x1d6c11f823902ae 0x79437a87490d9a))) (q (q (w 0xbc3b087590eba 0xc5619f842b08d2 0x212c3b382f10ec9 0x7943868315014a) (w 0x10ac24784690eba 0xbc3b087590922 0x1aa2178c0af07a6 0x29443b38473112e)) (q (w 0x1d6424782f10e6e 0x119a178c3d30036 0xc5c09b82ef131e 0x123c23484730d52) (w 0x1d9c1e987590582 0x19a403d83cd0736 0x62177ca5107a6 0x177c121824b0dde)))) (q (q (q (w 0xdf417786190e6e 0x123c2488409074e 0x1ec1e683cf0eb2 0x1d6c00d82f10cd2) (w 0x2bc37a870d0e92 0x7c3b0401987a6 0x2dc1a6424b805e 0xd34555883e85df)) (q (w 0x1d9c17784e70eca 0x14ec177c5030a7a 0x94e555825285e3 0x38434480370061) (w 0x1f6415082a70576 0x19a424f80b904b6 0x21c03d823f0472 0x89425a80730102))) (q (q (w 0x210c1ba81c104fe 0x136c27286050342 0x94c3b284e71012 0xbc3b0870d098e) (w 0x1cdc05786f50ec6 0x7c4178853d0063 0x1d8400d81e103f6 0x1ee00c824b005e)) (q (w 0x92c29e83a10061 0xbc3b088830032 0xc608d807b0a02 0x16dc2a183410541) (w 0xf3430b83ab0b62 0x2c62040c21d135e 0xdbc04080a5036a 0x9fc25b84b50802))))) (q (q (q (q (w 0x139430281a106d2 0x94c3b284e71012 0x1d24366875b098e 0xbc3b0875d0e1a) (w 0x1d9c05786f50ec6 0x92c018853d0e6e 0xbc3b088830032 0x140c280839b076a)) (q (w 0xbbc08d807b09f6 0x6c125807b09f6 0x6408d802f0ec2 0xc6528801a8033) (w 0x2dda03dcaad0035 0xbd401887370916 0x18145ca802f0ec2 0x6c03d82f5063a))) (q (q (w 0x1ee01887370032 0x1d7429d81e50601 0x15dc3b2850d0103 0xbc3b0870d0ae2) (w 0x1bd401887370032 0x16fc52a407b80f6 0xbc3b080310e6e 0x1fa42738b08810f)) (q (w 0x1d84302807b010e 0x1ee0188019005e 0x1ee03d818d03c5 0x15dc37a80810ec9) (w 0x146c2828a071456 0x1d84386807b0642 0x1cdc00d8019005e 0x139c5bb40318062)))) (q (q (q (w 0x1ee39b802f0ec2 0x97c24a86150c01 0xa8415284b5017e 0x1dc1f540818342) (w 0x21c15d8052810f 0xc4386873700f6 0x14e10c82f50036 0xb0c34481410339)) (q (w 0x139c3b280310ece 0x1ee386802f0ec2 0x1ec2cb85690101 0x642a082d30e1a) (w 0x1d9426380310ece 0x137c3af801b09ce 0xc5c354802f0ec2 0x14e00d8053016e))) (q (q (w 0x2dc26f81f7082d 0x14c0d2802f0ec2 0x7dc0a6407b8036 0x20600d8053034a) (w 0x126428481090679 0xc400c80770102 0x1ec00d8053034a 0x14c0d281f71376)) (q (w 0x1de1a680538036 0x56c0af80830545 0x2c444d4812d135e 0x1c343a486cd0eb6) (w 0x1cdc3b280310ece 0x1641c7407b8fd2 0xc43b388330cd2 0x1663f4873700f6)))))) (q (q (q (q (q (w 0x16403dcaad0349 0x166029801b00ee 0x85a03bc3990279 0x7c428881dd077a) (w 0x15d42b9860506d2 0x6c00c80770eba 0x13942738053098e 0x202438681a10ec2)) (q (w 0x6c03d802f00b2 0xe1c386405380a6 0x12440ab848e80b3 0xf4c3ac80310ece) (w 0x90c11f86690a7a 0x14c017876100b2 0xc5c4b086a880b3 0x1d6429e83d3069a))) (q (q (w 0xc43b380590e6e 0x14c00d802f0ec2 0x14f424c841c80b3 0x6402980590ebe) (w 0xcf202cc02f0ec2 0x1f641a982f3025e 0x6b4054818d0f8a 0xfa447784d3029a)) (q (w 0x14dc2888aad0a7a 0x14c0fb82330462 0xbc3b080190062 0xc600d80590dea) (w 0x1de119847f011d 0x15543ac861b08cd 0x267c3e2884900b6 0xc429e83d300ee)))) (q (q (q (w 0x7dc1188233004e 0xbc3b0801900a6 0x6600d80590dea 0x6e21684330c31) (w 0x5c10382851071 0xd2405d810503a6 0x16da00bc15f020e 0x1df456b402f85fa)) (q (w 0xb9c15740318356 0x14c43d8acc80a7 0x6e40188213041a 0xc40db83608063) (w 0x33c09d864080a7 0x7ac17681b700a6 0x7dc56f40598062 0x16456087fb0c82))) (q (q (w 0x14c01881ab0efa 0xd12018c2b1036e 0x15c1794017802e 0x8c2029c031090a) (w 0xc402980578552 0x100c1fb403183ee 0x15aa029c4270852 0xbf401785b30816)) (q (w 0xfc1c980b0805f 0xdfc0ae403f86d2 0x3cc15a82b905f2 0x1660af8349068e) (w 0x3bc16f82f70ba5 0x12c4314405b82b2 0xa5402d815b0546 0xae403f808500b7))))) (w 0xd1c1a4805905f2 0xe601c811880b3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425561),(1,5839020054),(2,14794586003383372562438),(5,1026919682631073927),(7,8412526041763293757582),(8,1026919682631073939),(9,9335174024610325127337),(11,2028458857761755621914343507148810),(12,1491030),(13,123314123386405015691821122),(15,16980517072),(16,12886425686),(17,1080962878159519856),(22,1121523863920238758),(23,921065172587917929112461074484),(24,1080966727188471920),(25,5354774034573095824041765148688390),(28,7969898747490334834823),(31,564566249962185813482026418316),(32,1085494518957334697),(34,9664462870),(36,132506453778649),(40,4464580493531110973495),(41,12470512452018630737938),(42,111611974123661),(43,824257149844930711),(44,30225580753349874091950114),(45,136123914217843328727649065152279419633670),(46,105565397712943),(47,15167873163),(48,1094475326778589318),(49,106115153797167),(51,995394484165582994),(54,130304678682797),(55,1139535513248047272),(58,102816082665614),(62,12215238703),(72,1080990361923018823),(73,1117025214578606253),(74,100615112966278),(76,1080963972637327414),(79,139104395952309),(80,16712081577),(85,102265118662742),(86,14564335713),(89,4888625268034374978970069171839115),(96,9334899280843397021864),(97,62128917241870),(104,133605830647955),(105,76472970675220451356410024),(106,63475173277808086433841299),(110,119311240331438),(114,76171514204273412018692263),(115,15503646895),(116,125906296438807),(126,10201784459),(129,8486186877131357364311),(132,133605830926517),(133,9003105606937009897652),(134,102265051070491),(135,111611772813446),(136,19109680895795185690677187267669344262),(137,5792966772361025167496),(138,1121523866068074665),(144,53332153073689),(145,1026921332435419304),(147,133606166282374),(153,133605830910133),(158,1121530463943147702),(160,12953264273),(161,132506319282349),(163,1089950282312065105),(165,124258371461259),(166,1035927981598785704),(169,102816485335210),(182,1026919682631073959),(183,842270998598467723),(188,91819019944070),(189,94018043199622),(190,98416089710726),(191,124804368777350),(192,102265051545696),(193,1103507265045233832),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,132506654941329),(205,1089973376687399081),(207,100617260572810),(210,1425454),(211,10847144907794660253702),(212,810742502202146832),(222,12549734422),(223,8523413684433464967302),(225,1035923583082487942),(226,1035927981128999046),(228,1139531664621674667),(230,8966153550553756844200),(231,891353100192596835057327996998),(234,129755929501869),(239,1139543212044017839),(242,1085492868750647441),(243,12282355881),(244,11677655065),(247,76472970648196653763477643),(249,1171478),(254,133606166577325),(257,1134990677303287855),(258,1121528812594897041),(261,544999332492271641),(263,1134992874514653270),(264,1067478468093370536),(269,100617461899411),(271,3288653839),(272,12550070327),(273,623997044361407791257596911796),(275,9298275991627162722397),(276,73148498426729119549341864),(277,1080947480969617497),(278,1134990677303369817),(279,12282380314),(285,950361788171845811),(286,8707890142817189241002),(288,6752197464743073595478),(291,837753100084912186),(298,702645111263797276),(302,106114483224733),(308,139101979762863),(313,5838856217),(314,103366643605651),(315,1089973376620331187),(316,1135044011537260713),(317,1089973376486105234),(318,1117025214578606248),(320,1139544861445783740),(321,9335169527061702738093),(323,1139543209426657434),(327,604181238061297189234534334598),(332,76171514204273412018700455),(333,139104395567261),(334,9335174016363987919017),(335,91816201084998),(345,463924093771718670),(351,12953493683),(352,14295900304),(354,35738087759897),(355,106115422896285),(357,9298240007367478976682),(359,9335079425928473149594),(360,66526963794007),(362,5838921745),(364,842273747645841542),(365,102262702284858),(372,134702188167317),(373,138546787590233),(383,11745468558),(386,12953428125),(387,1121523314097250473),(388,1116991675178483801),(389,37480390175748646505087004),(390,136355548889177),(391,9298280542513911357620),(392,136351924822074),(397,1035913683047768086),(401,6936818045460759527558),(404,15168037003),(407,56825306493165181198278796),(410,6899906538516784431238),(411,1135012671898730652),(412,6235706646178032672913),(413,133605830877331),(417,8892321549808993648780),(421,100617059385513),(430,128104850071694),(434,16175112400),(444,22972357881545279064326150),(448,85771570872335),(449,138548129792015),(452,6383294111765278867592),(454,12282355847),(462,20771215915288153484462613428554760226),(470,819734303528853558),(472,114912589840528),(474,15168282794),(475,1139547061072363632),(476,1139547611231649980),(477,83569326612506),(479,8855301932278463569979),(480,1080989811160612952),(482,127005338247303),(491,68727060889677),(495,79172421288017),(498,15369650290),(506,8412557571358933221526),(507,1522279351851835410),(509,702614322790490168),(511,824254950485975175),(515,12282281998),(519,133605831123122),(520,11409670190),(527,139102986518701),(529,123314123386405014953541657),(540,131951059804241),(544,71636972226331059042861204),(547,170157800778008366903696169689291595825158),(548,8412557571358597644445),(551,16617236416925606785221221818539524102),(553,16644776088),(554,819754099772031030),(557,139104395853997),(558,385046),(571,307039356319737415769300418588),(572,139104530301141),(573,4624936607492623158634518515122312),(577,1089970077414260850),(579,139100771688602),(587,47832715681821),(589,16242229475),(592,8121000024),(593,1026919682832400526),(594,8855274888140710928435),(600,14351864159359312551942),(606,9150666051479267565734),(613,517946396431925270),(614,12470512452569527910470),(615,1121529913046376658),(616,1581117),(617,11745239179),(619,1062974868466008232),(620,55012581810496695578968118),(628,6899883972134162595865),(629,1080992019110232232),(630,1117020816129196200),(631,9150666051479267508390),(639,136904701575369),(643,133604757184693),(644,124257498947757),(645,12550791183),(651,12953542837),(654,702645110592208913),(655,1049465722005479594),(658,7674633752569162375303),(659,102816081961015),(665,1139543209426657435),(671,1171482),(678,9150404794861318774800),(694,163425615864559321056148537350),(705,9335156008563756302517),(707,1117027414004367540),(709,1135043461982617780),(712,96218677125259),(719,16711983320),(725,136905372786904),(741,14351864145614343323654),(742,1139547611231740086),(743,14499438098204019736582),(745,14315123789751604543522),(746,14942159955973048975366),(747,15089733908562725388294),(748,15089887040847405711394),(753,12550774941),(757,400868200960679950),(760,139104933011672),(762,6241755206),(770,98967590600790),(771,9187451429043353919642),(775,842269348726972551),(776,3219821),(780,15052993570294320398402),(781,14831853648),(784,3187027),(785,7584096344),(789,16175087821),(791,1035926881885814886),(792,1089951383434608754),(800,1080944184179867760),(801,102816082608270),(802,6510272585),(809,136355885326525),(810,139104396017852),(814,1026919683100868776),(815,76169411027715291604025498),(831,810742502202212376),(832,136903694819497),(846,1121528813870096557),(847,12953297041),(864,819735405792378934),(866,837768498281513018),(868,864771402066083904),(869,15089828501748159987722),(871,14315123807345938333762),(873,80273610948704),(877,2028456387322249135360833805762570),(879,181424787914822),(881,12507189738243388162054),(883,9187577554025263325362),(885,1135006073687965820),(892,16174940333),(893,16980394189),(894,9335174027361922941128),(895,15089828501748160110606),(898,53332153073681),(977,508963389251969098),(979,1117019159009239136),(981,133606233923782),(983,1139547611231781084),(984,1026940026280878283),(985,53332153016342),(987,100617059246215),(988,9335147008512400974026),(989,62126769504303),(991,5838921742),(992,100617260572819),(994,1094477525801844870),(997,15839125643),(998,132502896615563),(999,3691192334),(1000,1139543212379734217),(1001,1044962122311065775),(1002,1139547611231568050),(1003,139104396001482),(1004,80273610948694),(1005,2176963522319282823190),(1006,134702725243034),(1007,1134987379708313724),(1008,2535581007851665260734022372622370),(1009,98410317701146),(1010,16980418780),(1013,139103523545288),(1014,136351656386614),(1015,1121529912374952103),(1016,1116998272918749241),(1017,16980418748),(1018,3959660558),(1019,12953542829),(1020,16309330098),(1022,103366643826827),(1024,12550791334),(1026,133606502359210),(1027,9298280537558256320614),(1030,1040432130981970062),(1033,544997684231585830),(1034,783706608773414958),(1038,102816082436235),(1041,100617059377294),(1042,1035930179346415643),(1043,869297544702107818),(1044,2040037),(1045,102816619372691),(1046,16175014089),(1047,120960373448843),(1048,13557538989),(1050,770203506942501000),(1060,15167774859),(1062,139104396001450),(1064,12550791310),(1065,9335043359741414219832),(1066,139104597450972),(1068,139102986403957),(1070,139104060407989),(1071,103915594293390),(1075,16980517096),(1076,123615616849935886723506194),(1077,139104865886425),(1084,1269782),(1085,1094477526070542490),(1087,1139543212178481356),(1089,132506319167658),(1090,133603213631638),(1091,5838684185),(1092,1094498968359362743),(1094,563016481593032760),(1095,134156727935186),(1096,47832715468825),(1100,136905372786896),(1101,16174940265),(1102,1085481867526471736),(1103,8892267458776856535065),(1105,213009),(1106,3959660566),(1107,4464621029226963206169),(1108,385050),(1109,139102986395821),(1110,1099011914909311159),(1111,851278747542053002),(1112,62129655578721),(1115,14563418204),(1118,180241),(1119,100616656593031),(1120,5838921754),(1121,48384350666807),(1122,106115422724249),(1126,14563549281),(1127,56630755123222),(1128,14831853656),(1129,62126769537071),(1130,12282380423),(1132,68725987016733),(1133,56630755123282),(1134,544983387359035417),(1136,136904701575337),(1139,7584096348),(1140,1035928531555958952),(1141,62128917282904),(1142,76171477315283916290687186),(1145,1121529913046130869),(1149,1121529911972389045),(1150,563016481593065532),(1151,57181517660247),(1152,136905506881717),(1154,53332152991769),(1156,47832514355250),(1157,9187577545770603921478),(1158,14026547288),(1160,562985691509047338),(1161,1425430),(1164,56630687957006),(1165,139104932790485),(1166,1094477525197996179),(1168,1121515062860415036),(1170,9335169527061703000269),(1172,1139547609687875765),(1174,108807788399861599707005000),(1175,544999334170198057),(1176,13429792699393166245964),(1177,1085494518957547718),(1179,139104394944600),(1181,132506990485703),(1182,16175169737),(1185,66526963753040),(1187,1139544311555612853),(1189,2250768520160596942870),(1191,8929066404872709161106),(1192,139104932790453),(1193,1139544311555645621),(1196,68723839295536),(1198,106115422855322),(1200,68725986951197),(1201,125359158263965),(1202,247603725590029681966163705866),(1204,30226244903699869036232770),(1205,76473745668182069678473425),(1206,136905372664009),(1210,34760417735056926087594018),(1211,1121521666105114777),(1213,990902974602207254),(1214,116004383023126),(1216,842273747780214938),(1217,9298240001317547622554),(1218,139102986281117),(1219,136905372663977),(1221,1139544312226742453),(1222,1094478076094898349),(1224,76473745654662473696542925),(1231,102816284008602),(1232,133606166577322),(1233,11745214507),(1235,15089733922307694616582),(1237,68725651284021),(1240,102816485294234),(1241,1094478076094660755),(1244,133605831155925),(1247,103366643802266),(1249,1094501718346637516),(1250,5838675982),(1254,127005338452137),(1255,103366643761299),(1258,9298276039463032750258),(1260,98416425255046),(1261,8966135548799832473746),(1263,127005875363990),(1264,6567734513308464062525),(1265,788210208669253766),(1266,1135039063399309484),(1267,1876088),(1268,91812912316438),(1269,517946396499173414),(1270,127008760782983),(1274,1237039),(1275,11677655095),(1276,131953609867318),(1277,1080966175620202523),(1278,1425559),(1280,56630687907854),(1282,1026919682832433320),(1283,103366643802285),(1284,1139547061408456877),(1286,864790096045736000),(1287,824256600088977543),(1288,6510313489),(1289,102816283992218),(1290,127008760971398),(1291,133606166544550),(1292,126456722677824),(1293,133606233923750),(1295,96218878623886),(1296,1139547061341700269),(1297,139103389049005),(1298,139103388950701),(1299,842269349196808334),(1300,6510280721),(1302,124258371461295),(1303,15504023778),(1304,127008761045127),(1305,96218610016391),(1311,132506319184045),(1317,130303873360038),(1319,134705611301043),(1320,16980123835),(1325,1139544860908757149),(1330,16644243545),(1333,1089954680358510679),(1334,16980123821),(1335,11745411211),(1338,563012080190840879),(1339,15570501721),(1344,1134986279256858705),(1345,14564303000),(1346,702640713217220636),(1347,57181517570086),(1348,11744370703),(1350,103916131229846),(1352,1974501),(1353,1135033558256771143),(1355,12282093703),(1357,9187577558970112794774),(1359,11745468582),(1361,1121523862846480534),(1362,1135039062660710570),(1366,12617998511),(1368,8412584596256037658792),(1369,136355616964781),(1371,132506722263211),(1374,1135043461781430389),(1375,124806650757288),(1376,8412557571359201657000),(1379,9150404784419448447030),(1380,544999334170386488),(1381,15089733908563463725062),(1382,133056746537130),(1388,8412557571358731853959),(1393,8523422685585472848022),(1394,1022438075786420378),(1395,1135044011537268916),(1396,9298280542513910939817),(1397,102816082641051),(1398,56631426211878),(1399,68727060832285),(1401,127006143799465),(1402,517946396499173398),(1404,100617059377302),(1408,139104932995265),(1415,1139544861982597307),(1416,12215058455),(1417,98967590600800),(1418,102264782405655),(1423,4966629423),(1425,47832514355238),(1429,16174915754),(1430,35738154885145),(1435,134702725259445),(1437,12282380335),(1438,122408351372412926619615298),(1440,123315045737123898500644930),(1441,1135039062660710443),(1442,8120967241),(1443,127005875183751),(1444,837770148085809267),(1448,74962256293718159898493070),(1455,56825417187140972093513867),(1459,1121523865866567833),(1466,131947905613910),(1470,11745411087),(1471,12953297049),(1472,6457126067974921437199),(1477,68723436568605),(1479,16980517065),(1481,139104395632733),(1484,9187564041575570153625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082559 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45a03bc0fb0481 0x190a03dc119014e 0x27f416c8a970552 0x139c0a1800a8103) (w 0x21e13987628107 0x6a052c4370cad 0x8ac3b740a78bae 0x2040fa80568153)) (q (w 0x1dba02bc9f5034a 0x260a040c43907be 0x70a02fc1fb00be 0x1c02b82b1061e) (w 0x2be137826115d2 0xd8c1b383ed06c9 0x2c43e683f48163 0x15c05781f50b22))) (q (q (w 0x29bc0dc8298815f 0xac2058c26104de 0x2b8c07240b780ae 0x15c13780b71052) (w 0x2b9c25d805e8177 0x1c130826f0386 0x2bc05880bb0316 0x1d62003c0570562)) (q (w 0x18c345845d01d6 0x2ac202bc001034a 0xb9402b834b1522 0xd2c55f8aa480bf) (w 0xb9402f805704c2 0x17e52887f7069a 0x48a057c1f709f5 0x622058c5170356)))) (q (q (q (w 0x209c18981fb04ea 0x2ee2c689e70246 0xd7c03881f3007d 0xc5c22880fd02d6) (w 0x16942d0834d0ae6 0x2ec0c681db15ce 0xabc07088d506a6 0x279c3fb80b10002)) (q (w 0xfe02f82ad0b1a 0x9d436980631029 0x2c401f83190ffa 0x279c3fb82af11aa) (w 0xfe02f858d055a 0xab43fb80b113f9 0x23f202fc05f055e 0xbd418b86af08e6))) (q (q (w 0x65425388ad0906 0x2c3c3c4818f0fee 0xd343c284ad0956 0xfe01f805f0ed6) (w 0xf0202fc4570aad 0x48c3f284691522 0x79c184832b064e 0x18e1a6832b064e)) (q (w 0x5043b288910d2d 0x1c62398a110cee 0x59433b8a651451 0x1c435b835302ce) (w 0x18c01f87310f36 0x1c613282ae80c7 0x2a2058c7cb011d 0x1fd435c40bb87b6))))) (q (q (q (q (w 0x1cc3fa40bf8e66 0x2c2077c85f01cb 0x3bc0af8b1502d2 0x217c039821306a6) (w 0x19ec0b48a848163 0x191407580f5088e 0x5740af8129021a 0x1a8c353869b0d5a)) (q (w 0x1cc05f83530162 0xe34536830510be 0x1aaa058c03f069a 0xd34182885f01ca) (w 0x2c601f80b10e4a 0x1aaa077c0e10089 0x1c940778167114a 0xaba077c0e1007e))) (q (q (w 0xd4c07780fd857e 0x3be05881e71626 0x41601f831b0e55 0x56a083c435119d) (w 0x18c083810d821a 0xc9408280ef007e 0x18e07e80e1069a 0x168c21588cf0219)) (q (w 0x38401f810500c6 0xd34148832501fa 0x20a4091403f81ce 0x1df2031c03f0162) (w 0x48c54880fd8c46 0x3bc05881e70612 0x79c031403f807e 0x1f8c157403f807e)))) (q (q (q (w 0xfc02b406381c2 0x28544f68a1e807f 0x2ac41a640578372 0x18e031815a8163) (w 0x6c405bc0b70559 0x416255821081df 0x2ba086c18f1731 0x2a44024411b80da)) (q (w 0x4b60b989648093 0x113a097c291051d 0xd64088414386b2 0x4d40b180b28223) (w 0x15b402387be8167 0x55e09d816e826b 0x6920b4c21f1645 0x5ae039808905fe))) (q (q (w 0x34e18c87f301a5 0x1244116896104a9 0x834527888282df 0x5ce34e818b11d2) (w 0x1db206ec9b901b9 0xec405588ff0922 0xf4c06e849309fa 0x124439240ab8856)) (q (w 0x131c10680aa81bb 0x8a419b82130a76 0xfc34e818b0322 0x2ae27281730b46) (w 0x7340e1849b0105 0x64c0c880ab016e 0x84c29b869d0316 0x17c402487ae8107)))))) (q (q (q (q (q (w 0x64404183210452 0x20e109869d0316 0x14ec10681930479 0x22c03040ab8426) (w 0x2ac20682c10ab6 0x84c29b859d0a76 0x8341198231036e 0x79404740618106)) (q (w 0x1f340db85a30ae6 0x8cc118819300c2 0x84c041853b041a 0x84c106869d159a) (w 0x20e0b2825c80c3 0x23a055c1ed0299 0x1e520b2c009001a 0x5ce38b8741057a))) (q (q (w 0x1eba0c4c4130b15 0xb820cec3b90426 0x15e452d41a19346 0x6d616483488363) (w 0x70627c81050a01 0x73610d87b70129 0x620eec0f70e29 0x4f2010c021007e)) (q (w 0xa7a09ec57511e6 0xd5c4b441e3898e 0x81e1e581f5874e 0x123424883d91681) (w 0x26ac10485d28423 0xd1c1a281d10b6e 0x134100812c8427 0xe22026c2df05ba)))) (q (q (q (w 0x6f201bc08d006e 0x224208412d84e6 0x228c330420180e6 0x227a10bc15b01ee) (w 0x31c0a7421d887a 0x692112c27b019e 0x57c22e807306ba 0x8ae0d980b68453)) (q (w 0x13ea11cc2450a5d 0x3a11ec5370a3e 0xf42120c85f151a 0xacc33242439432) (w 0x27143438001011a 0x285c39f873700e6 0x9e39c80270052 0x6a014c7c5133d))) (q (q (w 0xe941bc424b8d96 0x3d40ae8919009e 0x1cc121815f01e2 0x90e25786c70e6a) (w 0x285412880f713d1 0xff419d855d0e12 0x1cfc24c88490d92 0x9e39b80270486)) (q (w 0x90e0db81eb0461 0x23aa129c99f0349 0x2d4212ec46b087e 0x13ea12fc9ed0376) (w 0x40c3b642618596 0x7dc1308aac8207 0x1a54043870084c3 0x6d611f81b4810f))))) (q (q (q (q (w 0x267a043c001010d 0x684043423f93b2 0x1e6435a81250606 0x39435a41a18e5e) (w 0xb82072c72f0342 0x228c33a41a185fa 0xb4c1a880e502ce 0x1d0c17082f50b52)) (q (w 0x2e4c24740e58342 0x7c0ed83d30906 0x1e0432a416790ce 0x3943cc82e105ea) (w 0x3cc03f805a81cb 0x1640ad815d049a 0x1b84268874305f2 0x3943c9877f0ea6))) (q (q (w 0x394117871881cb 0x1cbc17182e104a2 0x39604381e103ee 0x396072820102b9) (w 0x28c21588d1029d 0x47c070811300f6 0x3640b1877101ca 0x21c046808b0c62)) (q (w 0x8cc039815f0117 0x59c3cc40a3810e 0x9241048793005e 0x214258805b0c96) (w 0x1b8439782d7068e 0xd4c3a1877f0ea6 0x1dc4072804702c6 0xad415c82bd03ee)))) (q (q (q (w 0x8d40cc82a5054e 0x28c0f9815f010e 0xbe0b183530e86 0x20d40a7803d12c5) (w 0x120c06d81cd00ca 0x7cc01787191046 0x39408f80870f02 0x732017c0a302c6)) (q (w 0xabc241828b16be 0x21c3c088230482 0x3dc3b1406582c6 0x38404580650e32) (w 0x19d4072811f005e 0x1962938718805f 0x207451986311056 0x4943978763010e))) (q (q (w 0x734032408b81ca 0x20743b1808b0906 0xbc35a81250e5e 0xbe07280870cea) (w 0x1dc40a387050ec5 0x109a017c02f012e 0x196248815f0792 0x1dc43b18a6b01d6)) (q (w 0x214a017c02f0d2a 0x14f43c9408b88d2 0x12dc1e983db098e 0x6e43c683711232) (w 0x57c3b180f70e32 0x83403982310332 0xbc3b8808710be 0x188c1ed85ea812f))))))) (q (q (q (q (q (q (w 0x10cc5a082128147 0xa6c3cc821105fa 0x20c3a180a30f26 0x3d436586950962) (w 0x1d4c370815901d6 0x49435a812b0efe 0xbc503872f0ec6 0x1dc40728097010e)) (q (w 0x20c0b5815e8107 0x137c55b402f805e 0x1102020c041139a 0x252c1a240838836) (w 0x22f4332408782b6 0xfc07386f0812f 0x1cc0dc84068147 0x39609a815a81b7))) (q (q (w 0x2482079c24f12b1 0x18ac4e1411385fa 0x285c01741358932 0x53e03c8660828f) (w 0x60a0b3c0790ced 0x15740174183895a 0x7ce3ea802e8343 0x57a104c0f70ec9)) (q (w 0x94438d82091702 0x1d92104c87b05e6 0x214403983d106e2 0x126c3c78a2d0736) (w 0x1efc3b242098412 0x82411881b90e36 0x826428807303ee 0x128a108c91d005d)))) (q (q (q (w 0x1cf40708af900e2 0x1cdc50c8027084e 0x84e02e80a3034a 0x9c42888a50e3d) (w 0x84c38480f71226 0x128a109c7370d4a 0x1cf401385a506ba 0x1d1434380011202)) (q (w 0x84c2158435086e 0x1efa109c7370e72 0x1f6c0b0422f80e6 0x8cc11880730332) (w 0xea42d8416183c2 0x175c30f86df0bea 0xf2c1e7804b010a 0x23b42bd888e8097))) (q (q (w 0x96415a804c8483 0x2014017404d83a2 0x4f624c813c83a3 0xba124c265005d) (w 0x15d4017424d84d6 0x9ae2bc802e84cb 0xba13ac557005d 0x1264017427b8ab6)) (q (w 0xa162a0858684ff 0xba147c7c5005d 0x155401742918aa2 0xa6e2b8802e852b) (w 0xba14fc3f9005d 0x9bc01742a187fa 0x9de2a0827684df 0xba154c573005d))))) (q (q (q (q (w 0x1fbc017427184e2 0xad62a0849a855b 0xba15ec889005d 0x1eac01742bf91f6) (w 0xb76207802e8597 0xba171c479005d 0x240401742e78f72 0xbbe2a0892485db)) (q (w 0xba14cc5410531 0x150450442f19366 0xbde4ea802e85e7 0xa0a17cc5411579) (w 0x263401742838a82 0x9e62a082788603 0xba181c9db005d 0x251c017430592a6))) (q (q (w 0xc3e479802e8613 0xba18ac5cd005d 0x42c01743179342 0x426084802e8217) (w 0x88a0fec1fd005d 0x223c01742238a82 0x66e2a0819a8633 0xba18dc885005d)) (q (w 0x21ec01740d181a2 0x4ce099802e863b 0xba18fca1b005d 0x17c01743258a0e) (w 0xc9e2a0894e80bf 0xba195c7f9005d 0x6740174337899e 0x6c60d8802e833b)))) (q (q (q (w 0xba112c5410449 0x9c017433b9386 0xa6014802e804f 0xba093c127005d) (w 0x262c0174135826a 0x1c6038802e867b 0xba109c213005d 0x4f401742418482)) (q (w 0x4f62a68664805f 0xa219fc3bf0e59 0x160a014c1f7064e 0x6542e285c30a32) (w 0x1cb431187248697 0x1a8446c871c869f 0x1c3a1a8c70f0856 0x264443f4353919a))) (q (q (w 0x1c4c38b886b06b3 0x10ac24883d308d2 0x1c3c45b842b0c46 0x94413d435186a2) (w 0xd8613f826086bf 0x24f20ebc1d70739 0xd8e0c987eb0a36 0x171410681d11441)) (q (w 0x14e20e8c51b06c6 0x11f437e84e512d6 0x64c0e8819d0536 0xad442641d18a36) (w 0x64c4b687ea86c7 0xd960c9847d10fe 0x171434e820d06c5 0xd8e0e8851b06ca)))))) (q (q (q (q (q (w 0x83411e43659442 0xd8c14183650a36 0xa5c00c89f703a2 0x83649d893283a3) (w 0xba406f80c90341 0xd7a064c41b0526 0x17d44b440df8abe 0x12442168433091e)) (q (w 0xf6c00c870b0e22 0x1b3c31084cc847b 0xda43e8871c8507 0xf4c141840108d6) (w 0xb445a284910756 0x64389870b0e22 0xda2149c27f0c56 0x18ac28682e3041a))) (q (q (w 0x1fb4149420d84fe 0x1c4c09a85ab0e36 0x2d141ea82828527 0x1c4438d87ed1286) (w 0x242a141c0190e16 0x112c19b82a90926 0x2c44200829f0506 0xf9c0a783ce85d3)) (q (w 0x12cc263853507a6 0xd7e315850f0926 0xa0c168840511b5 0xa0e00c871b0fda) (w 0xa0c272871316cd 0x1c4c174835f06d2 0x1c5c14987151622 0x27e211ec70f047a)))) (q (q (q (w 0xa0e11e80190842 0x60c0048a3f037d 0xa7c16e83190606 0xa0c31584dd06d2) (w 0x9fc0a382cb03b6 0x8f41b583710e2a 0x24b20a3c0190e26 0x2b438741bf8c76)) (q (w 0x1c5458888ce815b 0x2b41ed87171132 0x64387842b0922 0x6fa11ec71312ee) (w 0x1c2c3888b3d158e 0x21fc38e81bf8e36 0x1234248823d07b2 0x1c3c38984af0856))) (q (q (w 0x38419c42838a46 0x149446784ed0d82 0x2cc38a882d0a7a 0xf7438b86610506) (w 0xd4438980010c46 0x2b4387842b0922 0x2b611e84530032 0x114c05681630759)) (q (w 0x1c3c215849106a2 0xe7c1a140ad847a 0x1c5c1ee866100d6 0x124423483d306a6) (w 0x1c3c1a8842b091a 0xd7400740ad815a 0xa0e1448276847b 0xa260dc8a9f1409))))) (q (q (q (q (w 0xf4c403853d0f2d 0xb2e0fc89e28527 0xd3a168c4a7145d 0x28a16ec725048e) (w 0x29433540a380ba 0xa261688288814b 0xb460e0839b0f45 0xcca174c199097d)) (q (w 0x129c05743438902 0x8ec1f240af8956 0x1f9211dc1950656 0x64c0ca87f30686) (w 0x1dac25382d08687 0x6540c78a910efa 0x64c0c7862f0c0a 0x29d40d242d1832a))) (q (q (w 0xd0c3758a910efa 0x64c0ca818f141a 0x2d0c48843518e52 0x1ca45488a0d06a7) (w 0x64c0c783430dd6 0x1c4c12c84a7032a 0x12a425383510fa6 0xd4a168c2d10e52)) (q (w 0x129c168832b04a2 0x28341a186eb1522 0x1ca40c98195031e 0x239c3b540af815e) (w 0x75a168ca910efa 0x16bc11c852d07c6 0x1dac3a686d5093a 0x28343dd88d3048a)))) (q (q (q (w 0x6940c98195031e 0xb44548877d015e 0x75c2e3878883af 0x234c17a82d108d2) (w 0x12ac25680af034a 0x64c0ca818f141a 0x1aba057ca910efa 0xbd419682df024a)) (q (w 0x1c4c11d87f304b2 0x2bc01f80d30e52 0x34e0c781950326 0x279a0ebc8c5015d) (w 0x1a3c07482a30586 0x1abc163825103ae 0xfc38988e708e6 0x63c06986eb015e))) (q (q (w 0x3a63be81950326 0x75e2cf842b01f9 0xadc2c987e11161 0x974389874d0daa) (w 0x63c0ca81930dd6 0x8ec06982f9125e 0xf6c057803f01d2 0x1e1407e84430efa)) (q (w 0xba43bc40fd83ae 0xbe407e8ac913d6 0x1ca411d81d70f0a 0x12a4253877d01d2) (w 0x34c057803f0e26 0x1e6a057c76b1522 0x2bc1b440d385d6 0x3f605787b081d3)))))))) (q (q (q (q (q (q (q (w 0x420c7c0af0fd5 0x2bc0054011815e 0x64e057887e8017 0x25da0cac0af12c5) (w 0x2bc32e41d7815e 0x8ee0578a048473 0x2b62122c0af1581 0x2bc571425d815e)) (q (w 0xb1e05784d6856f 0x48a167c0af059d 0x2bc0f74123815e 0x2ce05780b283df) (w 0x792168c0af0945 0x2bc14041e5815e 0xba6057847a8503 0x1122007c0af001d))) (q (q (w 0x2bc05842f9815e 0x5b6057816c8163 0xcea195c0af07e9 0x2bc5b3432d815e) (w 0x90605782408677 0x4d21a1c0af0ca9 0x2bc1ac4135815e 0x836057820c86a3)) (q (w 0xfda057c0af0479 0x10a420180c50dc6 0x11c0428371119e 0x2da062c15f02b6) (w 0xd4e0c8823d84ba 0x2cb444382d71211 0x3dc00142d78576 0xd5458f40038e92)))) (q (q (q (w 0x2a241e8435986ae 0xd6c1ab83550972 0x5b4277435b8e9e 0xc541828a23139a) (w 0xc1613f836103ee 0x1bca0eac51103a9 0xf4218ac35b06b2 0x6e41ab835516fa)) (q (w 0xd6437980030e16 0x4e40bc4003862a 0xc560db8329066a 0x14ea19aca19084d) (w 0xc4396435583ca 0xd5e2c080e88063 0x278c51681bb0569 0x62c05541bb8c86))) (q (q (w 0xc7e271831e8157 0x1c9208ac27f0229 0x19ac3ba876f01e6 0xac458840f38e72) (w 0xb4261435981c2 0xd62016c4e30366 0x8c21adc18b055a 0xab60c581f7055a)) (q (w 0x21320dac1b50bb1 0x9ac18c41fb83f6 0x2bb436c42418482 0x20b8c17102ee) (w 0x2bc2d240ab8156 0x5de17687bf00e6 0x115415681470189 0xc00c86bf0e2a))))) (q (q (q (q (w 0xab6156823a86bf 0x2ac1af81770031 0x5de215800105da 0x1d7a1afc4ff01d1) (w 0xaa413d41038206 0x24f415a827101d2 0x6e40db817904fa 0x28fc54f839f08c2)) (q (w 0x14440c587cd03aa 0x2464412815c836f 0x27ec451867283ab 0x59c061427d8c46) (w 0x8413e8435061a 0xb0422d40c38302 0x83402082c7050a 0x148c1db8855013e))) (q (q (w 0x2844234822703aa 0x8433b816707ba 0x27e06181810002 0x8404f89430301) (w 0x199417d8062813f 0x4944608661007e 0x27c54283dd0cc6 0xe0204fc1810042)) (q (w 0x6a2061c38308e6 0x6a64c3895108b6 0x230407082af029d 0x49445287f504a2) (w 0xf7454086631716 0x92c24841d5950a 0x1a8c34d815d0256 0x2fc239846f0d5a)))) (q (q (q (w 0x840ea848f0186 0xd205fc0030302 0x26c2e781d30bb6 0x2f409580f5013a) (w 0x1e445188bd075e 0x1a8c34d865908ee 0x2fc2d481010d5a 0x12442168433091e)) (q (w 0xd600180210302 0x1fc32d866d014d 0x1fd445180f501e2 0x26e0018125114a) (w 0x1b0c00d80790dfd 0xc04d87270cc6 0x1244247803508e2 0x264201ac1810042))) (q (q (w 0x6a422681d7031e 0xd41e9843907ba 0xd604f8181017e 0x1e445e87f51629) (w 0x26e01a80210a3a 0x195c33188910cb1 0x26e01080350136 0x27617d812500c5)) (q (w 0xb840f082010fe9 0x2da04fc2fb024a 0x1b6a053c5a503b6 0x117c27e40bd8006) (w 0x2c45581f10a2a 0x26a05fc0ef06a6 0x32c15740c38282 0x23043b040cb819e)))))) (q (q (q (q (q (w 0x32e0658717023e 0x1e5c2da846915c9 0xbd40d0821103e6 0x9ec2af80cb05e2) (w 0xa84004800d051e 0x33c3298ae4819f 0x68410882f104f6 0x32c0068009051e)) (q (w 0xaac38b40cf8542 0xc3408388c301c2 0x3be3b787610f2a 0x18ec3088b3d1261) (w 0xf541ec81cf0c72 0x16340f987970096 0x24425c819901de 0x124c2af827f0f16))) (q (q (w 0x1b7405c81a104f6 0x1dbc3b082a10ef6 0x3143c5404b8006 0x1b741538199142a) (w 0x3be001876101ee 0x11640aa821509f5 0x3ba080c50903da 0x1c5c00482510522)) (q (w 0x1e2a077c04b04e2 0x168c21588cf04fe 0x3dc15080ef04ea 0x1d8402582710e2e) (w 0x22945bf86b281df 0x2374151869302e6 0x1e543b0871701ee 0x12c128827101de)))) (q (q (q (w 0xd32025c0cf0e5a 0x2bcc01140cf8506 0xad4067826712ba 0x3be000804b0196) (w 0x33c0008a5104c1 0x5cc161869301de 0xa8c3ca82970096 0x33e3b080f704a2)) (q (w 0xa0a077c9090ec1 0x1cc1ae834d0162 0x3dc48982970f7e 0x8bc03a41078ec2) (w 0x233c3c584e30046 0x43b080f704ce 0x41c3a082bb0d26 0x94406780ef0096))) (q (q (w 0x1acc035832e82e7 0xa0404087971716 0x5cc39682830922 0x1d0415d869303ae) (w 0x16842158397020e 0xa5c06780ef0b46 0x31c128804b0196 0x2a6c000406b8ede)) (q (w 0x109c1e48490819f 0x3ac0af80a901df 0x41e3b787610d26 0x11a403481630449) (w 0x250c24686b30102 0x8c3ca830d013a 0x41c0008af9019e 0xb6413187410e5a))))) (q (q (q (q (w 0x1dbc0358717007e 0x344ec804b0ec2 0xf40ca406b8012 0x1a40b1822505d2) (w 0xcfc4fd82de807b 0x9da034c03f0e5a 0x276025806b051a 0x24006832300f9)) (q (w 0x32c4df80cb034a 0x3dc157871680fb 0x94c22e80e10ec2 0x8040af41738196) (w 0xb9438b876101ee 0x2403e817305b2 0x4040e0407d801a 0x1a40c18289056a))) (q (q (w 0x32c083800115f2 0x276406382510096 0x1ac1468009001a 0x123a006c07d013a) (w 0x69c1ea83710bea 0x17542eb85f70036 0x57c095808501de 0x6e001845d02b6)) (q (w 0xa8c15380698396 0x1dbc3bd86dd0172 0x12c03e872d04b2 0x1c5a025c76101ee) (w 0x34083804b0f82 0x160018004801b 0x1b2a025c0030bad 0xc23b406b8006)))) (q (q (q (w 0x2e600186ce813b 0x172a065c0030c31 0xc2e741018006 0x606001886882e7) (w 0x269a0c1c00312e9 0xc56541958006 0x6a60018b40834f 0x108a0e5c0030961)) (q (w 0xc22341cf8006 0x16e001805a83a7 0x16200bc003002d 0xc07240598006) (w 0xe00180c481cb 0x3162cc80df0545 0x17206fc2d30041 0xfc051405d807e))) (q (q (w 0x4b6075812c8147 0xfc3a3809f0d71 0xf5418588da83ab 0x4fc246894307b2) (w 0x1dd43c382eb03aa 0x8e209fc2d30042 0x3e40638271007a 0x2cc3ef819f039a)) (q (w 0xf6c54087970142 0xf600087b70eea 0x17d4219842d0139 0x233a04ec48f0922) (w 0xf434c822d01d6 0x1e1c04f86b9013a 0x843ba803f0e8e 0x8743cd403d85a6))))))) (q (q (q (q (q (q (w 0x233c149409d87a6 0x1d1c1ed8797013a 0x1a64075822d007e 0x8b424880b38042) (w 0x3e416540c785a6 0x44068b4713be 0xf206dc00101b6 0x55a01ec7911526)) (q (w 0x2dc4158179000e 0x1d9a0eac0010f6e 0x75439980db007a 0x96401786ea807b) (w 0x8d415381ff035e 0x16415c821f00b6 0x1e1c0a08747010e 0x1fc03987330dd2))) (q (q (w 0x1c7407b815f010a 0x8b4077405b8ece 0x1dd40af838300b6 0x16e3b3871d01ee) (w 0xa9c3a382b90035 0x96409481411212 0xc0ad822d0cf2 0x16c3c888cf117a)) (q (w 0x3dc3ba86e90f0e 0x244c39987670e3a 0x16e3b3871d01ee 0x1d9c0d280010405) (w 0x75628589c481df 0x16c07785270ecd 0x7543b3405b8e3a 0x1a64063873303d2)))) (q (q (q (w 0x1dd43b3805b007a 0xf6c04e8030807b 0x1d9c34c80c70242 0x188a018c03f0e8e) (w 0x16e3ba803d01a6 0x1ccc122806d0125 0x1e5c3cd813f055e 0x3bc57c879100b6)) (q (w 0x207404a405b807a 0x16c3db873301f2 0x1e6c2488a81027e 0xf406980ef0062) (w 0x1f7a02dc7910eea 0x277c07c80fb14de 0x3bc018805b0372 0x142018c03d0eea))) (q (q (w 0x1d9c1e9853d098e 0x1e6c018871d0eea 0x34c3ba8491007a 0x5045404051807a) (w 0x227202dc7750922 0x1a64161849107a6 0x1dd4028874700b6 0x1c7401e80d30f36)) (q (w 0x188c3cb40318062 0xf406987750062 0x6941378b3a8063 0x7dc43c831c807b) (w 0xf413782af01c2 0xa8c2a28424807b 0x14616180ed0416 0x741bd83ab0285))))) (q (q (q (q (w 0x2304090848d008e 0x16e07684250f9e 0x123a036cabf0381 0x129438b409387aa) (w 0x4e1158012812b 0xa9a04ec0a70539 0x31e12c8059043e 0x34e0bf817d05ed)) (q (w 0x652077c6230d25 0x16c46140fb810a 0x4fe59b85a280b7 0x1c920a1c0190042) (w 0x21e39c870f010e 0x75629180bb0d15 0x7540edc61b0d15 0xe6c0b583cc83c3))) (q (q (w 0x10840c041e9883e 0x7840f4418181e2 0x756345822d03aa 0x81405283dd03b5) (w 0x1a2c53286890afa 0x29403085c4814b 0x2a40e8851b0d06 0x1a2c1168a6503aa)) (q (w 0xfcc00d82a680c3 0x1a2c33e868d0a96 0x6e3428259038e 0x3a2052c22914ed) (w 0x244c0e3c2690d02 0x2743418b110036 0x15f42bf80610cfe 0x2994215855f0536)))) (q (q (q (w 0x6e345822d0d12 0x168a030c8e70151 0x6e2158a650036 0x1aa003c00705b1) (w 0x18c0d4812b01f6 0xfc34382fd0226 0x1ae344867d0d1a 0x2bd4153812900d1)) (q (w 0x1a0c58882591182 0x1a2433e868d00d6 0x261c14c80b680d3 0x1be405d406b805a) (w 0x1ac33f848f07a6 0x1a4123813f0b52 0x1a2c34484330036 0x69204ec42b14ca))) (q (q (w 0x60417c845d03d6 0x11cc0d484890cf6 0x4fc035867f013a 0x91c2d4867d0d1a) (w 0x1a24219801b00d2 0x1ae345842b14ca 0x5bc0d383d50195 0x29433f409d84aa)) (q (w 0x694513809d0c0e 0x117408f8073010a 0x1a0c58888c10f7e 0x10ac034824700d6) (w 0x10b433e868d14ca 0x16a4344868b0866 0x188402940698036 0x122405c80bd0302)))))) (q (q (q (q (q (w 0x4a4089846f0352 0x1a1c17e80630256 0x19f4346842b007e 0x1a243458433085a) (w 0x1a1453280690036 0x6a404980ca80a7 0x56c0af8085032a 0x1a3434280531622)) (q (w 0x1a2c219842d0cfa 0xc02029c01b0d12 0x9bc50984651062 0x18c053867e80c7) (w 0x1a4532842b05da 0x814030406380a6 0x299434588bd0cae 0x168c15480631622))) (q (q (w 0x19fc2f1825508e6 0x1a4029842b05da 0x6e345801b14ca 0x6c0c582ad1225) (w 0x14c0318b1105da 0x6e0348a650856 0x7ba029c533050d 0x2fc24340618276)) (q (w 0x9b403087d900c7 0x181411683210182 0x6401080a70286 0x10ac532801b086e) (w 0x4e409d818680d3 0x692003c0071426 0xf5412181cf036a 0x1b34010848f1356)))) (q (q (q (w 0x6401f87370eb6 0x74a035c1ff086e 0x117404488a901c6 0x122417c81eb034a) (w 0x1c00a806b041e 0x29c30280690b52 0x84366875b0286 0x10ac21b84450032)) (q (w 0x802003c01b14ca 0x120458983310392 0xdc4081401592a2 0xc408985f501ce) (w 0x69402580cb002a 0x1aac0958129010a 0x27c0ad815f08ba 0x1b44532842b0e4a))) (q (q (w 0x1ce4218843b0ed2 0x1d6400d80eb007e 0x9b4031817c802b 0x1a7c39c404b8182) (w 0x31c02286ab00c7 0x1c941dd815f024a 0x1d6407687690da2 0x560038014808b)) (q (w 0x1aac33582d700c5 0xeec0af812500f2 0x18e392875901d6 0x18c38780a50029) (w 0x1c3ac801b01d6 0x1c3ac801b025a 0x563ee85a2800f 0x6f200dc08b0919))))) (q (q (q (q (w 0x1a6010806388ba 0x1a407082b70041 0x171445782ae80d7 0x7ec42681df08b2) (w 0x229c3b087d70a1a 0x384035875f056a 0x22343b382f300d2 0x843ac8737059a)) (q (w 0x1dca034c03f0eca 0x6c368406b80ca 0xb3444680170062 0x28c50c40798942) (w 0x109c035804700f2 0xfc075888702be 0x1c3a034c00700d2 0x2c44035805100ca))) (q (q (w 0x14600380690032 0x1a6166826f09d1 0x692035c3711209 0x233c3c7827301ce) (w 0x1e63b280eb000e 0xd12044c2cd0035 0x2364354813713c2 0x9bc00380890062)) (q (w 0x1cdc16680510042 0x2ca044c079007e 0x12342cc83450b5a 0x28c16689430036) (w 0x120442a401b800e 0x7942cc809b0abe 0x22e28682e30a76 0x109a049c3db0241)))) (q (q (q (w 0x6c04980eb0122 0x1e404482cd0116 0xcd2045c00700a2 0x1c045809181d6) (w 0x1e4044801b007e 0x16642d683448117 0x2441668093891a 0x1c00d808b0062)) (q (w 0x6e0448079007e 0x17401388510349 0xfc028801b00d2 0x1e9a00dc08900f2) (w 0x219c02f876f04fe 0x157c17e877510a6 0x166c2cc8345098e 0x1c03487730e4a))) (q (q (w 0x1dcc166875900a2 0x6e00d803f0e72 0x262013c97d0189 0x3ec0d4405d841a) (w 0xc4246815f02b6 0x1ecc38387110d7e 0x17438a40698032 0x2c44034805100d6)) (q (w 0x176003801b0032 0x16e3c186e500b5 0x16c034c2c3004d 0x1445888019000e) (w 0x26fa02dc05d0036 0x17608f81a5059e 0x6c02d812d0031 0x1c3c034877280b7))))))))) (q (q (q (q (q (q (q (w 0x1440038b1100b6 0x19200dc01b0032 0x1a2c3448051800e 0x24dc349405b8036) (w 0x6c34580070c46 0xb64087814a80d3 0x974122826d056a 0x3841ac82af056e)) (q (w 0x226c2ca406b9622 0x1a4c03cc49107a6 0x1a5c00385610c46 0x702044c01b0d16) (w 0x9fc0d9831908c2 0x22c54386908117 0x1a4c03c855f0b1e 0xabc0cc82490c46))) (q (q (w 0x1a2434b800706b2 0x2c4401880890d16 0xc4049801b01c2 0x1c345805b00d2) (w 0x16e00d86870d2e 0x1a2c01f8b1100c9 0x16c003801b0d12 0x117402e815a8037)) (q (w 0x6400d802d0042 0x8415b801880b7 0x64c05381c280bb 0x8f405b86fb03be) (w 0x8400c801b00a6 0x1c02d8b75056a 0xc8402540538eb2 0x4c02e80610322)))) (q (q (q (w 0x4e01080190036 0x4c15a8a2300d5 0x4e010805301c2 0xbe44c081050a75) (w 0x1aa41e980a1026e 0x188c46c8491020e 0x8400987670eb2 0x4e00d80070032)) (q (w 0x176c16480d70065 0xdb404f82c50bc2 0x140b98017117a 0x1b443b487390e4a) (w 0x10941f983f100ca 0x56c0af801d008e 0x1c00980eb084e 0x1600980eb00c6))) (q (q (w 0x1400c803d0041 0xc3c12486e68027 0x3a200bc12304ca 0x2a0c2d0829f072e) (w 0x18bc1768265057e 0xd7a00bc01b002e 0xe7c230832d066e 0x6c13f81fd003b)) (q (w 0x233c00b4033800a 0x1db200bc0eb000e 0xb401ec8cf00ca 0x3ac00d8007002e) (w 0xf2002c0050026 0x4c07580070066 0xaec0434005800a 0x3ac03287390e1e))))) (q (q (q (q (w 0xb62718114802f 0x4c002812d002d 0xbc00d4005800e 0x9fc00e81c08027) (w 0x78c5514017805a 0x1c46780e106b2 0x764678b110036 0x6c00388d10339)) (q (w 0x133431080b8805b 0x12442fa846b07b2 0x63c42c4033891a 0x138c270854900de) (w 0x66426284c30926 0x27e41b58259054e 0x2c04528842705ba 0xfc00c801b000e))) (q (q (w 0x6458880508097 0x2c40224051807e 0x14422e870f034a 0x2c4400d804b04f2) (w 0x12022c005007e 0xbc0b6404b80a2 0x694183823505fe 0x57c22e836b00e6)) (q (w 0x1c025870f1186 0xfc58880190036 0xf2022c045000a 0xfc5888019000e) (w 0x2262002c005008a 0x3bc00d8007121a 0x116002868b000e 0x1fc0ae804f1401)))) (q (q (q (w 0x17d41ec88db0222 0x233c246849101ea 0x114348804b86e2 0x1a2433e868d000e) (w 0x72027c0050d16 0x1c009869106e2 0x1a62009c0050d12 0xf4c234869306a2)) (q (w 0x1234311803306b6 0x6c00388cf0922 0x1434483710d1a 0x4e00280130cfe) (w 0x4c01680330d31 0x13c345868d000e 0x1a24022869106e2 0x6e44004005800a))) (q (q (w 0x12003c0190042 0x149c188401381b6 0x1e0c3728745018e 0x1fb43df80f7086a) (w 0x1400080070026 0x1ce40b483488037 0x6c00ec7bf0fe2 0x400380130fda)) (q (w 0x10c097401b800a 0x115405c834b0202 0x14ec074851b0802 0xc40cb82ef078a) (w 0x1041ee81bf0cc2 0x1afc3888b450a46 0xeac38d89f9015a 0x3c407a83d308d2)))))) (q (q (q (q (q (w 0x194248848d01ee 0x4c25780050002 0x7600e870e805b 0x1c00d8013005a) (w 0x3a003c0050002 0x6e039895102d6 0x1c5c0e583d70171 0xb638886bf0e0e)) (q (w 0x96c04a8aef01c9 0x664153817504b2 0x1694263802d046a 0x57c042807302b6) (w 0x16ac00d80310032 0x3a00dc8e102be 0x6c007c015144e 0x56c0af811f00e6))) (q (q (w 0x81c473401b91c2 0x1c442d5871707b6 0x10cc00d842101ee 0x6e2158019085a) (w 0x1c9403a80151625 0x230403980c7023e 0x1da438780f70f7e 0x400d87390da2)) (q (w 0x10ac47080130032 0x3a00ac005000e 0x44439283a303ae 0xdcc1b680c7060e) (w 0x1b443b4870f06d6 0x47c03980470e72 0x57c0328427084a 0x1c002800102b6)))) (q (q (q (w 0x3e00a80130032 0x3dc05685ab13f1 0x4c00c8007001e 0xd040264007802a) (w 0xcaa009caf5001f 0x64002802100ee 0x1b140d58b48802b 0xffc04786428037)) (q (w 0x6c0fb83150656 0x6e1948005039a 0xb638382d50cc5 0x11944288165064d) (w 0xb4019c1f7145a 0xca400a801b056a 0x3e457c401b856a 0x140e689e305a2))) (q (q (w 0xca400287b7011e 0x1fb4388804a805b 0x57c3df81dd0087 0x10d401e404582e2) (w 0x85c022815902ce 0xca45598015005a 0x140008007056a 0x1cc416d80dc808f)) (q (w 0x14000801b0236 0x59c48c401b856a 0x6c06f89430f1e 0x6e00380470102) (w 0x14000802d0039 0x1c00d8759056a 0x1c9c361804a8037 0xb6395873105b6))))) (q (q (q (q (w 0xad41948ab3002a 0xce2023c0050002 0x197c014814d019a 0x2bac0468315133e) (w 0x7dc0ef88511002 0xa65598329000a 0x8ea023c0470e49 0x140e6804d83ce)) (q (w 0x3dc265404f8652 0x144021871480a3 0x1cc11a81710332 0x1c0028001008a) (w 0x13c0238329002a 0xad400d8ab30052 0x740028001000e 0xca45598015009e))) (q (q (w 0x140008007056a 0xa60168020802b 0xcac232860f047d 0xca408d8a2d062a) (w 0x10c01487248087 0xa615a80050002 0xc9c21a862300f9 0x7dc51684650412)) (q (w 0xad40028001005a 0x6c00a80290032 0x149c387402d800e 0x6401687250087) (w 0x1c00280010052 0x17d40c1401b8036 0xa647383db06e2 0xb621a830d0f1e)))) (q (q (q (w 0x188a022c00d0c81 0x114023c171005a 0x292c0f684fa809f 0x204c57c81990022) (w 0x1b4c0e6837101f2 0x11402787730eda 0x415a83290f6e 0x1dec0254011800a)) (q (w 0x5c4023802d0f16 0x6c06f8011003a 0xd5a008c007002a 0x5619d85a309ca) (w 0x6e330814f0565 0x1c540ee80c70f7d 0x760b8873f0eee 0x4340eb80150475))) (q (q (w 0x28fc31580050002 0xad400280010022 0x289411c4015800e 0x7340cf819b0446) (w 0x7d2016c2b5000a 0x239c1ed842d0866 0x1c9c1a787a306e2 0x1902022c72d0e56)) (q (w 0x8e00680231466 0x1c5c484800f00b1 0xa43a0877b012a 0x410c801d02e2) (w 0x1140038021000a 0x4400a802d0042 0x400382b50652 0x4c02c400f800a))))))) (q (q (q (q (q (q (w 0x1da4392870f01ee 0xb400787390da2 0xca400882190042 0x5415a80050002) (w 0x71c11c400f800e 0x24a40eb899f1236 0x9841da846508b2 0x3c0fb811b145a)) (q (w 0x140008011002a 0x12003c007056a 0x2c401a400f8282 0x145bf8041001e) (w 0x30c0024011800e 0x285200ac0070027 0x12005c00b02da 0x14fc0dd401d96fe))) (q (q (w 0x273c08f84650276 0x2bcc55f83131362 0x294413081f70fee 0x1c008801d002a) (w 0x52008c0050002 0x56002800716fe 0xad401f800f0065 0x4400a80050002)) (q (w 0x1fc41fd4007800e 0x9ac02f85c28023 0x5ea00ac0070212 0x118415083171462) (w 0x1c13f82410652 0x1c01780050002 0x684066807a8053 0x2894064818902f2)))) (q (q (q (w 0x12f412f846105fe 0x15c51f810b0652 0x1c13f81c10016 0xb600280350002) (w 0x2a017c2e306a9 0x28cc0934033957e 0x140008007035e 0xa40028035005a)) (q (w 0xb60038029002e 0x119422c80830b15 0x42c2848a2509f6 0x9fc0e081ed00ae) (w 0xcc0028001000e 0xa400b8029005a 0x10425e4017800e 0x40d7800704fe))) (q (q (w 0xc7c00b8029800a 0x40038017035e 0x134c0bf4017800a 0x1c10d83090f6e) (w 0x682016c0050002 0x2afc11c806d08c2 0x9c40cf4033800e 0x134c046817f0083)) (q (w 0xb40198a2505fe 0x140008007006a 0x6c44c28032805b 0xb6003802d0902) (w 0x4269817b0461 0x22f433b4045800a 0x11a025c943008f 0x13e4bd8047886a))))) (q (q (q (q (w 0x14636880030ed9 0x11404d8481009e 0x6ac07080f9021e 0x1c0168af9117e) (w 0x5c01080050002 0x426981cc805b 0x1040694045800a 0xcc17f84d3011a)) (q (w 0x140008035008a 0xf201ac007005a 0x14400b8021008e 0x5c010807101c2) (w 0x59c1e74047800e 0x12c24889430842 0xcc55980f30102 0xb400b8021008e))) (q (q (w 0x3e409880d4808f 0xdc06982a104e2 0x58c022803309a6 0x140008035008e) (w 0x40f38007005a 0x52408b402d800a 0x23c2338025028a 0x1f2c1d880af05ce)) (q (w 0x7c5c788670686 0x14000886b0a1a 0x26c24081b1130a 0x3dc0a3401f800e) (w 0xd14127813c804b 0x55417a8097068e 0x43c02a800d01b2 0x14012804f08ca)))) (q (q (q (w 0x26c0168021000e 0xc0c27b8230801b 0x13c00481ad08c2 0x140008025001a) (w 0x2614019802d0042 0x1c04d84810362 0x9445e4009803e 0x8400380090cd6)) (q (w 0x14340174009805a 0x93413d400d800e 0x54537817f0542 0x14000800704d6) (w 0xbe0558004803f 0xbc01981c5003d 0xac45b8038803f 0xcf414584f3046e))) (q (q (w 0x115c0c7832504f6 0xcc00a826b08d2 0x400f808d005e 0x1c0168009000a) (w 0x13cc0a6401f802e 0x54002800110ba 0x1c3a00ac02f0066 0x7c39286ab092e)) (q (w 0x5c0168021002a 0x5424081b0802b 0xb401780070066 0x3442334015802e) (w 0x1c15084f509e6 0x84012815e803f 0x7c1198073000e 0x8c47384690b8a)))))) (q (q (q (q (q (w 0x28cc2698185001a 0xccc00280010012 0xb40178015031a 0x44392400d802e) (w 0xb40038213001a 0x2d407e811c801b 0x1c171815f00e6 0x4600281630076)) (q (w 0x1c2dc84f10215 0x840128010803f 0x5441508467003e 0x61409880d902c6) (w 0x24519800709a6 0x63424080050002 0x26006802d002a 0x3637280030f1d))) (q (q (w 0x1c006843500c9 0x8400380250042 0x652006c02d002e 0xa9431382e10346) (w 0x95c21783f702c2 0xdc415180270852 0x1c3c3f882fd004a 0x1b44392876d0ee6)) (q (w 0x24018800d0e72 0x140008007005a 0xa004c0170042 0x1c45e86710cb6) (w 0x13aa001c0170042 0x75c0fc85a11656 0xbb40e68265089a 0x140008007031a)))) (q (q (q (w 0x134c0208186801b 0x13400287b7000e 0x460028001001a 0x5e406782910651) (w 0xac40198271036e 0x1edc0038af9055e 0xa00ac0050002 0x34008801501c2)) (q (w 0xf2001c009002e 0x5c004800502ee 0x1c0108003004a 0xaf4231831c8007) (w 0x26003817f02f6 0x283c00480f90635 0x4003826f02ae 0x4cc0054009800a))) (q (q (w 0x1c13f80290236 0x1362005c0050002 0xa006c851011a 0x4d42d5400b8016) (w 0x140008007060a 0x2e001800b0012 0x1400081f702a5 0x3409c82108023)) (q (w 0x14000800703ee 0x2400c87150036 0x64110800b0006 0x402180030012) (w 0xc0048019000a 0xa004c0130007 0x74001400b801e 0x12408c40098012))))) (q (q (w 0xa54417806713ca 0x23c07f83290f96 0x2bac0d681d9133e 0x214446281651002) (w 0x1c00881f70066 0xc3fb8a51007e 0x2400580050002 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h88 h92 h95 h97 h103 h109 h112 h117 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082559 := ⟨⟨⟨⟨⟨(R u1 Z13 1),(R u18 Z1077 18),Z2117,Z3559⟩,⟨(R u39 Z316 39),(R u18 Z1299 18),(R u109 Z2365 109),Z3922⟩,⟨Z565,Z1509,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4031⟩,⟨(R u18 Z894 18),(R u34 Z1811 34),Z3007,Z4148⟩⟩,⟨⟨(R u1 Z103 1),Z1141,Z2179,Z3697⟩,⟨(R (R Z379 u16 16) u136 136),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u34 (R u18 Z2557 18) 34),Z3944⟩,⟨(R u15 Z619 15),Z1535,Z2805,Z4051⟩,⟨Z935,(R u117 (R u109 Z1898 109) 117),(R (R (R Z3119 u92 92) u123 123) u128 128),Z935⟩⟩,⟨⟨(R Z190 u66 66),Z1189,Z2236,Z3811⟩,⟨(R u1 Z421 1),Z1403,(R Z2643 u119 119),Z3984⟩,⟨Z681,Z1617,Z2912,Z4075⟩,⟨Z965,(R u98 Z1949 98),(R (R Z3225 u125 125) u128 128),Z965⟩⟩,⟨⟨(R u65 Z239 65),Z1262,(R u111 (R u109 Z2313 109) 111),Z3901⟩,⟨Z512,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2681,Z4011⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1736 98),Z2966,(R Z4120 u107 107)⟩,⟨Z1023,Z2025,Z3417,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1089 18),(R u34 Z2128 34),Z3587⟩,⟨(R u39 (R u15 Z320 15) 39),(R u82 Z1319 82),Z2446,(R Z3929 u107 107)⟩,⟨Z592,Z1514,(R Z2776 u53 53),Z4035⟩,⟨(R u82 Z903 82),(R Z1824 u164 164),Z3016,Z4152⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3726⟩,⟨Z388,Z1381,(R u98 (R u82 Z2583 82) 98),(R Z3950 u107 107)⟩,⟨(R u15 Z630 15),Z1540,Z2878,Z4058⟩,⟨Z941,(R u34 Z1911 34),Z3177,Z941⟩⟩,⟨⟨(R u1 Z206 1),Z1197,Z2247,Z3823⟩,⟨(R u65 Z441 65),Z1411,Z2652,Z3988⟩,⟨Z703,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4081 u107 107)⟩,⟨(R u18 Z971 18),(R u39 Z1965 39),(R Z3229 u128 128),(R u18 Z971 18)⟩⟩,⟨⟨Z287,Z1268,Z2329,(R Z3907 u107 107)⟩,⟨(R u15 Z518 15),Z1481,Z2693,Z4015⟩,⟨Z820,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2978,(R Z4133 u112 112)⟩,⟨(R Z1048 u53 53),Z2056,Z3489,(R Z1048 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1109 82),(R u98 Z2154 98),Z3633⟩,⟨(R (R Z350 u79 79) u103 103),(R u82 Z1332 82),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3934⟩,⟨Z606,Z1526,(R u117 Z2783 117),Z4042⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z3087,Z4157⟩⟩,⟨⟨Z139,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2227,Z3771⟩,⟨(R Z402 u88 88),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2598,Z3955⟩,⟨(R u109 Z651 109),Z1546,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4063⟩,⟨Z951,(R u98 Z1932 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z951⟩⟩,⟨⟨(R u65 Z225 65),Z1235,(R (R Z2271 u107 107) u112 112),Z3854⟩,⟨(R u65 Z450 65),Z1420,Z2664,(R Z3999 u112 112)⟩,⟨Z720,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2947,Z4095⟩,⟨(R u18 Z981 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3321,(R u18 Z981 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1277,Z2344,Z3912⟩,⟨(R u15 Z525 15),(R (R Z1497 u95 95) u125 125),(R u117 Z2732 117),Z4019⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1763 39),Z2992,(R Z4138 u112 112)⟩,⟨(R u117 Z1058 117),Z2067,Z3496,(R u117 Z1058 117)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1129,(R u98 Z2161 98),Z3641⟩,⟨(R (R Z374 u16 16) u136 136),Z1343,(R u117 Z2525 117),Z3939⟩,⟨(R Z615 u92 92),Z1530,Z2793,Z4047⟩,⟨Z917,(R u98 Z1841 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z4166⟩⟩,⟨⟨Z176,Z1184,Z2231,Z3794⟩,⟨Z406,Z1399,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3960⟩,⟨(R u109 Z663 109),Z1550,(R (R Z2908 u88 88) u119 119),(R Z4070 u112 112)⟩,⟨Z961,(R u98 Z1942 98),Z3221,Z961⟩⟩,⟨⟨(R u65 Z232 65),Z1248,(R u111 (R u109 Z2304 109) 111),Z3896⟩,⟨Z486,Z1455,Z2673,Z4005⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),(R (R Z4115 u107 107) u112 112)⟩,⟨(R u82 Z999 82),(R u39 Z2016 39),Z3328,(R u82 Z999 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1285,(R u109 Z2361 109),Z3917⟩,⟨Z541,Z1502,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4026⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2998,Z4142⟩,⟨(R u117 Z1065 117),(R u109 Z2096 109),Z3506,(R u117 Z1065 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u18 Z1081 18),(R u34 Z2119 34),Z3561⟩,⟨(R u15 Z317 15),(R u18 Z1303 18),Z2374,Z3923⟩,⟨(R (R Z587 u16 16) u140 140),Z1510,Z2753,Z4032⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1812 34),Z3010,Z4149⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1150 u31 31) u151 151),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3703⟩,⟨Z380,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u34 (R u18 Z2560 18) 34),Z3945⟩,⟨(R u15 Z620 15),Z1536,Z2859,(R Z4054 u107 107)⟩,⟨Z937,Z1905,(R (R (R Z3120 u92 92) u123 123) u128 128),Z937⟩⟩,⟨⟨Z194,Z1190,Z2240,Z3813⟩,⟨(R u1 Z423 1),Z1404,(R (R Z2645 u119 119) u123 123),Z3985⟩,⟨Z698,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2921,Z4076⟩,⟨Z966,(R u98 Z1950 98),(R (R Z3226 u125 125) u128 128),Z966⟩⟩,⟨⟨Z244,Z1264,(R u111 (R u109 Z2315 109) 111),Z3902⟩,⟨(R u15 Z513 15),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2682,Z4012⟩,⟨Z814,(R u98 Z1737 98),Z2968,(R Z4121 u107 107)⟩,⟨Z1025,Z2028,Z3445,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1094 18),(R u34 Z2134 34),Z3602⟩,⟨Z329,(R u82 Z1322 82),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3931 u112 112)⟩,⟨Z595,Z1515,(R Z2778 u53 53),Z4036⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z3017,Z4154⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2223,Z3745⟩,⟨Z394,(R (R Z1388 u92 92) u95 95),(R u98 (R u82 Z2586 82) 98),(R Z3952 u112 112)⟩,⟨(R u15 Z632 15),Z1541,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4059⟩,⟨Z948,(R u34 Z1916 34),Z3194,Z948⟩⟩,⟨⟨(R u1 Z207 1),Z1199,Z2265,Z3842⟩,⟨(R u65 Z443 65),Z1412,Z2654,Z3991⟩,⟨Z713,(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4085 u112 112)⟩,⟨(R u18 Z972 18),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3317,(R u18 Z972 18)⟩⟩,⟨⟨Z288,Z1271,Z2341,(R Z3909 u112 112)⟩,⟨(R u15 Z519 15),Z1490,Z2696,Z4016⟩,⟨(R (R Z825 u79 79) u112 112),Z1746,Z2989,(R Z4134 u112 112)⟩,⟨Z1051,(R (R Z2058 u103 103) u112 112),Z3491,Z1051⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1120 82),(R u98 Z2157 98),Z3635⟩,⟨(R (R Z351 u79 79) u103 103),(R u82 Z1334 82),Z2488,Z3936⟩,⟨(R Z612 u92 92),Z1527,(R u117 Z2787 117),Z4043⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),Z3091,Z4162⟩⟩,⟨⟨(R Z164 u2 2),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2228,Z3773⟩,⟨(R Z403 u88 88),(R (R Z1393 u95 95) u123 123),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3957⟩,⟨Z652,Z1547,Z2897,Z4064⟩,⟨Z952,(R u98 Z1936 98),(R (R (R Z3199 u61 61) u64 64) u190 190),Z952⟩⟩,⟨⟨(R u65 Z226 65),Z1236,(R (R Z2272 u107 107) u112 112),Z3866⟩,⟨(R u65 Z452 65),Z1447,Z2665,(R Z4000 u112 112)⟩,⟨Z721,(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),Z2948,Z4097⟩,⟨(R u18 Z982 18),Z2011,Z3323,(R u18 Z982 18)⟩⟩,⟨⟨Z300,Z1280,Z2345,Z3914⟩,⟨(R u15 Z529 15),(R (R Z1499 u95 95) u125 125),(R u117 Z2733 117),Z4020⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1764 39),Z2994,(R Z4139 u112 112)⟩,⟨(R u117 Z1059 117),Z2080,Z3498,(R u117 Z1059 117)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1130,(R u98 Z2163 98),Z3661⟩,⟨(R (R Z375 u16 16) u136 136),Z1344,(R Z2538 u97 97),Z3941⟩,⟨(R Z616 u92 92),Z1532,Z2794,Z4048⟩,⟨Z922,Z1852,(R (R (R Z3096 u59 59) u64 64) u188 188),Z4167⟩⟩,⟨⟨Z184,Z1185,Z2232,Z3799⟩,⟨(R u1 Z411 1),Z1400,Z2624,Z3981⟩,⟨(R u109 Z664 109),Z1551,(R (R (R Z2909 u88 88) u119 119) u128 128),Z4071⟩,⟨Z962,(R u98 Z1943 98),Z3222,Z962⟩⟩,⟨⟨(R u65 Z233 65),Z1251,(R u111 (R u109 Z2306 109) 111),Z3898⟩,⟨Z497,Z1464,Z2678,Z4006⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4116 u107 107)⟩,⟨(R u82 Z1000 82),(R u39 Z2019 39),Z3352,(R u82 Z1000 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1286,(R u109 Z2362 109),Z3918⟩,⟨Z546,Z1503,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4027⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),Z3001,Z4145⟩,⟨(R u117 Z1069 117),(R u109 Z2097 109),Z3521,(R u117 Z1069 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1083 18),(R u34 Z2122 34),Z3582⟩,⟨(R u39 (R u15 Z318 15) 39),(R u18 Z1305 18),Z2375,Z3924⟩,⟨(R (R Z588 u16 16) u140 140),Z1512,Z2767,Z4033⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),Z3013,Z4150⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3704⟩,⟨Z383,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u34 (R u18 Z2561 18) 34),Z3946⟩,⟨(R u15 Z621 15),Z1538,Z2872,(R Z4056 u112 112)⟩,⟨Z938,(R u34 Z1906 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z938⟩⟩,⟨⟨(R u1 Z199 1),Z1191,Z2241,Z3816⟩,⟨(R u1 Z424 1),Z1406,(R (R Z2646 u119 119) u123 123),Z3986⟩,⟨Z700,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2922,Z4077⟩,⟨Z967,Z1955,(R (R Z3227 u125 125) u128 128),Z967⟩⟩,⟨⟨Z275,Z1265,(R u111 (R u109 Z2317 109) 111),Z3903⟩,⟨Z515,Z1478,Z2690,Z4013⟩,⟨Z815,(R u98 Z1739 98),Z2969,(R Z4122 u107 107)⟩,⟨Z1037,Z2031,Z3449,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1107 82),(R u98 Z2145 98),Z3613⟩,⟨Z332,(R u82 Z1323 82),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3932⟩,⟨Z598,Z1516,(R u117 Z2781 117),(R Z4039 u107 107)⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z3071,Z4155⟩⟩,⟨⟨(R u65 Z129 65),Z1167,Z2224,Z3756⟩,⟨(R Z400 u88 88),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3953⟩,⟨(R Z643 u45 45),Z1542,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4061⟩,⟨Z949,(R u34 Z1922 34),Z3196,Z949⟩⟩,⟨⟨(R u1 Z211 1),Z1200,Z2269,Z3847⟩,⟨(R u65 Z446 65),Z1413,Z2655,(R Z3995 u107 107)⟩,⟨Z718,(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4088⟩,⟨(R u18 Z973 18),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3318,(R u18 Z973 18)⟩⟩,⟨⟨Z293,Z1273,Z2342,Z3910⟩,⟨Z522,(R (R Z1495 u95 95) u125 125),Z2697,Z4017⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z1751 39),Z2990,(R Z4135 u112 112)⟩,⟨(R u117 Z1053 117),(R (R Z2059 u103 103) u112 112),Z3493,(R u117 Z1053 117)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1121 82),(R u98 Z2158 98),Z3637⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1337 u92 92),(R Z2511 u53 53),Z3937⟩,⟨Z613,Z1528,(R u117 Z2788 117),Z4044⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4163⟩⟩,⟨⟨(R Z165 u2 2),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2229,Z3774⟩,⟨(R Z404 u88 88),Z1395,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3958⟩,⟨(R u109 Z653 109),Z1548,(R (R Z2906 u119 119) u128 128),Z4065⟩,⟨Z953,(R u98 Z1937 98),(R (R (R Z3200 u61 61) u64 64) u190 190),Z953⟩⟩,⟨⟨(R u65 Z227 65),Z1242,(R (R Z2274 u107 107) u112 112),Z3868⟩,⟨Z455,Z1452,Z2670,Z4002⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),Z2958,Z4099⟩,⟨(R u18 Z983 18),(R u39 Z2013 39),Z3325,(R u18 Z983 18)⟩⟩,⟨⟨(R u15 Z305 15),Z1282,Z2348,Z3915⟩,⟨(R u15 Z530 15),Z1500,(R u117 Z2736 117),(R Z4023 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1793 u97 97) u103 103) u107 107),Z2995,(R Z4140 u112 112)⟩,⟨Z1063,(R Z2086 u45 45),Z3503,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1132,Z2166,Z3665⟩,⟨(R (R Z377 u16 16) u136 136),Z1349,Z2541,Z3942⟩,⟨(R Z617 u92 92),Z1533,Z2795,Z4049⟩,⟨Z926,(R (R Z1877 u45 45) u53 53),Z3111,Z926⟩⟩,⟨⟨Z185,Z1186,Z2233,Z3800⟩,⟨(R u1 Z417 1),Z1401,(R (R Z2641 u119 119) u123 123),Z3982⟩,⟨(R Z665 u79 79),Z1552,(R (R (R Z2910 u88 88) u119 119) u128 128),Z4072⟩,⟨Z963,(R u98 Z1944 98),Z3223,Z963⟩⟩,⟨⟨(R u65 Z237 65),Z1259,(R u109 Z2307 109),Z3899⟩,⟨Z498,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2679,Z4009⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R Z1729 u2 2) 34),(R (R Z2964 u123 123) u125 125),(R Z4117 u107 107)⟩,⟨(R u82 Z1012 82),(R u39 Z2020 39),Z3357,(R u82 Z1012 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1287,(R u109 Z2363 109),Z3920⟩,⟨(R (R Z560 u79 79) u107 107),Z1504,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4028⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),Z3003,Z4146⟩,⟨Z1070,(R u109 Z2109 109),Z3524,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1087 18),(R u34 Z2125 34),Z3585⟩,⟨(R u39 Z319 39),(R u18 Z1306 18),(R Z2381 u112 112),Z3925⟩,⟨(R (R Z590 u16 16) u140 140),Z1513,Z2768,Z4034⟩,⟨(R u82 Z902 82),(R u34 Z1814 34),Z3015,Z4151⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3706⟩,⟨Z384,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u98 (R u82 Z2577 82) 98),Z3947⟩,⟨Z624,Z1539,Z2875,Z4057⟩,⟨Z940,(R u34 Z1910 34),(R (R Z3123 u92 92) u128 128),Z940⟩⟩,⟨⟨(R u1 Z205 1),Z1192,Z2242,Z3817⟩,⟨(R u65 Z440 65),Z1407,Z2647,Z3987⟩,⟨Z701,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4078⟩,⟨Z970,(R u39 Z1962 39),(R Z3228 u125 125),Z970⟩⟩,⟨⟨Z282,Z1267,(R (R u109 Z2327 109) u125 125),Z3904⟩,⟨(R u15 Z517 15),Z1479,Z2691,Z4014⟩,⟨Z817,(R u98 Z1740 98),Z2972,(R Z4123 u107 107)⟩,⟨(R Z1046 u53 53),Z2053,Z3488,(R Z1046 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1108 82),(R u98 Z2151 98),Z3632⟩,⟨(R (R Z348 u79 79) u103 103),(R u82 Z1331 82),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3933⟩,⟨Z604,Z1525,(R u117 Z2782 117),(R Z4041 u112 112)⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),Z3086,Z4156⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1176 u88 88) u95 95),Z2226,Z3765⟩,⟨Z401,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2594,Z3954⟩,⟨Z650,Z1545,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4062⟩,⟨Z950,(R u34 Z1923 34),Z3197,Z950⟩⟩,⟨⟨(R u1 Z212 1),Z1202,(R (R Z2270 u107 107) u112 112),Z3849⟩,⟨(R u65 Z449 65),Z1418,Z2656,(R Z3996 u107 107)⟩,⟨Z719,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2946,Z4091⟩,⟨(R u18 Z974 18),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3319,(R u18 Z974 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1274,Z2343,Z3911⟩,⟨(R u15 Z524 15),(R (R Z1496 u95 95) u125 125),Z2699,Z4018⟩,⟨Z830,(R u39 Z1752 39),Z2991,(R Z4137 u112 112)⟩,⟨Z1057,Z2064,Z3495,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1126 u88 88),(R u98 Z2160 98),Z3639⟩,⟨Z353,Z1341,(R Z2513 u53 53),Z3938⟩,⟨(R Z614 u92 92),Z1529,(R u117 Z2789 117),Z4046⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4164⟩⟩,⟨⟨Z172,(R (R Z1181 u95 95) u119 119),Z2230,Z3793⟩,⟨(R Z405 u88 88),Z1398,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3959⟩,⟨(R u109 Z654 109),Z1549,(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z4068 u107 107)⟩,⟨Z960,(R u98 Z1938 98),(R (R (R Z3201 u61 61) u64 64) u190 190),Z960⟩⟩,⟨⟨(R u65 Z231 65),Z1247,(R u111 (R u109 Z2303 109) 111),Z3895⟩,⟨(R Z484 u2 2),Z1453,Z2671,Z4003⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),Z4101⟩,⟨(R u18 Z985 18),(R u39 Z2014 39),Z3327,(R u18 Z985 18)⟩⟩,⟨⟨(R u15 Z308 15),Z1283,(R Z2354 u45 45),Z3916⟩,⟨(R u15 Z531 15),Z1501,(R u117 Z2745 117),(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2997,Z4141⟩,⟨(R u117 Z1064 117),(R Z2089 u45 45),Z3505,(R u117 Z1064 117)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1135,Z2172,Z3670⟩,⟨(R (R Z378 u16 16) u136 136),Z1355,(R u34 (R u18 Z2551 18) 34),Z3943⟩,⟨Z618,Z1534,Z2799,Z4050⟩,⟨Z934,(R u117 (R u109 Z1886 109) 117),(R (R Z3118 u123 123) u128 128),Z934⟩⟩,⟨⟨Z186,Z1187,Z2235,Z3810⟩,⟨(R u1 Z420 1),Z1402,(R (R Z2642 u119 119) u123 123),Z3983⟩,⟨Z671,Z1606,(R (R Z2911 u88 88) u128 128),Z4073⟩,⟨Z964,(R u98 Z1948 98),(R (R Z3224 u125 125) u128 128),Z964⟩⟩,⟨⟨(R u65 Z238 65),Z1260,(R u109 Z2311 109),Z3900⟩,⟨(R Z510 u66 66),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2680,Z4010⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1735 98),Z2965,(R Z4118 u107 107)⟩,⟨(R (R Z1021 u88 88) u92 92),(R u39 Z2021 39),Z3359,(R (R Z1021 u88 88) u92 92)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1288,(R u109 Z2364 109),Z3921⟩,⟨(R (R Z564 u79 79) u107 107),Z1507,(R (R u117 Z2751 117) u125 125),Z4030⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z3004,Z4147⟩,⟨Z1076,(R (R Z2114 u97 97) u107 107),Z3525,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
