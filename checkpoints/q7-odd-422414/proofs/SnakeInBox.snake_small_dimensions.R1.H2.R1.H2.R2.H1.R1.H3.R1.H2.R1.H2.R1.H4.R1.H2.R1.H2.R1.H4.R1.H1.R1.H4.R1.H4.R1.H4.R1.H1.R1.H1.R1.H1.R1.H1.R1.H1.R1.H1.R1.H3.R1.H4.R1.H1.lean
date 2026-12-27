import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2570633 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128658296356966) (lf 141838208024582) (lf 141838208024582)) (lf 1053937981860438154) (lf 15906611405) (lf 1117027414004367540)) (node (lf 3154239495) (lf 7084346957107568115856) (lf 16711885013) (lf 3227941)) (node (lf 10330573028832560988168) (lf 35737953558553) (lf 8781695141208057757862) (lf 3162467)) (node (lf 1482925) (lf 1135012671294636188) (lf 1135039063399170220) (lf 102264782405656))) (node (node (lf 13355835527) (lf 26941189349415) (lf 114912656949392) (lf 136905573990584)) (node (lf 6493974569610265067656) (lf 11289920815357093109778) (lf 999920078253867162) (lf 3244337)) (node (lf 3959660571) (lf 136902151184567) (lf 136904835915977) (lf 3506539)) (node (lf 127005875314855) (lf 14228750536) (lf 13577380161132188794928) (lf 128653330300956))) (node (node (lf 900812294652502150) (lf 26941189365777) (lf 1089990970819895442) (lf 1949918)) (node (lf 12013756563) (lf 7852204085) (lf 1135028616763703500) (lf 3522875)) (node (lf 120409073868939) (lf 1531963) (lf 1630361895557480490) (lf 3277173)) (node (lf 11879653543) (lf 13490512009) (lf 64329148555315) (lf 128655075131446))) (node (node (lf 1155085) (lf 106114751783085) (lf 14564352151) (lf 3482023)) (node (lf 3691192343) (lf 1396146674501828630) (lf 57731273252903) (lf 3408207)) (node (lf 19193348118) (lf 16980074677) (lf 13429734148749316948012) (lf 3441023)) (node (lf 58827831894059) (lf 120410282221707) (lf 66528306159701) (lf 131954281152576)))) (node (node (node (node (lf 9799024774) (lf 131957099724906) (lf 9799024774) (lf 9799024774)) (lf 7315234859) (lf 5033746447) (lf 70926621122617)) (node (lf 96216999387275) (lf 1466419) (lf 16711884953) (lf 3162407)) (node (lf 119307280507017) (lf 35737953542169) (lf 1908841) (lf 3424615)) (node (lf 56628003282983) (lf 175930450911280) (lf 16040943847) (lf 126454038577176))) (node (node (lf 7305658333200028598407) (lf 1360113478899417102) (lf 63228026200147) (lf 70926889558125)) (node (lf 7674638256168252833928) (lf 133603213615283) (lf 1810525) (lf 3326259)) (node (lf 50031738724379) (lf 106115288703129) (lf 132506789159081) (lf 3342701)) (node (lf 127005338427527) (lf 15503794375) (lf 132507192074449) (lf 105564793733166))) (node (node (lf 5033287691) (lf 62125695688745) (lf 7852499029) (lf 8658034801)) (node (lf 15944596496403) (lf 16443154611) (lf 1135028616360984732) (lf 3440961)) (node (lf 981886983818403978) (lf 172627285393434) (lf 131407411962027) (lf 3375481)) (node (lf 12416589993) (lf 15638143177) (lf 1666395641519685682) (lf 105565599039546))) (node (node (lf 95118293082253) (lf 97318524493969) (lf 14967005383) (lf 3457297)) (node (lf 100615582834835) (lf 101717107957911) (lf 1612345848116068390) (lf 3162451)) (node (lf 88521223381137) (lf 12953493661) (lf 132507057873101) (lf 95667175669776)) (node (lf 10994736874783114616842) (lf 128656552321162) (lf 68727597867061) (lf 1785946)))) (node (node (node (node (lf 2617434119) (lf 136355548954736) (lf 2617434119) (lf 2617434119)) (lf 11611234445) (lf 183623408467982) (lf 13872528070710125199416)) (node (lf 95667176464518) (lf 63225878454323) (lf 1794139) (lf 3309867)) (node (lf 7969714099905612644488) (lf 66524816023593) (lf 66527500755017) (lf 3178857)) (node (lf 56628003266567) (lf 106115288670369) (lf 1974385) (lf 138548666662936))) (node (node (lf 92919001325703) (lf 131403384971431) (lf 1522279351851835410) (lf 1711438235534458972)) (node (lf 3422773267) (lf 133603213598867) (lf 12839352759550854397980) (lf 3473719)) (node (lf 6107127819) (lf 136902151184553) (lf 1117020816129196200) (lf 3457393)) (node (lf 1035923583082487942) (lf 5973286983) (lf 132507057660081) (lf 131953073193006))) (node (node (lf 13624254603) (lf 35737416605713) (lf 14832836821) (lf 3187075)) (node (lf 99516339658901) (lf 2007221) (lf 194620672491619) (lf 3547567)) (node (lf 10805813397) (lf 12550824091) (lf 1071986469458493610) (lf 3219847)) (node (lf 15637881001) (lf 1663051) (lf 134706483585203) (lf 128655343566906))) (node (node (lf 918828892453707914) (lf 132503030849681) (lf 122060287918278) (lf 3359007)) (node (lf 12282175639) (lf 101167352135830) (lf 128108608643239) (lf 3391835)) (node (lf 88521156264080) (lf 16980123805) (lf 130307900154029) (lf 119856431841296)) (node (lf 129204361732267) (lf 7315497035) (lf 139104933028083) (lf 136354072559706)))) (node (node (node (lf 11208302727) (lf 1417357) (lf 7583965201) (lf 136905641238713)) (node (lf 10035389090457605750796) (lf 63225610002451) (lf 1558296054712582170) (lf 3457327)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 13282196226605859799080) (lf 3359083)) (node (lf 100617059377319) (lf 178126521466952) (lf 70926084153393) (lf 105563585773596))) (node (node (lf 110511187435657) (lf 1071953480082833550) (lf 16309248211) (lf 16980484317)) (node (lf 12013707411) (lf 1089973376486105234) (lf 121510733389981) (lf 3391803)) (node (lf 102814874558603) (lf 9150449853405433594024) (lf 58830516477995) (lf 3424627)) (node (lf 3825541159) (lf 99135754527527676485877768) (lf 1085498367919390896) (lf 105565330604086))) (node (node (lf 11476885643) (lf 62126769446953) (lf 14832803989) (lf 3293443)) (node (lf 954862087519273109) (lf 31339772698647) (lf 15705358563) (lf 3342661)) (node (lf 14832345237) (lf 12953542829) (lf 68727060930667) (lf 3539325)) (node (lf 32438747504683) (lf 6107521035) (lf 134156727763122) (lf 119859653066816))) (node (node (lf 139279) (lf 106114751733905) (lf 122059885166742) (lf 3490079)) (node (lf 1253401) (lf 35737953558581) (lf 131407143526567) (lf 3539291)) (node (lf 434221) (lf 1135012671697354924) (lf 139104127393965) (lf 131951059927056)) (node (lf 129205167055019) (lf 15906480331) (lf 139104664576181) (lf 1966192))))) (node (node (node (node (node (lf 1138823) (lf 131956831289446) (lf 1138823) (lf 1138823)) (lf 1053944578930204810) (lf 14832738445) (lf 1135041812513849524)) (node (lf 122887) (lf 8855301943827497320616) (lf 14564368537) (lf 3260709)) (node (lf 101715094462613) (lf 66524816023607) (lf 1044962122311188646) (lf 3309923)) (node (lf 12081004712) (lf 1581121) (lf 16175194347) (lf 105563317338136))) (node (node (lf 11208417415) (lf 26941189349391) (lf 131955422757008) (lf 136904768684216)) (node (lf 7674638247921714299016) (lf 102816619602099) (lf 999920078253801626) (lf 3162419)) (node (lf 6107144219) (lf 101717107875993) (lf 136904835915945) (lf 3539307)) (node (lf 127004935774343) (lf 1630279) (lf 13577380161131920359472) (lf 131951865233436))) (node (node (lf 1138699) (lf 62125695688749) (lf 5973385299) (lf 8658067577)) (node (lf 14161240211) (lf 12416622771) (lf 995415378645057692) (lf 3350935)) (node (lf 837755303000948874) (lf 32439015923739) (lf 131407546245347) (lf 3309941)) (node (lf 12416524455) (lf 14564335817) (lf 63228563054643) (lf 131953610063926))) (node (node (lf 86321394720907) (lf 97318524526737) (lf 14967054535) (lf 3514795)) (node (lf 3691175955) (lf 1396146674501730326) (lf 56631493189671) (lf 3457359)) (node (lf 19193348110) (lf 12550774941) (lf 13429788191944845393964) (lf 3473791)) (node (lf 58827026554891) (lf 129206375243915) (lf 66528306159669) (lf 133053792796736)))) (node (node (node (node (lf 1105927) (lf 136355146301546) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 183623811153990) (lf 70926621024345)) (node (lf 96216999387271) (lf 32439284441139) (lf 136903762026649) (lf 3211559)) (node (lf 101715631349909) (lf 66524816023605) (lf 66528037642343) (lf 3457383)) (node (lf 56628540153895) (lf 1441222253865271344) (lf 16040943791) (lf 128653061865496))) (node (node (lf 13745036271623) (lf 1360113478899384334) (lf 63227623530515) (lf 14020102025498824900700)) (node (lf 1812127763) (lf 102816619585683) (lf 68725718605909) (lf 3359031)) (node (lf 3959644179) (lf 136902151184565) (lf 136904835670185) (lf 3285391)) (node (lf 127005875298439) (lf 13490512007) (lf 132507192074417) (lf 119858445107246))) (node (node (lf 2885902347) (lf 35737416622097) (lf 14564368595) (lf 8658034753)) (node (lf 29139004497941) (lf 1515701) (lf 1827035) (lf 3473729)) (node (lf 981886983751221386) (lf 172627285327898) (lf 129207851638955) (lf 3424633)) (node (lf 11879653513) (lf 14564270217) (lf 1666395090623021106) (lf 119859250413626))) (node (node (lf 112711552966797) (lf 132503030849705) (lf 14967005335) (lf 3211543)) (node (lf 10268893331) (lf 101717107859607) (lf 1612345298024710182) (lf 3293523)) (node (lf 106113677893785) (lf 16980123829) (lf 132507057873069) (lf 100065222246416)) (node (lf 10994736881380184383498) (lf 128657491845258) (lf 13724918087124272185396) (lf 126458467762266)))) (node (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 1712209) (lf 13872528070710125068344)) (node (lf 95667109314694) (lf 63225475784723) (lf 50033349713947) (lf 3359023)) (node (lf 7969822190145161576596) (lf 66524816023577) (lf 66527500754985) (lf 3211625)) (node (lf 56628540137479) (lf 106115221553312) (lf 70926084186217) (lf 95667980976156))) (node (node (lf 110511187370119) (lf 792729753094504590) (lf 14698586323) (lf 139104664527069)) (node (lf 5570256915) (lf 837769598330101906) (lf 139103053766869) (lf 3506487)) (node (lf 6107389979) (lf 136902151184537) (lf 1117024664621220008) (lf 3482023)) (node (lf 1035927981128999046) (lf 7047028807) (lf 132506789224625) (lf 136351119769646))) (node (node (lf 10403045515) (lf 62126769446957) (lf 16443449557) (lf 3195139)) (node (lf 117108525703317) (lf 1499191) (lf 194621209362531) (lf 3178821)) (node (lf 121506840682645) (lf 12550758555) (lf 1062978719843958954) (lf 3375485)) (node (lf 15637749897) (lf 6107537483) (lf 133605898215603) (lf 131953878499386))) (node (node (lf 1171471) (lf 106114751766673) (lf 122060287918230) (lf 3408159)) (node (lf 12282159251) (lf 101167352037526) (lf 131407277777095) (lf 3440987)) (node (lf 105563922071704) (lf 16980025501) (lf 139104396091597) (lf 1179664)) (node (lf 129205167038635) (lf 7315628109) (lf 136905641320661) (lf 138553095848026)))) (node (node (node (lf 13355786375) (lf 1941677) (lf 132505178579089) (lf 136905641107641)) (node (lf 88520417992841) (lf 63225878437907) (lf 1558295504352788506) (lf 3506479)) (node (lf 1269787) (lf 136901614297269) (lf 136905372803303) (lf 3391851)) (node (lf 96218610196615) (lf 1679561) (lf 13577380161132188991568) (lf 119857237147676))) (node (node (lf 110512261177481) (lf 1071952929991475342) (lf 14698569875) (lf 139104597410012)) (node (lf 10403111059) (lf 1482805) (lf 139103053766813) (lf 3440955)) (node (lf 120407060603019) (lf 9150449853405433594008) (lf 1630362445917470794) (lf 3473779)) (node (lf 3825606697) (lf 14027399367) (lf 1085498367650955440) (lf 119858981978166))) (node (node (lf 13624369291) (lf 62125695639569) (lf 16443416725) (lf 3326211)) (node (lf 1237015) (lf 30239992635415) (lf 16242229475) (lf 3375433)) (node (lf 14832345229) (lf 12953542813) (lf 68726792478765) (lf 3359103)) (node (lf 58827026571307) (lf 7181262859) (lf 133605831098546) (lf 1572928))) (node (node (lf 3154255887) (lf 132504104607913) (lf 1777753) (lf 3522847)) (node (lf 48932092846103) (lf 31339772813337) (lf 127008828350631) (lf 3342685)) (node (lf 160532187676712) (lf 1135012671697354908) (lf 1135039063399415980) (lf 133050571571216)) (node (lf 129204361715851) (lf 14832771277) (lf 139104933028053) (lf 1982578))))) (node (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 8707854109071898132620) (lf 1135043461982617780)) (node (lf 3154239495) (lf 8855234388183685070992) (lf 16711885001) (lf 3309861)) (node (lf 101715631349911) (lf 66524279136297) (lf 1071984270166769830) (lf 3342691)) (node (lf 1368103) (lf 1441222253865271344) (lf 16175194343) (lf 119856968712216))) (node (node (lf 13355901063) (lf 26941189316623) (lf 131955422724240) (lf 1121530463204868280)) (node (lf 7674638256168252850316) (lf 100617462112403) (lf 990912328639266970) (lf 3277107)) (node (lf 32437539397651) (lf 136901614297257) (lf 136905372803273) (lf 3178861)) (node (lf 100617059360903) (lf 6912811079) (lf 132507192107241) (lf 136349911810076))) (node (node (lf 1812062219) (lf 35737416622121) (lf 6241820755) (lf 8658067569)) (node (lf 14161436819) (lf 1482931) (lf 1135028616763703452) (lf 3375425)) (node (lf 981870491076804746) (lf 1414162721943142426) (lf 130307900334251) (lf 3342709)) (node (lf 11342766217) (lf 15638077641) (lf 1666395641519816786) (lf 136351656640566))) (node (node (lf 95117487743115) (lf 132503030849709) (lf 14967054487) (lf 3547567)) (node (lf 3691175943) (lf 1396146124410372118) (lf 1612345848116297798) (lf 3490127)) (node (lf 19193315342) (lf 16980074669) (lf 13429788193594314162220) (lf 3506559)) (node (lf 58827831861259) (lf 129207314768011) (lf 68727329415221) (lf 136352327729216)))) (node (node (node (node (lf 1543626759) (lf 138554169589866) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 183623811153934) (lf 70926621024313)) (node (lf 79174434898054) (lf 63225610018867) (lf 136903761928345) (lf 3162411)) (node (lf 101715094446217) (lf 66524279119897) (lf 62129454243913) (lf 3506535)) (node (lf 30239724199943) (lf 12953526433) (lf 16040911023) (lf 131951596797976))) (node (node (lf 40133852274697) (lf 1360112928808026126) (lf 63228026183699) (lf 1711438235534524524)) (node (lf 3422740499) (lf 133603213631667) (lf 68725718605853) (lf 3408183)) (node (lf 6107127827) (lf 136901614280857) (lf 1117024664621465768) (lf 3375473)) (node (lf 819750800968704134) (lf 15503777927) (lf 132507191877809) (lf 1425454))) (node (node (lf 5033385995) (lf 62126769446959) (lf 14832804051) (lf 8657969217)) (node (lf 46731190542357) (lf 16443187381) (lf 1859683) (lf 3506497)) (node (lf 1279072873654468628) (lf 1414162721943142426) (lf 1071986469458690250) (lf 3449251)) (node (lf 15637815465) (lf 15638012041) (lf 134706483716307) (lf 1523770))) (node (node (lf 774704907479523466) (lf 106114751783057) (lf 14161600663) (lf 3424537)) (node (lf 100615582834823) (lf 100617327796375) (lf 131407277777123) (lf 3342675)) (node (lf 106113677893777) (lf 12953428125) (lf 139104127639757) (lf 102264245534736)) (node (lf 102816082665643) (lf 1679437) (lf 13724936101522781667380) (lf 128657491050586)))) (node (node (node (node (lf 4765048839) (lf 138555109113976) (lf 4765048839) (lf 4765048839)) (lf 1450157) (lf 7583965261) (lf 13872528070709319761976)) (node (lf 1187857) (lf 32439284424723) (lf 1558296054712647754) (lf 3408175)) (node (lf 7969822186296669536392) (lf 66524279021593) (lf 13282160193960348811304) (lf 3309929)) (node (lf 10847144907794660253702) (lf 630857) (lf 62129722695729) (lf 100066027552796))) (node (node (lf 110512261111943) (lf 1071953480082866342) (lf 16309199059) (lf 16980549869)) (node (lf 5570453523) (lf 1089973376620331187) (lf 121510733455517) (lf 3522871)) (node (lf 50031738707987) (lf 136901614182553) (lf 1925227) (lf 3539313)) (node (lf 1035927981531652230) (lf 7047094345) (lf 1085498367919587536) (lf 138550143057966))) (node (node (lf 11476787339) (lf 62125695672337) (lf 14564368533) (lf 3227907)) (node (lf 954862087250813074) (lf 31339772796967) (lf 194621209395299) (lf 3227973)) (node (lf 10805813389) (lf 102816283967642) (lf 1071985919098699946) (lf 3391869)) (node (lf 8560118009301034123400) (lf 7181279307) (lf 134156727894226) (lf 136351925076026))) (node (node (lf 25839664226315) (lf 132504104607917) (lf 118761350283414) (lf 3440927)) (node (lf 12282159239) (lf 100617260679318) (lf 128108608413863) (lf 3473755)) (node (lf 105563922071696) (lf 16979959965) (lf 139104396091565) (lf 126453501706256)) (node (lf 129204227498123) (lf 14027432139) (lf 136905641320629) (lf 1884262)))) (node (node (node (lf 10134610055) (lf 15906218125) (lf 132505178546321) (lf 136905574121688)) (node (lf 114909770817679) (lf 11289668611578937106450) (lf 122610245066955) (lf 3522863)) (node (lf 1946378259) (lf 106115288719529) (lf 132506789404873) (lf 3441003)) (node (lf 127005338443943) (lf 1745097) (lf 13577380161132188991536) (lf 1277980))) (node (node (lf 756688309946753158) (lf 1450033) (lf 16309182611) (lf 3129472)) (node (lf 12013723795) (lf 3825639475) (lf 139103053717661) (lf 3473723)) (node (lf 120409073885339) (lf 9150449853405433495704) (lf 1630362445917470762) (lf 3506547)) (node (lf 7046832169) (lf 14564270279) (lf 1085497268139327664) (lf 1490998))) (node (node (lf 13624500363) (lf 62126769446929) (lf 9003002018649834406036) (lf 3350935)) (node (lf 30238247673875) (lf 11437233557518980268054) (lf 16242262243) (lf 3293515)) (node (lf 8117288054694580748428) (lf 16980123835) (lf 68727060930637) (lf 3383707)) (node (lf 58827831877675) (lf 12175328519691929477130) (lf 2007157) (lf 126456722931776))) (node (node (lf 3154239499) (lf 132503030800529) (lf 66526426865689) (lf 3178789)) (node (lf 31337759285257) (lf 66524279136309) (lf 1071984270166999238) (lf 3318163)) (node (lf 1417385) (lf 1135012671697289372) (lf 1080994218401956012) (lf 136349106503696)) (node (lf 129205167022219) (lf 15906513101) (lf 139104933028021) (lf 2031736))))) (node (node (node (node (node (lf 1204363) (lf 138553901154406) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 5436399631) (lf 2039929)) (node (lf 385039) (lf 8855301943827363070096) (lf 14564270233) (lf 3326245)) (node (lf 119307817394327) (lf 66524279136281) (lf 1071983720075411622) (lf 3408231)) (node (lf 30239724216359) (lf 175930450911288) (lf 16175194287) (lf 1245208))) (node (node (lf 13356032135) (lf 1360113478899417126) (lf 1728595) (lf 2072701)) (node (lf 7674638256168252850312) (lf 133602945179827) (lf 999919527894007962) (lf 3309875)) (node (lf 32437539397643) (lf 136901614297241) (lf 136905372803241) (lf 3244397)) (node (lf 127005875364007) (lf 6912794631) (lf 132507192107217) (lf 138548935098396))) (node (node (lf 2885804043) (lf 26941189333009) (lf 7852433491) (lf 8658067521)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 1135028616763637916) (lf 3408193)) (node (lf 981886983818403986) (lf 172627285393450) (lf 131407411962059) (lf 3252619)) (node (lf 15637749927) (lf 14027399305) (lf 1666395641519816754) (lf 138550679928886))) (node (node (lf 95118293049483) (lf 106114751783081) (lf 14564253847) (lf 3383707)) (node (lf 10256632912558071889926) (lf 101717107957927) (lf 1612345848116297766) (lf 3539279)) (node (lf 157231907782670) (lf 16980074653) (lf 139104396091627) (lf 3539327)) (node (lf 10994520702001000833034) (lf 119860459298954) (lf 68727597867093) (lf 138551351017536)))) (node (node (node (node (lf 4764852231) (lf 133057014022256) (lf 4764852231) (lf 4764852231)) (lf 1417387) (lf 183623811121166) (lf 13872528070710125199448)) (node (lf 95667176464522) (lf 32439150206995) (lf 1117012018828214424) (lf 3244331)) (node (lf 6789122479188201341064) (lf 35737953443865) (lf 62129454243881) (lf 3539303)) (node (lf 56628540203047) (lf 12953460897) (lf 1080995317913796782) (lf 136349643374616))) (node (node (lf 84122371432583) (lf 97318524510351) (lf 1522266157712302098) (lf 1711438235534524508)) (node (lf 5570224147) (lf 133602945163411) (lf 68725718556701) (lf 3424567)) (node (lf 3959644171) (lf 106115288604825) (lf 1080992019110232232) (lf 3408241)) (node (lf 1035927981531660455) (lf 126457260597382) (lf 132507057856721) (lf 126455514972206))) (node (node (lf 5033517067) (lf 62125695688721) (lf 16443416787) (lf 3162371)) (node (lf 86321931657363) (lf 1482901) (lf 63229100089443) (lf 3522881)) (node (lf 14832345243) (lf 12550824107) (lf 1071986469458690218) (lf 3187075)) (node (lf 12416524425) (lf 8560262142083443769480) (lf 134706483716275) (lf 126456320278586))) (node (node (lf 918828891648401546) (lf 132504104607919) (lf 14966907031) (lf 3375389)) (node (lf 10268893319) (lf 101167352135846) (lf 128108608643271) (lf 3359067)) (node (lf 106113677861009) (lf 16980123821) (lf 139104127639725) (lf 105562780467216)) (node (lf 96218878664843) (lf 6241755211) (lf 13724936103172250435636) (lf 131956025983066)))) (node (node (node (lf 9597689991) (lf 15906250925) (lf 7583965257) (lf 136905641238745)) (node (lf 44533509398543) (lf 63225878470707) (lf 1558296054712647706) (lf 3440943)) (node (lf 7969822190145161576584) (lf 106115288719541) (lf 13282196222757367775272) (lf 3342697)) (node (lf 10847144912192706764806) (lf 696397) (lf 70926084186161) (lf 102265050841116))) (node (node (lf 92919001391241) (lf 1071953480082866318) (lf 133605361361107) (lf 16980549853)) (node (lf 10134659219) (lf 1089971177462849682) (lf 139103053766861) (lf 3359035)) (node (lf 102814874558611) (lf 7084382990303170461848) (lf 59930564976683) (lf 3391859)) (node (lf 1384489) (lf 7047159881) (lf 1085498367919587504) (lf 102266795671606))) (node (node (lf 13624270987) (lf 35737416572945) (lf 16443482325) (lf 3260675)) (node (lf 954862087519248530) (lf 31339772796951) (lf 133606435250403) (lf 3293509)) (node (lf 14832378013) (lf 12953542837) (lf 1941613) (lf 3416479)) (node (lf 1400875) (lf 7181393995) (lf 134156727894194) (lf 138550948364346))) (node (node (lf 3154255887) (lf 132503030833297) (lf 122060287819926) (lf 3473695)) (node (lf 819738705199775878) (lf 1515577) (lf 131407143526599) (lf 3490139)) (node (lf 105563922038928) (lf 864793395117523100) (lf 132507057627309) (lf 128652524994576)) (node (lf 102816082649227) (lf 14832738507) (lf 139104664576213) (lf 1917034)))) (node (node (node (lf 11208351879) (lf 1433647) (lf 131955422757064) (lf 136905574121656)) (node (lf 97317584773257) (lf 11289920813158069854226) (lf 999920078253867210) (lf 3178801)) (node (lf 1946378251) (lf 106115288719513) (lf 132506789404841) (lf 3457387)) (node (lf 100616656707719) (lf 1745101) (lf 13577312604388730732592) (lf 126454307012636))) (node (node (lf 900803498022609030) (lf 35737416622125) (lf 133605361344659) (lf 1958111)) (node (lf 14161207443) (lf 7852171315) (lf 139103053652125) (lf 3506491)) (node (lf 120409073868947) (lf 9150449853405299277976) (lf 1630362445917274154) (lf 3539315)) (node (lf 7046897705) (lf 15638012103) (lf 1990771) (lf 126456051843126))) (node (node (lf 7453250302387237781643) (lf 91882494649641645356941328) (lf 14967054547) (lf 3449251)) (node (lf 1677910023) (lf 1396146674501828646) (lf 1892455) (lf 3359055)) (node (lf 1812127759) (lf 12550840477) (lf 68727060930605) (lf 3408255)) (node (lf 32438747488267) (lf 129207314784459) (lf 68727597867123) (lf 128655746220096))) (node (node (lf 122891) (lf 132504104607889) (lf 66526426767385) (lf 3195173)) (node (lf 10330573028832560988180) (lf 35737953558569) (lf 1071984270166999206) (lf 3514795)) (node (lf 1482921) (lf 1135009372759752860) (lf 1135037413930401964) (lf 100065759117336)) (node (lf 837765199746654346) (lf 14027432077) (lf 136905641074869) (lf 2064508))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb240bc43908e1 0x1ea240cc773049e 0x1dba3d4c24f04ba 0x1da63d48769049a) (w 0x19c23d4c3c30741 0x206e36286718eba 0x1c2440ec74d0d2d 0x1fd428587fc903f)) (q (w 0x208e3ae86c49043 0x1b3a412c13302c1 0x198c36646cf8cca 0x1d2a413c6790716) (w 0x20a6364874b8e9a 0x13f2415c1330f99 0x121c1d0482d89ae 0x20c63ae8692905f))) (q (q (w 0x1f3a419c50b0c1d 0x18f241ac7eb0266 0x1d6a41bc6670eb6 0x1d7435b48398eba) (w 0x20ee330870a8d6f 0x70c178483d89d6 0x1d22420c2f5107f 0x210e31e88399072)) (q (w 0x1a4a422c7490c21 0xbdc17846939046 0x21260e38532908f 0xe82425c3f50f51) (w 0x199433d484d880a 0x213e0fc823a8cf7 0x1cb2428c18f044d 0x9341c548539062)))) (q (q (q (w 0x215e3b2863c90ab 0x1d9a42cc6790cc6 0x19da42dc63d0cca 0xbc242ec6990e66) (w 0x3bc23b485f81b6 0x218e099816290c3 0x22432c1e10451 0x1d3c35148678562)) (q (w 0x5ec14f867d0d47 0x21ae18182de90d3 0xeba436c2cd0c09 0x9942db486f8776) (w 0x8dc02b855090e3 0x7c4132856b10e7 0x21de42e816290eb 0x59243cc6c5070d))) (q (q (w 0xb0c159487b81c2 0x21fe35b86c490fb 0x16d2440c16b0fb5 0x69c27f48838ace) (w 0x221e2448622910b 0x592444c5f10bb1 0x1b8a445c3891036 0x9ec1c9488d8e66)) (q (w 0x1b9637f86e4911f 0x1b1a32fc65f0d5d 0x1bba448c7550eae 0x198c35f48938eba) (w 0x225e3ab86b8912b 0x225437b48998ce6 0x1f341b387fe912b 0x227632387fe9137))))) (q (q (q (q (w 0x4de09b81390011 0x1b6244fc8930ea5 0x228634383990cba 0x1ad23b0c7610c79) (w 0x120c417485b90b6 0x228e0d38234905f 0x8ac452c6610d31 0x1c0a348a78d96)) (q (w 0x1d7435541478292 0x1aae14483488293 0x19e417186630d65 0x22ae32f86749153) (w 0x22b62d186650e69 0x18f434c87330ec5 0x1a72458c22b115f 0x7bc11b48b38cca))) (q (q (w 0x22de0d382f4916b 0x1d5245cc4b70741 0x198c33c48bb8eae 0x22f624486208cc7) (w 0x1ff245fc1c70305 0x23063de87db0606 0xe62461c2610305 0x197434348c58da6)) (q (w 0x17c4310465d82f6 0x230e13388c28d0f 0x188431185f5117d 0x1eb40fb8008917f) (w 0x23260fc8234918f 0x1ab2465c1f90aa1 0xb941a488cd912e 0x23462f885d6919f)))) (q (q (q (w 0xe22469c4d70a9d 0x1d7436f48d5914e 0x235e3ab86f08dbf 0x236632386430fc9) (w 0x1f9246dc5f10c39 0x19da46ec6490c9a 0x190c3fe48df911a 0x238e32487fc91c3)) (q (w 0x1ff2472c5730b71 0x1412473c7db0c96 0x60a474c19d0a3e 0x23b63ff88eb86de) (w 0x35a357c81d0d5d 0x566167845902b2 0x1a64330867702c9 0x11660a3805e859f))) (q (q (w 0x18f41c488230eb5 0x1d6e28584e88d33 0x1fda40ec82702c9 0xb1c06b4823899e) (w 0x1e7409187e8858f 0x23be167822a904f 0x16ea478c86f0b75 0xf1429848f3838e)) (q (w 0x1e7a47ac5b90b6e 0x1d9247bc7cf0242 0x59233cc6790dfe 0x238c3fc48f990b2) (w 0x3a415582f091c7 0xf0c1e485ba81d3 0x23f6330873091f7 0x1e743ff84ad0fd1)))))) (q (q (q (q (q (w 0x83c10d855091ff 0x1c663ae87189203 0xcea3aec1e10695 0xe2a19dc33d02fe) (w 0x1d3439c433d8496 0x24160e181ae9207 0x241e3dd818f0fd5 0xd22484c4330741)) (q (w 0x24361c3890b90fe 0x193a357c6af0459 0x433e890f8e9e 0x76c0f1891182f6) (w 0x24563ab87369227 0x1c1a48bc1e10459 0x1f7a48cc7370eae 0xe2248dc80b0606))) (q (q (w 0x2349c2290d26 0x1cba327c6510c9e 0x177c2e446519176 0x247610682028e5f) (w 0x1ae448fc7570d29 0xc04181878e9243 0x21fe43f834a9247 0x24960be817f06fd)) (q (w 0x249e3ea81e10f65 0x13aa332c6650d81 0x1adc3a946c1831e 0xa5c1aa87cc9253) (w 0x16c2aa492b8512 0x15c2aa492d80b2 0x159c2a7492f80aa 0x1cc433086ca9263)))) (q (q (q (w 0x1b2e46682de8cc3 0x22e2466c5670c75 0x24ce24f88b98966 0x128239bc91f0e6d) (w 0x1ccc38f491f827e 0x24de168863a926b 0x24e61078215046d 0xd2249dc1c1046d)) (q (w 0x1d5c38d493d852e 0x8e249fc6ad0e37 0x1d3438e494184d2 0x171429d87398e72) (w 0x25161e581d49287 0x8a24a3c665068d 0x614280485390a6 0x25260c782de8a03))) (q (q (w 0x1b4c374c74f0dd1 0xf041df81d49297 0x1ec41258778929b 0x254610f824d129f) (w 0x18c24a7c769129d 0xc1c3f249538ab2 0x255e21c84a692ab 0x1c224acc5590b41)) (q (w 0x11441d047098e9a 0x25761de847292b7 0x16d42dc81cd0a61 0x114c1e583a092bf) (w 0x258e0be833e92c3 0x180a4b2c44d0741 0x259e30e8623059a 0x25a63ee84cf0fbd))))) (q (q (q (q (w 0x187431081d10a5d 0x25b60e6862292d7 0x8a24b7c9350a7d 0x25ce35e8971914a) (w 0x6c234ec8ad0d39 0xbd4456c2f10386 0x25de11e839292eb 0x18c24bcc2cb0725)) (q (w 0x1b4a333c6670ea6 0x243e1cc8001121e 0x334064802d0056 0xaca015c0ff0202) (w 0x162c26c402d858a 0xa5448840c98b1a 0xb4430240ff8516 0x175a4bdc6370203))) (q (q (w 0xab417a497d899a 0x2606284861e92ff 0xbba4c1c2ad06a9 0x26160bf83170362) (w 0xe4a450c8a102f5 0x114c31d4987842a 0x262e295861c9313 0x131a01dc03b0741)) (q (w 0x11ca262c4c5073e 0xf7c25144c78872 0x20bc430498d896e 0x263e22b85d490c3) (w 0x1872485c90b0711 0x18824c8c52b090a 0x11e24c9c61d03a2 0x1624469495d92ba)))) (q (q (q (w 0x3cc07a800891a7 0x129c1fb84a0932b 0x266615685da932f 0x58a4cdc7570ce5) (w 0x267e1a4899d9132 0x184e31e88390c25 0x235c3af48398bbe 0x268e31e84951343)) (q (w 0xf4e1e983d9121d 0xfa24d2c8990695 0x269e250849f00b6 0xb84455c8ab02c9) (w 0x26ae10d81829353 0x191c1c349ad8596 0x26c6200857e935f 0x26ce2a083430b95))) (q (q (w 0x199e24a86670ddd 0x14ea377c27b0b6d 0x146c2dd49b58ab2 0x1bc64cd86f0936f) (w 0x266e0998499104a 0x1ccc3b1c7630c79 0x1262385c70b1373 0x26c24ddc3d70246)) (q (w 0x26f62dd85b5042e 0x1c7e38f87330de9 0x26fe1eb8541092a 0x1024e0c12102c1) (w 0x270e05480a5002e 0x58a49dc93b0475 0x21c33cc63d0cf2 0x271e2b6854c938b))))))) (q (q (q (q (q (q (w 0x17624e4c2ad0bad 0x216c17049cb8512 0x27364dc86e290b7 0x17744e549cf8822) (w 0x274642c81609397 0x260a4e9c07911f1 0x147c27f49d583fa 0x1d7c31e49d78342)) (q (w 0x1d544edc75713b3 0x11d24efc62d13bb 0xc8c17949e1875e 0x1d543ab875e93c7) (w 0x1d5e4ee862a8eab 0x18c236cc6d90731 0x16bc30e475f9122 0x18f43aa86308b5f))) (q (q (w 0x22460fe88668eab 0x2796159800703fd 0x18f41a686650ecd 0x27a61d7847093cf) (w 0x11ca35ac6d10d69 0x27a4012c471004a 0x27a619286228da3 0x166c398c9b90e61)) (q (w 0x27ae42188329373 0xbc44f6c0230361 0x5fc4f649ef85de 0x18f24f6c2ef05e2) (w 0x18523b2c7650c8a 0x27ce18389f19086 0xe64380874f0da5 0x27d62c186408da7)))) (q (q (q (w 0xbca4fbc50b09c9 0xc7417749f98392 0x27f605f82f093f7 0x148c27f81c30c45) (w 0x17d415385d693ff 0x280e2c486409403 0x141a36ac6d50731 0x1ae2424c4fd1092)) (q (w 0x276e1a586b993b6 0xbca502c51b0c39 0x17c431d4a078642 0x75c1e885509413) (w 0x283630d82f09417 0xbca1a6c1330699 0x71c2974a0f864e 0x1262509c6231423))) (q (q (w 0x1b5c1cc4a158266 0x285e1ef849e8daf 0x181250cc4cd0ba9 0x286e2ea85db0592) (w 0x58a50ec2c50bb1 0x1b8e37187330cee 0x190250fc079081e 0x252c1cc4a218996)) (q (w 0x1bde37f86f68733 0x257a37fc141094d 0x34c22e494b8b06 0x153402e83e69447) (w 0x1ae41a44a258a9e 0xe8c06d84748d73 0x18f44d08496944f 0x83c0ff49a18252))))) (q (q (q (q (w 0x16d2515c34f1453 0x1e40b14a2d8a36 0xbc401182ee945f 0x28ce19086209463) (w 0x255a163c0b9058d 0xe0c4a749578996 0x25ee22b897a929f 0x20ca51ac64d0ff1)) (q (w 0x161c43a48338c92 0x28de323869890eb 0x232cc6590001 0x194c000465b8cb6) (w 0x195632a80008ca7 0x5ea000c6570001 0x19fc0bd46578cfa 0x19fe340817a8cfb))) (q (q (w 0x5ea340c68302f5 0x1b6c1dc417b8d0a 0x18f63b3863c8773 0x19a2336c74d0cd9) (w 0x1d3c38046698e66 0x1a163a786888d07 0x194a344c74f0d19 0x1d4433e46538ea2)) (q (w 0x19563a386548cfb 0x1b5233fc7470cfd 0x1cac000468d8e8e 0x1a0639586808003) (w 0x1baa36ac6fd0db9 0x1bf432c46db8dfa 0x1b5e37e86d68cb3 0x196a354c6c30d51)))) (q (q (q (w 0x191c1c2465b8d86 0x1b76174887c8d87 0x216a375c021075d 0x126a37ec30701c2) (w 0x268a380c13307ae 0x10042dc472b87ae 0x1d1e4ee862e8e67 0x1d361aa820f0401)) (q (w 0x1b123a7c0070186 0x1b3c1c44751906e 0x268e39885a08ecf 0x1a9a51cc6f102c5) (w 0x1e40b24a3b8cb2 0x257e2b9895e947b 0x176a4c7c44d131d 0x104251fc5d7089e))) (q (q (w 0x1bdc4dd4a418dc6 0x16143204a4390ae 0x16ec10b857e948b 0x24d43b14a478b6a) (w 0x292e378849a9493 0x12622bec21b0af9 0x12b40948631113e 0x293e2f98a04949b)) (q (w 0x2862528c4ad1375 0x4cc1a44a19884e 0x1d7e3af838894a7 0x176a52ac6050bb1) (w 0x27342064a57899a 0x296602a8200939b 0xd2a52dc7510715 0x109c2ec499d933a)))))) (q (q (q (q (q (w 0x59252fc28914bb 0x1b8c2064a618cf6 0x1b8a531c0790dc7 0x295a532c0790832) (w 0x25f252bc289084e 0x15643aa497d8512 0x26f628d89bc94cf 0x211a526c3d71499)) (q (w 0x15644d148478512 0x29a621c849e9347 0x2742535c1c105dd 0xf5c3334a6d81c2) (w 0x1d444d746678ab2 0xcac198818294df 0x1d463a8838694e3 0x11da539c5df0e8d))) (q (q (w 0x7c0044a7581b6 0x217e144885e94ef 0x1c5253cc5dd0b89 0x24542e24a7b8dae) (w 0x29fe091867894fb 0x28ba540c859145d 0x15744504a838242 0x15f431d4a858abe)) (q (w 0x2a1e2fd863a8afb 0x168a544c42708e5 0x125a330c38b0cc2 0x26ea545c123095a) (w 0xb443004a8d91ae 0x1bce48186f28c03 0x11e2547c3a308f1 0x15643164a918042)))) (q (q (q (w 0x1806300863a9527 0x10c254ac3f70a99 0x12fc1d043998732 0x10d45114a97897a) (w 0x19743944a238bee 0x278e0d089e28e53 0x1d5a4c4c4511311 0x15643154a998bbe)) (q (w 0x11c405f84409537 0x1c9c2b04a9d88ee 0x161428e84fc8ac3 0xea427e4a9f8752) (w 0x16e41e285b69543 0x20b62c4882c9547 0x1624552c4d70a99 0x185416085ec954f))) (q (q (w 0x185621a85d48bdb 0x17dc30a4aa988a6 0x17b62f6860e8c2b 0xa72555c5f90bad) (w 0xf7c2a64aad85ae 0xda40c14aaf8ad2 0x2ace13f83929563 0x1241ee4ab582da)) (q (w 0x220a1eec40f0816 0xe8c23b440b8b06 0xfcc1f7853a9107 0x2ade32e871687df) (w 0x2a6a55cc3a908e1 0x4ec4ab4a9b8bbe 0x2aee16381148277 0x13fa55ec5dd0bad))))) (q (q (q (q (w 0x27b255fc507077e 0x28924f6c60510da 0x2a9626b8aa507ee 0x2b061aa82c5056d) (w 0x2b0e1e183c90815 0x2b1612c83110d85 0xe123a7c0c50e9d 0x179c542831104b2)) (q (w 0xe16318862f0bd2 0x157620a855d0b35 0x17222f3c0db1511 0x235c5454a89884e) (w 0x15cc3004a8b8ce6 0x2b2615682ee958f 0x35a55ec4cd1579 0x2de08b8119016e))) (q (q (w 0x12e625c84b50741 0x2b2e33f868f03d1 0x18ea566c0270359 0x2b3427e4acf8ae6) (w 0xb0c15c4acd89fe 0x26f2568c2f505e6 0xbdc1c549bd8b0a 0x2b5629283a095a7)) (q (w 0x2b5e24284810741 0x2a8256cc05903fd 0x1b3c5694aa18a42 0x123424583a095a7) (w 0x2b6e1998392891b 0x1ea622883fb0f51 0x259e1ce852512cd 0x60a56ec1210695)))) (q (q (q (w 0x15b41d04adf8596 0x2b8e199862295c3 0x188c23b84f505e5 0xc6c30f4ae581e2) (w 0xf7c4e34ae78bfa 0x15b41a98552938f 0x271c31f83df131a 0x2ba62c484da938f)) (q (w 0x2bae3b089030b89 0xbcc22784f508e9 0xc9c07886230c42 0x2bbe18d862095db) (w 0x180a578c42708e9 0x148c4f44af385a2 0x16dc0e4862295eb 0x2bde2b385830a4e))) (q (q (w 0x13f257cc037022d 0x240c3b04afb88c6 0x283650685d695fb 0x2b32577c5f515dd) (w 0x10fc2ed4aff93fe 0x2c0645c8a08887f 0x2c0e2bb82770b79 0x582582c58f0c81)) (q (w 0xfe424f4b0781c2 0x12dc5044b098802 0x134e36984d29617 0x10e42658b0915ad) (w 0x2c361fd83a08da7 0x1762587c45f13e9 0x2c2a588c5f50552 0x2822369cad70da6)))))))) (q (q (q (q (q (q (q (w 0x22e4585c3a10ae6 0x13342a94b13886e 0x2c5e15689ee962b 0x2c6626b85891541) (w 0x14ba58dc00301ed 0x15a41d04b1d839a 0x17fe2ff8620963f 0x2c861ce85fb12d5)) (q (w 0x2c8e293851b0361 0x2bfa592c2770b71 0xe8257fc623064e 0x1892543c8b9150e) (w 0x5c41c94b278bba 0x2cae1ce84c29653 0x2cb612982590cb9 0x2cbe289818b09cd))) (q (q (w 0x21a2598c11b02c5 0xfdc4ad4b33857a 0x10f40798472966b 0x2ce62f985d4966f) (w 0x26241d04b3b886a 0x1bba59ec5671586 0xac41aa4b3f8a3e 0x25961fb89649683)) (q (w 0x2bfe31f851b15fd 0x175a3a1c6d70e85 0xf244244b438512 0xe7c5634b4589fa) (w 0x148c19a8622958f 0x2d2644a834a968f 0x18825a5c28905dd 0x3844cd4b4d8bfa)))) (q (q (q (w 0x18ec3d4861c9337 0x2d460918a64969f 0x1c825a9c0e11351 0x28e452847218dca) (w 0x28e44dd4b558246 0x18dc30e4a398246 0x2d66198862296af 0x187c5adc4530c05)) (q (w 0x2d7e168861e96bb 0x18425b0c129092d 0x2fc0044b639182 0xc4c3e24b658046) (w 0x2da636f840e96cf 0x12625b5c26d0471 0x4bc32d4b6d87ae 0xc2c1c34b6f8256))) (q (q (w 0xe1c160862e96e3 0x8fc122865696e7 0x21fe43f838896eb 0x2dde09681310cb1) (w 0x23925bcc309070d 0x9140bd48e58836 0xb141aa4b7b847e 0x2dfe045823896fb)) (q (w 0x43a5c0c4d71551 0x99411b4b8382ea 0x2d605a8868970b 0x247611c891d0475) (w 0x15025c3c19d09fd 0xfe41f34b8987ae 0x17b25c5c5550a9e 0xcbc1c945ed8e86))))) (q (q (q (q (w 0x2ac25c6c2790e87 0xf344e14b8f86da 0x6ca4e1c0a903a6 0x17d42eb4b91838e) (w 0x28644da4b938552 0x2e560ce82349433 0x1ba5cbc2150b71 0x58a037c15d0432)) (q (w 0x12243c34b998246 0x2e7618088c11737 0x8aa5cfc8b90941 0x1c242734ba1830a) (w 0x246648c85c49747 0x23d25d0c8b31741 0x8aa5d2c17d04ca 0x784429469d8d3a))) (q (q (w 0x26d43ff485392b2 0x2ea61fa8420974f 0x2eae1d084510941 0x2eb610a82c50701) (w 0x225d7c2ed06a9 0x11345864bb1817a 0xaca586c4a70946 0x2ece2ed85d50592)) (q (w 0xeba5dac55b0c59 0x2ede23c8473077a 0x10e42ed443b8876 0x175416485da9773) (w 0xacc2ed4bbb8872 0x2b025dec4391776 0x265c5d54bbf83ee 0x2f062c382369757)))) (q (q (q (w 0x1fda5e1c1a705e5 0x2e743de4bc583c2 0x2f1e5e287cc973b 0xada365c6cb0691) (w 0x16025e4c35506ae 0x24841a34bcb8802 0x2f361d483a09243 0x5fc0e182b905e1)) (q (w 0x1ff25e7cad10362 0x62448848339066 0x133c2e24bd18322 0x2f56459822697a7) (w 0x11da5ebc29705bd 0xd1a5ecc3c9077e 0x1ec1154bdb8442 0x2f7e31b8af297bb))) (q (q (w 0x128c5f0c4010aa5 0x86c2c04be387be 0x2486490822c97cb 0x2eaa441c47b1105) (w 0x2eae23c84730752 0xe225f3c6170c75 0x6145a54be98496 0x199411383471697)) (q (w 0x63c3fa4beb9166 0x2fbe28d84fe97db 0x1fb258fc8fb163d 0x133c2e34bf1899e) (w 0x2fd62f889c897e7 0xaca5fbc5250b69 0xb142a98bf9869e 0x2b5c2b6863b07ee)))))) (q (q (q (q (q (w 0x17c42eb85d5018a 0x2ff61b2818297f7 0x18844c9887d0586 0x175c2ea80c517f6) (w 0xfe42aa4bfb8be2 0xb3c11643f98a9e 0x2ffe20c85a2859f 0x2fe2457c8af0459)) (q (w 0x3141e4852f02fe 0x23e25fcc5d70baa 0x300e0708c01810e 0x1ef43ff87870c8a) (w 0x63c4584c058ff2 0x301660287ac9163 0x1dca603cbed0f79 0x12246024c098832))) (q (q (w 0xe841fc858b17f6 0x2fe65fc8aa90792 0x1752602c9490f59 0x19143b04c0b8872) (w 0x301432f87f90ffe 0x19042c587bd0fea 0x2fe430f82f708be 0x175c2ea828917f6)) (q (w 0x3036090879c97f3 0x2fe42ea845f1405 0x303e070881c97f3 0x2fe2608c1c90c3d) (w 0x153a587c5d5161e 0x204a5fcc5830ad6 0x20743238c138c9a 0x207604387db129e)))) (q (q (q (w 0x7cc4a7c21b0a9d 0x1884161818310fa 0x17540628b0f1326 0x20743d64c158bae) (w 0xf9c1ac80570146 0xbdc5fd821b0aa6 0xf141e6839b0b16 0x25ac5ec80db0872)) (q (w 0x21f40f98bf90b12 0x264c31082c30306 0x18742eb85d5018a 0x207660a863f161e) (w 0x8742a9805107cd 0xe6c21c8215103a 0x2fe460a858912d6 0xb0c0c1887d03e6))) (q (q (w 0x175406289930c42 0x58a10ecb0f0bae 0x2f942a7481d8cf6 0x251c31e4b0f87f2) (w 0x79c32c8690928f 0x3056107820283cf 0x8dc11a805314ed 0x305e0f6818294ef)) (q (w 0x21b25d2c5871749 0x8d260cc5d7147e 0xff42bf4c1b8b0e 0xd5260ec5b70b76) (w 0xb9c19c4c1f841e 0x141a610c1c30586 0x135c27f4c2389ae 0x7240e18234984b))))) (q (q (q (q (w 0x30a61d18506984f 0xfa6253899707d1 0x2e92615c21b0c75 0x15bc2a74c2d8aea) (w 0x1902617c58b03e2 0x70c1194c318b16 0x3242eb4c338392 0x30de1cf8420986b)) (q (w 0x103261cc5670b6d 0x10f45db4c3b87ae 0x30fe1d18410987b 0x2e2a620c1a505e9) (w 0x16242824c438b16 0x160c2c284d8988b 0x312626787be988f 0x28405383ff00e1))) (q (q (w 0xffe02b895680e3 0x213a621c1f91885 0x177452e484f8b16 0x25161e4894494bb) (w 0x3da625c3310725 0x2dfa626c473004a 0x22c1194c4f8336 0x74011823898a3)) (q (w 0xbbc5d8863f18a7 0x7c45fc4c5585e6 0x28461e48a1098af 0x284a62cc61f0c42) (w 0x31643018453073a 0x316e322862c9427 0x109261bc39d186d 0x8d2211c4230736)))) (q (q (q (w 0x109631f8213042e 0x317611c80550405 0x7240e1817d184e 0x3186285859c98bf) (w 0x2ab2631c5cf09b5 0x2332556c2bd015a 0x16142db4c6585a2 0x160c4804c678a36)) (q (w 0x50e02d814298d3 0xbca635c1c90b79 0xb2c30f4c6d88ca 0x31c6198861e98df) (w 0x2db2637c5fd18dd 0xe82639c9d911ae 0x24642724c75883a 0x2a7400283ae9233))) (q (q (w 0x15644dc4c778882 0x78429e49b98c8a 0xf241de882c98f3 0x31f629184fe98f7) (w 0xbca5d5c4cb1755 0x6041be4c7f83a2 0x23843ff437b86f6 0x227644e87da86fb)) (q (w 0x1d8a640c32105dd 0x14ca41ec4cf107a 0xc843114c83878a 0x321e18e8392990b) (w 0x1744644c0c50571 0x16cc5e04c8b8592 0x20325e0c3c50a5e 0xb241774c8d87ae))))))) (q (q (q (q (q (q (w 0x324664582f0991f 0x324e23883bf0da1 0x8d264ac70709cd 0x2f415c405580aa) (w 0x2d8264bc2f305de 0x11da64cc4270dee 0x3bc08b4c9b875e 0x7ec4394c9d8062)) (q (w 0x15602a823890e7 0x307430f8453163d 0x71c11c4b1f8c46 0x149c60e4c9f839a) (w 0x328e19581829943 0x329626c819d0305 0x592653c58d0c81 0x21c0b14ca9810e))) (q (q (w 0x115c5ef4cab8cf6 0x205e265881697bf 0x232a557c583155d 0x161451648cb8b16) (w 0x32b60b78b8c945b 0xe2259fc585167d 0x106c5814caf8c8e 0x23a62c288e89607)) (q (w 0x254a4acc64512b1 0x16345ca49538c8a 0x30e62c18c38972b 0x288a620c0f51881) (w 0x190c5b844838906 0x2dc61c18b9c9447 0x31fa439c58b10e5 0x5f46504b9d838e)))) (q (q (q (w 0x27ae32489ea98ff 0x2bb241cc6431071 0x191c5b94aed8902 0x23c001809096e7) (w 0x24625e8482811f 0x2a6a241c6450ab9 0x191c43f44bd8c92 0x21fe0038bbe8abb)) (q (w 0x251a54dc5891549 0x190c4f94aa58c8e 0x214e322885293e7 0x2efe51f86050bad) (w 0x2b42548c01d1521 0x30541194ca1834a 0x32c626784e6982b 0x8d402a82130405))) (q (q (w 0x15fe1cd857e9967 0x32d603981850471 0x16da65bc3f507cd 0x109c5db4cb99966) (w 0xae400281b09977 0x69c0cc88f4997b 0x741794cbf8b0e 0x14c62bf85309983)) (q (w 0x176a2bfc1a718b1 0x7bc00440c38186 0x13fc55f85329987 0x153402e81fe8a67) (w 0x2adc28b4cc58a9e 0x2ade26e84fc8a2f 0x187a663c4f90bad 0xb241784cc98a36))))) (q (q (q (q (w 0xfe42c04ccb8c3e 0x142c4054ccd8a9e 0x99c0c14ccf9002 0x334e05d814499a3) (w 0x60a66ac3cd0081 0x33661ac8cd786ae 0x306266dc0f105e1 0x1c7c2a04cdd855a)) (q (w 0x2efc0d084d88e3f 0x33861568ac919bf 0x338e58b81c11591 0x180a672c2a30305) (w 0x177c4074ce7889e 0x177c3e24ce99026 0x33b665384d899d7 0x92677c50b0c21))) (q (q (w 0x47432d4cf18872 0x68426d411d823e 0x33d61f286fe99e7 0x19464a9865112b1) (w 0x25661aa836319c9 0x2ba62a88ae90aa5 0xab4564802305e1 0x67c67282f099ef)) (q (w 0xef44ad4cf98046 0x18824adc47308f2 0x330267dc5fb08a2 0xf0c3114cc1803e) (w 0xa8c3014cfd878a 0x14c49c4603855a 0x85402a4cff86aa 0xd5405d82f09a03)))) (q (q (q (w 0x213c2c5892e9a07 0x333410b854e9a0b 0x14c62988c1c9a0f 0xbba684c0f305e1) (w 0x6846724d0b834e 0x29ca686c2f105e6 0x29743174a738c86 0x1bdc3a98a5d892e)) (q (w 0x3212687c857106e 0x344e2938d1196ba 0x188a68ac5e902f5 0x148c68bc61f16b6) (w 0xa5c1704d198662 0xb2c61381829a37 0x187c6388ca29a3b 0xc6c19281829947))) (q (q (w 0x16402e89569a3f 0x348619b862080b3 0xbca691cafd0b91 0x218a692c3230332) (w 0x34a603c8d2790b2 0x34ae16581c30305 0x60a696c2f505e2 0x66c11a4d2f863a)) (q (w 0xbba698c27b0b0e 0x4843cd4d33854a 0x34de0b188631a6b 0x133c63c87390b8d) (w 0x89a69cc2970e73 0x23aa39bc5c70e6e 0x4843d04d3b86d6 0x225c1a3834903c2)))))) (q (q (q (q (q (w 0x5c269ecd370ce6 0x33f41d0841b0912 0x188c31a85fb0b7a 0x149c62583710c3e) (w 0x187a67ecd3b04f6 0x133c3f54d3f8be2 0x350e1eb87e89a83 0xb7a69ac1331a69)) (q (w 0x24fe0c78c79127e 0x24fa6a2c5750305 0x2b3249fc297099e 0x111c53d4acd8b0a) (w 0xecc0de851907e2 0x13ac2a085cb0b8e 0x78449f822709ce 0x24d441d88a5099e))) (q (q (w 0xb7c35689150d62 0x24c2356c18f052e 0x29c467e46b18b06 0x24fe28d8acc9263) (w 0x29ee00481b300a9 0x1f02566c5870f59 0x24c267ec7b703c2 0x48c3cb493186de)) (q (w 0x63c07087889a8f 0x8a442e88629a93 0x1dc0c788ee9a97 0x1e043b687cf01c2) (w 0x25ce4b9834a9a9b 0x18f26a7c0771a95 0x63c4024bd597aa 0x161427f4d518f8a)))) (q (q (q (w 0x265c4ad84a09aa7 0x205a4adc4cb0872 0x205a6aac3bf0792 0x324a6abc3bb0786) (w 0x2cd44c7881709de 0x265c4ab8d550742 0x355621c84cb0942 0x1dca6acc6450ec5)) (q (w 0x21c2084be997d2 0x35760908b069ab7 0x25f26afc1c10475 0x184443584e70bba) (w 0x25f63a5865f0e12 0xe1a6b0c24d0711 0x12c0f44d638602 0x226b2c3470692))) (q (q (w 0x2d626b3c0eb01de 0x17f44734d698a46 0x21c4774d6b913a 0x32a26b7c23d1adb) (w 0x1e1a6b8c2f101b6 0x1f432c4d7381c2 0x17ac35487449aeb 0x1f8215fc2bf053e)) (q (w 0xa0a354c9510ed2 0x192c40842838392 0x156463c47698c9a 0x35de00382b292a3) (w 0x2b626bcc30314b5 0x15342a989c70b16 0x2b6615685d8938f 0x80606485490401))))) (q (q (q (q (w 0x268a4b1c18112c5 0x12624d1c6450832 0x1dc0b14b499692 0x18426bec1331af7) (w 0x2cb43a248439086 0x2d0a2f5c2c10bd6 0xf942aa4b438bba 0x36062df8c969aff)) (q (w 0x360e27f8c9f0a65 0x139a67fc1f719fd 0x7ec11b470b8e16 0xabc4fe85da9b0b) (w 0x362649a853c9b0f 0x31f26c5c12f0c9d 0x19fc2b04c7d833a 0x363606d88f88ac3))) (q (q (w 0x363e63382131839 0x36462ac8d891ab1 0x12626c9c1330d71 0x29726cac6310a6e) (w 0x190252ec8bb11ae 0x31745ca4d978b0e 0x366e322863c9b33 0xd2c6cec89902cd)) (q (w 0x17d419586209b3f 0x368e072864e9b43 0x35e26d2c2f70ea1 0x19c45174da78c96) (w 0x36a612e83890d8a 0x2e426d5caa31171 0x19c40b14dad803e 0x1b143388b069b5f)))) (q (q (q (w 0x75c0c28c1a9b63 0x36d622385ee9b67 0x15cc293848d0c45 0x17745444db7866a) (w 0x36e614b86b89513 0x317a6ddc23d14b5 0x36f60e885871872 0x17746dfc64919dd)) (q (w 0x370e0908a809b83 0x371635f86631ab9 0x5926e3c8971279 0x93451b4dc981ca) (w 0x13ac1d985189b97 0x10041d04dcd89ce 0x59247dc5b911f6 0x57c1724dcf85b2))) (q (q (w 0x2af43164dd1845a 0x4ac6c54abd98f2 0x368e0718da29b17 0x3fa6e9c4d509cd) (w 0x7640ef818d030e 0x375e0f089469bab 0x36d62e38db50b95 0x328a6ecc4d717f5)) (q (w 0x2046ba4ca38a46 0x376e06282b29aeb 0x159c6eec5830b71 0x2bf657e85c69bbf) (w 0x8b26f0c6350bad 0x114447d4de3810e 0x379642c816691f7 0x379e10682170aa1))))))))) (q (q (q (q (q (q (q (q (w 0x16e42dd857715a9 0x31d620d8c7495ab 0x7841a34de995aa 0xd1c0588b329bd7) (w 0x314c5d84ded8696 0x69c5e182ef00aa 0x37be2678d9098a7 0x37c662c82c91425)) (q (w 0x209442fc85f0691 0xe2436286710d6e 0x9ac6de4df38266 0x315602a8c549b7b) (w 0x2c726facaaf150d 0x2c763438d3f0792 0x8546fbc20f0469 0x153402e8a289bf3))) (q (q (w 0x28a61538aaa80bb 0x282e1a58a0b0931 0x20dc555c6c51ac1 0x1ca639485649bf7) (w 0x37f628e841d0b75 0x37fe4ec871b0a81 0x1974700c7171b99 0xb1416582ee9c07)) (q (w 0x381e1d284e49c0b 0x2712704c1d10b6d 0x21c4314e0b8266 0x2d615e80b49c1b) (w 0x352a707c6711c19 0x198c7064e11810e 0x4cc1a58e138d7e 0x66464b4e1583c2)))) (q (q (q (w 0x61406d82f29c2f 0x7844b94e1982ca 0x386e2ab875492e7 0x16da70ec0571bcd) (w 0x9bc4f74b1f963e 0xe1a70fc3210a36 0xc0c3ca4e218606 0xa8651d82a09c47)) (q (w 0x1a6251dc0190229 0x2ddc0bd4e2584ba 0x38a612586989c4f 0x38ae1aa820f0701) (w 0xb3a716c07311f1 0x19645bd4e2f83ae 0x38ce40d81629c63 0xa82537c2f714dd))) (q (q (w 0x38d604182a18162 0x222a71bcc010f59 0x135c1fc4e3980ee 0x15c62b885509c77) (w 0x195a71ec527163d 0x174c10e4e3f85f2 0x14ac3114e418ba2 0x8546334e438742)) (q (w 0x7cc2b84e458436 0x38e61258e388ae3 0x141271ec27b1c79 0x21c3d64e478a46) (w 0x392e32287f89c93 0x39360f68263046d 0x8da727c0870451 0x2d9c3bf4e518112))))) (q (q (q (q (w 0x25543c1477f9246 0x7cc5fc49239246 0x9a40cc823892ab 0x6644fc823896cf) (w 0x17f419686209ca7 0xd941b081829cab 0x39c329866a9caf 0x9dc13e818281cf)) (q (w 0x396671487728cd7 0x16da72dc36702e9 0x397631f852704fa 0x397e125807b0d25) (w 0x395c730cdb71cb9 0x399632687f91cc7 0x1542733c3030ea1 0x36c6004e6987ca))) (q (q (w 0xb1a736c2f11cd7 0x36bc43c4e6f88b6 0x48c3f74e718236 0x193c3924e738f46) (w 0xcf46e7822a9ceb 0x92c36788b30cf6 0x1f6c3de87730c7a 0xcf644e87ad010e)) (q (w 0x373e26588271389 0x22743d6833d02d2 0x8a273bce5b067b 0x36dc6a2487790ee) (w 0x132c41386789a8b 0x1f6c0438e651b6f 0x30fc23a4e6582d2 0x39944738dce9cf3)))) (q (q (q (w 0x1eb419e8e7702d2 0x34c51d81b0867b 0xbcc0e3848915da 0x34e193888701e2) (w 0x12240ba86210c06 0x396c19e832719b6 0x13d422084749477 0x45401781b115da)) (q (w 0x188417981c71cde 0x12240788887055a 0x28ec0b484cb19b6 0xbe19e832701d2) (w 0xbca074cba105e5 0x39643d6433d9cd6 0x28ee3ed802f11ce 0x2bb6362811b1b5d))) (q (q (w 0xbca5d0cdcf0f59 0x18fc191827d11e6 0xbc4738ba091e7 0x2742017ca3b02d2) (w 0x36c0744a3b8266 0x60a074c8f90c7a 0xa2435c4ba186ea 0x373e04380e89b5f)) (q (w 0x1e7472cc1210cf1 0xa060e682809cb7 0x276a732c1a1192d 0x88c4314e7783c2) (w 0x215c51b89db0cc6 0x2c940c14e7b8266 0x16da592c63f1a8a 0x2c8c3114e7d8382)))))) (q (q (q (q (q (w 0xbc41778a31020e 0x4844cf4e7f864e 0x33ce6798c96933f 0x2ea25f3c57317cd) (w 0x159c2a88ddf1546 0xbdc1794e818c7e 0x3a0e115838b030a 0x3a163de8dd50691)) (q (w 0x61474280f1141d 0x1ef40788e82941f 0x283c47387fd1af2 0x225c45286c50456) (w 0x19cc33b86711a96 0x1dcc0998e0d0496 0x1eb404387cd0fd2 0x336a507c4cb005e))) (q (q (w 0x104c2064e858512 0x2bdc2a88b2507a2 0x18fc2448e551a8a 0x19343fc88e71a8b) (w 0x7843fb8857113a 0x225c446834b03ae 0x383433986770cc6 0x1f343f48827010e)) (q (w 0xbc3d68a0f02d2 0x188a017c7db0996 0x75c1164a0f8a36 0x3a2667289ee9d0f) (w 0x3a2e00180050289 0x45c0878455058d 0x3b451882f30032 0x2a8c5d485b881db)))) (q (q (q (w 0xc002814a88ab 0x3a3e09987b69d1b 0x18fc2dc82810b69 0x1a1c0e38c968503) (w 0x249c4054e918c46 0x3a4e2938886924f 0xc1d74e95866a 0x2be274bc3e708ea)) (q (w 0xa9c66d4e998646 0x34408943198632 0x399e73387ba81a3 0x21c31e8ad301d1) (w 0x239631f88e495a7 0x35e6325824d1af1 0x39ea357c6af05c9 0x19346fd4e7b8c8e))) (q (q (w 0xd1c5a5822c9bf7 0x3a6e44e86989697 0x2ddc0bd82f9070d 0x198c36780e502c6) (w 0x21c42b863d1802 0x3a7e20d882e9d3b 0x150420884cd1851 0x3a72614c63f1a86)) (q (w 0x227474d823f048a 0x1ef43d684cb0fd2 0x2e6444d879c9d3b 0x395a751c6271d43) (w 0x8ac0c787f5168e 0x12247518677114a 0x132c3f4869911ce 0x2d1e3de87cd010e))))) (q (q (q (q (w 0x1fa442b86631d41 0x398c4738627010e 0x93412587f90ee6 0x1eb42658e9d168e) (w 0x180c3104b478f9a 0x3a7656987ac9cc7 0x34c310860319b5 0x2c8a069c489064e)) (q (w 0x1fe408b82f30032 0x19342448327110e 0x3a7400cc0f111ce 0x2c8a301c02f168e) (w 0x221c06982f301da 0x7aa069c0f1064e 0x44208822d1a86 0x2dd45bb86890026))) (q (q (w 0x58c511813116f6 0x198c37286cf1166 0x1fa442b863d1802 0x1ffc265823f010e) (w 0x3a7c47940ed8ffa 0x3b2479c0f11d32 0x9343fc801901a6 0x2d1c01787ad0c06)) (q (w 0x1dcc4798e570f9a 0x180c126824b0ff2 0x1f343d6802f168e 0x7440e184fe81a7) (w 0x39ec3ff40ed8c7e 0x1eb426587e901a6 0x23ce4608a5a8c07 0x36e43fa8dd90ff5)))) (q (q (q (w 0x1fdc3de88b111e6 0x237c6a248f392e6 0x83c3ce8e811732 0x2bdc0c18375042a) (w 0x19342448e550ff2 0x25cc3fb88f311ce 0x132c3f48133010e 0x23cc00c8ad291e7)) (q (w 0x180c06987ad005e 0x132c70587e88033 0x1fda479c7ad005f 0x22346a2840d1a86) (w 0x2c9433b820f0826 0x395473088630306 0x239441788f311ce 0x93412587f90ee6))) (q (q (w 0x34c3018019047a 0x1eb426587e9010e 0x34e31f8b8a8033 0x1e92301c5f50c41) (w 0x318c62c48e59c46 0x16dc10d8c1c91e7 0xde410c815c95a7 0x18fc02e854e964b)) (q (w 0xa5c5ed8bd680bb 0x175c062887c968f 0x376c2eb4b8b8baa 0x17d46644bdb8baa) (w 0x376e29583a09a8b 0x1f22711cb211c85 0x17d430f4e4386ca 0x39ee21384a49cc3))))))) (q (q (q (q (q (q (w 0x1f6a57fc48915fd 0x7841a640198032 0x3a6606d8e36869b 0x1c7e0f0871f1429) (w 0x17274ec2af0011 0x227c3154e9f8ade 0x83610681829d43 0xd743e64ea3839a)) (q (w 0x3a9e0c78cb09d4b 0xd32754c4cb0fd1 0xf5c2a087230cca 0x3aae14b81e1099e) (w 0x1ef2756c82702c5 0x1fd47528ea91d56 0x1eb400c87f70ff6 0xcbc19488ea9d4b))) (q (q (w 0x3ac614b8dd69d5f 0x279c2a084930b95 0x1d8448181e1052e 0x2bca759c9d90e36) (w 0x122e571861f0916 0x29443e6835b0f39 0x132c46b87e91d66 0x1fd43ff84cf13b2)) (q (w 0x643fb87bd0ff6 0x3aa2759cea50f5a 0x24ac2e34eab9d56 0x2db40eb86290236) (w 0xf5c25685410a76 0x1bdc38d89151d52 0x1424273870d0e0e 0x1f341ad848b0f3a)))) (q (q (q (w 0x1ffc0c784cf1d56 0x1fdc3de87fb0fea 0x3a94759837d0666 0x58a245c7ad0032) (w 0xdc43ca86298242 0x3ac43e64707810e 0x1fec3de87ad0fee 0x1e740438b988f2b)) (q (w 0x19ec3ca835b1d52 0x1e563d680190c7a 0x60a495c333110d 0x6146144ea5865e) (w 0x22944468935045a 0x1244043834d0d7a 0x1fec14b8ea903c2 0x191457f87f89853))) (q (q (w 0x1f3257fc7ff06fa 0x1eb43fb87bd1852 0xf5c5a84c298916 0x30a41ae8afe96a3) (w 0x6426e848b0f2a 0x1e5613a81828917 0x34ea57fc36b0305 0x30a6757839304f6)) (q (w 0xe4c0e681c109fd 0x2672755c63f065e 0xb442eb499d8242 0x117c0894eaf858a) (w 0xdb47524eb188d6 0x2022759c3690726 0x200275ac7d303c2 0x14dc28484e10a0a))))) (q (q (q (q (w 0xe8c75a85a10b46 0x8a40c2840d081e 0x1cb4459888d0456 0x18fc41b863d0ec6) (w 0x14de752839289c3 0x14de29b827b0305 0xe4c4bc836f1d49 0x1e7409089da9d4b)) (q (w 0x1f3456d8eb306fa 0x1e7409089729d67 0x60c3b9836900f6 0x8f413d827504fe) (w 0x1f340f08c291d66 0x1e74043899c9d6f 0x13824cec1e102d6 0x302469f807b11c6))) (q (q (w 0xcbc13c81cd0ee6 0x2674752823d0ff2 0xdac47587f70f9a 0x3abc2668d9089c3) (w 0x302403d88529d4b 0x9cc0c14eb98ee6 0x3a9475c8b8d1d77 0x13843ff8eb3047a)) (q (w 0x7844ce8eb70ff2 0x122c3d680190f9a 0xd6429b448b8fee 0x20644d144e186ae) (w 0xd743ff8b8d0ee6 0xd640c145378032 0x13843fc8537133b 0x122c3fb801906ae)))) (q (q (q (w 0x641ae848a89c3 0x132c5aa87e88917 0x1e74043848b0ffe 0x643fb84e102d6) (w 0x2aec66d448b8f5a 0x3a43d644e181e2 0x268e0b78ab28a6f 0x14de3d680870a6d)) (q (w 0x19cc44b81e11695 0x2482559c677114a 0x3c4179492183c2 0x2a0c3ce4abb838e) (w 0xda46064a8382d6 0x8f413d89730306 0x2acc5418393042a 0xc7c4d1877300f6))) (q (q (w 0xd5c55d818292e7 0xc7c31f8359183a 0x9d413d8cd69577 0x25cc3e6835d1576) (w 0x25ce3fb80190f5a 0x1dcc0438ab31505 0x2aee18f839302de 0x34ec3ff8beb1b35)) (q (w 0x78418f816f171a 0x1fdc3e68abb047a 0x1e7444b8adc9697 0x1ffc43283710d2a) (w 0x2d2c3b98eb900f6 0x1f340f08abb047a 0x25cc3fc87f70032 0x23fa55dc7ad0916)))))) (q (q (q (q (q (w 0x302440c86510996 0xd741c987ff02de 0x335a328c01906b6 0x9ce0b78b8d04e6) (w 0x9cc3b98b511d51 0x2aec1ad879d0ca2 0xc7c3fb89730ff2 0x8aa139c0190916)) (q (w 0x22941a583491baa 0x28bc3398677112e 0x1dcc1b4879d0242 0x21c3de87cd0306) (w 0x8543d689a304f6 0x122e00c8393047a 0x8aa328cdc70ce5 0xe8c4528c4517da))) (q (q (w 0x4840b18a1f0cee 0x704604877300f6 0x1fe43ce8b8d039a 0xdac3de87cd0306) (w 0x8f410a827306e2 0x643d6848b0726 0x3abc755818292e7 0x4cc6dc87fb09ae)) (q (w 0x22c43fa84cb0fd2 0x1ffc3fc8645010e 0x122c4b987bd0f9a 0x9cc1c98215047a) (w 0x2402245c0190f5a 0x115631f856b08aa 0xd2a4b9c2d11179 0x1f341c78e8103ae)))) (q (q (q (w 0x1fd41d384ea9577 0x1c1475784d509ae 0x115407f865d06fe 0x1fec115823d048e) (w 0x77c0ec828b1baa 0x2aec1a58349127a 0x1dcc3e687bd0a6a 0x3114284859e83bf)) (q (w 0xe8c2a887f50aae 0xf440eb8185031e 0x2994114822b143e 0x77c3fc88191812) (w 0x225c38488fd114a 0x48433986750cee 0x1f343ce87731506 0x5ac0b780870f7a))) (q (q (w 0x1eb4139863f0916 0x83c74041df8032 0x30a40b783910306 0x1fea123c329065e) (w 0x18441e885df154e 0x1d242098509081a 0x16e42db88f5111a 0x9d42b58763106e)) (q (w 0x1ffc3fe8183010e 0x9cc31f824706fa 0xcbc19982f70f5a 0x91e00c81df0652) (w 0x2841fa8039083d 0xe7452a4039814a 0xf9c20f84db093a 0x2a464183f5188a))))) (q (q (q (q (w 0x7c00b80210566 0xe402b8093000a 0x86c10c890100ba 0x18fc0b78d3b0306) (w 0x91c194832f04e6 0xe600c81df0666 0x1f343ce8dc30ee5 0xe4471818306da)) (q (w 0xccc1238329065e 0x273201cc01903be 0x21c47187f91812 0x3aec1428de707a2) (w 0x91c3d683330652 0xe400c81df065e 0x36da01cc2730c7e 0xd5c0c18e9506fa))) (q (q (w 0xd741ad808706b2 0x29600c87ad0072 0x77e01c8cd90031 0x2a02123ca810ee5) (w 0x1ffc3b988270c8a 0x32b41ad80a50ff2 0xe400c835d03be 0x11540c140398996)) (q (w 0x77e10a8182814b 0x23e2052c2c5014a 0x21c1c98e7f06fa 0xbc406d8d3b0f5a) (w 0xe418f89a3014a 0x6146b7801904e6 0x29417882ef01b6 0xe43d6831f1346)))) (q (q (q (w 0x1eb2052c01904e6 0xa1606d823d1ada 0xbc20b3c85d02cd 0x38141628185050a) (w 0x6401c831f0306 0x209c5324285842a 0x24041e887f90ee6 0x132c66d82c50306)) (q (w 0xa141c9816b02de 0xe418f863f014a 0x1dca052c01904e6 0x34a43f442859506) (w 0x30e447187cd0ee6 0xe4c443816b06fe 0x3c417981c1038e 0x5f40bf831f04e6))) (q (q (w 0x6401c80a5195a 0xe74270428b8996 0xfe42dd882f1752 0xd741a78ccd0aaa) (w 0x7040e381c509b6 0x336c17989e3055a 0x32b40be863f01e2 0x294145831f06b6)) (q (w 0x6600c82730072 0xe631f8afb13fd 0x6842918d3f192d 0x9ce2b38b3e814b) (w 0xa2e3f881330fa9 0x373a20fce190455 0xc6c5a64455847a 0xa9c26b89ee8917)))))))) (q (q (q (q (q (q (q (w 0x1194519449d9402 0x9e40b68c4a8b3f 0x1f545bb8d1490bb 0x5940b1886301be) (w 0x7345648d10939b 0x278e18e817f0382 0x325a447c31d111d 0x1bc45b64a559c0a)) (q (w 0x331255dc163154f 0x25fa57dc5830ace 0x2ec253401d803a 0x2d360bf8cf29697) (w 0xbcc23c8027176d 0x2e365548a1a96ab 0x21b41cf8457134d 0x187c242852e90db))) (q (q (w 0x303627d847897db 0x1fca614cc470bb5 0x1302622c7d70266 0x337c4fd4c8387f6) (w 0xc5c69749fb82fe 0xbd40628baa99bf 0x2b4417a80c115a2 0x1f5c0f0880c9757)) (q (w 0x34560bf8e6499e7 0x35be19083591d11 0x344a6cdc35b02e1 0x2482689c31d02fe) (w 0x11842ea4db7810e 0x13dc30a848e9b87 0x13de2398479077a 0x370e2f88dc30d0d)))) (q (q (q (w 0x11cc23c83bd091d 0x37562f88c589b8f 0x30724f8c50b13e1 0x5f413d8e198a3e) (w 0x1c6c1448abc9ccb 0x20dc4ec8dd70ea6 0x1e5c09187ca957b 0x3a2628d8c849cff)) (q (w 0x1cc6127873117fd 0x325a752ca13192d 0xb1465ec9ef197a 0x33a45f94ea993de) (w 0x2a4a5f9c80f1012 0x6840c14a938bbe 0x3aae078831905e6 0x1e6e4e088250f35))) (q (q (w 0x3aae18f836f1d55 0x3a23abc5590ead 0x7f400440e980ee 0x3ace4a987ee9d5f) (w 0x302a75bc5df13d5 0x2a42436c43910da 0x74c66a4a918872 0x33c62658cf099ab)) (q (w 0x275a354c21f0d51 0x9e475d49d78b0a 0x22162c688849d77 0x394a6fec5851bf9) (w 0x148c01c4e538c7e 0x332e18d8cca8073 0x215268cc17f1a31 0x32468e48558c9a))))) (q (q (q (q (w 0x314e2c68c529a3b 0x318270fc5271c3d 0x18fc62a4c618c92 0x344e4988d1298ab) (w 0x3a42696c20f1a59 0xc940524e91864a 0x34461908d10814b 0x29ea670c17f19c1)) (q (w 0x24c471e4a7b82fa 0xe1632683849c7b 0x292748c17f1d21 0x9dc6f440a582fe) (w 0x271e2b689c684ef 0x2fce4088bf31005 0x163a6f4c2130305 0x9e46434ebd843e))) (q (q (w 0xbc46448b54990f 0x1fda75fc38d1913 0x3ae43fb4ec18ab2 0x2af62ac8abc9d73) (w 0x58c15681210f99 0x215c06d866305e2 0x280c3fa4ec391f2 0xabc0a14ec58fee)) (q (w 0x3b1e2ed84a1093e 0x1fec3ff88ff14e5 0x1dc5cc4ec98ffa 0x3b361b681829d97) (w 0x8541ab89e30305 0x214e20c885293c7 0x3b3e3cf81290fd5 0x3b46320858d0f59)))) (q (q (q (w 0x3b4e0cc858b1191 0x14ca76ac2ab0011 0x3b660d38ed78b1a 0x1fec3fc8eb70fe9) (w 0x30c43d64eb78ffe 0x14c629888f49db7 0x153a76ecd970f59 0xd5c5df4edf8b16)) (q (w 0x99c1308ab09dc3 0x27ec4f74ab18726 0x19041568cdd0b0e 0x1de2771c9f509b2) (w 0x3a611e8ebb01d2 0x1fe43ff8a930fed 0x2a4e41b87530ff6 0x20844214ebb8ffa))) (q (q (w 0x2112421c7ff0bbe 0x30044f5883701f6 0x1ffc3c385df1042 0x1fec3fc87f50ffa) (w 0x1fe442187fc81f7 0x3ec3d648438ff6 0xab426c8ee081f7 0x3b860438de4908b)) (q (w 0x12b42858a5d1929 0x1ec43d987b50f5e 0x50477087930f56 0x275409c84cd0236) (w 0x240c280db177e 0x2b2468482f1130a 0x21141ac8cdf19ee 0x230a07dc0fb055a)))))) (q (q (q (q (q (w 0x38b4119479386ae 0xbcc1a780db0f57 0x6640c147af85de 0x1e4c1ab87af0f63) (w 0xd4425147af86b2 0x3ee3d780fa8f67 0x26723d7c3a314e9 0x3ec3dac31d062e)) (q (w 0x336c1568eba81f7 0x14da422c0fb063e 0x373a29bc31f047a 0x1eb44c2c7f91032) (w 0x30c429b839302de 0x3ee07d831f108a 0x14de64b81c11979 0x13a2422c9d30ef1))) (q (q (w 0x61417680c5151e 0xae61628c970572 0x254a53ac2f71085 0x9544e64a8f91fe) (w 0x1dcc3f481b7012e 0xdb40b681830f0e 0x142c4dc8a8f02d6 0x23fa04bc5590c5a)) (q (w 0x1774605809706d2 0x8f41c989530c5a 0x1ffc3fb855918c2 0x20dc33d872d0ea6) (w 0x3aec07d84d90c7a 0x177460540978fea 0x18c4256862d0fd6 0x23dc42f89c0939b)))) (q (q (q (w 0x1fe242fc79f0f9e 0x3b3447f4097812e 0x18442ee8c0b12a6 0x136441b87490ea6) (w 0xc7418b82f71d76 0x1ffc3fb850b012e 0x2734766879e91ef 0x20042ac88370ea6)) (q (w 0x3aec26c88f7100e 0x23de04b831d062e 0x12b40948d9513b5 0x2024409886d0fde) (w 0x276446b88370ea6 0x21b41b687a290db 0xc7447b87d30306 0x3ec26c8097062e))) (q (q (w 0x27ba04bc7fd1d76 0x142c61882b9124a 0x199442f8d591076 0x3ec04b863d0cf6) (w 0x21c76142b98ff2 0x30c43d6885f8f3a 0xae63ff80970572 0xf4461f486d94ea)) (q (w 0x27360f8823691ef 0x197438181891ba5 0x18442f486d90dae 0x23f441d87490906) (w 0x356441b847f08fa 0x1e1c41089f1040a 0x2d820c4c7f50306 0x1adc449834914be))))) (q (q (q (q (w 0xbdc29a81888daf 0x16fc18e831f062e 0x21b461887ad0572 0xae63ff87f9012e) (w 0x316a381c17f1c2d 0xc3423f847d150a 0x1e1c75b85df062a 0x20dc3a988430ff6)) (q (w 0x334429b430d82d6 0xc341c9836d06d2 0x1fe453a80fb0572 0x5b44c2430d8ffe) (w 0x2ffc5308734862b 0x9e4179876d01b6 0x60c043850b0382 0x3022421c23d0f9e))) (q (q (w 0x23f42d1818304f2 0x8f41b4850b1ab2 0xf4402f486d8726 0x10340eb811b00c2) (w 0x22341a383490132 0x19cc33b88970cd2 0x3d45d8841902ca 0x1dd4047828901b6)) (q (w 0x70413c82ef05e6 0x210c4368183010e 0xe4c11e83690f5a 0xe4c4c3836901d2) (w 0x1fe202fc7ad062a 0xc5c18f831d0312 0xae429a805f05ee 0xc3461887ad0b7e)))) (q (q (q (w 0x1ff43ff80fb012e 0x17c5018a9280bf 0x25e127885280c3 0x336204cc31d1a29) (w 0x3a650182ad13f6 0x1fda07dceb90f99 0x1eb450187cd157a 0x9e62568a5c8313)) (q (w 0x62215cc1210691 0x1fe402f806101d2 0x3a603b887680c3 0x17c65380610ffd) (w 0x18655c83a080bf 0x62618e826718a5 0x25a186c0551329 0x17c3fe409780ee))) (q (q (w 0x11ec735847280bf 0xa246b882f71072 0x24542e285c7084e 0x27642ef84cf0cc6) (w 0x1fd43fd87f710ae 0x17c4fa87ff0f5a 0x12b454643158ffa 0x291418a431f8ce6)) (q (w 0x2ee43f4431580be 0x375c4ed82890252 0x1f343ce87f703c2 0x1db2334c7ad09b2) (w 0x210e3e587971d96 0x17c77189f50cd1 0x256c3f44669862a 0x36c0b18d7d0236))))))) (q (q (q (q (q (q (w 0x1dc42b88f90cc6 0x19a40b687cd0ee6 0x17c18a8ee30f5a 0x223c5c78668862b) (w 0x17c522805f062a 0x19a60398c9e862b 0x17e02f8d970629 0x17a18ac31d0e05)) (q (w 0x39ac75f470386ba 0x17c1b587030f5a 0x34bc29b839290a7 0x17c1b7836b10a6) (w 0x29ac4f748538e06 0xd36144834c90db 0x1eb41b8838d10bd 0xe4a429c05f10a6))) (q (q (w 0x11563d6885308aa 0xdac22a831d11d5 0x317411a445580be 0x217e331879a90a7) (w 0x34ea4c2c2670725 0x17c22a8703062a 0x1f344e0879c93f7 0x664179837101b6)) (q (w 0x23ac42b8663063a 0x30c44fd84d91452 0x115602f870308aa 0x274a4fdc4391d8d) (w 0x32a43d64a2981b6 0x1fa40c28baa94c3 0x3004431822d01b6 0x18f433188b3010e)))) (q (q (q (w 0x1eb43e681e110ae 0x5b456e879c94d7 0x225c45282291032 0x36c0b286730cee) (w 0x38543f4843909ee 0x29ac3208eab010e 0x1fe476287cd03c2 0x115426f87030f5a)) (q (w 0x264475470380be 0x321c4754a6b86d6 0x13da53ac36b1032 0x5943f480db0872) (w 0x1a6c33180871c2a 0x3aac0438a7510ca 0x3b143e68a6b0c82 0x1c0c1ae87ad0ff2))) (q (q (w 0x329c02f845509be 0x17e22a8a4508aa 0x15227bc2ab1a11 0x29dc1ff47038332) (w 0x36121ffc059046e 0x18c0b948658112 0x28a535c0a70146 0x25fa053c0a702aa)) (q (w 0x25d20aac2ad115a 0x1762456c2ab01e6 0x3145684a7588ae 0x30cc5644a8585ea) (w 0xd9402981830332 0xab40fb835506c2 0xd540eb8692951b 0x33c0b4810e951f))))) (q (q (q (q (w 0x2a4e07c8dc6821f 0x2ae62c581fb1afd 0x128255ec4350bb1 0x1cc6c64ad18976) (w 0x10fe157843e95bb 0x60a5b0c58b10c9 0x112c64d4bab84ca 0x22220c441073a)) (q (w 0x20f43ef48ad915a 0x1f2262dc7dd0fc6 0x11045db4c5d9476 0x257e4af83a08883) (w 0x1c0a64ace0b0f59 0x83c358470384d6 0xf9a57dcafb1937 0x66411a4d1587ee))) (q (q (w 0x2e926b8c58704d6 0x27d43ef4ba58ad6 0x35fe31c8daa9afb 0x4524fec0c513f9) (w 0xf3a1dec3bd0782 0x30a01dc5290076 0x114436840c38182 0x36562678b889b0b)) (q (w 0x256a6d5c98f0981 0x211c1a44dc781e6 0x1b3636686bf070e 0x305a143c1c9050d) (w 0x211e11c823b0392 0xd5260bc02708ed 0x17dc55e4dcf83ee 0x230c45a8182957b)))) (q (q (q (w 0x374e21e85da916b 0x3cc21d4e17855e 0x38b61f0849e8877 0x16e2270c32709c1) (w 0x5042514eab9362 0xefc1d743e187c2 0x215412688a69d6f 0x38b671689a6914f)) (q (w 0x246275cc24d0b39 0x63c4354919899e 0xe7c21b89a69d77 0x1f0c75d88029d7f) (w 0x3b160f08e5e9d87 0x16ec1e781cb0079 0x354c0e08c7e807b 0x28926a9c93f0a36))) (q (q (w 0x248c3dc4ec78ace 0x192432188129247 0x20345b687f29d97 0x3ace75987ec9dc7) (w 0x22ec46b8ee3092e 0x3b9e65985b89dcb 0x7843388e0d0fd9 0x191c1c4855d0d8a)) (q (w 0x15643228a4c8abb 0x1e643ec87df0fce 0x3b943634a4d8fc2 0x190c32288109dcb) (w 0x21c5b587ac9dd3 0x4cc24b4b6b80e6 0x3bb641286f11dd7 0x3aaa777cc371905)))))) (q (q (q (q (q (w 0x266a755c36d04fe 0x1ef43fb87871a86 0x285444f89529337 0x1fe43f487f71a86) (w 0x3bce0948b489de3 0x28ea533c64514cd 0x36bc6874ef581c2 0x1fc43238e669a1f)) (q (w 0x218c3788a149ccf 0x92c2ae46f187ae 0x1bc43ef87770266 0x191c72f455d810e) (w 0x1fb43ec877103c2 0x36c46b1455d8aba 0x36c63558a5c8de3 0x3bde1cd839d0981))) (q (q (w 0x1252762cec50ee1 0x7846f5854114ae 0x1c6444986b707ae 0x224e13d8c4a8e33) (w 0x15762c3855d0f59 0x399c52bc1331a1d 0x28dc3ed4e678fb6 0x130420085b9047a)) (q (w 0x399c4de84d9131e 0x3bbc254855d113a 0x2a9e5538a2e8abb 0x2274733c4a914ad) (w 0x22be0c788ae9df3 0x36aa77dc08b1d39 0x36ae54d84d70802 0x1b1436386b71b61)))) (q (q (q (w 0x383e70786c49b63 0x1fa2399c3fb0e65 0x293c6414ef99df2 0x31cc3fb4c83937a) (w 0x3bf6254813318e7 0x1eb43b985871d55 0x1be433d8e0d145e 0x4cc25487f716da)) (q (w 0x263c26083fb1d57 0x3bf44708c8309b2 0x252a77fcef9098a 0x1cca780c3fb0802) (w 0x60c781c3f71bce 0x321422b85270982 0x3c162c18a3315de 0x9d41c886030305))) (q (q (w 0xe462c1873304f6 0x176417b828916a5 0xe4426084570c42 0x1e40708eed084e) (w 0x5b40b587730f0e 0x3c143de84c50952 0xe444498b8e8723 0x3bfc73388e1098a)) (q (w 0x2f44f043919df2 0x2b6c4e14603800a 0xfec13f816d0b7a 0x1fa2470c4030802) (w 0x149c4f443918722 0xe461c887fe95b7 0x3bfe1c88ee91ccd 0x2d0e1a48b430c5d))))) (q (q (q (q (w 0x343a4eec9dd1d65 0x10f41594d0f8252 0x1b541d283dc9d67 0x17a454d817b0fd6) (w 0xe5420b85570abe 0x2b141c286310c5e 0x215c36788bb0dca 0x14d4254863d13b2)) (q (w 0xe163f887ef1dd2 0x1b721caceff0fd1 0x3a845b643dd817a 0xc9c66d455f8ab2) (w 0x254c44f8b6c8dab 0x191432387e08fd7 0x2b161c88e67113f 0x399e30e84ef0ba9))) (q (q (w 0x1334332834d0bad 0xf5c5b6871f0df2 0xcac766434d8266 0x3b3238fcd690c42) (w 0x35a4262871f0bea 0x312a38fc395158a 0x25b6766833112da 0x5b46b4c133048d)) (q (w 0x25ac2fa896d1d43 0xe4438f84c51dee 0xe447258395158a 0xe562c587ac8723) (w 0x20521c8c3910fd1 0xe443ff471f9d96 0x12a45228ef08723 0x3b043fc496d9b56)))) (q (q (q (w 0x276445d8631158b 0x3b2e44e8a569d83 0xa2424a88951bd5 0x17742ea85d7084e) (w 0xf5c38c87530c5e 0x365c3d6889d0fee 0x12a4760449589b2 0x12a44b6889d092a)) (q (w 0x160c47d44958fd2 0x1fe41268eda8e33 0x36c4657823d0e32 0x12a43f487db0266) (w 0x227422884c107f6 0x1fe224ac391092a 0x1fa477e86451d56 0x114426083fb098a))) (q (q (w 0x1fa244ac4950722 0x1ef24b6c37d14ae 0x21746b44a579dea 0x3a841b489870306) (w 0x35a63c38a570642 0x8f43d681d71a9d 0x1c646cb87730aa2 0x19143fc88e10b06)) (q (w 0x12241fb87e91ad2 0xfec200889512da 0xe4422884c50982 0x157224ac4950952) (w 0x9c413281830632 0x12a477888fb11d2 0x643d484630c7e 0x286c26c8ef7091e)))))))))) (q (q (q (q (q (q (w 0xe44228849508be 0x60c19789848abb 0x22560b5836906da 0x3c0476583850fb1) (w 0x6444a855d1b56 0x3bdc26284a9091e 0xe4422884950982 0x136430b85d4870b)) (q (w 0x26d22aec9bd0b6a 0x157477848e187ae 0x1ea422884c10802 0xe14254863f08be) (w 0x1fa22aec391092a 0x25b633188fb9c1a 0x1eb404382290d36 0x1c6638c823d04de))) (q (q (w 0xc8417988f305e1 0x1fe43228a5691e7 0x1c6447987e90f0e 0x15342a881d71df2) (w 0xe14244855d1b56 0x13043d48b350802 0x125431f84651dee 0xe163ff839108a2)) (q (w 0xe4646e87690fc1 0x3bca24ac3ab10c1 0x1fdc3ce8d4303c2 0x1fdc6a18a148abb) (w 0x2ecc05e85da8e33 0x276446b87188ed3 0x218647384a90e33 0x23762b385831545)))) (q (q (q (w 0x135c20086150985 0xc4c07348f39536 0x2bc1ec80830606 0x3bac50a8863070e) (w 0x274446b86630d9e 0x4cc4ec88570c7a 0x12a447387fd0fb6 0xe6c59543d98fd2)) (q (w 0x36c5788eea930b 0x285642b8a3b0dee 0x23424d0c9a10f39 0x19941a4828919da) (w 0x4a43d68b6d0df2 0x1fdc3f4879d0aba 0x295e1c283d90952 0x324c2eb843d0db9))) (q (q (w 0x2a5c2908bd909b2 0x1874343834114ae 0x1b761c283d90be2 0xb2c2c1890106ed) (w 0xd044c2896b12ca 0x295e3438a030be2 0x1fe43268c090cc1 0x3bb43f446618fb6)) (q (w 0x295c54b8bd901b6 0x1b745018c93084e 0xf642f8861d0952 0x193443c46dd870a) (w 0x1e743fc81330dae 0x222243cc7e90fb6 0x21e252bc46b07ba 0x17c430e84a90a36))))) (q (q (q (q (w 0x1cca43cc68705ee 0x130c1618183042a 0x13644b586150bae 0x264c343898510f2) (w 0x1fa243cc63f0be2 0x202254dc7f7069a 0x2e82578c7ef069a 0x148426c85d70586)) (q (w 0x1a1c4c98879152e 0xe141ec85f10c3a 0x259474b45218dba 0xb2c0c1890107ee) (w 0x264c343898511e6 0x285243cc63f0be2 0x1fa43ed87f90c9a 0x21e454b8525077e))) (q (q (w 0x187436e8a570a42 0x12a41ec85f10d0e 0x1eb21ecc3850682 0x14862548d971536) (w 0x11cc2ec80eb0565 0x21e62548a9a8dbb 0x19043688eb31869 0x17c43c87ad194e)) (q (w 0x14841b5834111c6 0x26fa43cc38507b2 0x1924404496583c2 0x19243f749bf9016) (w 0x3acc2ea4a578fe2 0x329c32084d9186a 0x1b7405e80f69657 0x1b7623980250bb2)))) (q (q (q (w 0x1fc25d0cd351dc1 0x2e8432489bf069a 0x13641d4847701b6 0x1b7421e82b30bae) (w 0xd0459587ad15e2 0x18426c434d86d6 0x1861ce839b0baa 0x30d426689650f59)) (q (w 0x1be433286ab0bae 0x109c52b81331dd6 0x17c32089bf00c2 0x12a42908879069a) (w 0xe141b883d9070a 0x1e54399406187b2 0x1eb21a6c585167e 0x25ec0304521978a))) (q (q (w 0x1fa447189a080c3 0x261447986d1084e 0xe1403084a913ea 0x1861c283d906e2) (w 0xae306860b0055 0x11d427784fb1971 0x2af416282b3017a 0x9bc39984c3131e)) (q (w 0xd34261460b8c7e 0x2a6c2fb86330bf2 0x12a4305834d8f5a 0x180c2ed460b8682) (w 0xd0430584d91766 0x9bc1a6460b930a 0x130c1fd873312be 0xf64254860b089a)))))) (q (q (q (q (w 0x1844c283850c7e 0xdac30182b2869b 0x3c04261844d157a 0xf641a0834d11e6) (w 0x1c621a6c985070a 0x2c1c3c3460b91c6 0x23b2319c1330f7a 0x91c3138cad06d6)) (q (w 0x4cc42b86630c66 0xd343f4838511c6 0xf641c2837107b2 0x13640c48d3a869b) (w 0x9bc39984c3131e 0x25ec54d41898c7e 0xe1425481890f5a 0x1afc52987e88313))) (q (q (w 0x71c17980db10be 0x34ec1448c39063a 0x130c61b8abd04fe 0x23cc78085671296) (w 0x6264c283850312 0x1fa4305c4a90c15 0x2e640138b6a8c67 0x2a0433d83af0ee6)) (q (w 0x238c3ce863d142a 0x261431f84a90266 0xd340c4863311e6 0x1fa4030838507b2) (w 0x1861c283d906e2 0x1842f889931a75 0x1eb2030c38507b2 0x6262548d970aba)))) (q (q (q (w 0xd364c288f31e01 0x109c4f589cb0d71 0x1fe44d087f50252 0x18ce1c887fd0f3a) (w 0x18ca355c9f10fe9 0x12a443088f3069a 0x1144261847b070a 0x1fe2319c7e900c2)) (q (w 0x1c645618c7b0d56 0x1ff43ed87870626 0x3172355c8e708f6 0x1aaa36ec78301c2) (w 0x18cc54b84bf105e 0x1fa4254838500c2 0x1aae6a18ef28c67 0x123c399826f0031))) (q (q (w 0x62431f89850986 0xdc4319806108a2 0x62630583850c66 0x182e59e84bf0699) (w 0x17542f684cd1c0d 0x177422387490e12 0x109c4f588370ec2 0x26843fa882107da)) (q (w 0x16fc25488f30986 0x1ff4228847b0c4e 0x62430587f911c6 0x18cc1b8838500c2) (w 0xc4c7e9070a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,14966702233),(14,8965959893569615552647),(18,122060287918215),(21,46525596582924153230980564185069527050),(22,102266796662930),(23,122604136914991),(28,1121523315976691881),(29,4888595568657767060404891605606545),(30,40047821160975727666214591715507044486),(42,1071953480082833547),(44,133605361016971),(46,8707921672963121168558),(47,1117014766332076160),(48,1094496220117401659),(55,544755278406032920444406988938),(56,435806883542358030672054009992),(71,11678122127),(72,1139544310682984601),(75,4612194984013112664081),(76,8929264569304701395113),(82,9335174024610325127337),(83,7674638254518985408648),(90,34457448275268036261675048),(91,534854176828936409132123234440),(97,133605830647955),(100,16040878255),(104,65288783476248604570755222),(105,8670987650769452613770),(115,1992356458997280227334),(116,216198623455821841),(118,1040455773703315625),(125,70729023284838300075294767),(127,17833685210871661313736710),(128,138555110105300),(135,55616380669045303061651592),(142,224852074258438),(155,102814874558598),(157,1094495119531548811),(161,914332989407846546),(163,119859250954395),(164,3383607),(170,73450729886136376067539078),(172,14832279698),(179,166577756618766),(189,222104838832168),(196,1117026313083502651),(239,12081045672),(243,17531121683048928624328710),(256,1076485117055426698),(262,98967926169768),(270,9187577560622870315190),(291,9664725018),(313,9335137998015349399721),(315,9187564047073665196177),(316,1032515441575166157706720682010),(320,596758433787095266784433242256),(321,8855301948225745174700),(322,10552406893410900901947),(323,8855301948225745158288),(325,1117012566838542363),(336,34456525915544701768908806),(348,172627285393437),(351,36272091640008663909163026),(355,116560246309013),(359,211692274780913678),(390,8781474434586324025495),(394,8929093428670369226921),(396,133602945179801),(399,1292601819713462301),(413,1116998273120780440),(414,828762947891232815),(422,5132063721434494096574678006603932),(445,138551351525532),(446,16913465473),(450,1135040711592984635),(456,136355549544577),(458,16040943662),(460,4206235996809310306322),(476,124523196739434889154707464),(478,7416487435122425118868),(489,3357685765020355543046),(492,8966113035201755480123),(494,102266997989527),(496,8191345281055344517259),(500,8634076146023963771018),(503,1630361895557636173),(508,1071985919098724522),(511,73451025178152895272599691),(517,1139543212648366288),(527,91284451747277604525563918),(529,16107839632),(530,1067475718978773158),(541,8486502193432475361414),(543,1094498968963309715),(544,73148498588877945574670470),(554,9150621010532977008768),(556,539802914745270831757384581259),(577,1657393389933232205),(581,1139547609419407541),(582,136903761952921),(586,999911280952418439),(590,616567590478459443214514765992),(604,121510733349021),(606,114852565094406983399596124),(610,138553297944732),(611,1094496769940324502),(617,4206317070399232901192),(624,75263602219314245438480520),(635,102816686727315),(640,8781695141208057757735),(651,36271648864101102147436584),(656,128654537875499),(664,5111781311226268831380319266767016),(665,74962256325246109491724454),(667,599232499111769452597506089134),(686,70730203930484069596880943),(687,316950433269073898224441057306),(688,33853944816841031007174696),(696,8781708637711678005421),(702,9335151511563212128460),(703,75264635363083714307678375),(719,9187577549624935112855),(727,9187577559523492823249),(755,122060286877719),(757,297140974715081595626671513649),(767,1121515068766748853),(768,9335169527061367455956),(769,8486475166888049926291),(777,576527280542253112),(778,139104530219221),(788,157234122432526),(798,3539072),(807,213856219643910),(808,1292596318933803034),(809,216055242899462),(810,218254266155014),(811,213308745809960),(812,222652312666118),(813,224851335921670),(814,224853617901608),(815,3449143),(816,8855301925680856891440),(817,3514655),(818,3547451),(819,38690238422652148918214738),(820,1071984816164249615),(821,132503232192657),(822,3449113),(824,3383583),(828,8590147598),(829,3547423),(830,216057524879400),(831,218256548134952),(832,220455571390504),(833,3187043),(834,3186983),(835,1139547611231617208),(836,3186987),(838,218258695880776),(841,4722659243236857823246),(844,8590467120),(846,316946806048744545341571121166),(849,3186995),(852,1080969473349263407),(853,65890405186610261322448925),(854,2434173912501107104681488659439663),(855,16624574905800796888285198),(856,1139543212648317098),(858,3547447),(859,3383611),(860,70372704010266),(864,13208332681418425950255),(865,1441220604597829680),(869,2176968032516785356826),(870,129361814882706616601763866),(871,3547457),(872,1035949974583132360),(873,1139547611231641817),(874,136901480038553),(875,1022612225890252600466632581146),(876,224306009833544),(877,3318099),(878,58035302214915138551021623),(879,3383631),(881,43985431379982),(882,3514703),(884,3187027),(885,126457260597391),(887,8892402629997260972201),(888,576496490122526745),(889,3039579),(891,3514715),(894,576527276448301081),(895,8191340772507713495179),(896,1558304301049856059),(897,8892402600856377434251),(899,86447531024242070625108015),(900,3449191),(901,576517933821083686),(909,3416427),(911,1135043461646393468),(912,2974031),(916,37480832969660159670714408),(917,576519582350270546),(919,13651153631026661179442),(920,576522881690099729),(921,1085498366912733360),(923,287236849347309189185243791398),(924,287236849716500806075570077743),(929,869291496448458905),(931,70377133736028),(933,3449209),(934,8633918497494601515146),(935,1053958323832209555),(936,8590467128),(938,70377133670492),(939,4722929496602325114972),(941,13208413754460270542886),(942,1414189110826229786),(943,4722929492202868973616),(944,3440768),(945,3473536),(946,28723617905),(947,238052857880624),(948,8966135548799832473751),(959,1116992773347090489),(969,106115422888111),(970,1085473625149415592),(973,1288149350664855574),(980,14832836817),(981,6494042137350181486614),(983,122060286779415),(984,824257699600760999),(985,8191345281055143190707),(986,106115422953655),(1013,4612194984015327617050),(1035,133605361385670),(1036,95667176218673),(1037,2629919),(1038,29058351118),(1039,2941231),(1040,136354877808745),(1041,128650578813027),(1042,157236270161942),(1043,14631010331),(1044,3088705),(1045,12482994203),(1046,1094503917638443206),(1047,14564294809),(1048,3383599),(1049,13873068499916429254744),(1050,1035947773545725979),(1051,3383424),(1052,563016481593032760),(1053,3481959),(1054,4722884455657577693222),(1055,824256599686439062),(1056,100617260703894),(1057,86446239720617425618026543),(1058,1080943083996971030),(1059,71937986182618902122774670),(1060,74962256325246109491986630),(1061,119311240405195),(1062,71334740879533037279838348),(1063,1058448728514674830),(1064,11142297321521979711530),(1065,71939720181063231424790694),(1066,1441214007528063023),(1067,3506304),(1068,2351232),(1069,576491542320398358),(1070,1121502421430018193),(1073,157236270161934),(1074,8781708621766947119243),(1075,1094477525801844870),(1076,34456378341592113233592338),(1077,11437526296992653131814),(1078,8486331036855090684078),(1079,126457864577158),(1080,8892402629997260824749),(1081,1062978716488294539),(1082,1085496714558021771),(1083,216198623455821838),(1085,157233853964302),(1086,837771247731761298),(1087,8929066404873044705419),(1088,88521223381056),(1089,122055857741895),(1090,1044962122311065775),(1091,136904768422041),(1092,1139547611231568050),(1093,576496489652731918),(1094,3481935),(1095,1085473625350676640),(1096,8966176068551625236614),(1097,1121528811319795872),(1098,106114617417881),(1099,3416379),(1100,2580767),(1101,10537107514),(1102,16913006721),(1103,131954281291901),(1104,3099395317540793450536),(1105,8781690611216795689130),(1106,3481903),(1107,4169256925423617753102),(1108,1292563883072208918),(1109,20871036942),(1110,8486344547653704040582),(1111,4722830383870988599310),(1112,4722830383871055749134),(1113,3547439),(1114,71938207521027039251513483),(1115,1040432131183337622),(1116,139103053766856),(1117,3416445),(1118,136905573728409),(1119,9187573042176412975271),(1120,136352328237113),(1121,106114953126063),(1122,213310893555784),(1123,842267148361449518),(1124,8781708627814328426662),(1125,1062978718233223343),(1126,1139544862318485724),(1127,2176963526167573512214),(1128,1139547611231699122),(1129,1094504467595583658),(1130,4722659243236857790478),(1131,3416411),(1132,136352327803005),(1133,1139547611231748312),(1134,1139543212648112304),(1135,2744607),(1136,13356005721448725102683),(1137,16644964481),(1138,9150404801458388541468),(1139,16644571265),(1140,1085494517078286505),(1141,139101174399144),(1142,106114953052284),(1143,216198623187353614),(1144,72846562326922064265871494),(1145,76473524266718039000170652),(1146,74962293218737005958398120),(1147,183632066568206),(1148,8590114830),(1149,157244792987695),(1150,3481969),(1151,138553096110173),(1152,130857655943341),(1153,3449203),(1154,1035929631336022183),(1155,8486484158686758821927),(1156,120410684883144),(1157,4722659249284373151770),(1158,4722659249284775821338),(1159,3099395317538511470598),(1160,1918659564040838266886),(1161,32340684347767820887670790),(1162,3416435),(1163,11142315338119445266446),(1164,35063092001903540909523014),(1165,9150639008432972570679),(1166,71939720181062681064751242),(1167,8191345281055680061587),(1168,3947868971642804027406),(1169,9150449851754151936057),(1170,138550948733084),(1171,9150639005139001606187),(1172,3121467),(1173,136904768495769),(1174,1071985919098314891),(1175,1071985919098216587),(1176,139104932995265),(1177,9335052420824927125704),(1178,3481963),(1179,139104060407989),(1180,130853629173902),(1181,1071952929991499918),(1182,1414193508872806426),(1183,75264524642109965081100456),(1184,8781438401940410212494),(1185,35063092006408789468790858),(1186,8006792252681929171110),(1187,70372704010282),(1188,11437445227251558137903),(1189,74962293209729256948105416),(1190,7416487435123968778406),(1191,1071985919098462378),(1192,109412398870107956040917039),(1193,1711436585461702748),(1194,1085496717980688557),(1195,133605361270938),(1196,6899906535768945041562),(1197,133605360877718),(1198,122059885191318),(1200,134704738697353),(1201,1116998273120706712),(1203,9298280542513911234761),(1204,8634112159971199967296),(1205,9187577558973267247304),(1206,235859874373679),(1207,1914089222441615402),(1208,1914056233065988110),(1209,136901547171993),(1210,8486326530506415587462),(1211,106115221422129),(1212,106115020226720),(1213,16645005533),(1214,69955552220664109067963232467118645286),(1215,1094477526070509718),(1216,136905573728361),(1217,1094477526070542490),(1218,121510666248348),(1219,106115221528736),(1220,139104060383445),(1221,1121530462131003561),(1222,9335110969269954388122),(1223,133605831188693),(1224,136905573867689),(1225,136905573990569),(1226,12282159242),(1227,999919527894032538),(1228,1094498968359362743),(1229,70730204047610645324718139),(1230,106115422912680),(1231,32438948700174),(1233,1085473625417654417),(1234,157783878352922),(1235,8634076146574324023500),(1236,252231819058135054),(1237,15906275496),(1238,15906316456),(1239,175930249584696),(1240,1135037413930541228),(1241,7505387856700126030729720984199195),(1242,13356005721448725102666),(1243,9187564047074940551344),(1244,563012083009781840),(1245,1558304301117038621),(1246,76171514199766513923891408),(1248,157234122432534),(1249,70427603630808318149271692),(1250,8590319642),(1251,626468692609219500911581560987),(1252,1099011914909311159),(1254,8781708621766947348622),(1255,70373710807054),(1256,8590147606),(1257,8590114833),(1258,8966176068551893532811),(1259,1085494518957400233),(1260,3408000),(1261,70372703944730),(1262,72544183234959342452834394),(1263,70377133736044),(1264,8486475166888049688710),(1265,9298280515572252205233),(1266,56221766037669437796352171),(1267,576493191252230170),(1268,1121523865061089449),(1269,544999334170386520),(1270,623996742240588306150480822446),(1271,8486331036855090659496),(1272,4722911480553876947000),(1273,4612231011162810408985),(1274,16175161566),(1275,13208413754460270772294),(1276,824256049930616982),(1277,601707171592848321203414687900),(1278,116010826260627),(1279,9187550532427432263849),(1280,1121529913046130869),(1281,15772475614),(1282,1121530463808970968),(1283,1121502422369616022),(1284,1139547611231781084),(1285,7018491221147943374168108472688666),(1286,75264598406563314047271062),(1287,1121528813870317752),(1288,1080992019110371495),(1289,623997044361407791257462669479),(1291,8670969634721743126733),(1292,896342341883292443312474710090),(1293,9298276039463033012434),(1294,134156727763125),(1295,43985162944529),(1296,1949915),(1297,1441220608355999797),(1298,8781713157805590659276),(1299,118761349242903),(1300,10134487057),(1301,98417969029258),(1302,1121528814205984976),(1303,19193348113),(1304,101167352135815),(1305,1121530462130938039),(1306,16107184193),(1307,8389140528),(1308,481935743770664974),(1309,70374851567638),(1310,19193315345),(1311,133605831123122),(1312,40686628061198),(1313,576519582350270493),(1314,16175128798),(1315,76171219038350535755956428),(1316,2973824),(1317,1292583126337929242),(1318,623994323983066653078063677499),(1319,9187573055923462799573),(1320,1558314197728321565),(1321,172629432950834),(1322,1089973376754573478),(1324,1053937981860438159),(1325,70373106712624),(1326,1032515441575166157706788298778),(1327,134156726722611),(1328,19194560534),(1329,43985431379985),(1330,62127373238289),(1331,68727060914268),(1332,1094496770007457994),(1333,515041091275998237371667669128),(1334,70372435378201),(1335,101713416527937),(1336,136902151184556),(1337,68727597850716),(1338,1094496219781808306),(1339,8781442908838840983698),(1340,1666466560019808338),(1341,589328978649876424613101191302),(1342,1878064824006230098),(1343,70374851321870),(1344,8590147601),(1345,10552406893410900205585),(1346,8929174493463661822102),(1347,9335174027361318961352),(1348,1666466566462398514),(1349,1292601818639646749),(1350,9335146978823103701131),(1351,463043377573878745002741719054),(1352,1094496769939726471),(1353,9150584976239540486169),(1354,8781713157805590683853),(1355,139103053611165),(1356,4722929499351238410332),(1358,8929224050653963911366),(1359,132506655146185),(1360,1121527164602958025),(1361,1085498367919333552),(1362,562985691509047338),(1363,481935743770640401),(1364,133605831155925),(1365,1855553422804656175),(1366,1378133375638200343),(1367,1085496717980950733),(1368,869295894897623197),(1369,86747216783386328040857614),(1370,1085473625417687185),(1371,8929296117045168758982),(1372,1058470171944280203),(1373,481935743770640398),(1374,139104530112690),(1375,1071983720075436198),(1376,8929066404872709161106),(1378,131957099831405),(1379,9335169527061703000269),(1380,1094477526137757862),(1381,32038452888361113923944458),(1382,16175194158),(1383,1139544862318362829),(1384,9335052420824926757018),(1385,9298244511517399384240),(1386,75264524673627467636146349),(1387,16711885004),(1388,1099011913835569335),(1389,1121528812863414441),(1390,10134610048),(1391,12416549032),(1392,1139541013624946888),(1393,1121523865061171353),(1394,75264155666690596819886233),(1395,1139547610493149365),(1396,1090000867967975594),(1397,576524531696156754),(1398,21543215118),(1399,1121529912375042229),(1401,138554908754132),(1402,1121523315305275561),(1403,9335174030111171870889),(1404,65288783422205408773849233),(1405,9335137998015013798062),(1406,576524531696156722),(1407,139101174333608),(1408,9335174031210750632136),(1409,1085495067303846033),(1410,1080992568866226350),(1411,157233853972505),(1412,1067475172176052429),(1413,76473745663681218024734920),(1414,8191340771957957787802),(1415,9298240007917839073450),(1416,1121529911972421813),(1417,76473745663681217957617864),(1418,1062978718233084003),(1419,73450729886136926427529384),(1420,1121529913650503881),(1421,819738705199775883),(1422,76473745663680668939780273),(1423,623997044324505297010300420268),(1424,9335174029561080512725),(1425,9187564044322335940742),(1426,5111711971772808855189187672096916),(1427,1121523865061097589),(1428,7121271971550816567440),(1430,1842034374364004401),(1431,13208413748962376736809),(1432,19194404878),(1433,34456489031063754745643026),(1434,121510599155912),(1435,1094496769738727571),(1436,1121529913046376658),(1437,136905506963669),(1438,1139543212648243404),(1439,1085497268072095913),(1440,1094477525197996179),(1441,7708093149182888026352109174087706),(1442,74962256325246109492125894),(1443,777520040665255826518918438959),(1444,3394610777814538207258),(1445,8191340772507713200275),(1446,8929246551057766998185),(1447,9335174031760506552529),(1448,508965587872096273),(1449,252231819058159630),(1450,8486502188484740440214),(1451,1139547610493460696),(1452,1121523865061171369),(1453,1135041812513890484),(1454,76171514204269013099806900),(1455,136904768422069),(1456,1058442681200550027),(1457,931005870027791523546487750760),(1458,116009685147786),(1459,8781474434036165386382),(1460,227054520418318),(1462,1558304301117038618),(1463,224854087524358),(1464,119309225959481),(1465,14020966716625669070901),(1466,1747432393037717551),(1467,222657211752454),(1468,1441222253865246745),(1469,1819489987075645487),(1470,102816485294234),(1471,8781442908838572466311),(1472,1094503917571219669),(1473,475424591429361582716973351048),(1474,8892402596458196713614),(1475,8781695141208057569449),(1476,1630361895557619754),(1477,9003105606937009922230),(1478,9298276039463033053394),(1479,12953387165),(1480,1049465169229701254),(1481,1121529913046163637),(1482,1040428282691272873),(1483,1085498367919390893),(1484,157236269916174),(1485,16711884824),(1486,128105386942614),(1487,9335052420824927109274),(1489,1896072624640639014),(1490,9150670557278186627245),(1491,13356577678601401155658),(1492,114912589840528),(1493,1085466478122492072),(1494,1135012671227568284),(1495,6899906535768877908119),(1496,98416425255046),(1497,8966135548799832473746),(1498,14020102025498824892461),(1499,1035949974179987590),(1500,133605831172274),(1501,133605831172277),(1502,8966135553747634798738),(1503,9298276039463032750258),(1504,70428415436174596618125454),(1505,1040432681274695830),(1506,128646820257835),(1507,128655343083563),(1508,73147133372170714242826386),(1509,1135039063399309484),(1510,127007821758663),(1511,599232499111764944048062873734),(1512,31131758528153741401669642),(1513,13651113095330943262802),(1514,576487143736950822),(1515,11437499272096421175334),(1516,128108004450454),(1517,9003105606937009897652),(1518,1360113478899384337),(1519,16443654365),(1520,8670987649669068832938),(1521,71032730830600308289519770),(1522,138554573168844),(1523,76473745654669620723523789),(1524,1441231054186225711),(1525,130873009199293903900368938),(1526,75264635363109005356892328),(1527,9187564047074940698790),(1528,8634058074443668545626),(1529,7505115550093248009750285254524978),(1530,9335174031210079281335),(1531,9187564047075276095689),(1532,1085496717980573866),(1533,9335174031210683580598),(1534,139100771745960),(1535,13577380161131920097297),(1536,8590319638),(1537,70372435550233),(1538,11437765008663691845682),(1539,126456051392551),(1540,9664602193),(1541,134156727894235),(1542,8523418201229110861974),(1543,38688024556629534756249614),(1544,1121530463204548777),(1545,1135039056150757441),(1546,70729023428980979499384970),(1547,999917875740459143),(1548,9298276039463032791218),(1549,1085464278964977830),(1550,76171219038350535755694252),(1551,102816283992218),(1552,1116998273120755879),(1553,8966189605742276296870),(1554,8966189605742343676070),(1555,1071958427885191337),(1556,1094507216642916530),(1557,139104597278893),(1558,9335169526511208620205),(1559,1139539913509036205),(1560,15772401839),(1561,833262149740863630),(1562,1099011915781652655),(1563,14295900304),(1564,1139543212648366256),(1565,1504261105521393678),(1566,8966153569792995516550),(1567,183631797108750),(1568,100617260753031),(1569,8670987648018593210506),(1570,1135026965348057115),(1571,16175194339),(1572,8486321992267675230262),(1573,1121502421899878560),(1574,8191327261707488919698),(1575,8781442908838773792903),(1576,6494042137350181625991),(1577,1040432681274704047),(1578,8228076619823022727334),(1579,1085496717980590253),(1580,9187577558973266985127),(1581,599233709660938544266187636774),(1583,8781704123665549222057),(1584,13577348635934797389872),(1585,134705611301043),(1586,1139543212648267957),(1587,1121528814205984944),(1588,132506923385005),(1589,8892393620597372297385),(1590,1004422026264764582),(1591,139104932921525),(1592,1121530463204679849),(1593,1053912687723634714),(1594,132505379938449),(1595,599232500440088166436014022856),(1596,13355929156955920621615),(1597,1094503917571219657),(1598,9187550532427431927977),(1599,76171514199768713148104873),(1600,1121502422369714342),(1601,5111783787710920992413178685767896),(1602,1121523865061171383),(1603,869295344739156113),(1604,599232500439944033653805711510),(1605,134704335896755),(1606,1135035757280059467),(1607,1103483076057931942),(1608,9039854957905986379926),(1609,1049465171914457298),(1610,95666102296635),(1611,8929061902373466046630),(1612,15828256725347812728861),(1613,1139543212648317101),(1614,7969822195093433688199),(1615,1071984816164249742),(1616,73146875099735434166681735),(1617,9187577554022981533865),(1618,8634098642579275219111),(1619,15503966383),(1620,19193520150),(1621,29058523162),(1622,106114214731921),(1623,175930249584688),(1624,13208386729564038815782),(1625,71939831077705953421156518),(1626,1071953480081793039),(1627,119860794843274),(1629,1035949970153324627),(1630,599232499111769452597506064552),(1631,74962293209700666021634215),(1632,101167351849095),(1633,788225054022451334),(1634,71939794188743396533059756),(1635,9003105614086855344295),(1636,1121530463808970936),(1637,1121523862846480534),(1638,76171182144862937689718954),(1639,9150639029324163661929),(1640,869293696008708268),(1641,981870491076845706),(1642,128103306305670),(1643,106115422847144),(1644,12953542824),(1645,101167352135833),(1646,76171477315281164759933111),(1647,106115288719532),(1648,623996742166819330510323900585),(1649,73450729886136926427553966),(1650,842273747646120104),(1651,1135041812513841332),(1652,9298249016208954138736),(1653,9150404784419448447030),(1655,113643749955257346237980728),(1656,133605361385607),(1657,9298212957725321977899),(1658,8670969634171383144587),(1659,1094477526137757831),(1660,6899911046515666509959),(1661,1139547609755197624),(1662,8633913996085943459883),(1663,8781492450084345192587),(1664,1071952930192801931),(1665,6899911046516069187731),(1666,8670987630975357599883),(1667,76171182144862937689759914),(1668,101167352135827),(1669,1040432681274720431),(1670,8523238036351483216022),(1671,73446966471072129072193565),(1672,76171514204269011489185972),(1673,9187568552321285021865),(1674,121510666264714),(1675,9298280542513306992820),(1676,9298280542513239957673),(1677,11437499272096421175318),(1678,1022418831984132266),(1679,136901614297260),(1680,616567892008974100318041473176),(1681,576524531696025650),(1682,824254950418882710),(1683,70374851567630),(1684,70374851567633),(1685,12416549031),(1686,100617260720278),(1687,869296445190471852),(1688,8892199934474763706503),(1689,828762948898177171),(1690,119857236893723),(1691,1288149350664855566),(1692,287236849716500806075570118703),(1693,16980123816),(1694,70730203930465924903460878),(1695,1139547611231748280),(1696,8486484121854260568154),(1697,14630608971),(1698,9187573055923462537397),(1699,837755298705260571),(1700,8486186851289478258711),(1701,3357573160184586780686),(1702,569508638730345755353794609199),(1703,3357573160184586780689),(1704,9150620988537844391975),(1705,5111783787106347402141422176354478),(1706,133606300934298),(1707,133605361328329),(1708,28455182449),(1709,183623408468015),(1710,1288061932712206361),(1711,8781447412438468468878),(1712,1441222257086570543),(1713,1441222253865263129),(1714,94911671576630320557309996),(1715,10268893322),(1717,134703060787329),(1718,26391433494550),(1719,75264118642582117221253288),(1720,1085468127255675049),(1721,10200997911),(1722,222654258888719),(1723,837769598330101899),(1724,544997681681326127),(1725,157233317101585),(1726,1085489568872742976),(1727,9335137999663945965744),(1728,6863017558368784269427),(1729,614090803816416128956676489358),(1730,8486502194534000771272),(1731,1094498966614499475),(1732,1914089222441812010),(1733,213858971246598),(1734,10134487054),(1735,5111783787106347402141972267663531),(1736,563012083009732650),(1737,70374851567666),(1738,13355960682153648021546),(1739,16175055023),(1740,4827792911429812183138106617438374),(1741,869297543225475216),(1742,173174826385422),(1743,265735469504053262),(1744,1121529912375124149),(1745,213858702778378),(1746,12416188481),(1747,66524816007216),(1748,576522879072682001),(1749,9298253517067185266906),(1750,1049465169229701263),(1751,98414881103898),(1753,1085464278963937319),(1754,921139219441970303187357696050),(1755,481917599077490726),(1756,576523978181894170),(1757,97315369525304),(1758,9335137971074227364009),(1759,13872496542763753201720),(1760,13873054991866326212664),(1761,9335174031210079256727),(1762,1418666321905950745),(1763,1094495118256455827),(1764,157233853874183),(1765,68727060570159),(1766,891425031574052344718489354278),(1767,842270998598467723),(1768,767614100285683728870908674075),(1769,133605830836371),(1770,76473745663680668939780263),(1771,576519580135342127),(1772,9335174031210683621558),(1773,1121524414548639913),(1774,1085497268340654256),(1775,1139543212648169648),(1776,1139544312294162610),(1777,166029410254886),(1778,70370489188366),(1779,1071985917487882413),(1780,130304208887976),(1781,1414189110826254383),(1782,777460801234050365134383431720),(1783,4612203994514123972650),(1784,623997044361407791257462661287),(1785,55617339787114704177422384),(1786,626472924403067052012930293960),(1787,1071953480082890918),(1788,130853629173926),(1789,7583834159),(1790,1085494517279621265),(1791,576519582752784426),(1792,1010267275345448851108805279782),(1793,7261399777570449922909246547361830),(1794,12282405030),(1796,8892402629994106716329),(1797,70374851567663),(1798,157236270161967),(1799,176477723648047),(1800,409860004905345066),(1801,173179188764719),(1802,58829979476015),(1803,133605830877331),(1804,623994626362167588360891498665),(1805,130300718850140),(1806,8781708622316568699019),(1807,75264524651099022461124785),(1808,1441222257623441463),(1809,626472924366146531820909822121),(1810,70376328011793),(1811,3357541632787702046726),(1812,70373106638865),(1813,76169411027718040785748122),(1814,8634076146574324023435),(1815,770141377353924622),(1816,19646963250823611354791942),(1817,21542158350),(1818,34456525915544701768949770),(1819,11677990934),(1820,576496489585623057),(1821,8966189605742276354218),(1822,75264524673617020665036969),(1823,14314966166514163875880),(1824,9187573052623585460403),(1825,1139516270451359802),(1826,136905372786861),(1827,9187550532425552830630),(1828,1425423),(1829,16107184253),(1830,8781492448434943303822),(1831,166029477404714),(1832,8781442908838840901771),(1833,8228072111824878878862),(1834,1139547609419391129),(1835,16980074664),(1836,70372703838222),(1837,85770497384462),(1838,9187564045974891733137),(1839,576496489585786897),(1840,1121529913448792245),(1841,623997043402050974995499638963),(1842,76171219038350535688724649),(1843,75264635376620353927921863),(1844,8781713157805120503947),(1845,10134487087),(1846,828762948696539183),(1847,134702188167317),(1848,698128315349139470),(1849,1080983767806246939),(1850,200662080110598),(1851,576519580135317530),(1852,12323397934216280358926),(1853,990912328102002771),(1854,8892402629997260775591),(1855,981886983817609243),(1856,76473450479737343095160976),(1857,6491118844266153752437046743785486),(1858,101167351930931),(1859,1360181098864492558),(1860,9187564043225643098295),(1861,119857237680263),(1862,119859250946183),(1863,837769592356388891),(1864,9335174016363987919017),(1865,1121528810715816089),(1866,136905372278937),(1868,11678179456),(1869,138551350534192),(1870,1094475326778589318),(1871,76473229078276062605328557),(1872,7121168378312147034171),(1873,128105185681579),(1874,5111783787408652625982233968566452),(1875,108203104088588605979025455),(1876,73148498426729669506482344),(1878,157244793782286),(1879,1058448728246075526),(1880,8228198217561643622548),(1882,8855491099955487432747),(1883,128108541304966),(1884,111225898279994892218802223),(1885,93696215596106098189680687),(1886,1080995317913796655),(1887,8966171584196203208917),(1889,6288141257870824601636739226157103),(1890,539785383180780344018467250223),(1891,76473450493254742402875596),(1892,1135043461781340316),(1894,106114953052317),(1895,8486484144393913065499),(1896,15503966254),(1897,8670811988390934077609),(1898,842273747645841542),(1899,74962256293718159898509478),(1900,74962256293718160435437736),(1902,16175054894),(1903,1062978719843737770),(1905,104581381609640741120475162),(1906,794833676403340975669575827482),(1907,596759038655833440422230089894),(1908,136355549028477),(1911,1135028616763678864),(1914,576510784042360857),(1915,138553297944777),(1917,73448995856160250357997706),(1920,74962293205222907937661128),(1921,8892402629446767059117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570633,get4 s2570633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176426c845f194d 0x1eb41a4828911a2 0x2d2437c81e10cca 0x1e746a1812916da) (w 0x125a2f6c5f10fee 0x182e0998a5314be 0x6241c284a90bd9 0xe1454b87e900c2)) (q (w 0x17b60308189090a 0xd2c2ec8c990d7d 0x24040c181d7058a 0x102c2c185270aa2) (w 0xee2319c1290be2 0x1b6420b83a50a1a 0xe241c38b2d01fa 0x33431987f9146a))) (q (q (w 0x1b14337814d0196 0x1fd43ed81290dae 0x17c423d87870f3a 0x235c30540cb8912) (w 0x1eb447d8673112e 0x1cc0708d9e819b 0x154464f87bd03ae 0x334618858b18aa)) (q (w 0xcc469f8b1d1baa 0x1e1c3ce81830252 0xdac2f8836f1262 0xfdc3f484890196) (w 0x130c1f683fb0802 0xe1422884a911e6 0x2a5c2f680610312 0xe140308189090a)))) (q (q (q (w 0x32e0708e3680c3 0x236440a864b0fcd 0x3f63bf8386819b 0x1cac38d85dd1431) (w 0x5361eb89d90eae 0x6264bf8c1702a9 0x1c7a1c2c3130f09 0x26ec40643b99dd2)) (q (w 0x48c583450d8f4e 0x1e5c54588428bdb 0x35ba305c7cb0fae 0x22ba319cc850a4e) (w 0x63c3b5466f810e 0x22bc3dc46d78eea 0x386238cc0870fba 0x29d238fc58502fa))) (q (q (w 0x55c2624757889a 0x210e03087cc902b 0x109c44680db1cf1 0x1e4395876313a6) (w 0x217e3fb877307ae 0x3942f48e2716d9 0x184c128825711ae 0x369c4ec89d308f6)) (q (w 0x1dcc3de88c110be 0x9463ed87fd0fee 0x347212bc89d0952 0x3374004896303ee) (w 0xbd456480f301e2 0x17a615681a71882 0x210c2f482570ffd 0x2dfa12bceef137a))))) (q (q (q (q (w 0x10f42ec45e98352 0x2e5402a834f0012 0xd7c4bd8183033a 0xd8c4d88c6706c6) (w 0x161412b82710bd2 0x95e3f484c51086 0xab4547811b154d 0x1f6c3b982510496)) (q (w 0x21c44e87ff0fee 0x1f3477789bd0f5a 0x94612b80610952 0x17a64de87a91905) (w 0x3940988b731c61 0x2aec45d86c50166 0x276441b872b1802 0x1ff43de80871b4e))) (q (q (w 0x227425487f70fb6 0x184e3ff82570f5a 0x6ac42fc0f512fd 0x9f40e780a090c3) (w 0xd540c18a5919c2 0x53c1af815b06c6 0x20542628613055a 0x17a4421825104ae)) (q (w 0x1cac3fb415b8fd2 0x286c21380cd04a3 0x13644c784a909b2 0x9ac5d5425782b6) (w 0x210c5c984c10e66 0x56c26c898f0b0e 0xa2460245e984ae 0x1b442ed865f16e2)))) (q (q (q (w 0x1ef412884270ec2 0x227426c87db0fea 0x184e11e8e9a84a3 0x21c3ee88b10f71) (w 0x18fc2dc823d0c26 0x227477b84a904a2 0x263c260840107f6 0x17a43d6815b09b2)) (q (w 0x17a62308a0c84a3 0x2b6c309c3630305 0x94415689990bd2 0x131412b88431726) (w 0x56e3f4815b09b2 0x56c128c35b1085 0x25ec4e4415b898a 0x1fdc0a687f884af))) (q (q (w 0x11ac4bf472b8ffe 0x21e656c81a1102b 0x198246cc35f0c25 0x391a330c7db16e2) (w 0x141a4afc58d033a 0x6a62c683ad0352 0x1ffa4b2c58d18f9 0x21c60749a1958a)) (q (w 0x1fe45b88787049a 0x32a24ddc7db0f7a 0x1f0c3c689bd81c2 0xab42f48998937f) (w 0x272e25489dc8bd3 0x19143e884a90299 0x1f9a0a6c7d70fa6 0x56c395889f1826)))))) (q (q (q (q (q (w 0x1840a6835b0952 0x272a0a6c15b098a 0x1fcc0ad87ef0c8a 0x21ec3c0414d829a) (w 0x10041fb88ca82b7 0x22477785ba8e57 0x8dc0cd80091722 0x2e940c1826b1836)) (q (w 0x38843e1487b8b16 0xb8244fc8110fc2 0x1ef446089f7144e 0x1d84384865f0fea) (w 0x1b1444f87fd019a 0x21ec1ad80cd106e 0x133414482a90562 0x263c2288ad90bb2))) (q (q (w 0x1cac260844d08ae 0x53426281f91b56 0x53c1aa40cd9086 0x21c144822d03ae) (w 0x200c3e18ec3031e 0x227e181897c90f7 0x13024bec44d1b09 0x36ac77b897d1e02)) (q (w 0x352416f49cb829a 0x1ef43b0865f10b6 0x248c4a449dd8efe 0x197c4ee87dd0f72) (w 0x176414489498ec2 0x3c04260844d08ae 0x3343d689cb0032 0x5346d5837d1dee)))) (q (q (q (w 0x272e42184c506b6 0xd541af8549177d 0x35e443d49dd829e 0x1d8432f82df1aa2) (w 0x45243dc763114a 0x21ec17b8c9d02a6 0x22440c18d670062 0x174c2a981fd03e6)) (q (w 0x54e15482890da2 0x54c5b88c050fe9 0xa244a487610cbe 0x1ef432089dd0f5a) (w 0x2c54273415386fa 0x1c64285818f03ae 0x1f843ee87e50f72 0xdf43b0870902a6))) (q (q (w 0x130420083f70f5a 0x3bdc42184c512fa 0x3344e5814d1b56 0x1b1407e87da82a7) (w 0x54c00c837d106e 0x1314421835b019a 0x67c18c818282a7 0x26540c4897f091e)) (q (w 0x15c42a881fd115a 0x130420083f713ba 0x36ac77b84c512fa 0x2b62154c2ad029a) (w 0x34b243dc44d08ae 0xaa431f855108d6 0x2b6426083f70802 0x5346d5887b13da))))) (q (q (q (q (w 0x210c0668153055a 0x17743a387fe819b 0x1f0a0a9c89d12d6 0x26ea154c803031e) (w 0x227425481530912 0x17344b541538f5a 0x27d40a947478da2 0x1304421872b019a)) (q (w 0x53477b8dab12fa 0x200c33787c282a7 0x22b672587fe9123 0x54e262825102a5) (w 0x115c58889930c25 0x1cac2608ad7089a 0x1ef460187869293 0x2c444c98d209377))) (q (q (w 0x393a4e5c44d08ae 0x1ccc11e863d1166 0x10041fb855103ae 0x277644e89cb0982) (w 0x2c441408e5d0305 0x1ea422f85710802 0x277431f8b3515ae 0x13144a480190f5a)) (q (w 0x54c31f87cd1dee 0xa06030814d019a 0x130456b845712d5 0x22744dd44579dee) (w 0x115c39580190f5a 0x33403087cd0502 0x9440a9814d1b56 0x160c7814061898a)))) (q (q (q (w 0x54c68f8ce282a7 0x54e39585830e66 0x2cdc07a8eaf0aa5 0x260a128c1890e8e) (w 0x9442f48549029e 0x100477b84c50c82 0x13040a9872b07ee 0x3346d5806110f6)) (q (w 0x13dc757414f829a 0x15442b88d1f19ee 0x10041fb814f0c7e 0x334421887b0982) (w 0x32a2030c061029a 0x21c55d40cd9152 0x1e7452187f6829b 0x53e25487e911ce))) (q (q (w 0x3320a9c8f300c1 0x63c44f40cd81c2 0x21543fa88210d92 0x9463fc87fd0606) (w 0x1eb41a687bd11ce 0x1844be8c310986 0xa064c2814f02a6 0x30dc1f3827110c9)) (q (w 0x9c62b3894b1196 0xf9c02880570141 0x30e42a8817303a6 0x19ac0c1834f0032) (w 0xd841b28abd04e2 0xd344a584c3186e 0x18431f89850ace 0x213c375847480a3))))))) (q (q (q (q (q (q (w 0x21ac170818501b6 0xc0c1c386c50292 0x2af422882890ffa 0x18439584c3089a) (w 0x9443d64149930a 0x1443de88e70292 0x53c0a988430502 0x63c06640518fb6)) (q (w 0x1b144188e4e8293 0x210c1b38050829f 0x184421835d00c2 0x9460e48b1c80a3) (w 0x1fdc3fc8b510ee5 0x34fa138c7e90f3a 0x9c405489c3039e 0x12240c1817304a2))) (q (q (w 0x25ac1b283fb0806 0x136430a8b930986 0x17c44218d97194e 0xa060308051130a) (w 0x34fa1a6c4511395 0x115e0c1852718d6 0x73c260c0a904e1 0x5cc2918d3f0506)) (q (w 0x115c72b8b050507 0xd841b283fb0806 0x210c1a684c30c72 0xa06140806100a2) (w 0x1a1c4c9832d17f9 0x17c442182810912 0xa0a140c06100a2 0x118c2ea84d912be)))) (q (q (q (w 0x60c22b899308be 0xd841b283fb0806 0x17c41a684c30c72 0xd364c98bfc8507) (w 0xa0414184891caa 0x18402885f11086 0xa0e35486608503 0x1fd40c78a3511a9)) (q (w 0x115e35487bd0fb6 0x15262c185270b69 0xa0e28489c30505 0x73c054808708ad) (w 0x152412882831a7e 0x60c4c9848902e6 0xd841b283fb0806 0x26144be84c30c72))) (q (q (w 0x17c44218c310f5a 0x184028828102a6 0x264c22f888882a7 0xfdc2a88183069e) (w 0x130c31c836106ca 0xd32128c63f0be2 0x94422684511622 0x17c4421828102a6)) (q (w 0x210c1ae806100a2 0x184421836700c2 0x1904623825680a3 0xc8c0b984c082a7) (w 0x60c56481c9039e 0x18dc1b08365198e 0xfec32082ad00c2 0x54c43d84c30806))))) (q (q (q (q (w 0x95a0a9c0511086 0x210c0a9817389b2 0x18dc43c415380a2 0x54c0b9836117fa) (w 0xd9c028884300c2 0x32a20a9c0611086 0x1fe46b086c50ce2 0x123c0c480db0fb6)) (q (w 0x60a0b9c7ad0722 0x5cc18c8cdb0646 0x261447984c30e56 0x27d41b2887b055a) (w 0x144421815300c2 0x5ce030884306ce 0x26544bf819f02a9 0x15441b081fd0306))) (q (q (w 0x130c20083f70e56 0x1441b2887b11e6 0x5cc1b3863f00c2 0x54e03081531086) (w 0x1840a9835d1085 0x1a1c23082f082a7 0xab456c83651a3e 0x1440a988430be2)) (q (w 0xa24486405180c2 0x69c5e182f505ee 0x339416582f080c3 0x309c17941538306) (w 0x5ce31f81530332 0x1eb20c4c63f1a01 0x149c5ac4251846e 0xa0619585fe84af)))) (q (q (q (w 0x149c1988b5d04ad 0x60a141c93102fe 0x35343db4323854e 0xe460c786ae869b) (w 0x264a200c27515a9 0x28e43cb44038be6 0x32a2226c7cb0fa2 0x35bc75444518cc6)) (q (w 0x130600f81b288af 0x152660d8dad046d 0x154e0b088251a8d 0x4cc2b8c9a502c1) (w 0x17fe0eb88768bd3 0x23ba330ca7d0ce5 0x1ebc20746a9830a 0x1b262a28c268d5f))) (q (q (w 0xbdc11e8c530f59 0x1bae1c48d61070e 0x1882395c0db1479 0xbca3a3c31b191e) (w 0x1cd40c2867b0e56 0x1a760438bff0d3a 0x8ca395ce330711 0x1ebe0fb8141175e)) (q (w 0x14ba418c4a912a5 0x132c21d484397b2 0x21962c38b848877 0x2b5a09ec13d12b1) (w 0x16dc58f88798ae6 0x5f4293832515b6 0x1114059890e90f7 0x227e2c289b69113)))))) (q (q (q (q (q (w 0x158a479c575172d 0x145a2b1c1e1195e 0x22cc7414517837e 0x7e449d49498d9e) (w 0xf2c020493b8b16 0x12c637d84b09297 0x1d4237dc1e113cd 0x25f6189864b8c96)) (q (w 0x39324c2c08d1271 0x2ec1aa49b78112 0xaac68140bb8556 0x8d470e823a9377) (w 0x162c0fb82ed19ca 0x172c379849a9387 0x272e2bf82328de7 0x18824eec32505e1))) (q (q (w 0xb4416589370f52 0x2b6c0e08c6c941b 0x15344cd4a15864a 0x119402882f109b6) (w 0xb143108b35117a 0x1f340c187e90596 0x395c47984a91172 0x2fdc516889d0c76)) (q (w 0x1fe431f85b50a4e 0x286647387db0c9a 0x149c50c85fd03bd 0x239c31f85b90b6a) (w 0x1f6c32687f9113a 0x227450688e69433 0x5243fa4a0d9432 0xbcc28287bd16e2)))) (q (q (q (w 0x188c3c3846508c6 0x9ac0e487ad0032 0x18fc29385b70382 0x77c0a4c64d0ff2) (w 0x289e3ed88e7141a 0x1fdc4468d430819 0x2ea45cc89010cee 0x289c1ba8aa30f3a)) (q (w 0x1dcc26587e900f2 0x1fe431f85fb18ea 0x5240c184130c9a 0x2834473889d1432) (w 0x1cc4324a278fb6 0x1fdc2ae8abb0f5a 0x4a41ec84db0d62 0x35fc3e6879d0fd2))) (q (q (w 0x39141ba84a90f52 0x18ec107821506ca 0x28340a48183144e 0x1f6c32687f91432) (w 0x52644e88e70c7e 0x1fe42b98ad70b5d 0x52444e87db0c9a 0x22740a4863511ce)) (q (w 0x149c60885ba87b3 0xb2c31045af8c7e 0x1fe42b98d6b15ae 0x239c44e81490c9a) (w 0x12143114a0d8fb6 0x16ec2fd81c90742 0x28340c185270b5e 0x15d42b983d90c7e))))) (q (q (q (q (w 0x5243ed864d0ff2 0x2a20a4c8e7113a 0x202a054c2150432 0x39d42b243d9899e) (w 0x28360a486408b5f 0x28663fc864d0fb5 0x1fdc3fd86ad0f79 0x395c44e4a278fea)) (q (w 0x188251ac527145b 0x1f4a51cc99315be 0xcb43124a43852e 0x347c5134a579ad6) (w 0x2b5c25f855c944f 0x12a43f488e7113a 0x10b414d86f2897f 0x7940ee85ae885b))) (q (q (w 0x4d609a842c8abb 0x3140c1832510f9 0x227446885d50586 0xbdc513842d91ce) (w 0x164447386070c3e 0x1eb462385830b0a 0x1bce3e68a190b0e 0x21f64738c111459)) (q (w 0x239a513c2150de5 0x16943794a2d890a 0x227445c863b1856 0x12fc56745a59432) (w 0x239c44e85a515ae 0x28642c387ad0b06 0x21b43de45a58f9a 0x34e439c85bd0512)))) (q (q (q (w 0x186c1d087fb0ae6 0x17742fd85f10c2e 0x239c44e87cd0b4a 0x160c3fb85850fea) (w 0x286450685870f5a 0xe9448745a5945a 0x8ac27581e3010a 0x10a44598709044e)) (q (w 0x14ec4a187230e3a 0x244a042c4cf07ae 0x240db88770016 0x395c08d813f010e) (w 0x1fa445c83e10e9a 0x52414c828d010a 0x22741f685830fee 0x16143fa818f047a))) (q (q (w 0x2e50c85870f5a 0x8ac27584090a75 0x1cec459883b126a 0x63c00585c70e7e) (w 0x161c3d6886d0f7a 0x1fdc2c287f5099e 0x2e11e8a190b06 0xf5c3f488b90f65)) (q (w 0x1cec49a853b07a2 0x16f400582890b8e 0xe843fd8573099e 0x17ec2f886170c36) (w 0x239c44e81490bba 0x160c3fb85850fea 0x16945168a19141a 0x28642d5887c8017)))))))) (q (q (q (q (q (q (q (w 0x239c51a85bc810b 0x21443c86f39432 0x239c44e85a50016 0x1f32005ca19141a) (w 0x1bcc1d084b7097e 0x16f430b83c90c76 0x161c3d6858311ce 0x2c2ab89891432)) (q (w 0x289a25fc89d141a 0x21650c85ab010a 0x16960c782970e6d 0x7842d285370f79) (w 0x133c11e87ad0f9a 0x1dca29bc7f50ff6 0x22cc11485ab80f6 0xa2433585c70e7e))) (q (q (w 0x24ca379c23d1432 0xf443f48427090a 0x24542a08b890b8a 0x63c11386950e36) (w 0x524379886d0f7a 0x177411e85870f5a 0x1fec267861b0bfa 0x227425f80850be2)) (q (w 0x1fdc2c287f511ce 0x1bce50c8a0d0b06 0xa3439483ed15ad 0x133c2c886270b8e) (w 0x1eb40ed87f50ff6 0xd940c181b70f7a 0x17c430d85370de6 0x161c2c187f70bba)))) (q (q (q (w 0x2142fe8a190b0a 0x239c506800b097e 0x16ac115400b913a 0x9f4005873f1166) (w 0x1ef41b2818f0306 0x14dc11e87ad0fea 0x239c2fe85f10c36 0x12fc04285dd113a)) (q (w 0x16142c385830fee 0x107a005ca0d1432 0x1cfc459867b0b56 0x21b4144866b0b8e) (w 0x186c3fd84cf0016 0x2142ee85fd0be2 0x1fdc3d684bf047a 0x16142c185870fea))) (q (q (w 0x2864473889d141a 0x28642d68a0c8017 0x120463a40858016 0x107e0058a1911ce) (w 0x133c2e2881d0e7d 0x1fdc213811b0bba 0x2abc24f8b0d0c76 0x10841fe8ba90292)) (q (w 0x286461b8b0b0ff6 0x150225fc8e7113a 0xf5c0f0840d0e42 0x1f3457d87f7099e) (w 0x14de10f8a19113a 0x75c1448b3106a9 0x1c6c48a85410b8e 0x103437386e10cf6))))) (q (q (q (q (w 0x30e43fb84cf07ae 0x14dc31d85dd0c2e 0x1fd426d84bf0fd2 0x2c2c1fe87fb18ce) (w 0x21420f8c370842 0x104c50c88e7113a 0x21600583c30f52 0x216042841f0b55)) (q (w 0x9941358c6f0305 0x2864473889d0b66 0x14dc5f385b68a6f 0x161c20f842107fa) (w 0x1ea41e180850f5a 0x22744738a190016 0x2166d3877c8017 0x13621e1c77f1245))) (q (q (w 0x324c30e441f89da 0xf9a2d6ca050a6f 0x2c30e466b800e 0x1eb42d584be8dc3) (w 0x1fd42de85b70b0e 0x2c0c722821509b6 0x2c46d839b096e 0x31da25fc89d11ce)) (q (w 0x10b434346f38bf6 0x10b6473800b113a 0x3b72280c3a30a01 0x28640a4871d810e) (w 0xe842928b568e6f 0x286447384b70966 0x28f23a6c89d0016 0x11c406d84270cc2)))) (q (q (q (w 0x1fdc3fa84cf08ee 0x1fec0a488dd18ce 0x17741dd889d11b6 0x149420e87730c3a) (w 0x198600588e71432 0x17ec2ba84bf0741 0x2274573861d0306 0x286400588e715b6)) (q (w 0x1df62b38df4897f 0x18640c183651979 0xe842b98acf126e 0x146c64984331626) (w 0x2c56d874d097e 0x5244738a191b2e 0x19842de44bf913a 0x2b9c0c18575042a))) (q (q (w 0x2c56d84bf0a4a 0x12fe44e88e71432 0x46c23b88f70945 0x22340b2816301b6) (w 0x198639f873b0cf6 0x227461589930305 0x2c31082cb0016 0x1fd457b88228f67)) (q (w 0x5241b28a450306 0x239c50c800b113a 0x26a42f385c8903b 0x109c48f8c4c8bcf) (w 0x20740c185c5066a 0x179c14b87cd06ca 0x198425f87bd05ee 0x17740a4800b0e6e)))))) (q (q (q (q (q (w 0x1ecc2f887fb0bfa 0x12fe473889d0e9a 0x1df42138bd30fed 0x149464987f509b6) (w 0x198450c8623141e 0x17740a4800b0e6e 0x1d343d985f10ff6 0x12fe25f88e7113a)) (q (w 0x16144ff8af709b9 0x10422f3c52711b6 0x3841eb816511be 0xe8c3f487bd0fee) (w 0x17ec19a8a9d0f0e 0x52457b89930c46 0x236c56d84bf0e6e 0x239c0058a190a4e))) (q (q (w 0xdcc0c145fd913a 0xdce2fe889d06ea 0x14ec2a083ef0ab9 0x133c38d83a7026a) (w 0x1fec3398abb1482 0xf5c2168d370266 0xd843fb84d90f9a 0x189c0c08d6b18ca)) (q (w 0x1fa439b8591113a 0x146c3fa8373097e 0x18ea09ac8e71432 0x15d450486d10de6) (w 0x149428d81350306 0x2864005889d0292 0x4d625f85fd11ce 0x52452083a31539)))) (q (q (q (w 0x239c005813511b6 0x12fc1b98827113a 0x31a43fb41498e6e 0x17ec0a483d107ae) (w 0x2864005889d0c3a 0x4d425f87e911ce 0xbdc14b8b528293 0x18943c387bd0f9a)) (q (w 0x35ac52b8ae706c2 0x236c3fd81490306 0x239c005889d026a 0x239a09ac5fd0e6e) (w 0x240451c41498dc2 0x235c2c1849907a2 0x58c55d86730fee 0x5242928a97104e))) (q (q (w 0x239c50c800b113a 0x12a425f87e90e6e 0x4d444e8637026a 0x2c1c387da8017) (w 0x1e6c2a987ca826b 0x1e1c41386f08293 0xdce00587db0f7a 0x10b62a683f51449)) (q (w 0x1266192819918a9 0x8e2256c4ad1a1d 0x38ea25fc63f1186 0xb4450e45538c7e) (w 0x18fc0f8894e8abb 0x1576213855c8bfb 0x8d2312c00b0d31 0x33622d9c5b309e2))))) (q (q (q (q (w 0x25bc3b146618e86 0x1bce00588568dc3 0x16142dd47378cc6 0xb2c5af47438a3e) (w 0x1df61958e608e9b 0x1e6e2ac864513bd 0x53e126814f10a9 0x21543d9c0871c65)) (q (w 0x21e66ea8234903b 0x130611b84c10469 0xada43ec1ed042a 0x13c431142b7818a) (w 0x2e242e1849a913b 0xd7400545c387ae 0x23de16a8dcc91cf 0x243e6648b5b141d))) (q (q (w 0x16ea370c3d70dc1 0x2c3a8491f98ea 0x250e63a85bc9247 0x24424b7c3591839) (w 0xd2c023800d03ba 0x215c33189d102c6 0x1b62023c9d9112e 0x8324c4c417082a)) (q (w 0x135c069420d8392 0x127c0a184a09353 0x127e02982328287 0x54a4efc1991cad) (w 0x29bc17841538332 0x2c4ef881306a2 0x28360a983590fc2 0xbc41448df117e5)))) (q (q (q (w 0x240c367838705ee 0x136c76f87610c7a 0x2c3f08a0d1306 0x54c1ac821b041e) (w 0xee20a9c9df034e 0xbca4efc00b0642 0x2c1c34a0d82a6 0x309c0ef4a198fc2)) (q (w 0x17a50ec2cb046a 0x20dc3628a190642 0x286650e863f05ee 0x2864005835d13bd) (w 0x31541ac8d2e93bf 0xee61ae83b89433 0xa8c4618a1900be 0x281e0a98a0702a6))) (q (q (w 0x1f8250cc3f10e51 0xbdc5038a1d9246 0x54e0a982f5141a 0x281e18e82f71439) (w 0x7dc619805306a9 0xb2c5038182941b 0x281c0f689de940f 0xbbc175c15305d6)) (q (w 0x281e00589d093bf 0x46c4ef819919b2 0x277e0a980db06aa 0x1eba1dcc3b908a9) (w 0x23e41f4823d00e6 0xd9c5038e730d32 0x240c2e58bf3084e 0x133c0a980db0ec2))))))) (q (q (q (q (q (q (w 0x203c2c588091006 0x16341dc87e10016 0xab41a882890c7e 0x222c3f0435193be) (w 0x1cc11e88c30016 0xbb41a8823b046a 0x54c06d89df0546 0x28c427b800886a3)) (q (w 0xd440fb834f05d6 0x2d9426c899886a3 0x7dc0fc8ac9034e 0x115600588f88773) (w 0x60a27bc99502a5 0x277e2bf888b85a2 0x1fba503c00b13b1 0x31543d18e2d14a2))) (q (q (w 0x230c1ad881319ce 0x245437b8a0706ba 0x202426785c70e7a 0x13dc40184db1a0a) (w 0xbbc1518289101e 0xbac5648bdf0bba 0x2bd4233895e8e7b 0x312c0838170901f)) (q (w 0x1cc044845506b6 0x188430f81cd0466 0x54c06d880f0e7a 0xbac1a884f703ee) (w 0x85400587aa820f 0x36c0838ce506b2 0xbbc27b81f702a6 0x224422410785d6)))) (q (q (q (w 0x2c0a984f701b6 0x58418f88128e7b 0xb443d1818306ca 0x202408d81390fde) (w 0x162c1aa87af0afe 0xd4417580db046e 0x54c17684f703ee 0x54e39e81070332)) (q (w 0xbac0a9821513bd 0x54e083819906a2 0x6640a9835913bd 0x41e1758351020e) (w 0x54e3ea83030f91 0xbae3f781330fa5 0xb8218fc3f30ac1 0x26c21a8c7bd1182))) (q (q (w 0xdf227bc21b0c72 0x23d22bfc00b06de 0x279a39ec17d0aea 0x278c1c947a3852e) (w 0x226415c47ab8642 0x4846ce8348901f 0x26c6213849a908b 0x39403f80ff0691)) (q (w 0x199433d89d102c6 0x277e1c1800b0c7a 0x38fa4f1c15f0691 0x278c4e8885b1b16) (w 0x2c31e866501fe 0x82c18f49e38706 0x18961c18624863f 0x38c4ef8179008d))))) (q (q (q (q (w 0x2c31e867b02c2 0x6ec1c341798706 0xfa24efc3830016 0x1d3e003813f0e9e) (w 0x102a019c0330229 0x303a205cddf039a 0x26c08949e78602 0x15c65b409b822a)) (q (w 0x33545e080a2943b 0x36c45688f8944f 0xab4689835d00e6 0x2b724cec2a3133a) (w 0x398a516c99d0016 0x345c297839d0792 0x306a518c2a3055a 0x28d61518d711756))) (q (q (w 0x2bf24cec99d08a9 0x2c7354a39899e 0x295e6898d6e9483 0x3b5252cc00b1801) (w 0x22b46004a5f81ea 0x29d61ae88ac94df 0x60a411c8230fe9 0x395a4aac52712aa)) (q (w 0x28e43ba4a7d82fa 0x115403b87770ef6 0x1156498800b04fa 0xfc2b9841b0b79) (w 0x7541e5810912c2 0x9ac22a87ac807f 0x2b6c30f85dd007e 0xa2453e81830a4e)))) (q (q (q (w 0xbb406d82a3055a 0xfe1748a5f0006 0x2fba084c1f71469 0x137401f83cb8b0a) (w 0x283a01fc2ed055a 0x2ba426d83e3167a 0xfc0fe86b10ace 0xfe1748a5f055a)) (q (w 0x295c20dca410f59 0x297c1768109121e 0xa8c17482ad007e 0x1fe44d08eb8807f) (w 0xf82084c00b0fb6 0x188c30f8ad717be 0x1ebc10a8183039a 0xa8c15684cb145a))) (q (q (w 0x9c21f0c2e914be 0x7341348d1706ce 0xfc15682150306 0x7dc11982a305d2) (w 0xf861f082ed14be 0x36c1f080731339 0x11bc4af84da87c3 0xab461889c31a0a)) (q (w 0x1eb41f08a5f05da 0xf8406d8a6e87c3 0x11bc2834455807e 0x204c12687e68ef7) (w 0x243e1f18ae88f5f 0x32a43388aab0fb5 0x11541ae87f90016 0xfe01f83e101b6)))))) (q (q (q (q (q (w 0xf8665488df1ab5 0x23fa22acc090ff1 0x2c3a09cc1410272 0x345a46fc63f03fa) (w 0x37c24b0c3250a4e 0x1cd4084499d9a1a 0x283e2788d169387 0xc944b0899d05e5)) (q (w 0xfc15182ad0306 0xab42658ec88547 0x3b7a4b0c35b06ba 0xa8c4b0499d83f2) (w 0x1ec24b0c35906ba 0x11944f447b186ae 0xd641788cd7038e 0x28b619089611902))) (q (q (w 0x1ec41ae837d1d31 0xbc41778359145a 0x1423dac7b512c2 0x31524b0c63f1442) (w 0x28b61338199063a 0x215a51ac63f1271 0x84c65f4a4186fa 0x5c252bc4bf046e)) (q (w 0x1fe252fc09d0daa 0xa2452f85b90eca 0x19cc33188970572 0x1ffc3ce80730c52) (w 0xdb41c9821b1272 0x98431f832106de 0x39623b2c7b50f9a 0xdb43ce893900e6)))) (q (q (q (w 0x238c3da87cd0c7e 0xdb43ce4a5f8eca 0x19cc38d8b8894df 0x60431f8a5694fb) (w 0xf5c3714a5784c2 0x349c3e64a8b8fee 0x1fa452b80730f6a 0x1d9452f84cb0afe)) (q (w 0xdf42568ec88ecb 0xbc426587e90b3e 0xb1416887ff0f3a 0xc5c3e6836b06d2) (w 0x1d943da8a2d0306 0x1dcc03b89208ecb 0x174516c7f70f9a 0x71c30f8d110b9e))) (q (q (w 0x27741798289030a 0xc843da87650f5a 0x2174514877294af 0x119456d88ad06fe) (w 0x353a514c7b50306 0x1fa43b981d71032 0x15ec66687cd0ff2 0x1ed43b287ad0c7e)) (q (w 0xdfc42e8a5710f6 0x70430f8d110b9e 0x28a44ee82f3038e 0x60c3da863f0996) (w 0x31b4748457b8642 0x15ec19087b50306 0x165c5f5873e93bb 0x208c2e381e11bae))))) (q (q (q (q (w 0x1fd43fd87f70e72 0x1d943d687cd0ff2 0x11944ba82890f6a 0x177431a8b4d00ba) (w 0x27740cf8c591baa 0x15ec4988e91014a 0xc843da87650306 0x4cc7098348814b)) (q (w 0x1eb43e684cb0fd2 0x283a2bdc7b50eca 0x1d743fb805d11a6 0x4844e08673112e) (w 0x1e741b7820f0436 0x1ed43e687ad06da 0xbbc3b2817d13de 0x15ec14482f101b6))) (q (q (w 0x1f32052c321014a 0x1f322bdc0871cb6 0xbc2017c7ad005e 0xba2cbc0db1b5e) (w 0x1ed43b280a511c6 0x15fe2bf8856805f 0xbbc3fb81c71871 0xd241a5828903c2)) (q (w 0x337c0c18ab5124a 0x4cc017827f0afe 0x383433988970cc6 0x1f3405284cb0fd2) (w 0x1ce63da87650f5a 0x223c0b883711481 0x3834331802f0306 0x1f3400c84cb0fd2)))) (q (q (q (w 0x1d943d680a50e72 0x3834331857f0f6a 0x1eb405284cb0fd2 0xbe3b287b50f9a) (w 0x1fdc0438ab31c19 0x1ed43d687cd0fd2 0x15fe01783170eca 0x127239cc36b005d)) (q (w 0x332422b449d82fe 0xc5e18b817f093a 0x1d943da8c950f99 0xb4418b837d0fd2) (w 0x15fc39c8765005e 0x115e168802e862f 0x1f3218bc4cb062d 0xdac456449d8a42))) (q (q (w 0x1f7a290c317005e 0x166c3d7824d0ab2 0x334a2bfc00b0b46 0x22de2c688b719fe) (w 0x103a4bac2630f59 0xed428b49dd8832 0x145e18d8d44876b 0x33923d5c35d0f55)) (q (w 0xbcc17883590332 0x60c0cc8852941f 0x1fe440c88ee9453 0x295410a832291df) (w 0x32041908c870726 0x203e40789c09483 0x36843be8a111901 0x39140c149c1854e))))))))) (q (q (q (q (q (q (q (q (w 0xdf402f4a1193de 0x223e4478d3a94af 0x2742074c12101d1 0x1ec417745978b2e) (w 0xc841ac8a0f007e 0xfe01f82f2941f 0x7252fc3211902 0x83c05d401d803e)) (q (w 0x260c1078d2a952f 0x2a5c10089989537 0x2fe00380bb017e 0xab41788a9b05e9) (w 0x32427c81548403 0x2fc17a82010186 0x1f8a05fc2ad000a 0x2c3ef87dd1472))) (q (q (w 0x2b1c48489a689f3 0xfc17747e39172 0x20244a18776807f 0xfa3bbc24d0496) (w 0x1362484c19f064a 0x250e5dc8439181a 0x28e62fb84370bb1 0x1c0a290c5210015)) (q (w 0x132c53447038b0e 0x2a5e2f885d494d3 0x399254dc5891849 0x12dc5634a9d8b0a) (w 0x10ee002843a954f 0x2a555c64d1ac1 0x16345c3488f911e 0x12561cd84949567)))) (q (q (q (w 0x29024cec21b1339 0xf7c4e34a418f56 0x2ad61988e3c938f 0x18ca270c48909c1) (w 0x191433346339d12 0x15262c385488ccf 0x16ca301c0c50c05 0xe7401d45b38b0a)) (q (w 0x2aee2c38ee68077 0x158a326c64d0dd5 0x8f43bb45638412 0x1dde4cd87e88dd7) (w 0x266e1c1800b0711 0x2b0e0b286710d8a 0xbcc281846713d1 0x140e29181a1064a))) (q (q (w 0x2b560fc858b046d 0x27c255ac17d1569 0x2c62d46498c92 0x2b662c18ec693e3) (w 0x1d52321c6431531 0x1c1ff46478c8e 0xee20e803a87ff 0x157a20ec5851aa5)) (q (w 0x2c38c455f8c8a 0x1dc125872a8e33 0x1cae2448cf080ef 0x2c7a3aac087059d) (w 0x1cc4a04a998a36 0x2b6e0a08dce9283 0x1afa56ec5cd08e1 0x1e74094834b12da))))) (q (q (q (q (w 0xd741b887cd093a 0x295c4fa8d970f5a 0xf3a4b6c7e9062e 0x118423685a7038a) (w 0x190452a85290c02 0x269c3f184331912 0xe341ae8a45154e 0xdac1b78183111e)) (q (w 0x13644fd852111c6 0x238c1b8835d148a 0x148447189f50a42 0x180639c805e8b4f) (w 0x132c52b45a78b4e 0x19cc69b45a78b4e 0x3b2404382a714ba 0x1ffc3e687e90252))) (q (q (w 0x1eb41b488ff0f3a 0x295c3da802f0eca 0x25b4471473986fa 0x169e2d387390c02) (w 0x180239cc3171b2d 0x132c262460191c6 0x17c01783690c02 0x295a262c5a711c6)) (q (w 0x1806262831706d6 0x131418b835d14ad 0x295c30088ea8fc7 0x1fa2300c4c5062e) (w 0xac27346ab8d56 0x133c093878707aa 0x1fec1a58a83081a 0x1c2433186e501b6)))) (q (q (q (w 0xbc42eb88970cda 0xa2434a86970d36 0x61403d8a2d045a 0xf1c63a81d50ee6) (w 0x22e429485bd0826 0x18dc3ce86ab0966 0xc7413d837109ee 0x136424e87f70c02)) (q (w 0x1eb43f189f50f9a 0x291444787f50e72 0x131418b805f14ae 0xae3fe85a70952) (w 0x1cc04389cd0f59 0xbbc06d86a880bf 0x6643d6412785e2 0x6140c1822b063b))) (q (q (w 0x148c69f8098893b 0x244204cc02b0642 0xa6c02184e9074e 0x242cc82070522) (w 0x8c0c2849d0ff6 0xbc417787f51baa 0xa240db80991a12 0xdbc1a4834b0306)) (q (w 0x22b4015832106d6 0x225c38488a50f9a 0x48433986750cee 0xa6e53a87cd0c52) (w 0xbca24ec2d11465 0x66406484b39b86 0x1eb43b98b67062a 0xac190808700f2)))))) (q (q (q (q (q (w 0x1ffc1b78aff00e6 0xd743ff44c58c8a 0x191414d84c50b33 0xc540cc84b28537) (w 0x314c0c184b389b2 0x1eb4618826d06d6 0x1e43bc836f010e 0xac190852106ba)) (q (w 0x60c04c84b2898b 0xac190836f1862 0x282458080508967 0xf242c78dc30a86) (w 0x325c3438d3f0c82 0x264015832105e6 0x2654717890e8793 0x322406d802b15ae))) (q (q (w 0x18d44f486410b1e 0x61462c8dd5038e 0x1eb426283210792 0x60c04c85210966) (w 0xdac1b7829b0056 0x1e7204cc8ad06ba 0x264456829b86e2 0x1a3c14786548133)) (q (w 0xd2402781e91596 0x96c12a85590696 0x225c47e8bff0b36 0x287c3398677074e) (w 0x1cc420c8a2f14ca 0x7a60d08cd8809f 0x2f7205fc0bf0c81 0x1eb212ac7731032)))) (q (q (q (w 0xd741b880990af6 0xdac1ae80a50966 0x12b4537425b8056 0x5f45098b170f9a) (w 0x26412d87ff0302 0x37c2147c02b0642 0xac19089ef0646 0x3a841bf43c984b6)) (q (w 0xe4c00480bf0f9a 0x7040cf8a13014a 0xc8414783c902fe 0x2fe04c825b0056) (w 0xbc426c85471695 0xabc4fe843f0c82 0x5fc0cf8a130012 0xc8462c825b08ae))) (q (q (w 0xae43ce428f8056 0x229444b825502da 0x9564c38d5913b2 0xf241448a310f9a) (w 0x2fc3f4828f13de 0x1fe40158321030a 0x26412d87ad0ffe 0x1eb40158321067a)) (q (w 0x5b452040bf8132 0x280c3fb80970ee6 0x21143ce8369014a 0xa243e680db010e) (w 0xc846408a5f05e6 0x1eb43ff87f90056 0x60a147c0bf04b6 0xaac15287cd04aa))))) (q (q (q (q (w 0x1eb43ff87f90512 0xc840c2825b0132 0x6ac0048e6d0056 0x1eb405f828f0342) (w 0x2fe04c802b0642 0x95605f87651861 0xc541648bed0e8d 0x329c12d83211d4a)) (q (w 0x297c64080bf0eca 0x230c60a428f8056 0x297c1908cc104aa 0x1d94653828f1382) (w 0x2f4004802b017e 0xac1908c8105e6 0xac1908d8684ab 0x136412a81a50012))) (q (q (w 0xa3e05f8765194e 0x284c152c2d118b1 0x2fc3b28ca7051e 0xac190825b04aa) (w 0x2fe05f87651862 0x16456b8c6317c1 0x32141f28a69024e 0x34a428487e90c3e)) (q (w 0x30c43d688190d3a 0x2fc04c802b0642 0x1dcc03c87f91812 0x36c4218cca824f) (w 0xc84752817f11f2 0x95612d80990056 0x46c0998d550fd1 0x96c3ff8509009e)))) (q (q (q (w 0x298a027c0990ff2 0xa3e3f48d430266 0x265c17688c3093d 0x10e402c8bb9176e) (w 0x13c6428ad7051e 0x13643fb80970f5a 0x1e412a89c1024e 0x1dcc3e687f51812)) (q (w 0x96c01587f90ffe 0x2f3a027c0bf0006 0x1d944e082d10b3e 0xc015804f005e) (w 0x552027c0bf000e 0x21c50988ef01b6 0xc12d87ad05a2 0xfc62c8185017e))) (q (q (w 0x1660158321009e 0x16404bc3590f61 0xac190804f007e 0x19cc13c87e8809f) (w 0x2754654811b0282 0x19040aa858f01b6 0x1ffc3ce8a130546 0x1eb40d8817f02fa)) (q (w 0x2fc001825b0132 0x5b43da8321007e 0x25c027802b0f56 0x1660158321007e) (w 0x1ea44258a6908b1 0x289c642894b0146 0x60c2f9823100ca 0x6641688ea5116a))))))) (q (q (q (q (q (q (w 0x164001825b18b2 0x5bc0b680bf0112 0xac190826d0726 0x7bc1bf4065809e) (w 0x5b40328e050466 0xc8413680890726 0x13c05f825b0056 0x203c3ce406580b2)) (q (w 0x290414480db02da 0xac1908c8105e6 0x21741bf40978f9a 0x25c0d8817f02fa) (w 0xac027805900ca 0x13e05f800304b6 0x1660158a5f012d 0x3ec70280a51405))) (q (q (w 0x1fe43ff80591032 0x297c027825b0f5a 0x1d9465340598056 0x127202cc04f00b2) (w 0xbc4501802f08ca 0x19cc44b82b90512 0x1e743e680870c52 0xac19081a1171e)) (q (w 0x13c02c81a70f5a 0x12bc2e082be805f 0x25444a9862d024a 0x1c6c45d875d1bd6) (w 0x1a546f14065912e 0x2b143fb81e100ca 0x1f345c7879d005e 0x614015860705a6)))) (q (q (q (w 0x1eb43ff87f90342 0x2640278059034e 0x7a402c402f84b6 0x2bca017c02f009e) (w 0x35b411e8c1d1852 0x2c8c30f845308c2 0x27d467c821f0c66 0x36c01f8185062e)) (q (w 0x24c41ac82a305e2 0x13e0158321005e 0x1eb202cca0f0055 0x2a62027c059009e) (w 0x27d401740599c8a 0x136423085da80cb 0x1d345088d110e3e 0xbc40118b23190a))) (q (q (w 0xac190802f1262 0x1fdc6db87cc8047 0x61410f80230512 0xbc18b8065009e) (w 0xbc18b89f48047 0x145c2338ab680cb 0x21b470f85851d12 0x60c015832105e2)) (q (w 0x25e017827504f6 0x14243fa882309cd 0xb2466587fb1992 0x19404b82ed0646) (w 0x1ec11586970e12 0x61410f83210ee6 0x9ec0c1827f047a 0xac011802f04ea))))) (q (q (q (q (w 0x19622886be8047 0x36c64082891bd6 0x13c3e6832105e6 0x1fda011c0230056) (w 0xbc18b802313ea 0x8c39c87ac8047 0x161402c4023805e 0xbe03283488057)) (q (w 0x36c0178e390ed9 0x46c74681b105e6 0x2c265817702ba 0x1f6c00c89ef0512) (w 0x1ccc017c7ad0046 0x6406a8c750742 0x16e410c85f30c82 0xabc1bd821b042a))) (q (q (w 0x5f44f78181197a 0x1752027c0231c8a 0x1b94206405988be 0x1544240884a80cb) (w 0x2fa204bc05909b2 0x1fda04cc6b70d8a 0x26604c87cd1bd6 0x16e410780970c81)) (q (w 0x60465e821b042a 0x13c3108e4502fa 0x208c385404f8a4a 0x2c04bc7f50ff6) (w 0x2c5c01f81850046 0x136c4aa817d1c8a 0x5f40c0804f162e 0x1f32027c5091c8a)))) (q (q (q (w 0x2c5c3d687f71bae 0x27bc14480230016 0x13c2c18e4502fa 0xfc0c280968147) (w 0x13c2c180a3197a 0x604011800b0a12 0x1f6a027ce4502fa 0x8c0058c750132)) (q (w 0x188c22985bd0512 0x86c10a85b70b06 0x2c5c4f7861f0f5a 0x39140c0804f1a2e) (w 0x22e4028404f82fa 0x32f469f8a090a4a 0x5f40c0804f06ca 0x162027c21b1c8a))) (q (q (w 0x3914425855109b2 0x365c2db8617041e 0x86c10a85870b72 0x17640448e9c80b3) (w 0x16e402c844b186e 0x8542c385b70c2e 0xa3c3b940598436 0x306c0d28058812f)) (q (w 0x854027820f10ca 0x26663a808c80b3 0x28e23a82ed0bb5 0x69431085f30131) (w 0x28c2358c90814b 0x21d426c86211b2e 0x391402c886f014a 0x83c4328c1b034a)))))) (q (q (q (q (q (w 0x86c02785870b72 0x33fc0044059842a 0x161c02c82ad1376 0x8541078c1b034a) (w 0x5dc037404f809e 0x225c5e2834a80b3 0x1f62051c1630ce6 0x29600587ed1d8a)) (q (w 0x21c05281330145 0x2fe1ee85d8814b 0x1a2a07dc5f31ccd 0x229c00881970ca6) (w 0x32a40b182eb0156 0x2aac75a41258ce2 0x19c444b86c50696 0x1f3469a8d370ce6))) (q (q (w 0x113469a80a2824f 0x34da051c4cb11fe 0x132c47f844d0e6e 0xc4c3c541e98046) (w 0x78417b86871016 0x1b341a5838708ca 0x1b1401187db0a42 0x19cc3388663112e)) (q (w 0x132c3e68d351a6e 0x13620f4c7ad03d2 0x8f417b85db18a6 0xe241c3828908d6) (w 0x1f6c29083490d9a 0x19c433188970d8a 0x1f3469a8d370ce6 0x8660f484cb0046)))) (q (q (q (w 0x155c63383850fe1 0x18c411e8a5d09b2 0xe241c382891686 0x22ec36283491dc6) (w 0x19cc338889711ae 0x2c2268d351a6e 0x8c3bb42318706 0x113412ac8ff0fb6)) (q (w 0x8c647f823104b7 0x9e6621892f1275 0x315c0c1851f1565 0x26a46bb8bbe851f) (w 0x3b640f8899d185e 0xa8e26b828f0306 0xe82155c6c90b6d 0x1542b98867157a))) (q (q (w 0x1c7c1d483ad1966 0x9ac474819d0b6e 0x310a15fc63f0a3e 0x3a8c2da42c991be) (w 0xfe42b4842d0b72 0x1a7c07e825e862b 0x2ecc1a081eb0d12 0x81c4d480070086)) (q (w 0x22cc116822b03ae 0x21c20786e70d9e 0x1d0c2098421012a 0x20b40c281c10746) (w 0x6dc28f89d71536 0x15ac00c87ad0306 0xdf41ce8591051e 0x14d421a86151676))))) (q (q (q (q (w 0x18fc1cf84cb144a 0x132c512861517ca 0x11d207ec63f073e 0x24bc1d782371d32) (w 0x85c10980d30006 0x185459d837d0b02 0xe7c2658a25086a 0x2aa41ce80fd0c7e)) (q (w 0xebc73584748427 0xdf406982178006 0x85c0ff428f8996 0x85e10f837d051e) (w 0xba4147c02108e9 0x1c0c11c8c550012 0x85c3d6826b0332 0x10d459d8615055a))) (q (q (w 0xe7451f80fd0c06 0x84c2b581831552 0x132c31f839f144a 0x1e1407087ba842f) (w 0xebc07b8474862f 0x641a780d30006 0x60c10b8bb304f2 0x3f430182130ad6)) (q (w 0xe74265863f144a 0x10d451f8aa9073e 0x1e1c37e87fc81fb 0x45210bc7bd0427) (w 0x6c0108027108e 0xd4200dc0ef08ea 0xdf431e86b506b6 0x18bc28687f2804f)))) (q (q (q (w 0x11d406d802711fe 0x18fc00c801b075e 0x1bdc41b87530512 0x85c1be84cb10ae) (w 0x2cec1be82891766 0x10d42ea845b0bba 0x28fc301861501fa 0x1f32013caa9073a)) (q (w 0xdf4190c7e91b26 0x2cec01382ad0647 0x18542658a3f0512 0xcf66228ee2804f) (w 0xd463d6808703d1 0xe163c083130fa9 0x96e1c184cb04b5 0xdf451f82890641))) (q (q (w 0xc8630a84cb1676 0xafc1c4c79b0ff1 0x1bdc528879d0c26 0x1ef410988570032) (w 0xa243ff87f70fd2 0x17542ee8b3b06fa 0x9c26580fd086a 0x185451f8321055a)) (q (w 0xea45a28474804f 0x18fc2be83a10ba2 0x185c23a40fd92c2 0xd9450d42138baa) (w 0xb1c0ba8c211d62 0x184c0c489b706b2 0x60c00c80270c7e 0x2acc0e68b948313)))))))) (q (q (q (q (q (q (w 0xea64db82708643 0x624309899d1c8a 0x640fb83210306 0xac400484cb0c7e) (w 0x2c6b187da8313 0x58433886c506b2 0x132c0c18613104e 0x1ef40c4878701c2)) (q (w 0x7dc19043c9855a 0xb84359866314c2 0xf2401c87fd060e 0x240c4878701c2) (w 0xac415682890f7a 0xb864de87868313 0xb7418083590fb5 0x38417086750cbe))) (q (q (w 0x68c0c187bd0f0e 0x18fc1d68507030a 0x6240d480190f5a 0x26a20c4c289055a) (w 0x68e31f892d03e6 0x1fdc2af836311fd 0x68c3f487ff0ff2 0x46c1b286050a36)) (q (w 0x141c0e38183183e 0x175c23485dd09fa 0x132c31f81890bb6 0x83c2a94189804e) (w 0x238420b84d28347 0x1bd447e89350b36 0x350c2af849b0956 0x4cc0d18ac50fee)))) (q (q (q (w 0x1fa43e687ff0ff2 0x146c1d088ad07da 0x132c2df8aa111a2 0x109c0c484df004e) (w 0x60c28485d70bba 0x11a428384fd038e 0x25a0d1c63f0bb6 0x2124479841318ea)) (q (w 0x27620d4c63f0736 0xe8446b851d11c6 0x4cc6a181a90936 0x13f43f487cd0fee) (w 0x13f40e381830c7e 0x109c234863f0a0e 0xa8c74f41a98996 0x60c0d18bbf0352))) (q (q (w 0x11a427e8507038e 0x9c265863f0bb6 0x86c46941a38312 0x641a841a983ea) (w 0x202470a87d283eb 0x2943b642a38fde 0x92c15185b918ea 0x86c04388d5049a)) (q (w 0x1f6c0c28521042a 0x6ac00480270352 0x69c3d681a10306 0x10f415980230a0e) (w 0x132c0c481a308d2 0xbb407e40a58c7e 0x15d42bc856f0a66 0x7d20d4c17d0c7e))))) (q (q (q (q (w 0x83c10a88d31146 0x18fc2f881a906ea 0x186423782f28353 0x92e31f84ff0a0e) (w 0xa8e23184f50c45 0xa8c16ec21309f9 0x18fc12582ed05ce 0x1dec179424b8baa)) (q (w 0x6a40c180ed0342 0x9c31f824b0c0a 0x2942ea81a30312 0x92e47182168353) (w 0xb8669a89a51a6d 0x147c0e981150495 0x13fc2f882890306 0x21c69e87cc8643))) (q (q (w 0x83c10a82350f5a 0x5f41ba8533062a 0xe842f882890642 0xdbc19c4321957e) (w 0x118c19081d10306 0x132c31f84ff0a0e 0x2ecc05e80b9004e 0x17c40d181890352)) (q (w 0x3082190c0a50baa 0x24e219cc0ed11d6 0x60c0d688f30132 0x26428f8e7c8133) (w 0x26654f83a10ae6 0x92e0ce80190495 0x1dfc1c3881b1a6d 0x2343ed87cd0136)))) (q (q (q (w 0xce41b7893900e6 0xe6c1ba884908c6 0x60c0d68c2f01fa 0xc8404c88e30496) (w 0x9c265863f0be2 0x1c00285d50512 0x6a45d980bd0172 0x2660d18189014a)) (q (w 0x96a04dc63f05b9 0x24e41b6807311fe 0x157a07ec4cb0c7e 0x1f443e987970246) (w 0xcda091c7cb0fae 0x2932125c1ad01fa 0x23fc0918d35121a 0x5a44c242dd915a))) (q (q (w 0x92c57182dd164a 0x6b44b084cb0c7e 0x7c44d4424b85ee 0x92c2bb887085bb) (w 0x6b427a82a305ba 0x6b623184cb0c7e 0x247404682631bed 0x21c093424b8c7e)) (q (w 0x49e47f8123149a 0x23fc093808704b5 0x15fc4df41278996 0x1b9c36f867b0e5a) (w 0x29c2098087081e 0x5741b68177042a 0x24c020812700d6 0x258412580190f5a)))))) (w 0x83 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,1572993),(12,14966702233),(13,4827748339241574267973951735103623),(14,1094477526070321287),(17,1581239),(18,122060287918215),(19,1094498969231990964),(21,9298280541963484070064),(22,102266796662930),(23,2564889266259858006274731880548878214419841164),(25,65289410679054060817121415),(28,1121523315976691881),(29,72845750544066088493457553),(30,40047821160975727666214591715507044486),(31,1121499123901980838),(32,6957779324686928539278443250518358348594818806951866188001685275413381190),(35,38689574096640875436392466),(39,9187573055920308412589),(40,16309264602),(42,1071953480082833547),(44,4462635250373628241199814742769802),(46,8707921672963121168558),(47,1071985915743019023),(48,571983612963129092403693576218),(50,235850613473294),(55,544755278406032920444406988938),(56,435806883542358030672054009992),(59,576496489585655825),(66,9150233614644098236432),(71,11678122127),(72,1139544310682984601),(75,981863890785271867),(76,9335147003015245586612),(77,616567590331074663801366823062),(81,76170960716353116031016974),(82,8966158075596545614004),(84,936843840987472008),(90,34457448275268036261675048),(91,534854176828936409132123234440),(93,842273747041968275),(95,9003105598140916899991),(97,133605830647955),(100,16040878255),(101,95666102001689),(102,252231818856939545),(104,65288783476248604570755222),(105,8670987650769452613770),(115,1992356458997280227334),(116,2176931999321182937105),(118,1040455773703315625),(125,75264598429080764441837767),(126,623992510188396268224748298392),(127,17833685210871661313736710),(128,138555110105300),(131,1080966727188471920),(132,111230473644551600002105391),(135,55616380669045303061651592),(142,224852074258438),(145,5111761502069281994993903371780154),(146,4605430590794053445536702535317488009912369162),(154,21476409400),(155,102814874558598),(156,1135009920837574749),(157,1094495119531548811),(158,8080516178031825715357),(161,67103500542408130997485714),(163,119859250954395),(164,1288149352678916118),(166,481935743770812442),(167,508942495779250218),(169,9150449853946866901047),(170,73450729886136376067539078),(172,14832279698),(173,10552375363259330912270),(179,166577756618766),(185,67404514350054094482522262),(188,3947895998188907462682),(189,222104838832168),(196,8966158075596545417396),(209,8966158075596545360050),(212,8966158075596545384628),(214,6957799545880906669807544410713716109271423455138455525962061774744092722),(239,12081045672),(243,17531121683048928624328710),(244,4929204957030218927553231086354446),(250,73450877622220202200907932),(256,1094477526070411414),(262,101716906614955),(265,75264598438093461053292694),(267,1116992773347606578),(268,601709589481227896428629786638),(270,9187577560622870315190),(280,5111768931825728331543195963031566),(291,9664725018),(296,1071953479747092526),(298,76170960693818624951451707),(299,1121528812863496361),(301,5111746643463342229286691290185742),(312,1080992568060379280),(313,9335137998015349399721),(315,9187564047073665196177),(316,71939757254718454488228009),(320,1121515068766822581),(321,1121529364297031849),(322,10552406893410900901947),(323,8855301948225745158288),(325,1117012566838542363),(327,972892978300444807),(333,16980123676),(336,34456525915544701768908806),(338,9187559539074112331943),(340,8855473083357954695207),(341,4888650044971704627210636840263849),(347,1089987120515678387),(348,172627285393437),(351,73451135926201571731693737),(355,116560246309013),(356,623994324019996187069093732527),(359,211692274780913678),(368,981870484633501710),(373,1080983769819512859),(390,8781474434586324025495),(394,72846562340430665400033460),(395,981884784526180375),(396,133602945179801),(398,100616656707630),(399,33853944816850376856051752),(401,1135043460170465330),(413,1116998273120780440),(414,104581381609640745281486940),(422,569508639837186475852587991087),(424,601709589481227896429837779096),(441,981890284098125976),(445,138551351525532),(446,16913465473),(450,9150422813657874776121),(452,131949784891499),(456,31131869222130632009891854),(458,16040943662),(460,4206235996809310306322),(468,4868367635065304812899485573415051),(474,36271648864106050285371436),(476,73449143452635238231269527),(478,7416487435122425118868),(481,1116998272919207993),(485,1121528813870399654),(489,3357685765020355543046),(492,9150638968851158327395),(496,40686628233238),(500,8634076146023963771018),(503,1630361895557636173),(508,1071985919098724522),(511,8966189596942492098699),(512,75264524673627467636285613),(513,1121529912375287977),(517,1139543212648169641),(525,12886327447),(526,623997044324487282064853745838),(527,131407344902371),(529,16107839632),(530,1067475718978773158),(541,126458535534739),(543,1094498968963309715),(544,73148498588877945574670470),(554,16107307089),(577,1657393389933232205),(581,1139547609419407541),(582,136903761952921),(586,122059280818311),(588,9187482952041386860713),(600,15052962048396000591900),(604,121510733349021),(606,114852565094406983399596124),(607,8228117150570334437518),(608,71939572589096243238879400),(611,1094496769940324502),(624,9187433412444143427720),(635,15906717917),(636,73148646198845036336513074),(640,8781695141208056717351),(641,1121523315976364201),(656,14966775937),(664,5111781311226268831380319266767016),(667,9187577553475172237522),(676,72846377850447738093035690),(686,16308936787),(688,33853944816841031007174696),(689,7383589410300383460056998363914283),(696,32438411804694),(702,9335151511563212128460),(715,828762945340530714),(716,12953542780),(722,2353044271366085089298874074783786),(725,9664061455),(726,9187577559522486190290),(727,307042983687456023622700843014),(729,72846377854976078946623658),(737,896373164769245056595105497114),(755,9335174030110903435433),(756,50031738830870),(757,297140974715081595626671513649),(758,1288079524898250777),(766,1058470172212715693),(767,770141927713751054),(769,1035946674974253203),(773,623987673119892091971343695919),(777,102816418168989),(778,139104530219221),(786,532528),(788,157234122432526),(798,3539072),(801,563016481593196636),(803,68726725247041),(804,544997684231733304),(805,8120705080),(806,1441278886633414721),(807,213856219643910),(808,1292596318933803034),(809,216055242899462),(811,213308745809960),(812,222652312666118),(813,224851335921670),(814,224853617901608),(815,3449143),(816,869297544232173721),(817,3514655),(818,3547451),(819,4612194984015327617106),(820,1071984816164249615),(821,119860459298963),(823,576517380843626538),(824,3383583),(828,8590147598),(829,3547423),(830,216057524879400),(831,218256548134952),(832,220455571390504),(833,3187043),(834,3186983),(835,1139547611231617208),(836,3186987),(838,218258695880776),(841,4722659243236857823246),(844,8590467120),(849,3186995),(854,2434173912501107104681488659439663),(855,12323424959107881426958),(856,1139543212648317098),(858,3547447),(860,70372704010266),(864,13208332681418425950255),(865,1441220604597829680),(869,2176968032516785356826),(870,129361814882706616601763866),(871,3547457),(872,1035949974583132360),(873,1139547611231641817),(874,136901480038553),(875,8486322008206566809616),(876,224306009833544),(877,3318099),(878,58035302214915138551021623),(880,576520133112717354),(881,43985431379982),(882,3514703),(884,3187027),(885,584378429263391017159820189743),(887,8892402629997260972201),(888,576496490122526745),(889,3506368),(891,3514715),(893,4722848400468722704410),(895,8191340772507713495179),(896,1558304301049856059),(899,86447531024242070625108015),(900,3449191),(908,8486367065094702358570),(909,3416427),(910,16175054863),(911,9298244509318174343337),(912,2974031),(916,37480832969660159670714408),(917,1121529912576123015),(919,13651153631026661179442),(921,1085498366912733360),(923,2351296),(926,76473708761184222754242733),(929,1085494517749383337),(933,3449209),(935,8634076146022420430995),(936,8590467128),(938,25841342136342),(939,133605495578802),(941,13208413754460270542886),(942,1414189110826229786),(943,4722929492202868973616),(944,3440768),(945,3473536),(947,238052857880624),(948,8966135548799832473751),(958,1121529913448865973),(969,106115422888111),(970,1085473625149415592),(973,68727262290027),(977,4722884429266077171738),(980,14832836817),(983,9298239982621621100591),(985,21542330394),(1013,4612194984015327617050),(1034,8966122038550773293222),(1035,133605361385670),(1036,95667176218673),(1037,2629919),(1038,508942495779250202),(1039,2941231),(1040,136354877808745),(1041,128658296430691),(1042,157236270161942),(1043,14631010331),(1044,3088705),(1045,12482994203),(1047,14564294809),(1048,1711489362825191531),(1049,13873068499916429254744),(1050,1035947773545725979),(1051,3383424),(1052,563016481593032760),(1053,3481959),(1054,4722884455657577693222),(1055,824256599686439062),(1056,100617260703894),(1059,71937986182618902122774670),(1061,119311240405195),(1062,71334740879533037279838348),(1063,1058448728514674830),(1064,11142297321521979711530),(1065,71939720181063231424790694),(1066,1441214007528063023),(1067,3506304),(1068,2351232),(1069,576491542320398358),(1070,1121502421430018193),(1071,1094477526070509703),(1072,1094501715594895495),(1073,157236270161934),(1074,1085463729074946190),(1075,1094477525801844870),(1076,34456378341592113233592338),(1077,11437526296992653131814),(1081,1062978716488294539),(1083,216198623455821838),(1084,42041886288400677170076260665316991146),(1085,9187564047071719063721),(1086,71939572611617539910639784),(1087,8929066404873044705419),(1088,88521223381056),(1089,122055857741895),(1090,1044962122311065775),(1091,136904768422041),(1092,28110587807869520008265734),(1093,16443080872),(1094,3481935),(1096,72544035498877165318299690),(1097,1121528811319795872),(1098,106114617417881),(1099,3416379),(1100,2580767),(1101,10537107514),(1102,9187519005030346064039),(1103,1121528813870252208),(1104,3099395317540793450536),(1106,3481903),(1108,1292563883072208918),(1109,20871036942),(1110,16913399937),(1111,4722830383870988599310),(1112,4722830383871055749134),(1113,3547439),(1115,4685776416824698670783515229126811),(1116,139103053766856),(1117,3416445),(1118,136905573728409),(1119,9187573042176412975271),(1120,136352328237113),(1122,213310893555784),(1123,842267148361449518),(1124,8781708627814328426662),(1125,1062978718233223343),(1126,1139544862318485724),(1127,2176963526167573512214),(1128,1139547611231699122),(1130,4722659243236857790478),(1131,3416411),(1132,12550733981),(1133,1139547611231748312),(1134,1139543212648112304),(1135,76171182131347190804078731),(1136,13356005721448725102683),(1137,16644964481),(1138,9150404801458388541468),(1139,16980074625),(1142,106114953052284),(1144,72846562326922064265871494),(1145,1139543212849496237),(1146,74962293218737005958398120),(1147,59822521210098784730594229708680224808),(1148,8590114830),(1149,157244792987695),(1150,3481969),(1151,138553096110173),(1152,130857655943341),(1153,3449203),(1154,1035929631336022183),(1155,8486484158686758821927),(1156,1121499123834757255),(1157,4722659249284373151770),(1160,1918659564040838266886),(1161,32340684347767820887670790),(1162,3416435),(1163,11142315338119445266446),(1164,35063092001903540909523014),(1165,9150639008432972570679),(1166,71939720181062681064751242),(1167,8892402627796895400081),(1168,3947868971642804027406),(1169,12885434424),(1170,138550948733084),(1171,9150639005139001606187),(1172,3121467),(1173,136904768495769),(1174,1071985919098314891),(1176,139104932995265),(1177,9335052420824927125704),(1178,3481963),(1179,139104060407989),(1180,130853629173902),(1181,1058448728514699406),(1182,1414193508872806426),(1183,75264524642109965081100456),(1184,8781438401940410212367),(1185,73450877617734744179794070),(1186,8006792252681929171110),(1187,70372704010282),(1188,1072111387911986405949902807054),(1190,7416487435123968778406),(1191,1071985919098462378),(1195,133605361270938),(1196,6899906535768945041562),(1197,133605360877718),(1198,122059885191318),(1199,1121523314097250473),(1200,16309280989),(1201,1116998273120706712),(1202,1121523315976298665),(1203,9298280542513911234761),(1204,8634112159971199967296),(1205,9187577558973267247304),(1207,623994626362167588911788286128),(1208,1914056233065988110),(1209,136901547171993),(1210,97318390079534),(1211,106115221422129),(1212,106115020226720),(1213,16645005533),(1214,8120705049),(1215,1094477526070509718),(1216,136905573728361),(1217,1094477526070542490),(1220,224307956056145),(1221,1121530462131003561),(1222,9335110969269954388122),(1223,133605831188693),(1224,136905573867689),(1225,136905573990569),(1226,12282159242),(1227,999919527894032538),(1228,1094498968359362743),(1229,21475369008),(1231,32438948700174),(1232,138554573144173),(1233,1085473625417654417),(1234,157783878352922),(1235,8634076146574324023500),(1236,73450914551757489952866442),(1237,15906275496),(1238,15906316456),(1239,175930249584696),(1240,1558361475654434842),(1241,7505387856700126030729720984199195),(1242,13356005721448725102666),(1244,563012083009781840),(1246,157233854144537),(1249,130573286758385666797404207),(1250,8590319642),(1251,76473229078273864857125019),(1252,1099011914909311159),(1253,5050924178590775604089392517693582),(1255,70373710807054),(1256,8590147606),(1257,8590114833),(1258,8966176068551893532811),(1260,3408000),(1261,70372703944730),(1262,1504264402646474766),(1263,175926222921769),(1264,8486475166888049688710),(1265,160950038792278780000107315206),(1266,56221766037669437796352171),(1267,4722659247085215490062),(1269,544999334170386520),(1270,623996742240588306150480822446),(1272,73148646198845033249505318),(1273,4612231011162810408985),(1274,16175161566),(1275,13208413754460270772294),(1276,824256049930616982),(1278,116010826260627),(1279,9187550532427432263849),(1280,1121529913046130869),(1281,15772475614),(1282,1121530463808970968),(1283,3408064),(1284,1139547611231781084),(1285,7018491221147943374168108472688666),(1286,6899915547366716153995),(1290,9187564038825381863593),(1291,8670969634721743126733),(1292,37480832969659609914900520),(1293,9298276039463033012434),(1294,119860794843279),(1296,1949915),(1297,1441220608355999797),(1298,8781713157805590659276),(1300,589330187723301519778324537516),(1301,98417969029258),(1303,19193348113),(1306,122607291965582),(1307,8389140528),(1308,1139544311086096562),(1309,70374851567638),(1310,19193315345),(1311,133605831123122),(1313,8855274888140710928435),(1314,16175128798),(1315,76171219038350535755956428),(1316,2973824),(1317,1292583126337929242),(1318,623994323983066653078063677499),(1319,9187573055923462799573),(1320,1558314197728321565),(1321,172629432950834),(1324,12885286934),(1325,70373106712624),(1329,43985431379985),(1331,68727060914268),(1332,133605428519114),(1333,515041091275998237371667669128),(1334,70372435378201),(1336,136902151184556),(1337,68727597850716),(1338,131954348875905),(1339,8781442908838840983698),(1340,1666466560019808338),(1341,589328978649876424613101191302),(1342,1292591923504832554),(1343,70374851321870),(1344,8590147601),(1345,10552406893410900205585),(1346,8929174493463661822102),(1347,9335174027361318961352),(1348,1666466566462398514),(1349,1053892345952681998),(1350,9335146978823103701131),(1351,463043377573878745002741719054),(1352,1094496769939726471),(1353,9150584976239540486169),(1354,8781713157805590683853),(1355,1139547611231699154),(1358,9298244509318174482601),(1359,132506655146185),(1360,1121527164602958025),(1361,1085498367919333552),(1362,562985691509047338),(1363,9335169527061702992077),(1365,175929444278319),(1366,1378133375638200343),(1367,1085496717980950733),(1368,869295894897623197),(1370,1121528814339891369),(1372,1058470171944280203),(1373,72846414644858892733243558),(1374,139104530112690),(1375,1071983720075436198),(1376,8929066404872709161106),(1377,35737349308430),(1378,131957099831405),(1379,9335169527061703000269),(1380,1094477526137757862),(1381,32038452888361113923944458),(1382,16175194158),(1383,1139544862318362829),(1384,9335052420824926757018),(1385,9298244511517399384240),(1386,1058448728581857422),(1387,16711885004),(1388,9335137998015014060236),(1389,986391134678147211),(1390,9039999095636601012422),(1391,12416549032),(1392,1139541013624946888),(1393,1121523865061171353),(1394,75264155666690596819886233),(1396,1090000867967975594),(1397,576524531696156754),(1398,21543215118),(1399,1121529912375042229),(1402,1121523315305275561),(1404,65288783422205408773849233),(1405,9335137998015013798062),(1407,139101174333608),(1408,9335174031210750632136),(1412,1067475172176052429),(1415,9298240007917839073450),(1416,1121529911972421813),(1419,73450729886136926427529384),(1420,1121529913650503881),(1421,819738705199775883),(1423,623997044324505297010300420268),(1424,9335174029561080512725),(1426,5111711971772808855189187672096916),(1427,1121523865061097589),(1428,7121271971550816567440),(1431,13208413748962376736809),(1433,34456489031063754745643026),(1436,1121529913046376658),(1438,1139543212648243404),(1439,1085497268072095913),(1440,1094477525197996179),(1443,777520040665255826518918438959),(1447,9335174031760506552529),(1450,8486502188484740440214),(1456,1058442681200550027),(1457,931005870027791523546487750760),(1459,8781474434036165386382),(1460,227054520418318),(1462,1558304301117038618),(1463,224854087524358),(1464,119309225959481),(1466,1747432393037717551),(1467,222657211752454),(1468,1441222253865246745),(1469,1819489987075645487),(1470,102816485294234),(1472,1094503917571219669),(1473,475424591429361582716973351048),(1476,1630361895557619754),(1477,9003105606937009922230),(1478,9298276039463033053394),(1479,12953387165),(1480,1049465169229701254),(1481,1121529913046163637),(1484,157236269916174),(1485,16711884824),(1486,128105386942614),(1487,9335052420824927109274),(1489,1896072624640639014),(1491,13356577678601401155658),(1492,114912589840528),(1494,1135012671227568284),(1496,98416425255046),(1497,8966135548799832473746),(1498,14020102025498824892461),(1499,1035949974179987590),(1500,133605831172274),(1501,133605831172277),(1502,8966135553747634798738),(1503,9298276039463032750258),(1507,128655343083563),(1508,73147133372170714242826386),(1509,1135039063399309484),(1510,127007821758663),(1512,31131758528153741401669642),(1514,576487143736950822),(1515,11437499272096421175334),(1517,9003105606937009897652),(1521,71032730830600308289519770),(1528,8634058074443668545626),(1530,9335174031210079281335),(1532,1085496717980573866),(1533,9335174031210683580598),(1534,139100771745960),(1536,8590319638),(1539,126456051392551),(1540,9664602193),(1541,134156727894235),(1548,9298276039463032791218),(1549,1085464278964977830),(1550,76171219038350535755694252),(1551,102816283992218),(1553,8966189605742276296870),(1555,1071958427885191337),(1557,139104597278893),(1558,9335169526511208620205),(1559,1139539913509036205),(1560,15772401839),(1562,1099011915781652655),(1563,14295900304),(1564,1139543212648366256),(1565,1504261105521393678),(1566,8966153569792995516550),(1567,183631797108750),(1568,100617260753031),(1569,8670987648018593210506),(1571,16175194339),(1572,8486321992267675230262),(1575,8781442908838773792903),(1576,6494042137350181625991),(1578,8228076619823022727334),(1583,8781704123665549222057),(1584,13577348635934797389872),(1586,1139543212648267957),(1587,1121528814205984944),(1592,1121530463204679849),(1593,1053912687723634714),(1594,132505379938449),(1595,599232500440088166436014022856),(1596,13355929156955920621615),(1597,1094503917571219657),(1599,76171514199768713148104873),(1605,134704335896755),(1606,1135035757280059467),(1609,1049465171914457298),(1613,1139543212648317101),(1615,1071984816164249742),(1616,73146875099735434166681735),(1617,9187577554022981533865),(1618,8634098642579275219111),(1619,15503966383),(1620,19193520150),(1621,29058523162),(1622,106114214731921),(1623,175930249584688),(1624,13208386729564038815782),(1625,71939831077705953421156518),(1626,1071953480081793039),(1629,1035949970153324627),(1633,788225054022451334),(1634,71939794188743396533059756),(1635,9003105614086855344295),(1636,1121530463808970936),(1638,76171182144862937689718954),(1639,9150639029324163661929),(1640,869293696008708268),(1641,981870491076845706),(1642,128103306305670),(1643,106115422847144),(1644,12953542824),(1646,76171477315281164759933111),(1649,73450729886136926427553966),(1650,842273747646120104),(1651,1135041812513841332),(1652,9298249016208954138736),(1653,9150404784419448447030),(1655,113643749955257346237980728),(1657,9298212957725321977899),(1658,8670969634171383144587),(1659,1094477526137757831),(1660,6899911046515666509959),(1661,1139547609755197624),(1662,8633913996085943459883),(1663,8781492450084345192587),(1667,76171182144862937689759914),(1669,1040432681274720431),(1674,121510666264714),(1676,9298280542513239957673),(1677,11437499272096421175318),(1678,1022418831984132266),(1681,576524531696025650),(1682,824254950418882710),(1683,70374851567630),(1684,70374851567633),(1688,8892199934474763706503),(1689,828762948898177171),(1690,119857236893723),(1691,1288149350664855566),(1693,16980123816),(1694,70730203930465924903460878),(1695,1139547611231748280),(1696,8486484121854260568154),(1697,14630608971),(1701,3357573160184586780686),(1704,9150620988537844391975),(1706,133606300934298),(1707,133605361328329),(1709,183623408468015),(1710,1288061932712206361),(1711,8781447412438468468878),(1714,94911671576630320557309996),(1715,10268893322),(1718,26391433494550),(1720,1085468127255675049),(1721,10200997911),(1722,222654258888719),(1725,157233317101585),(1726,1085489568872742976),(1727,9335137999663945965744),(1728,6863017558368784269427),(1729,614090803816416128956676489358),(1732,1914089222441812010),(1733,213858971246598),(1734,10134487054),(1735,5111783787106347402141972267663531),(1736,563012083009732650),(1738,13355960682153648021546),(1739,16175055023),(1740,4827792911429812183138106617438374),(1741,869297543225475216),(1744,1121529912375124149),(1745,213858702778378),(1746,12416188481),(1747,66524816007216),(1748,576522879072682001),(1753,1085464278963937319),(1754,921139219441970303187357696050),(1755,481917599077490726),(1756,576523978181894170),(1757,97315369525304),(1758,9335137971074227364009),(1759,13872496542763753201720),(1760,13873054991866326212664),(1762,1418666321905950745),(1763,1094495118256455827),(1764,157233853874183),(1765,68727060570159),(1766,891425031574052344718489354278),(1768,767614100285683728870908674075),(1769,133605830836371),(1771,576519580135342127),(1772,9335174031210683621558),(1773,1121524414548639913),(1774,1085497268340654256),(1775,1139543212648169648),(1776,1139544312294162610),(1777,166029410254886),(1778,70370489188366),(1779,1071985917487882413),(1780,130304208887976),(1781,1414189110826254383),(1782,777460801234050365134383431720),(1783,4612203994514123972650),(1785,55617339787114704177422384),(1787,1071953480082890918),(1788,130853629173926),(1789,7583834159),(1790,1085494517279621265),(1791,576519582752784426),(1792,1010267275345448851108805279782),(1793,7261399777570449922909246547361830),(1796,8892402629994106716329),(1797,70374851567663),(1798,157236270161967),(1799,176477723648047),(1800,409860004905345066),(1802,58829979476015),(1803,133605830877331),(1805,130300718850140),(1809,626472924366146531820909822121),(1810,70376328011793),(1812,70373106638865),(1813,76169411027718040785748122),(1814,8634076146574324023435),(1818,34456525915544701768949770),(1824,9187573052623585460403),(1825,1139516270451359802),(1826,136905372786861),(1828,1425423),(1832,8781442908838840901771),(1833,8228072111824878878862),(1834,1139547609419391129),(1835,16980074664),(1839,576496489585786897),(1844,8781713157805120503947),(1847,134702188167317),(1848,698128315349139470),(1851,576519580135317530),(1853,990912328102002771),(1855,981886983817609243),(1856,76473450479737343095160976),(1858,101167351930931),(1859,1360181098864492558),(1861,119857237680263),(1862,119859250946183),(1863,837769592356388891),(1864,9335174016363987919017),(1865,1121528810715816089),(1866,136905372278937),(1873,128105185681579),(1875,108203104088588605979025455),(1878,157244793782286),(1883,128108541304966),(1885,93696215596106098189680687),(1886,1080995317913796655),(1887,8966171584196203208917),(1894,106114953052317),(1895,8486484144393913065499),(1896,15503966254),(1897,8670811988390934077609),(1898,842273747645841542),(1899,74962256293718159898509478),(1906,794833676403340975669575827482),(1914,576510784042360857),(1917,73448995856160250357997706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146c020820f1351 0xe8c0d684ff0a12 0x2a840c183a10136 0x2f404c8a1b0072) (w 0x1400380c30172 0x17542ee81a91766 0x6240d18289014a 0xe601384cb0c7e)) (q (w 0x14bc1cd821b1449 0x1ef2020c63f02fa 0x75c049c7f50cde 0x18fc3d68041199a) (w 0x10645680390996 0x1fbc3e98ef50f19 0x3bd43e640998f86 0x1fa43de87870137))) (q (q (w 0x22b4053c4cb014b 0x60c0f884c08173 0x132c16480b8824f 0x18fc7518d068173) (w 0x49e31f812682bb 0x6267378dd301ad 0x1f343b981331b51 0x22b43f487f91102)) (q (w 0x68e08b818902d2 0x2e46b381a9822a 0x132c164821d004e 0x49c0e381d300aa) (w 0x185c30c804102ba 0x10610e863f0072 0x2e631f820d1a0d 0x2e40aec8870149)))) (q (q (q (w 0x2e626582c9115a 0x132c16488ad02b9 0x574198837882bb 0xb2405c812702fa) (w 0x224205cc0390996 0xcc44568719029e 0x5f466681d705ee 0xd3c4f2415d8c7e)) (q (w 0x574311845f0bb6 0xe431f817d199a 0x60a05cc0b90f5a 0x2e40c1894f041e) (w 0x34a020c63f0082 0x2f6c46f82c91456 0x132c0208bbf0c0a 0x24240c14041804e))) (q (q (w 0x244f681f30173 0x237c15689c901a6 0x6b6011837882bb 0xe40208e1702ba) (w 0x2c3c10784cb004e 0x18ac3ff415d8c7e 0x74e45686731176 0x87669b8e7f02c5)) (q (w 0xb24125c5fd06f1 0x104011815d0996 0x576011824a8083 0x272400489090c09) (w 0x28ac2ed42a39c2e 0x2414047802908d6 0xd41d586230076 0xa8c01c83a115ae))))) (q (q (q (q (w 0x149c01380d303fe 0xc54512856b0306 0xd626580410c7e 0x23e21e82b10bb5) (w 0x2401a837d0125 0x7fc0eb82a3011e 0x60c01c802701a6 0x18fc18a8a250ad6)) (q (w 0xd602087ad0996 0x2f6c3028ab506f1 0xc54512856b0306 0x7f4013863f0082) (w 0x7f40d684cb006a 0xc54512856b006a 0x24e02084cb0c7e 0x24b401189d506f1))) (q (q (w 0x132c18a8a250ad6 0x34e01a863f0082 0xacc1ad88270dc5 0x21c2658bbf0676) (w 0x182c69a86e283fb 0x39040bb8355164a 0xf1c0ea81fd156a 0x21c01e84130b62)) (q (w 0x109c22f84690076 0x35449687ad12c2 0xe842948019000e 0x28942b58183004e) (w 0xf4402084cb062a 0x6d431f80930aaa 0xd4001803901a6 0x11d40e488f0807b)))) (q (q (q (w 0xf450d8ad70c46 0xe8429480d301ee 0x6401a8003000e 0x15ac0c18039004e) (w 0x10431f8315144a 0x2ad412540358996 0x9e40138bdb0c0a 0x28942b58183006a)) (q (w 0x18fc2658041062a 0xf413c815c807b 0x28942b58183006a 0x18fc02084cb062a) (w 0x18fc50a8c7e806b 0x1060e089f8807b 0x11ac0208b9d1839 0x5f431f803d1436))) (q (q (w 0x19dc47e8108807b 0x286c31185091952 0x36c232846b0f5a 0x18fc56482f31452) (w 0xd401e817d0046 0xa24191403d804e 0xc9466e8093977e 0x2664235815481a7)) (q (w 0xe40cf8199035a 0x20544cc410982fa 0x188c0e6803c82ab 0x11ac2ed8a1b05d2) (w 0xf6084802708ca 0x42401e80d305e5 0x2b14316403d8996 0x53c3638cf31176)))))) (q (q (q (q (q (w 0xd43ed87f91556 0x22069c5210046 0x1eb402a82390042 0x177430d847501a6) (w 0x9c31f85d51436 0xbcc17b81551c2e 0x22c02c82188043 0x8e4004814b00e6)) (q (w 0x2584265863f00aa 0x25244e140598046 0x8c04387f9049a 0x35402c87ad0fb6) (w 0x25ac19385090736 0xd401c80270c3a 0xbcc0118e170a42 0x5540108c8b08be))) (q (q (w 0xf3c426405985ea 0x80c10880170846 0x32cc1f580090116 0x6402a8239046a) (w 0x11a402c833f0a5a 0x132c31f802108be 0xd401c802712c2 0x55401e8e170046)) (q (w 0x32cc00c401785e6 0x8631f833f11ea 0x5dc0438b250145 0x2c9202cc02312c2) (w 0x5dc04381e91ce2 0x37dc3d687db04ee 0x60c010832701aa 0x9c4b0863f002e)))) (q (q (q (w 0x385c29080350072 0xbdc0aa803d0046 0x14c0a5401785e6 0xf40ef80168043) (w 0x5dc0a5806e802f 0x19e034806700d6 0x2b0c034c24d0ff1 0x2ec453587db00e6)) (q (w 0x8d41e287ad005e 0x13c10a820f0a5e 0xe44b0863f00ce 0x36c0aa80230996) (w 0xf40c18e1701aa 0x176c174862319aa 0x9c2358a1b08ca 0xbe00b80f501e2))) (q (q (w 0x13e48e81ef0475 0xbc1a8821900e6 0x55400b80f10306 0x5e01e80350c7e) (w 0xbe176846b0bb5 0x293469a8ee50715 0x219411b8123047a 0x8c0d2800903de)) (q (w 0x109c2ee82f706a2 0x176c2eb82f10306 0xf470b85210c7e 0x132c47f8017005e) (w 0x19e01a821900e6 0x117c64586210645 0x1ae17382890996 0x8f45268d351215))))) (q (q (q (q (w 0x330c43282370246 0x17741a88023034a 0xa2403585d50306 0x18fc10c807300ce) (w 0xf470b8521006a 0x19e26588ff002e 0x221c1e685d113c1 0xc9c27086d50912)) (q (w 0xbc01c80270c0a 0x1ae00b8019034a 0x27c72881ef0305 0x117c089811502ea) (w 0x175c2ea800905ce 0x19c00c81a500d6 0x8c013863f01ae 0x5c017803d1c2e))) (q (q (w 0xb9c45e832280cf 0x132c2eb828900d7 0x3adc23a406f802e 0x1b5424488870ba2) (w 0x6940378605064e 0xbc01c80270032 0x8449c406f802e 0x2240044021964a)) (q (w 0x69401081771272 0x93446a40218046 0x16413b80870ff2 0x1eb40d887db1d1a) (w 0x132c31f81830042 0x148401a803912c2 0x5c0c2803d0046 0x9c03780d500ce)))) (q (q (q (w 0x8626580931c2e 0x5147458cff0361 0xab410081830c26 0xf400b802f0042) (w 0xe4265863f1c2e 0x1fdc04b87cc802f 0x6cc00f89388043 0x5c01c863f035e)) (q (w 0x18fc027403d82fa 0x2ecc23581a8809f 0x181430c8617000e 0xf34013801717b6) (w 0x132c01c817d0a5e 0x3bc0d1803280b3 0x640278059011a 0x185c01e80350996))) (q (q (w 0x5c5ed86050c32 0x5f429783cd004e 0x26e43c540338072 0x84a02cc0990f22) (w 0x22c53d8d67087a 0xcc02782630112 0x14bc1df80590032 0xd401c84cb0c7e)) (q (w 0x2f6c302803d02fa 0xce2848027002e 0x1cc043804f0f59 0xcc13b8020809f) (w 0x181426580350c7e 0xce013801717b6 0x132c01980f90149 0x12fc7244033802e))))))) (q (q (q (q (q (q (w 0x74a02cc25b00e6 0x13c10e40679342 0xca033c8ff00ce 0x99455d85b70826) (w 0x13c1188019084a 0x132c31f800b00ce 0x2f6c2ee803d006a 0x9846fb4033802e)) (q (w 0x19e31f8019009f 0x132c47f803300b2 0xce1b6803d006a 0x16600280070119) (w 0xf601e863f1bf1 0xcc0058017014d 0xdca019c03d0032 0x5c265836306b2))) (q (q (w 0x29b43c3403d8066 0x1fca049c7bd00df 0x21f400c4097991a 0x18fc0be8033007a) (w 0xb1a019c0170072 0x72c08a811702a2 0x117c23581830392 0xcc0138bbf1436)) (q (w 0x221c5718286807b 0x7340c140998912 0xf6019803d0132 0x1fa43fb89a10dc1) (w 0x8d40eb8099915a 0x132c01a863f007a 0xd3c5df403d8032 0x60c135823518fe)))) (q (q (q (w 0xcc01a863f007a 0x22c463403d8032 0x60c1348239046a 0x6401e809f843e) (w 0xf604780330c7e 0x2c4568ab506f9 0x27c3d640a38c7e 0x28c4e98c010ee6)) (q (w 0x60c3de878701c2 0xcc00b863f007a 0x2dc445f403d811e 0xd6c3ed87511182) (w 0x276446b8a510f3a 0x1ffc3fb80a30386 0xf426587e90306 0xf60198017006a))) (q (q (w 0x27e3ff83890fed 0x2ad409981790fb5 0x1fdc3de87cd036e 0x27c31f87e90306) (w 0xf45ed85dd0c0a 0x132c01a80170066 0xc0c3254017804e 0x152448f80588067)) (q (w 0x1c101826b046e 0x16dc0eb8548800f 0x1be433286350696 0x1c5d984270936) (w 0x59c116400784d6 0x301c0f0808701c2 0x1c00c87ad0f0e 0x1ef43e6813307ae))))) (q (q (q (q (w 0x18fc0c187e90fee 0x5c5ed84cb004e 0x85439e40078072 0x18fc5ed85f1000e) (w 0x23d2003c0170072 0x5f42ba82151412 0x5c01c89610c7e 0x104c63a8020806b)) (q (w 0x8201ec63f0b72 0x14a401d85bb0826 0xe840c1845f08d2 0xf42b986350baa) (w 0x132c013863f006a 0x1a643ed4021802e 0x8411e85210046 0x37ec3fc4007800e))) (q (q (w 0xd601187db0043 0x198c3e488250fb1 0x10406d88570d32 0xd43d68a29047a) (w 0x5f401185210c7e 0x640788d24806b 0xf642c81488077 0xd600384cb0069)) (q (w 0x282204fc45f1d21 0x198c36640a79356 0x1f343ed821d1a6a 0x8dc11a8073005e) (w 0xdd410a820f03ea 0x8c29084cb0c7e 0x34e42c821c805f 0x5c01a802f0305)))) (q (q (q (w 0xd62358768805f 0x1fe43fe882116c5 0x54c3db40d591c6 0x1f8418188108213) (w 0x4cc0bc41178f86 0x1d2c2ee80d48247 0x17c447180390ec2 0x1c00b802f17b6)) (q (w 0x1fd467787fc8297 0x238c3fc87610e96 0x39bc1de860282a7 0x176c5d9847506e2) (w 0xc1c213847b0f0e 0x1ef43e6870113d6 0xd43f487f50fee 0x235c0a982f70ff2))) (q (q (w 0x17742f888e313b2 0xe40a587fd0996 0x1c0178bdb0be2 0x32b43b94007802e) (w 0x6461781831502 0x33bc06a83070f0e 0x1ff409987610e96 0x1fd43de87cd0ff2)) (q (w 0x5c26588e30fd2 0x2f6c2ee8039000e 0xd618a8ad8805f 0x1eb403980db1ca5) (w 0x1f347058d271476 0x15bc0c1814b8fd2 0x132c01a88e3144a 0xa3c72941538c7e)))))) (q (q (q (q (q (w 0x310407a848f0ba2 0xf8c0c180090076 0x18ec2a6805d041e 0x54c1cd83f90ada) (w 0x9c4b0802f1c2e 0x132c00b8007006a 0x27c053402f8c7e 0x1c0178a9717f6)) (q (w 0x264a003c01712c2 0x17c454b80a708be 0xdca017c01712c2 0x132c1b9403b8032) (w 0x44c01b8174813f 0x27c00c8c27022a 0xd741b3834f01ae 0x9c31f85d71392))) (q (q (w 0x11ac003808f002e 0x14c6af8a76806f 0x5d2089c355028a 0xc401481110116) (w 0x44c0fb80090336 0x9c265863f0312 0x11a42358007011e 0xd9c00c80370ba2)) (q (w 0x5c1ae8007002e 0xd741b94029800e 0xc600384cb002e 0xc2045ca8b0fd1) (w 0x1c00b802906ce 0xa441f897e8053 0x1c23580370ba2 0x31d41dd84208053)))) (q (q (q (w 0xc62db85bb0ae6 0xd3c19d8c270031 0x5c01bc63f06ba 0xa44cc85db005e) (w 0x5d405b4111800e 0xd9c1ae82690396 0x45600c863f00aa 0x54e2ed8867000d)) (q (w 0x8dc05b808902e9 0x7040e2836706ba 0x3bc0a981f7022a 0x5c013863f0032) (w 0x2de08880070052 0x456265836706e5 0x4520a7c14f0ff1 0x2dc0aac01706ba))) (q (q (w 0x2de00380291332 0x1c014899902a9 0xef400d83ae82ab 0x55400c83670312) (w 0x175408880b708ea 0xe4013863f0052 0x2e0a00dc007002e 0x8d411b81c50112)) (q (w 0x72c1348b828053 0xa40cd81528073 0xd742328039046a 0xd3c01383670312) (w 0x26642ea80370c7e 0xbc00d845f0bb6 0x27c00c8017000e 0x266400b836706ba))))) (q (q (q (q (w 0x2ff400d845f000e 0x298a003c017000e 0xf5c3fc87731812 0x2200bc7e90fee) (w 0x24e411a801f0752 0xac431f809f0032 0x132c5d6834f055a 0x60c1ac83631cae)) (q (w 0x16dc2d9803a8037 0x18fc26c801b0b72 0x86c5d6834f055a 0xd641b18e570996) (w 0xea00dc0070306 0x2eb400d84d7024e 0xab472b835906c6 0x6e00381830996))) (q (q (w 0x186c24482f106e5 0x17641d7860508ea 0x334c21e839b073e 0x3a2c02d800907ce) (w 0x135c1ac83631202 0x307c1b284cb0c7e 0x7e00381830036 0x176423a84530c09)) (q (w 0x334c11a843d09f6 0x33fc1b18215028a 0x1c265863f03da 0x1ba013cc1f06ca) (w 0xd941be80270032 0x9e3de8c1f0236 0x1fe41b188ff0fd5 0x307c08d80271c8a)))) (q (q (q (w 0x132c3f4800709b2 0x60c3fb83650ffe 0x1fda013c01f0036 0x1eb447f87e9029a) (w 0x9c4308137116e 0xd942658c1f0236 0x7c26c81830036 0x60c07e801b800e)) (q (w 0x19c199889c803f 0x28d40c140278912 0xbe03980d28053 0xdf4265801b0052) (w 0x1c0c184d9004e 0x7e0c1836d003e 0x7c013c4d7024d 0x8c003818304c2))) (q (q (w 0x23ec0f08a7c803f 0xa63f487cd0fee 0xe0c3e6836d04a9 0x198c0ad87b6806f) (w 0x8c01cc8571a4e 0x23ec5d186748077 0x14243fa87cd180e 0x22b42b582750b6e)) (q (w 0x18fc04387e90076 0xdc26b84cb0046 0x132c00f80190f5a 0x6c0038183099a) (w 0x282200fc18306de 0xbc49c40378436 0x7c31f800b06ea 0x60c00d84cb0032)))))))) (q (q (q (q (q (q (q (w 0x1f340998016805f 0x5e13282630fd2 0xee3f88303135d 0x1fda02dc7bb0fb2) (w 0x1ffc3fc805b11c2 0x20dc50386c50e36 0x29dc592405b8016 0x11d407581050206)) (q (w 0x1224443861d0b9a 0x6c00389610c7e 0x16dc02d8019003e 0xdec11a84f109f6) (w 0xbc00b820f0436 0x1334265863f09b2 0x7c00d80070306 0x3024206402f8032))) (q (q (w 0xbc10a802680b7 0x9e00381830032 0xd34017cd270fd1 0x1be4f3878680cf) (w 0x103204fc7bd0fb6 0x3f629d80b78e42 0x21c06580390f09 0x38543e040398f5a)) (q (w 0x292065c7bb0f6e 0x2c00d84cb004e 0xdd401e4027803e 0xbc406d800b0996) (w 0xdc4b18c2b0b9e 0x98c3b9403d92c2 0x19c447d8a2f0f5a 0x4cc3ff8caf0d8a)))) (q (q (q (w 0x1dc2081c7db047a 0x28bc043805f12ea 0xa7c6b2410582c6 0x19645ba86910d4e) (w 0x17c0b280df0c9e 0x14d4102863f047a 0x28dc5bc812b025e 0x1fcc3e587d9020a)) (q (w 0x198c41b86c50c7e 0x2c31e866510ae 0x349c081805e820b 0x17e3e6800b0c7e) (w 0xb4c2df8787020a 0xf626c84cb007a 0x1840d380170619 0x1f6c01481330f5a))) (q (q (w 0xf426b87e90f9a 0x2c26684cb0c7e 0x69c00b8df6807b 0x64265863f09ae) (w 0x3c46d282f0802f 0xa242e7806a820b 0x18fc0058235020a 0x6400b84d903e2)) (q (w 0x60c00f8027007a 0x1ae00d84cb000e 0x7c03581030fd1 0x1f62035c4cb0306) (w 0x17c3e5410380be 0x5c26c810300d6 0x6c00f803d0996 0x17e00380270306))))) (q (q (q (q (w 0x31c086810b0151 0x21cc50e8009011a 0xbc462082151272 0x15bc2e785cd028e) (w 0x17c615890106ea 0x64078801709b2 0x6c00f8027007a 0x2584265863f0306)) (q (w 0x3bec17a4017800e 0x18fc0cc8b67132a 0x18fc627401b802e 0x25341d7401f84d2) (w 0x11d44a2848e804f 0x1f32013c33b004e 0x33c063811b13b6 0x75c00f800b004e))) (q (q (w 0x363431f8269046a 0x18ec1bb85cf0bee 0x7e42a280731412 0x258431f82350472) (w 0x6c26b800b02fa 0x1c00f8009087a 0x9e00b826916c2 0x29201ec0eb021d)) (q (w 0xf41bb405f8016 0x240be84cb00be 0x9c0e181c5003e 0x5c1348b610036) (w 0x19d43a580d4807b 0x176408d85dd02c6 0x7e443380731682 0x34fc61c803d15aa)))) (q (q (q (w 0x135c01381c3038e 0x7c004843d0036 0x5c1348b61000e 0x7e409b8b408037) (w 0x240be838106f2 0x5c1348b61003e 0x15142a4401b8036 0x9e31f8ddd0b76)) (q (w 0x2b8201ec4810805 0x17c4504803d1322 0x1f2202fc01712c2 0x2c3ec876f1a52) (w 0x1dcc71287f880d7 0x6e3ed800b0036 0x35c462a85451c11 0x2a6135863f0332))) (q (q (w 0x33e00588c10ea1 0x11d406d88ab05c9 0x1f6a081c2890ba6 0x6c05480cf819e) (w 0x2c7a054c007002e 0x18fc293805f0556 0x5c135817d000e 0x33200dc01b0152)) (q (w 0x2a63de8787180e 0x641e184d70f5a 0x2332066c01b000e 0x2b2417783790b9e) (w 0x4160be81c703a2 0x260c09b819f10bd 0x16dc1c083790a8a 0x258431f81051872)))))) (q (q (q (q (q (w 0x33400b817d000e 0x2c671814a819b 0x2a2082c1c909ae 0x132c06681050786) (w 0x6400384d7002e 0x1542054c01b0f5a 0x2a3c425811b0bfe 0x2b5c2b480670b6a)) (q (w 0x187c31180870b9e 0x18fc11e81c904fa 0x149c00384d70996 0x11d2033c017007a) (w 0x264c1dd85cd1b1a 0x15a40438ad70742 0x1f6c03385bb0b6e 0x1eb4003800b0c7e))) (q (q (w 0xf4293801b0032 0x21ea01ec0a9002e 0x18fc054803d142a 0x1a43ed403d802e) (w 0x19c03787bc80cf 0x21c033c00b0fb6 0xf400d80190f5a 0x210400d841a807b)) (q (w 0x52a00dc03d002e 0x132c01e801b055a 0x49200dc00b002e 0x2c1c386c5010e) (w 0x1cc5b4403d89be 0x5441c380a10d8a 0x30dc22e837700c6 0x1c7c2dd80310826)))) (q (q (q (w 0xeb40048043007a 0x1f6c28283a308c6 0x1eb417b81d1039e 0x173c2e982af1452) (w 0x10417a897f05e6 0x5f44b084cb0c7e 0x684169800b036e 0x5c003801b09b2)) (q (w 0x2b2401487ac8063 0x14140e681d100aa 0x684018846f132a 0x5c26684cb0c7e) (w 0xa6003801b09b2 0x2c3dc86dd0fb1 0x257c23186228063 0x48c3c5403d8a46))) (q (q (w 0x1fa2020c7810f0a 0x1ef400580410136 0x5c26581b70062 0x1daa018c0290036) (w 0x8e411e8269010a 0xba020c07300f2 0xbe02087cd0016 0x1f24693894100d5)) (q (w 0xf4005802f0fb2 0xc400c8c5f033a 0x136400b84cb0c7e 0xbe01480070036) (w 0x1042018c029019d 0x1fdc6a18b890e42 0x211c0eb80730fd2 0x257c01e83a3184e))))) (q (q (q (q (w 0x132c31f819d0062 0x6c26c8017099a 0x1eb2017c02f000e 0xa4017801900ce) (w 0xbe01787ad010e 0x136401782bf1c91 0xc600b801b000e 0x2c38f823d013d)) (q (w 0xafc0148019022a 0x5c00d84d9005e 0xe2018c031000e 0x6401880cb0016) (w 0x5c01782bf0f5a 0x6c00384d90052 0x350c07e401b8996 0x1eb42ab80870fee))) (q (q (w 0x2cfc15f87430826 0x9ec26684cb09b2 0xa600d8007002e 0x132c1ad80230149) (w 0xbe00b80a30036 0x132c01788270125 0x5c051801b0046 0x74463a8b28805f)) (q (w 0x233461c83710bee 0x9ec4b0802f0816 0xbe014801b002e 0x1cc018c2e10f99) (w 0x30e47408c9f03ae 0x32b431f84cb06ba 0xbc0148019112a 0xf600d801704f6)))) (q (q (q (w 0x15a441781030f79 0x232c089818511e2 0x1642a48c1b1a62 0x24ec0fc8073143a) (w 0x2254013803d124a 0x135c0178019195a 0x132c31f827b0052 0x6c0118017000e)) (q (w 0x132c4138246804f 0x6444a80a3195a 0x3662014c01b002e 0x5f431f84d9194a) (w 0x1c2427587f4805f 0xe8c4a681850ec2 0x17dc41784750742 0x1b431d84050b9a))) (q (q (w 0x7ec2a2854b1ace 0x22540be84cd12c2 0x9c4718cad0846 0xd7401784d700be) (w 0x64133832f0052 0xf600d8007002e 0x17641e7846b0779 0x18d41d080d7105e)) (q (w 0xacc4398abd0ada 0x7140cd8059011a 0xf411a8237038e 0x108c014835d005e) (w 0x32b41978267112a 0x5c003863f0032 0xa6013801b0046 0x52406c80db018d))))))) (q (q (q (q (q (q (w 0x18ec2e788590bee 0x34c03982370a8a 0x2d8400f8009087a 0xe4c1b88171028e) (w 0xa44b084cb0c7e 0x99c02f802711c6 0x5c00d800706ba 0x1cc1b880d2803f)) (q (w 0xd7400f81c30472 0x5c265863f04ce 0x6c02f802711c6 0x132c04380d2803f) (w 0x17c1b8802711c6 0xd7400f801b0f5a 0xd7400d401f8036 0xbe133802e807b))) (q (q (w 0x31c201cc8e30071 0x32c01c85230be2 0x136401e802f0f5a 0x5c00384cb003e) (w 0xa4013801b0046 0x1ffc52488e0803f 0x13343f487f70ff2 0x5c00380270146)) (q (w 0x1dca017c01f0996 0xe6424d4039947a 0xe9c099829507a6 0x120c3e6847f08fa) (w 0x20841ad89f313ee 0xe442e87fd042e 0x1bdc38485ed0f3a 0x215c3b0872d0cc6)))) (q (q (q (w 0x1e1c3ff80e1106e 0x1fa43de87f50ff2 0x7c051802f09ae 0x6c01180270052) (w 0x16fc00384cd002e 0x23041c340078996 0x5e41b86c50fb6 0x157424b401b86fa)) (q (w 0x6c1b488ff104e 0xdf400388570dee 0x1f6a00dc4cb0fd2 0x1e1c18980230ea2) (w 0x6c01183190fb6 0x6e3fe800706fa 0x11ac00582f1002d 0xb142ec836b0596))) (q (q (w 0x5e003801b0bf2 0x216c47c81311c69 0x1e1c0708ef513a2 0x2c17b832d0f7a) (w 0x117c6d0862115de 0x17d415d85bf0bb2 0x132c3f48017000e 0x1552003c007058a)) (q (w 0x2b8a00bc54d1bd2 0xf9409d401b891a 0x12c1038aca803f 0x3452013c349068e) (w 0x17c44c9402980ae 0x1cc0438250805f 0xe14325403d8c7e 0x3a3c3dd40418faa))))) (q (q (q (q (w 0xe1c55581168087 0x1c61e40578016 0x16fc4b34059800a 0x6fc0dc84e680bf) (w 0x319c1fe889e80c7 0x1a1c0178ade80cf 0x1a60038640805f 0x2abc18a406b8b0a)) (q (w 0x1be54e879480db 0x1f3a042cb8b0c41 0x1f02046c7d1099e 0x784428409b9892) (w 0x2865538b3c813f 0x308a051c7170a31 0x1a440f540a98b12 0x32e2658a90818f))) (q (q (w 0x2b62017c037005d 0x3362c18567152a 0xf2c63381c1127d 0x35e2858ea681a7) (w 0x3665c08c7b0741 0x1fd207ec7450bdd 0x40e41b87491066 0x1fe43fb8823174d)) (q (w 0x1fe46e587fe820b 0x26bc40d88248217 0x43e0028ca0821b 0x2c7c0018b9100a9) (w 0x31fc260820f0406 0x9202ac58704de 0x2b7454f4025971a 0x1c52383a10776)))) (q (q (q (w 0x236c1d08b190b0a 0x19c56b8a4f140a 0x2fc31041118a36 0x1c21a85f308e6) (w 0x120421a86d0817f 0xb2089c007073a 0x17c454b85d7087a 0x45e0708824822b)) (q (w 0x25ba02ac51b00a9 0x2e643ce41238b0e 0x336431e867b0cd2 0xdf4091858702d6) (w 0x19840918cd90a4e 0x60a092cd9b0c4e 0xe4c4bc835903a2 0x27470d85b8824f))) (q (q (w 0x33642938c9f06fa 0x49c092835b11fe 0x161c24886270246 0x49617c89ae8247) (w 0x4b44e880af0935 0x48a096c8570dee 0x2264314412384de 0x5166bf88cc8277)) (q (w 0x51e0be81c710a5 0x363a0a4c1d70465 0xe0c491414b8a36 0x5461e889b2829b) (w 0x2b4425d84270946 0xf4441884a282a7 0x10ac2e54155936a 0x1c9c327868d0526)))))) (q (q (q (q (q (w 0x16542b287290e4a 0x124007820b037a 0x32c41168bd50766 0x1d8c41d863d1166) (w 0x37fc1f889d9122a 0x934708400f899e 0x177c3cd404983c2 0x5761448d0a82b7)) (q (w 0x28f20b3c4cf11c1 0xd1a0b8c0790d5e 0x1ad43328bd71b66 0x2a43fd4175852e) (w 0x2b5c05f83a08153 0x5de5dc87fa817f 0x335a0bcc3570015 0x62600583591126))) (q (q (w 0x6240cdc35d06f9 0x2c5e38a750016 0x2f1c53a800a8347 0x2c6cd8bc68353) (w 0x25607c81a3012a 0xd641ab8e930305 0x1e1c00581a90666 0x2c5e380950336)) (q (w 0x2a744458cc8812b 0xd641be818f0fea 0x2c420cdc00b0352 0x10740c184dd0b9a) (w 0xdf40118a9d1992 0x35b20d6c00b06b2 0x6dc33f86a104be 0xb9415e81790306)))) (q (q (q (w 0xe0c1ac819b05c6 0x16443fb81db0016 0x6a45e3809511ce 0x68c005838d0cbe) (w 0x25433a8ca8812b 0x5e601187bc812b 0x24643fd419b8016 0x60c21383a31726)) (q (w 0x11dc2ee84d90fea 0x6b4284852708e6 0x221c24488bd06b2 0xdf43c383330032) (w 0x36c1ae81a38016 0x6a40cd809501c2 0x2f1c005821f0fee 0x6a666c800a812b))) (q (q (w 0x6b6428881f1d4d 0x256c69e41af9302 0x2f406087cd0512 0xd741b8802d056a) (w 0x21c162800b0046 0x63c72287f48183 0xdf41a0892106fe 0x3840d141b38336)) (q (w 0x2a743fa839101b6 0x25410f800b0352 0x6d60cd87f70512 0xdb43fa8a9d0305) (w 0x1f3449081b3031e 0x21c060819b036a 0x1fdc16282890016 0x136465181828183))))) (q (q (q (q (w 0x3142f88a970367 0xd741b7802d056a 0x2c01188e3115a 0x306060802d858a) (w 0x146c20e877d09b9 0x44426e40c58046 0x8c20e80c500de 0x63c3aa406f8016)) (q (w 0x2541be806f0fea 0x66c3c380e1043e 0x4844d28d5c818b 0xd5c1b487cd0f3a) (w 0x1e720dac19b0016 0x1dcc3e6836901d2 0x9ec13f81890306 0x2c11e838f042a))) (q (q (w 0x68c3e640e986fa 0x35ec3ce80db0242 0x268c0b58773059e 0x8b434d86630726) (w 0x3e419980e9010e 0x1bc3fa818f018a 0x2c3fb837d0336 0x1fea037c095043e)) (q (w 0x176c3fd40c59832 0x5ae69d800a81d3 0x46c1e889570fd1 0x1b941a5840d1876) (w 0x8b434a869b112e 0x104c63a877300f6 0x2c01187bd031e 0x46c6aa8d348313)))) (q (q (q (w 0x378c34a88970696 0x30451f81890b7a 0x1fd40c784d904f6 0xdc401187bd167e) (w 0x2543fb835d0f9a 0x36da0c4c00b00de 0x8c3de818f052e 0x6243fd41a38016)) (q (w 0x1f3459f87f50346 0x2c03787f706ba 0x6240608de08313 0x68e26f84d900de) (w 0xe8205bc0b70a7d 0xf5c3f48a391aae 0x30404a8087016e 0x6242b985570fee))) (q (q (w 0x68c3fa87430826 0x2de005827b00de 0x21c4908501081d 0x161428f87430826) (w 0x24d429e84cf0fea 0xa5c1a386bd111a 0x8c3de835d0f9a 0x1fec26e800b04f6)) (q (w 0x2540c48557016e 0x1bc0b5806f0fee 0x238a05bc8ad00df 0x107c69f418980de) (w 0xa5c3fd81a391a2 0x1f343ce813b068e 0x8c0c483330f7a 0xdc41ae80c1012a))))))))) (q (q (q (q (q (q (q (q (w 0xd1a0dcc00b016e 0x68c3fd82971b8a 0x1e743c381830662 0x25401187bd0f9a) (w 0xdbc1b8835d0182 0x6e400580b706d6 0x1b5c12782a8816f 0x8c0d1c22d0452)) (q (w 0x6e603780950016 0x21c03780b711c5 0xbdc2ee81ae816f 0x14f42c986ad0b4a) (w 0x133c0d686950e36 0x45a0d6c60710a2 0x6ca08bc1330ca2 0x24420d7c8d10be2))) (q (q (w 0xbec00680dd00ea 0x2f5c172822d0482 0x148c27f8185044e 0x6dc14b80b7012a) (w 0x90417d8a1880eb 0x6b435685410a7a 0x1de403a87f5099e 0x1fdc303806f012a)) (q (w 0x1d43fa40dd836e 0x37440c8773035a 0x1d63fb8095043e 0x27fa06ec5ab0371) (w 0x1d43c380dd0912 0x1aec45289350cbe 0x60c14b83470d7a 0x6bc3fd84dd0f9a)))) (q (q (q (w 0x189c05b80c1012a 0x2c1ae836b06de 0x32b43c340758336 0xd1c35f86631aba) (w 0x1e740d787fb052e 0x30404a87cd0306 0xdc41ae836b06de 0x62403a819b0016)) (q (w 0x60a037c06f115a 0x259c1d040758a56 0x2564988da10502 0xd6426d805d0da1) (w 0x319c1d085f3089e 0x60c13a856b1546 0x87c56b8257012a 0x176005806f0b06))) (q (q (w 0x240204aca710015 0x2c2c1840107ea 0x149c37740b7873e 0x1742b480b71116) (w 0x176005806f0b06 0x2de02e80950c3d 0x160c10f81a91989 0x33242df84db00de)) (q (w 0x17404a80b70a4e 0x27d205bc06f0ad2 0x2b5c05b87fb000e 0x17404a862100de) (w 0x2de1078bf880bb 0x136a060c05d00de 0x15441fa80c1017e 0x160c5518359041e))))) (q (q (q (q (w 0x15ac13a8c671bba 0x176005806f00ba 0x1fa41ae81170f99 0x8c02e87bd115a) (w 0x14450440c18016 0xdbc03a8c7681bb 0x122472a8c931642 0x3043c38333110e)) (q (w 0x280c00580dd0ff6 0x1d6037805d115a 0x25456b86350c41 0x1bc03a856f0ada) (w 0x1e1a03ac05d115a 0x6400387fb0182 0x263203ac21f00ea 0x2b5c71140c1938e))) (q (q (w 0x30458084da81bb 0x60c06e839b0ada 0x2c1b7836b012a 0x1bc501805d115a) (w 0x5aa02ec0750996 0x1bc1be800b04e6 0x2bea03ac05d11c6 0x1bc10f800b06ba)) (q (w 0x30602e837d11c6 0x35fc3f481291415 0x9ec47387cd0952 0x1c3437b870f0cca) (w 0x34ec377850909ce 0x238c03785670b06 0x133401187bd031e 0x1e7403a87f50182)))) (q (q (q (w 0x2c02e837d06e2 0x1ec743855081bb 0x17dc63a87731752 0x1c3c45980dd119a) (w 0x1bbc46e850909ce 0x160c69d827b0816 0x238c037837d0ace 0x1743de87f5031e)) (q (w 0x136c266800b0046 0xb8202ec0750182 0x75c30f8c9f00e6 0x60c3e688e30aa2) (w 0xdbc39984b707ee 0x162c1ae836b06e2 0x18e431b805d0f5a 0x376a037c00b071a))) (q (q (w 0xc203ac61f19f6 0x1cc005835d06e2 0x3066bf88e28063 0xdbc0c180750062) (w 0x1eb42c5863706d6 0x1bc005838d00ba 0x1d40c1403183ae 0xe3431b836b06de)) (q (w 0x30e206ec06f0016 0xdbc0c188e3193e 0x1eb42c5800b06d6 0xc406e811780ba) (w 0x1d406080288063 0xdbc11b85510306 0x162c31c863706d6 0x2c1c6805d0f5a)))))) (q (q (q (q (q (w 0x252014c03100de 0x2c014839306de 0x60c6de88e28063 0x1eb401483930062) (w 0xd741b5836f00ba 0x2b1c21040298016 0x27403488dd1bbe 0x238c6ef8dbd0726)) (q (w 0xa40c1835d022e 0x1743d6836f0b16 0x2b8a014c00b06d6 0x1e1c0398489193e) (w 0x1743d68d5d02c6 0x8c3de86630016 0x1f341b8879d0242 0x21e2018c00b06ba))) (q (q (w 0xd2c3fd81d71bb2 0x48401886bf127a 0x29c43de87cd0f3a 0x8c0c180291262) (w 0xd741b5837106de 0x1743d6858b0016 0xdbc02e87ad19a2 0x1eb2014c00b06d6)) (q (w 0xdac1b7805d19a2 0xb0448840318016 0x4c0f281dd015e 0x13ac29e85cb0b8e) (w 0x1aec41d89351206 0x24f436588cf0d7a 0xa5c0c28557036e 0x6743fa87f7099e)))) (q (q (q (w 0x161c0a385b71966 0xa4005835d11c6 0x5ac02e87ad0062 0x183409087a480df) (w 0x2c1b8883b1962 0xb0432e80fc80eb 0x171c0ee84470c12 0x1af439d83470b96)) (q (w 0x1d6267862700ea 0x124c21384a50fd1 0x1cfc29d85cb07a2 0x46c03a81750e46) (w 0x1fdc14b84cf00de 0x61427b8557036e 0x16dc659819d0fea 0xd744718587028e))) (q (q (w 0x1eb401880290016 0x1fea018c16b00ba 0x161c018806980d2 0xc602e87ad11c6) (w 0x17746ae88bd0f0d 0xa5c35d89030b8e 0x13744b287f5099e 0x24f435f86630fee)) (q (w 0xa401681af0ff6 0xdc43ce805d0f5a 0xc44988183012a 0xa6005836b06de) (w 0xb60f283db0a81 0xdc43ce81210051 0xd743e6819b0016 0x22a40b240298016))))) (q (q (q (q (w 0x1be0938ad28063 0xdf203acbbf0ff5 0x175c3fd409d8052 0x37651f87fa8183) (w 0x13040be8331163d 0x27401480230a92 0x1743d6826f0b0e 0xbdc01540fd8016)) (q (w 0x59433a865f05c6 0x19c00d878701c2 0x61404e80fd0a36 0x161c11b80731836) (w 0x2c02e87ad04de 0xa445680290336 0xae01488ac8037 0x19e0c5819301fd))) (q (q (w 0x6a042c0850ff5 0x95c44540fd841e 0xac04e80950c42 0x22b2015c0fd0016) (w 0x1743d680071b2e 0x6d40c1405d8052 0xac24482830f0e 0x3f400d81d700ba)) (q (w 0xa4456809d0016 0x6e26583e88017 0x19e2014c00b1501 0x1643fd402b8016) (w 0x1f7c0ad87e080b3 0x2c4e2405d8fce 0x9a41318182812b 0x3f60058c00813b)))) (q (q (q (w 0x2c42b41178f5a 0x5ae00588f8824f 0x2c4e9418980e6 0x6a666788088337) (w 0x6ec14b82f9004d 0x6be21c87fa835b 0x1fea0d9c2a70ff5 0x135c3fd41b58baa)) (q (w 0x6fe43387fa8373 0xe2a0e0c5bf09b9 0x17c43fd41c58016 0x72e005860e838f) (w 0x1fea0e6c00b0c21 0x2c2d041d1886e 0x756005859c83a7 0x18ba0efc00b0c59))) (q (q (w 0xab43fd41e58016 0x7be005838683d3 0x1fea0f8c00b0b45 0x16fc26d41f592ae) (w 0x7f64cc87fa83ef 0x216a0ffca1b0ff5 0x28243fd42038016 0x84e4bf87fa8423)) (q (w 0x20da10cc6150ff5 0x2443fd421b8016 0x876005863c8123 0x2762113c00b0ec1) (w 0x2c3b142298016 0x8d64c787fa8463 0x1fea120c00b13a1 0x1b4c3fd4247902e))))))) (q (q (q (q (q (q (w 0x94658b87fa8497 0x1a4a12ac00b16f1 0x2ef43fd42578016 0x97e5dd87fa84b7) (w 0x1fea132cbf50ff5 0x16fc5e442699726 0x9ce2df887e84d7 0x2baa13ac00b1079)) (q (w 0x23443fd42778016 0x9ee61a87fa84f3 0x1fea13eccdd0ff5 0x16fc674427f9816) (w 0xa0e67b87fa8503 0x1fea143c9c90ff5 0x16fc68c428f9592 0xa7e69f87fa8527))) (q (q (w 0x1ae2151cbb30ff5 0x256c3fd42a78016 0xab600589ce8557 0x375a157c5bf15d1) (w 0x2c6f942b18016 0xafe50087fa856b 0x22c2163c00b128d 0x2c4ed42c98016)) (q (w 0xb3e0058e5e8597 0x1fea16ec00b1b71 0x16fc4f842e1998e 0xba621f87fa85cf) (w 0x28ea177c00b0d99 0x16fc55342f58016 0xc1e2df8a8485f7 0x1fea186c5bf0881)))) (q (q (q (w 0xffc3fd4315951a 0xc866e387fa8633 0x1bc2061c0c30ff5 0x2c03043238016) (w 0x14602887fa80c3 0x1fea19bc00b115d 0x29a43fd43399d7e 0xcfe00588908677)) (q (w 0x1fea1a6c00b0ecd 0x2c52d434f9306 0xdce005894886a3 0x339a1bbca970ff5) (w 0xee43fd43798b7e 0xdf600587a286f7 0x29fa023c00b008d 0x1df43fd437f8016))) (q (q (w 0xe1e0058dfe870b 0x37921c4c00b0dc1 0x2c2cb438b8016 0xe3e2df84f8871b) (w 0x2b02100c2010ff5 0x250c3fd43918b7e 0xe6e39587fa8733 0x36a21cec00b1a45)) (q (w 0x2c03b439f8016 0x7600e87fa80ef 0x1fea1d4c00b1769 0x2ce43fd40fb81f6) (w 0xde01b87fa8757 0x1d7a053c0a70ff5 0x2c37d43b98016 0x85e00582168777))))) (q (q (q (q (w 0x1fea1dec00b1a4d 0x7c3fd4007800e 0x29600580a4803f 0x1fea049c00b0125) (w 0x1ac3fd408f811e 0xefe0058dba80d7 0x38a208ac1150ff5 0x2c73b43c58016)) (q (w 0x36606c87fa878f 0x43a1e4c00b18e5 0xbc3fd410f8b7e 0xf2e26387fa805f) (w 0xada081c00b0205 0x4443fd42b78b7e 0x9601287fa8223 0x282089c1130ff5))) (q (q (w 0x32c3fd40a18b7e 0x4b6005812c8197 0x1fea005c00b001d 0x2fc3fd400f8eae) (w 0xd14103899a817f 0xbfc17c82d70cae 0x1f6a1a2c6650d9e 0x197c11343cd8216)) (q (w 0x9bc03743cf85ca 0x6bc1f4406f8b0e 0xf762ef81cc87a7 0x36221f3c58d1b05) (w 0x14f21f4c231099e 0x8c449a83891a82 0xfb649481de87d7 0x87433282911bd5)))) (q (q (q (w 0xfe62858cb087ef 0x74e0e983b503a9 0x1f443e78ea70f6d 0x1ee414b838e876b) (w 0x1f7c75387b887fb 0xa5c1dd43ff8fba 0x10060eb82ae8777 0xabe0eb83d1055d)) (q (w 0x77a201c3df0675 0x2a8a202c6c71176 0x22e42ba8c47042a 0x103e41d82308817) (w 0x102e205897b04fd 0x6bc15180c30941 0xd9439e863f188e 0x2914205821505a6))) (q (q (w 0x2d3c2de42a3800e 0x2a1c208c5250817 0xdc0e384b7042a 0x22e2151c5750546) (w 0x104610a85750822 0xb22209c12105b9 0x18dc208407b80f6 0x53416a85c68823)) (q (w 0x1f243e8808d1962 0x89c48187090f9e 0x172408d8e7a882f 0xfd420b829705ba) (w 0x89c48185dd11e6 0x1494543850906de 0x391410781f70d62 0x30ac15183650aea)))))) (q (q (q (q (q (w 0x109c5cf43f58822 0xa5c16e85c90236 0x18fc2c387ad076a 0xb4c284852507ea) (w 0x89c48187090bba 0x391410781f70d62 0xa8c20883651856 0x266c15886ea876b)) (q (w 0xfd6169829707fa 0xfd43e483c50ed9 0x16dc63a85870f5a 0x87436783b50b7a) (w 0x17742fd81f70d62 0x30ac7228215041e 0xdbc2ba841106ca 0x4240a643b58546))) (q (q (w 0x20021fac7c90213 0xac449387df1d76 0x19941fa8297068e 0x2bec3d6821d0d6a) (w 0xdbc16981f7185a 0xff615183b506ca 0x249c1818b470389 0xd1c35a86cf0f5a)) (q (w 0x5d2208c2970cca 0x5d6151821d042a 0x10440ba812111c9 0xd94169821d05ba) (w 0x5d615183b506ea 0xdbc0ba84130f31 0xb4c1fa82a306ea 0x5d61da836506de)))) (q (q (q (w 0xe8422784cb08e1 0x153c05084ef028a 0x161455185b702ea 0xbec10a820f07fa) (w 0x2862ba82a3076a 0x1d0438b88f71b69 0xbe417f86810cba 0x16440bac14d028b)) (q (w 0x240c38482050c4e 0x7b426042a3844e 0x23217dc17d0b0e 0x326c30382a306ca) (w 0xa8e1b78e4303ee 0x1f3a1dac36507e9 0xb4c1da82a306ca 0x3b3c16e42a386de))) (q (q (w 0x1ac45f88144876b 0xd1c181812903ae 0x189c2c881ef127a 0x1b3c14b81f7040a) (w 0x240c384821d0cca 0xdd415183b5044e 0x4a416e43f58142 0x2841b783f50fb2)) (q (w 0x133c3d041298546 0x5343588303028a 0xed40948799041e 0xa8c11387091206) (w 0x814313859103ee 0x4a6050836f06ea 0x33a151c8c10269 0x4a472283b585a6))))) (q (q (q (q (w 0x20a40f7412986de 0x34d21fac303039a 0x5321fec3750142 0x160c1e38d7d1236) (w 0x30b439e87ad0c7e 0xfd43ed441186de 0x16142db85090ffa 0xff41b785750822)) (q (w 0x1fdc1e387ac8823 0x105e4798ddf0b0e 0x3c480866b0565 0xfec04284c309b2) (w 0x102c20b85a90f52 0x10446338037038e 0x15d40c082d307fa 0xd0409483750142))) (q (q (w 0x8f4312400f842a 0x3c1b287cc806f 0x15d4028863a801f 0x4a400785dd0142) (w 0x30c05e82aa801f 0xdca042c25b02ee 0xc0c0f740a181b6 0x4a602e87e48187)) (q (w 0x53212dc2f70719 0x3d408742b385ee 0x1ee127807a86e7 0x93e41281331495) (w 0x1961e88065024d 0xdd604380db0715 0xb8a036c58300d9 0x99c57f406780ce)))) (q (q (q (w 0x1cb21c6c36f0726 0x48404943fb8436 0x1e741ac87cd07fb 0xccc198818306da) (w 0x1f32195c0230656 0x14241ab83850826 0x9843ce81d50306 0xe4c558823d04ce)) (q (w 0x1ef44d083fb0656 0x29c2130c7f90046 0x986130838d06de 0x177c6df8ed70fe9) (w 0x62411d42678382 0x31841f387f48313 0x1ff43fc823d045e 0x75c29e84cd12f2))) (q (q (w 0x2684133827b0312 0xb8c0c2836b0ffe 0x1d2c32f872d0e36 0x384113821b0452) (w 0xca416682c30f0e 0x8c3fb87f90f7a 0x62617b82610ffa 0x26d2117c36f00e9)) (q (w 0xe6411784cd1a86 0xb8c14480db000e 0xbdc027818505be 0x1c6c113865f0ffe) (w 0x6240c1836f0452 0x1fe401187bd04c2 0xae43e6404f8fee 0x1d41ac879d0512)))))))) (q (q (q (q (q (q (w 0x199402780c906da 0x6240c1836f043a 0xdbc3ff815b04c2 0x1fdc3fc81890306) (w 0xe2027c2610ffa 0x5ac039835b00e2 0xa2414b87cd141a 0x98410e82170cf6)) (q (w 0x3840e781c902fa 0x1ef4027832f0f0e 0xd7406240718046 0x5ac03982390192) (w 0x1e1c07082170512 0x72413080230f7a 0x1c402781c3065e 0x1fd46e080c08313))) (q (q (w 0x1634064874b0512 0x62462f8227042e 0xbdc027832f00e2 0x9843fe80230ff2) (w 0x1c6558879c809f 0x62606082d100e9 0xe340c480c900d1 0x1c20c4c261009e)) (q (w 0x1f340c482890572 0x1c6027821d0cca 0x13c03887930725 0x13c1c687ff02b6) (w 0x1fdc3fc82610ffa 0x1be1ae806e809f 0x1b2c14482970189 0x3b342d9879d0242)))) (q (q (q (w 0xbdc01187bd11ea 0x16e447686270f9a 0x306c0c289ad0b6e 0x1bc62f8183041e) (w 0x9bc4bc85870726 0x319c2a44071809e 0x60c2db820f00e2 0xe4c0378c5f135a)) (q (w 0x13c2c3826f12f2 0x4bc033404f8046 0x89c10182410cbe 0x1ef43fa82fb0f9a) (w 0x6140184067840a 0x52c4328c1b00e6 0xccc3c380e100ce 0x8c3de82f714e2))) (q (q (w 0xc6498826f0b0e 0xc45698cd900a9 0x161c011893118fe 0x28843f4403184de) (w 0x14c40a3812300ab 0x9bc2c387ff15a6 0xb7403440678062 0xdc43e6879d0242)) (q (w 0x1be01187bd06ba 0x2b4c033820f0a91 0x8c137858700de 0xa2414b807480cf) (w 0x306c039899f09e2 0x24e456987cd0f3a 0xdbc1ac836d041e 0x161c01187bd0302))))) (q (q (q (q (w 0xc6033803104de 0x1cc4cf82970181 0x161c60d823709e2 0x1bc0eb82ca80df) (w 0xda4168879d0242 0x33640c187cd058a 0x161c3de8ad3153a 0xc4033802304de)) (q (w 0x2cfc0ce8cb280df 0x1bc1b5835d0306 0x9bc2c380670062 0x299c51088fe8063) (w 0x1fe41ae835b0ffe 0x5aa033c7f70062 0x1e402d406f81c2 0xbd402a405b8ee6))) (q (q (w 0x5bc14240558f9a 0x15433180e10f0e 0x1f3401187bd024e 0x1e7202ac04f00ce) (w 0x8c0b6816f07fa 0x66c5418d7280cf 0x49c33180670ee6 0x1c601187bd0f9a)) (q (w 0x8c3de806f0f0d 0x1ff2037c77300f2 0x122436c81030bc2 0xaac1ea83a508f6) (w 0x47402d89dd02e2 0x1b9406d80e50236 0x49c0cd80290cc6 0x1bc440879d04e2)))) (q (q (q (w 0xe0c3b9845500f2 0xc43fc804f0f7a 0x16343fa863f0fee 0x166202dc02300aa) (w 0x1c431f882302aa 0x1c6c10d8753009e 0x1fe402a858d0452 0xf4a018c7f70062)) (q (w 0xc404782ab1636 0x18fc049811b104e 0x8c02a80710192 0x13c02d816f02da) (w 0x189422485ea8063 0x13e3cd8a67029a 0x60418d8cf9007d 0x16e16c835080ab))) (q (q (w 0x1be4d781ad195d 0x2b5a038cd1d04f9 0x1440e3802f159e 0x15602a80b880eb) (w 0x269a049c58900d1 0x4c40b140c18992 0x38412040c580fe 0xdd410940c98f0e)) (q (w 0x60c038819f0f5a 0xd8c09b82830172 0x1c608d836706be 0x71205cc26318a1) (w 0x60a081c1631036 0x7e449d893916fa 0x18fc464411d8b16 0x93412287288247)))))) (w 0x1b1402b41378416 0x51e1c180578436 0x144427283b10395 0x2db))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(3,1826930),(5,2515303550009019421672902249234470),(7,139104395567159),(11,8781708649256550039720),(12,14966702233),(13,1053962723422060682),(14,842273745229897842),(15,1058466319492538482),(16,16106659887),(17,1581239),(18,76171477238717773614473330),(19,777458383382388615679209488424),(20,213009),(21,213006),(22,1630361895557357579),(23,1139547609688113266),(24,15705055407),(25,8120705079),(26,76473450493254742402875572),(27,1450049),(28,19194314774),(29,96723216136084338197930039),(30,122607359049743),(31,1121499123901980838),(32,1116994972370346042),(33,981886985562406939),(35,3947868972741845794834),(36,4169446095850628931631),(39,4612226513062419324993),(40,14832844914),(42,1121499123834781831),(43,9150666030035837132847),(44,126453904728178),(45,292764215570391063),(46,76171182126824892633342016),(47,9298280541962477576307),(48,69822218379288215059652634),(49,1612345298024603689),(50,13623754766),(51,106113677795387),(52,1949810),(53,16175128690),(54,1085496717980836020),(55,6491148537296380845987170557026350),(56,6899906535768206827634),(58,1139547611097415794),(59,35737282232337),(61,508963386433069073),(66,1017933924792713330),(69,1053962164941045774),(70,8634112156672665083962),(71,124257364500594),(72,1139527814250438770),(73,15772475506),(74,385050),(75,1135035763588563019),(76,1135039063197958186),(77,8634112154473641828406),(78,98967926202513),(79,91277847448039477437923375),(80,130872971774374953070288910),(81,15053083657681976754216),(82,119859251167384),(83,9335174018562608398450),(84,1058472919313989746),(90,34457448275268036261675048),(91,132506923581613),(92,6457139642003507781767),(93,842273747041968275),(95,1121508470824583282),(96,623992510151619887963641053340),(97,175929981149239),(98,19193880587),(99,14905446625006609326090),(100,10200997914),(101,120406120915058),(102,9335137998015014084826),(103,16644571318),(104,65288783476248604570755222),(105,75264524664630714949877934),(106,113648177709826069652488308),(107,886401642377635721902182293551),(108,1058472920589369458),(110,124259109585010),(115,1992356458997280227334),(116,124258908258418),(118,1040455773703315625),(125,75264155639667351533183090),(126,385046),(127,17833685210871661313736710),(128,138555110105300),(129,292764765326098446),(130,109417084915129658790273098),(131,1080966727188471920),(132,9150449853955188465722),(133,138554571759663),(134,4612095881731566403606),(135,6863013050369096867955),(136,1121528813869990002),(137,136904634441842),(138,9335174021861546049650),(139,1425430),(142,1058448728514576526),(145,8670974120176542671014),(146,1441220604597821493),(147,428),(148,76171477301774764259303488),(150,6107512851),(154,21476409400),(155,37480722140570882396266543),(156,1135009920837574749),(157,173177041035278),(158,8080516178031825715357),(161,67103500542408130997485714),(162,4126125166683064173642484422395012804478689324),(163,1117024661197561903),(164,792729752825872427),(165,623997044324505298112966164651),(166,532536),(167,1080899648455303210),(168,7505387883296789250697935456788507),(169,4126130632636805403974371225820104741190328347),(170,7708211985079540732558256110395490),(172,14832279698),(173,563016481593237611),(174,1040432681274695731),(179,109412398879118454434881627),(181,180238),(182,113652235457531251960594505),(185,67404514350054094482522262),(186,503677388511116232134092336718141211467820),(187,124259512238194),(188,1581110),(189,222104838832168),(209,747788327763868571996120236046),(212,9150666053128802877545),(215,14698569842),(217,100617462112370),(218,134155586912370),(220,129208120270962),(223,842271545871089778),(224,15705333875),(227,139104933027954),(230,1693419988130267192),(232,120410819158130),(233,7464223873909382567510261274902572),(234,1657386792527921200),(239,208915598835820),(242,208915598835804),(243,17531121683048928624328710),(244,102816619585650),(247,21475369016),(248,1657386792259289136),(250,120410080493682),(251,15436898419),(254,1017928977057505394),(255,9298276030116244635762),(256,842273745968218226),(262,101716906614955),(264,1139547610761887858),(267,136351656902706),(268,139103389261938),(269,413),(270,432),(275,420),(276,416),(280,424),(282,124259646742642),(288,213014),(291,120411020378226),(293,1139547609621012594),(295,409872651033993238),(296,69520134538887693346340978),(298,175926222954521),(299,292760367212609550),(301,100609273831450),(303,124259512262770),(306,9335174021861613166706),(308,1121520564580032626),(309,58337570698438026057629811),(313,6899902034917157068915),(314,517972787932479526),(315,63779392733266),(316,1139547610090455154),(319,134155586986098),(320,9298239943588489093232),(321,842274297670066290),(323,1099002566443196530),(325,1117012566838542363),(327,842274297670320242),(329,9298280536463375671411),(333,16980123676),(335,1139547610493157490),(336,34456525915544701768908806),(337,175938505015478),(338,9187559539074112331943),(339,3959832602),(340,8855473083357954695207),(341,120406859235442),(342,4966629390),(343,1062978712393834539),(344,58827831918639),(345,1515585),(346,6789226027889065418800),(347,950359589014364275),(348,172627285393437),(351,1121520564311597170),(355,3959832618),(356,463901001410535438),(357,3959767066),(359,35737282363409),(366,63225878470682),(368,9003087595286742491250),(371,70730646814484068185931814),(372,1017933924591100018),(373,1080983769819512859),(375,15791237168294919626778),(378,6107389974),(387,7785363769252576936051),(390,69521425964077096524365939),(394,9334894775044410531954),(395,981884784526180375),(396,8781636564172909142130),(398,100616656707630),(399,33853944816850376856051752),(400,986388934044049522),(401,35737819103257),(411,463901001343385614),(412,8634076146574324047986),(413,120960977551474),(414,104581381609640745281486940),(415,8855473083357954695210),(418,1072173342223984410392617238551),(422,29058670640),(423,842273747041992818),(424,4362534960),(441,837770147750010995),(443,1139547610090717298),(444,1135041810433212531),(445,56524071293057989585592434),(446,517946396431958042),(447,6107144206),(451,58830449360938),(452,59380809293866),(453,1745010702),(455,70730646814484620961644594),(456,6899902032168378056819),(458,16040943662),(461,1121516714007257202),(462,63779392602162),(463,62126769258513),(468,1711436585663029293),(469,1121520566325100658),(474,16644571191),(476,563009333223759920),(477,4243233054552609906714),(478,6107389966),(479,11878801464),(481,1116998272919207993),(482,4362461201),(483,58827831894042),(484,128649035210778),(485,999919528296235122),(486,138554572800047),(487,30239925518358),(489,8634076146020205543538),(492,9150638968851158327395),(494,13872514559911175979064),(496,40686628233238),(500,517973337956999210),(501,8486484121854327742506),(502,173181470933100),(503,1630361895557636173),(506,544999333566095415),(507,517972784979550255),(508,108203325485551235583762470),(511,7261682063566002567025611843829807),(512,1062978718232633387),(513,1058466873409642610),(514,176480005816428),(519,359),(541,126458535534739),(554,16107307089),(581,1139547609419407541),(582,136903761952921),(586,122059280818311),(588,9187482952041386860713),(600,15052962048396000591900),(604,121510733349021),(606,114852565094406983399596124),(608,71939572589096243238879400),(641,1121523315976364201),(667,9187577553475172237522),(688,33853944816841031007174696),(689,7383589410300383460056998363914283),(696,32438411804694),(702,9335151511563212128460),(726,9187577559522486190290),(727,307042983687456023622700843014),(737,896373164769245056595105497114),(755,9335174030110903435433),(756,50031738830870),(786,532528),(788,157234122432526),(801,563016481593196636),(803,68726725247041),(804,544997684231733304),(806,1441278886633414721),(807,213856219643910),(809,216055242899462),(811,213308745809960),(812,222652312666118),(813,224851335921670),(815,3449143),(817,3514655),(818,3547451),(819,4612194984015327617106),(824,3383583),(829,3547423),(830,216057524879400),(831,218256548134952),(833,3187043),(834,3186983),(836,3186987),(849,3186995),(856,1139543212648317098),(858,3547447),(864,13208332681418425950255),(865,1441220604597829680),(871,3547457),(872,1035949974583132360),(877,3318099),(881,43985431379982),(882,3514703),(884,3187027),(889,3506368),(891,3514715),(895,8191340772507713495179),(896,1558304301049856059),(899,86447531024242070625108015),(900,3449191),(908,8486367065094702358570),(909,3416427),(910,16175054863),(919,13651153631026661179442),(923,2351296),(935,8634076146022420430995),(938,25841342136342),(941,13208413754460270542886),(942,1414189110826229786),(983,9298239982621621100591),(985,21542330394),(1013,4612194984015327617050),(1038,508942495779250202),(1040,136354877808745),(1041,128658296430691),(1042,157236270161942),(1043,14631010331),(1045,12482994203),(1047,14564294809),(1050,1035947773545725979),(1052,563016481593032760),(1053,3481959),(1063,1058448728514674830),(1064,11142297321521979711530),(1066,1441214007528063023),(1073,157236270161934),(1076,34456378341592113233592338),(1077,11437526296992653131814),(1083,216198623455821838),(1089,122055857741895),(1090,1044962122311065775),(1091,136904768422041),(1092,28110587807869520008265734),(1098,106114617417881),(1099,3416379),(1101,10537107514),(1103,1121528813870252208),(1104,3099395317540793450536),(1106,3481903),(1113,3547439),(1116,139103053766856),(1118,136905573728409),(1120,136352328237113),(1122,213310893555784),(1123,842267148361449518),(1131,3416411),(1132,12550733981),(1134,1139543212648112304),(1138,9150404801458388541468),(1149,157244792987695),(1150,3481969),(1153,3449203),(1155,8486484158686758821927),(1160,1918659564040838266886),(1161,32340684347767820887670790),(1162,3416435),(1163,11142315338119445266446),(1165,9150639008432972570679),(1173,136904768495769),(1174,1071985919098314891),(1177,9335052420824927125704),(1178,3481963),(1179,139104060407989),(1183,75264524642109965081100456),(1196,6899906535768945041562),(1198,122059885191318),(1204,8634112159971199967296),(1205,9187577558973267247304),(1208,1914056233065988110),(1209,136901547171993),(1211,106115221422129),(1214,8120705049),(1220,224307956056145),(1221,1121530462131003561),(1226,12282159242),(1227,999919527894032538),(1229,21475369008),(1232,138554573144173),(1239,175930249584696),(1240,1558361475654434842),(1246,157233854144537),(1253,5050924178590775604089392517693582),(1263,175926222921769),(1265,160950038792278780000107315206),(1274,16175161566),(1275,13208413754460270772294),(1278,116010826260627),(1281,15772475614),(1283,3408064),(1291,8670969634721743126733),(1296,1949915),(1297,1441220608355999797),(1303,19193348113),(1307,8389140528),(1313,8855274888140710928435),(1314,16175128798),(1321,172629432950834),(1324,12885286934),(1337,68727597850716),(1340,1666466560019808338),(1347,9335174027361318961352),(1348,1666466566462398514),(1353,9150584976239540486169),(1362,562985691509047338),(1365,175929444278319),(1366,1378133375638200343),(1367,1085496717980950733),(1372,1058470171944280203),(1375,1071983720075436198),(1381,32038452888361113923944458),(1382,16175194158),(1384,9335052420824926757018),(1386,1058448728581857422),(1387,16711885004),(1389,986391134678147211),(1393,1121523865061171353),(1394,75264155666690596819886233),(1398,21543215118),(1402,1121523315305275561),(1404,65288783422205408773849233),(1405,9335137998015013798062),(1412,1067475172176052429),(1427,1121523865061097589),(1431,13208413748962376736809),(1433,34456489031063754745643026),(1443,777520040665255826518918438959),(1450,8486502188484740440214),(1462,1558304301117038618),(1463,224854087524358),(1466,1747432393037717551),(1467,222657211752454),(1469,1819489987075645487),(1470,102816485294234),(1476,1630361895557619754),(1479,12953387165),(1485,16711884824),(1496,98416425255046),(1499,1035949974179987590),(1509,1135039063399309484),(1510,127007821758663),(1512,31131758528153741401669642),(1515,11437499272096421175334),(1521,71032730830600308289519770),(1539,126456051392551),(1560,15772401839),(1567,183631797108750),(1568,100617260753031),(1569,8670987648018593210506),(1578,8228076619823022727334),(1586,1139543212648267957),(1594,132505379938449),(1596,13355929156955920621615),(1599,76171514199768713148104873),(1609,1049465171914457298),(1619,15503966383),(1620,19193520150),(1621,29058523162),(1622,106114214731921),(1623,175930249584688),(1624,13208386729564038815782),(1626,1071953480081793039),(1629,1035949970153324627),(1650,842273747646120104),(1653,9150404784419448447030),(1658,8670969634171383144587),(1662,8633913996085943459883),(1669,1040432681274720431),(1677,11437499272096421175318),(1689,828762948898177171),(1697,14630608971),(1701,3357573160184586780686),(1704,9150620988537844391975),(1709,183623408468015),(1715,10268893322),(1722,222654258888719),(1728,6863017558368784269427),(1733,213858971246598),(1736,563012083009732650),(1738,13355960682153648021546),(1739,16175055023),(1745,213858702778378),(1747,66524816007216),(1764,157233853874183),(1766,891425031574052344718489354278),(1768,767614100285683728870908674075),(1774,1085497268340654256),(1779,1071985917487882413),(1781,1414189110826254383),(1782,777460801234050365134383431720),(1783,4612203994514123972650),(1789,7583834159),(1790,1085494517279621265),(1792,1010267275345448851108805279782),(1793,7261399777570449922909246547361830),(1798,157236270161967),(1799,176477723648047),(1813,76169411027718040785748122),(1814,8634076146574324023435),(1844,8781713157805120503947),(1858,101167351930931),(1866,136905372278937),(1878,157244793782286),(1886,1080995317913796655),(1896,15503966254),(1897,8670811988390934077609),(1898,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x532066c0cd18c9 0x24b4139417184b6 0xd20c4c63f1886 0x2543d64035819a) (w 0x7bc0dd8dec819b 0x66e36786651336 0x20220cfc4cb07a5 0x30c40841ad899e)) (q (w 0x1c6038834e8387 0xf2a0e2c0230fb5 0x8c13541c98996 0x52e2c2814a8397) (w 0x1de3ed80770ee5 0x73e3e482dd0f71 0x1282101c29905c9 0x23c042420b835e))) (q (q (w 0x1924441875a811f 0x14ec10481e6841f 0x32c20f3c3d71712 0x5343f34209881e) (w 0x7ba109c2f70046 0x1f9c12882f70f66 0x1eba117c7ad0046 0x19c4362899b00d6)) (q (w 0x84c17880db02c2 0xd8c715811b045e 0x1f9c0f4818102fa 0x1a2035c7ad0046) (w 0x6840c182d105c2 0x1d52034c1e9051e 0x5fc1c0807103ae 0x1a40c281b101b6)))) (q (q (q (w 0x84c147828305e2 0x1eb401181e900d6 0x25c4d880e880d3 0x266c11e8ad509b2) (w 0x19c43f988d70d8a 0x58456d80530ce6 0xd3c05d811b0012 0xbc468580db06f6)) (q (w 0x8c3f381e90506 0x2cca029c21300d2 0x1932034c1bb040e 0x19c40b0406b8d8a) (w 0x2ee6d1865680e3 0x5fe1a3804b0691 0x60615382d70481 0x46619a848d0231))) (q (q (w 0xcda0d0c00b07d1 0x132c06041b1810e 0x7ee0fd8e688183 0xa72109ca430f85) (w 0x4cc3e4422f84aa 0x1b1406142378fb2 0x209404180e684a3 0xf212ac0c510c6)) (q (w 0x198c0b1837d03ae 0x9b43ed425b824e 0x6403c86250ee6 0x96c06483bd047a) (w 0x4cc0b8425b8266 0x96c3de80230fb6 0x1f3426580070fd2 0x2dec184814c84b7))))) (q (q (q (q (w 0x1e1c0b580df16ee 0x8c3ed821f0032 0x236206fc4cb0fd2 0x209c06f87ad0932) (w 0x37e12d802b0996 0x9860c181ed12b1 0x75c0768d950fe9 0x5cc62a81c10fee)) (q (w 0x9840be81991da6 0x25f43c340ed86be 0x36c076801902e7 0x1ff4118816b126a) (w 0xac08d882701be 0x96c26587e9000e 0x1f6a015c0230fb6 0x3b601180df8c4a))) (q (q (w 0x208c1c3402b8056 0x8e43fb81a707ae 0xf43d681d703f2 0x18fc0158073010e) (w 0x96c26587e9000e 0x23040a580988057 0x170c25482df126e 0x1fdc1c485570792)) (q (w 0x52e3de87e903ae 0x60c0a5835f104d 0xf5c1c38823033a 0x7b40c280310fee) (w 0xf411c8ad503ae 0x1bdc3f4863f00e6 0x24d410e86b5024e 0x67446c403d8462)))) (q (q (q (w 0x141c1eb8c3e8297 0x52c09181c10fee 0x208c0f341238c7e 0x48c0fb81890fee) (w 0xdfc07280e30f3a 0xd043d6803d02d6 0x31411889350dca 0x1fa43de81270cc6)) (q (w 0x26f400c8786807b 0x49c331803d043e 0x132c003802b0f7a 0x38407e400784b6) (w 0xac07687bc8057 0x8f43d680190f0e 0xdc0034019800e 0x25ca01bc0230fb6))) (q (q (w 0x369c1a887fd05ee 0x1dcc136809d0fb6 0x64003823d145e 0xdc3de81270cc6) (w 0x209c1ad80de807b 0x1c11e825b007a 0xc041a8403d8996 0x38401c826d0fb6)) (q (w 0x49c331803d0f0e 0x8f400c80370f7a 0x35d40bd4007800e 0xde60383ce8033) (w 0x100a01cc3e31bcd 0x13640ff403d8972 0x8e4106823a813b 0x1c4ae83a081bf)))))) (q (q (q (q (q (w 0x48e244802e81db 0x1eb20a5c00708f1 0x3ac02c417d8466 0x1c1938ae481d7) (w 0x6762b682108313 0x2dba045c0870115 0x1c6cb41f98106 0x12c026838683ff)) (q (w 0x7b60f687ac841b 0x1eb2108c4bb0f39 0x7441d5411d823a 0x8e617b83be8467) (w 0xe2a11dc82b0fd1 0x1a2c329807f025e 0x346c1728305032a 0x65610e86b5052e))) (q (q (w 0x1c42068c32d01a1 0x1b14037425b8c9e 0x1be11488970436 0x18436280db00e1) (w 0x1fda038c7f90c9a 0x1fe43ff8261809e 0x99e16081de84c7 0x9ae26a865b0e09)) (q (w 0x2912136c65b1311 0x1c6184271800e 0x18606d806084f7 0x57213ec1ff0f59) (w 0x225c0868a5305ee 0x4cc03088250ce6 0x57600389f480c3 0x10c2141c0071405)))) (q (q (q (w 0x1114142c65b0dda 0x19c4035428f825a 0xb0613d87ac80d7 0x278a161c0070c81) (w 0x94c12c807f0106 0xc1a162c62502d6 0x30c3e342cd88da 0x21c126825685a3)) (q (w 0xbee06187bc85c3 0x1eb2193c1dd068d 0x6040f743298562 0xcae10d86c50242) (w 0x1eb4043813b0eb9 0x4ee3ce812103fe 0x1eb4196c007194d 0x9c43fc8dfb065f))) (q (q (w 0xce01987bc8663 0x902198c3310fb5 0x1f4a0fcc16b03f2 0x362c5ba43359bf6) (w 0x1fa21a3c1631336 0x30c457d43518792 0xd7e003833103ee 0xfdc48b8191068d)) (q (w 0x1eb43fb87f5010e 0x198c10d86c503fe 0x1f3410e88b3024e 0x5421a3c33106be) (w 0x54c3ce4151884e 0x54e003811b0242 0x27f40c282f7041d 0xdcc5db830d060e))))) (q (q (q (q (w 0x277c565420f800e 0xdf46d385e3040e 0x36c10787bd01aa 0x1fe417a80c50f5a) (w 0x8ec3fe87f511f6 0x1d2436283470fd2 0x1c2409386630436 0x195a107c331044e)) (q (w 0x14d410743079b16 0xdcc004420f8f9a 0x7dc55c830d8876 0x83c6fd87ad0546) (w 0x86c36283470ff2 0x10a4462420f8662 0xe941f7812d0c9e 0xd446a1802d0e02))) (q (q (w 0x1fdc3f481270dee 0x1fe44fb83f9002a 0x1fdc3e687fd0fea 0x89c38488230476) (w 0xd1c1078a070e36 0x8f40a442a38662 0x10243d681f10a82 0x86c3968dfb080e)) (q (w 0x58c0c281f180e6 0x54c4fb83f91042 0x1f343fe87f50ff2 0x1c6c15188230fee) (w 0x281c33187091206 0xd1c1078127044e 0xc4418f420f8662 0x28dc51181e503be)))) (q (q (q (w 0x1ff43ff85df135e 0x83c10d86c50ea6 0x1e1a0f2c5910a6a 0xc2c18980271d0a) (w 0x1ef4332825905ee 0xfd410e8a37029a 0x1ffc08585df0a16 0x1f343fe87f50ff2)) (q (w 0x83c198853503ca 0x7742ad853c8217 0xfbc22288a083cb 0x288c0b683a90376) (w 0x1c2438d814d14e6 0x9dc36287490ea6 0x86c1138a07146e 0x1ff43fa87ff0bbe))) (q (q (w 0x83c08588230fee 0x10140f7410b8662 0x46c2518236841f 0xa4402342a3800e) (w 0x11e12082a7015a 0xa8a085c10b0fb5 0x1e6425d8ad102a2 0x1f2408d82370242)) (q (w 0x281c38d82271206 0x2b443ce4151800e 0x46c08581af000e 0x8ec3e687ff0242) (w 0xa8e06d82aa846f 0x310417981b301bd 0x6ce07a858b034a 0x1fc12c825313c5))))))) (q (q (q (q (q (q (w 0x25416043118c4a 0x109c54980e6863f 0x1fa41eb8701025a 0x36c09386f70fee) (w 0x864006807f000e 0x49c331816309b2 0xcc408582d30482 0xcc11b87cd063e)) (q (w 0xa3c38040338ffa 0x9ec406833d012e 0x3404a87ad00fe 0x49c37b87f3077a) (w 0x42c11b87cd0482 0x1c740b140338066 0xbdc3244097800e 0x6bc0e48b5508f6))) (q (q (w 0x36c3e787d5000e 0x90433180970fa6 0xcc11b8331024e 0x6cc06640978216) (w 0x49c331816300e6 0x90406d81af176e 0xa241534219800e 0x25c10c84d902ee)) (q (w 0xcc11b810b0662 0x86623d8648812f 0x1362147c2fb0fa9 0x21419d80ed07be) (w 0x1e3c25d8091035e 0x1f1419580e10f4a 0x1b1414782fb01b6 0x25c11b82410436)))) (q (q (q (w 0x246198810b0066 0x257426c803d105d 0x1e440d780850392 0x1f1c19580e10f4e) (w 0x90406d80910fae 0x8dc0858331012e 0x6ca019c0070066 0x2b4034403d8196)) (q (w 0x294c1a589af195e 0x19cc33888970d8a 0x8ec18f40698266 0x126c25582848123) (w 0x1fc1eb8b6d025a 0x198c0b1800d0dee 0x1f4411d8241024e 0x42c04880330f96))) (q (q (w 0x25c11d8170812f 0x10c099803a8197 0x2b412a87ba8077 0xec12082a70302) (w 0x25c4d783c301f2 0x86c36281270cc6 0x10201dc0cb0066 0xec08d82ab01e2)) (q (w 0x6cc26c40418216 0xebc04380250f5a 0x1cc0d7895d08f2 0x2dec3124097800e) (w 0x86c3628a231aea 0x58c06d80968197 0x49c33180410482 0xec08580330c4e))))) (q (q (q (q (w 0xf9404e40418662 0x5cc3d28009096a 0x7d410580f101ea 0x46c0d783210556) (w 0x189c1988121000e 0xcc020803b0216 0x2b41038868812f 0xa9c16581bb0616)) (q (w 0x1ff451b814d0482 0x42c020809705a6 0x10608480338066 0x46c00f8d670555) (w 0xcac0c084d911ca 0xf0c0a687bd010a 0xec0198041029a 0xce3ed83310216))) (q (q (w 0x8ec3b9839f0ff1 0x704442403b84e2 0x1c603887cc8083 0x25e33f87270ac5) (w 0xc3c18486c503aa 0xd3408186710e6a 0x21c47d824d10ee 0x1e1c10280710f5a)) (q (w 0x142424581890306 0x1fe411d87cd0a46 0xef4006831080e3 0x1c4006c7bd058a) (w 0x1f343f487f9082a 0x74a038c2710066 0x7641878309012e 0x21dc08188fd0d8a)))) (q (q (q (w 0x105412686770ce2 0x8ec3fc878710c6 0x1eb404387cd0fd2 0x9c426f8607065a) (w 0x1c401980978912 0x1c618804080e3 0x10440e87ac8083 0xbdc138823b0ff2)) (q (w 0x10601980710c46 0x1f343f4800d0ff1 0x25c138804100e3 0x265423940418066) (w 0x37c28382cd0112 0x30c40d381c11b02 0x352a04bc0070b1a 0x9342b783d10802))) (q (q (w 0x1fe40c1808b0dc6 0x21c3e687e90476 0x2bd424580970f5a 0x352c2b682ae812f) (w 0x2b5c04586e3049a 0x1fa411d87f9010e 0x25c19687ad0f9a 0x1f4c16e87c28117)) (q (w 0x343f4409785d6 0x10404580970f9a 0x3601982710076 0x1843268e0f0f59) (w 0x1f343f487ff0ff2 0x36138800d00e2 0x1fa43fc806b1c19 0xee19687ad0f9a)))))) (q (q (q (q (q (w 0xc8c3c380510245 0xee01d823b0f7a 0x982020c0831b91 0xec3ff87f90126) (w 0xcc3038271001a 0xee0878cba801b 0x16ec2b48525017d 0x2f42030c5831bba)) (q (w 0x162035c12f0256 0x2b5c017405981e6 0x11841794071833a 0x29c1bb83250332) (w 0xec380402f805e 0x25437b80db0f5a 0x1fa43e681270482 0xee00387f70476))) (q (q (w 0x23ec0f080690bd1 0x1d43ff81ff0f5a 0x1fdc3f487cd05a6 0x96405a40758066) (w 0x77444b82b514a6 0x15c4127867305ee 0x22e1698825021a 0x20c38080af0509)) (q (w 0xbbc43180c50dee 0x12ac04580db00d2 0xb4c01787ff0fd6 0xafc6a187e900a2) (w 0x1d43fc80490f5a 0x24426c87f70076 0xcc3e687e90476 0x3c3ff400d801a)))) (q (q (q (w 0x3a5406889af0306 0x12243fc8169068a 0x1e7418887731b46 0x36c072807900fe) (w 0xbd41de832b0d8a 0x1ef4052821b043a 0x343e687e90476 0x74407d400d8066)) (q (w 0x6ac0548abf0742 0xf7c1f280d90012 0x140c17482bf002e 0x1b4200bc5890372) (w 0xbe00384330902 0x1aa01dc48500bd 0xbc2024c9170522 0x109c2e582890566))) (q (q (w 0x240c0b580db176e 0xd22034c007044e 0xa242ee811b07da 0x1c07481b50942) (w 0x71c12585ac80d7 0x91a03ac007035e 0x36c56b83e10746 0x129c155899707a2)) (q (w 0x14da03cc007035e 0x1c0d781c70496 0x22e0f0825680ff 0x21c12682830fee) (w 0x1c3fc8ca70f5a 0x54a048c2710f9a 0x2bec04a87f71046 0x7dc3e68d970f5a))))) (q (q (q (q (w 0x25e00382271206 0x1eb404380491bd5 0x208c02381e503fe 0x6ec1d08aaf0fee) (w 0xec51b89af005e 0x1b140fb80970ffe 0x199445987cd0436 0x5c201dc7f5043a)) (q (w 0x1fdc113890302a6 0x7dc1868ab91046 0xec3fc8dfb0f5a 0x1f340068a070e36) (w 0x272a023c0330122 0x8f417b81d70bba 0x28dc4d78def03be 0x1cc02387ff1342))) (q (q (w 0x2ae43fb882300d2 0x37ec3d6830d06e6 0x7dc006803b0ff2 0x1c6c10d87530d8a) (w 0xcc04887f5140e 0x31d425c83388077 0x8f43b9889f1bfa 0x21c0f08257059e)) (q (w 0x1fdc0ff87ad0276 0x1ffa023c007002e 0x9340454049809e 0x1fdc19687ad010e) (w 0x1f3402387f9002e 0x8f403087f6802f 0x1b141a58caf03c2 0x19cc3388c75112e)))) (q (q (q (w 0x1e408d816300ee 0x1d43ff80870226 0xec00b81ff0f5a 0x11e3e68033001a) (w 0x50c26480391795 0x2400f831903f6 0x1c0d7803d0b16 0xbb40448148803f)) (q (w 0x1dcc0cd80f51762 0x8f412e825316aa 0x83c1dc875905ee 0x1ac2ee84a903be) (w 0x13644d0827f02ee 0x6bc3fc82d3003e 0x1fc3ff811300b2 0x2aaa00fc0070f9a))) (q (q (w 0x1eb4043807915da 0x11c3fc8017003e 0x5e00680330076 0x58a00fc06f1019) (w 0x198c020831116de 0x109c53c4039824e 0xee00386d112d6 0x109c2be8b090c75)) (q (w 0xf62e385cb0bba 0x49c3318ca91da1 0x1eb2030c007008f 0x24c47d80698062) (w 0x1ae3e681270cc6 0x1ac3f4813305b9 0x285a035c1790f9a 0xca43fb4075800e)))))))) (q (q (q (q (q (q (q (w 0x12e441780750062 0x109c3ce847312ba 0x1c14b872f0572 0x21c314829a80eb) (w 0x1d43ff8ca70f5a 0x1d600387cd01b6 0x904654812b0329 0x240c332804100ea)) (q (w 0x89c10e82170cc6 0x1ff43e68297024e 0x1d603584df0046 0x11cc23b84331799) (w 0xcb40664077800e 0x1d403582ab0236 0x11ca030c06101b6 0xccc24488bd1512))) (q (q (w 0x1c3e68787052e 0x89c48180db01c2 0x11e003804700c2 0x36c0708b9b0391) (w 0x5ac023806100d6 0x1c65387ad010e 0x20bc03b404782f2 0x33f46c887c680c3)) (q (w 0x1ae04d87c10f86 0x1ac03ac2970561 0x1de011870680d7 0xa5c1dd8c071ba1) (w 0x49c33181e100ee 0x87445982270cbe 0x8c02387f700d6 0x8c02183c680d7)))) (q (q (q (w 0x92412180fe8087 0x1eb4035808480ef 0x1ae023802309b2 0x1ac3d680430fed) (w 0x374404080768087 0xbac04f818f066e 0x197c0f08835025e 0xf1c10e88b3044e)) (q (w 0x1eb43fb80470086 0x111c217404380d6 0x10a035c5cb0b8e 0x1e613d80438062) (w 0xbdc0b789770591 0x2f5c3b8815f062e 0xbac483807b05ca 0x1eb40118133106a))) (q (q (w 0xa5c02382270cbe 0xd0c03b88508113 0x46c15180fc80ef 0x24aa048c0950117) (w 0xbf4273828b0a12 0x1c1416f830709aa 0x2dbc1a181d90492 0x39418b83370592)) (q (w 0x89c384865f02be 0x8c0238907106a 0x20403b40938266 0x241c049816b05ca) (w 0x4cc097883505d6 0x22cc113865f0046 0x2e3a03bc047043a 0x75c5f1882f15f2))))) (q (q (q (q (w 0x4840448dd10f3a 0x87445980430236 0x1fe403d877300ce 0x2f5c17b81f70fea) (w 0xdc070878701b6 0x8c3d68c07052e 0x1c02382270cbe 0x19e03c87ad012a)) (q (w 0x25429a808b00ed 0x1e43d6804300ce 0x365c021c0230f7a 0x32d41724067800e) (w 0x1de113865f02d6 0x1fdc01880750f59 0x1da03cc0230f7a 0x9bc44a878701c2))) (q (q (w 0x1de2c180230f7a 0x153c32b855704cd 0x75c0ec8bd70376 0xb1c3a9865f0592) (w 0x86c11380871b46 0x2bec01b8c070ffe 0x4bc3ce80770f5a 0x11c0fb87f50242)) (q (w 0x160c01187bd052e 0x1ef201bc04300f2 0xde01b802305ba 0x8ec1518031022d) (w 0x10c0ae811b006e 0xc403380cc8063 0xa3448940318f9a 0x5ac17280810532)))) (q (q (q (w 0xa8201bc2270cbe 0x20417282e3057a 0x31a021c045031e 0xb2402582070cb2) (w 0x38c072815f066e 0x5840218164808b 0x1b02021c67b0d6a 0xf2005cc790016)) (q (w 0x1c23b403d800e 0x19e00384a2808f 0x265a03bc00708e5 0x1c37f4079800e) (w 0x206003893280f7 0x324a044c007176d 0x1c67a408b800e 0x25e0038e2c8127))) (q (q (w 0x1d3a04ec0070929 0x1c01240a5800e 0x29e0038154804b 0x1eb2003c0070415) (w 0x9cc3d640a9834a 0x2fe62187ac816b 0x1eb2063c84f0f59 0x87c49f40cd9882)) (q (w 0x37e08387ac81b3 0x292074c4c10f59 0x2b6c3d640a5843e 0x34e10f80d281db) (w 0x1eb2078c3150f59 0xc401940b98172 0x1884544808a8067 0x1fc028408b8c46)))))) (q (q (q (q (q (w 0xc43ed405180e2 0x22a079cdfb00e3 0xbdc180878d0912 0x1f4c154821317ae) (w 0x1ad4169807101e6 0x1441138903043a 0x1f22028c0330582 0x2c9a045c031066a)) (q (w 0x109c274839d0a12 0x36c02380770746 0x1c2410e86b505ca 0x1bc3ff40f3844e) (w 0x1f34028853500e2 0x14401883cc80df 0x1224079406f80de 0x7e41358e0081e7))) (q (q (w 0x4bc16288030082 0x89c384867b0302 0x9c14a82d705aa 0x6ec10e866505f2) (w 0x86c36289af146e 0x14430385350ffe 0x1f34038806f0066 0x1c4048800c804f)) (q (w 0x9e0378031004e 0x2b5c02f802f0741 0xa0c0ae8026805f 0x19945a386c2804f) (w 0xb72028c6cf0d6a 0xc43ef896902a2 0x208c01e405f804e 0x240c02f832b0422)))) (q (q (q (w 0x9c3e68297044e 0xf5422284b0807b 0x41432380390b96 0x26843ff87f91046) (w 0x1244114871b0656 0x9c1138903052e 0xc43e6803d0fb6 0x1f3401e87db003e)) (q (w 0x1c201cc0270062 0xe60188039001a 0xe201ec1ad1005 0x165463c405f8116) (w 0x1f7c4b483ff013e 0x1be16987dd0fc2 0x17c0378dfb1011 0x1c24114871b0072))) (q (q (w 0x9c10e88b3044e 0x17c14b82b10062 0x1f7a01cc32f0072 0xc43e4805f80ea) (w 0xcd4037c0270072 0xac440440918072 0xe404882971bf6 0x45201cc06f004e)) (q (w 0x1362037c03905a6 0x9c019806f065e 0xcc303804e8123 0x1f2401387d10072) (w 0x2443eb87d30062 0x51c3f0404f8116 0x1fdc0f0814e8117 0x13b414f82f70fb6))))) (q (q (q (q (w 0x13c01c80310586 0x9c019806f09b2 0x214006404f8122 0x98a006c2d30062) (w 0x181c013804f0072 0x9f401cc0710066 0x76c11f8850809f 0x15cc56b85e680df)) (q (w 0x512042c0d301b2 0x87433284cf064e 0x89c48182970e12 0x7840c7800a8123) (w 0x1c243ef87dd12d2 0x2e11382290e36 0x189c3e6804f029a 0x1e2a04fc031004e))) (q (q (w 0xa5c0c7807501e6 0x34c158880081a7 0xbdc06940d9852e 0xc0406c40d38602) (w 0xc4005809f05ee 0xcc3e68627004e 0xb4c26c8115009e 0x4d2005c033004e)) (q (w 0x2140e0829f05ee 0x1b14027800b0a36 0x9c16980310436 0x201a005c0330072) (w 0x31fc074404f8122 0x28dc552823d03ae 0xb4488404f809e 0x346c0c9818b015e)))) (q (q (q (w 0x1f7c3f381e517ae 0xb6013800b0062 0x73c0bf80b30cb1 0x64c018829705a6) (w 0x5ec33e87131b9a 0x7942e5802d00c6 0x1f744b487e70bca 0x1ad42c887df071e)) (q (w 0x1c6c384821d0cca 0x240c14b86070452 0x2c01987cd044e 0xb601880270072) (w 0xb400f804f0299 0xb4c56687cd052e 0x9c00580390b22 0x380a00fc0330c0e))) (q (q (w 0x53417c802d85fe 0x2343e7818f00de 0x164401887d10f92 0x1c2410e88b30072) (w 0x142027c027044e 0x1d4406880101a6 0x181c00f804f00be 0x2c018821d0066)) (q (w 0x1364006400b804e 0x9c403880270016 0x1c2005c7bd0072 0x2e0058031002e) (w 0x4da006cdfb0f71 0xd0400540178616 0x9e1ae800a803f 0x33a018c0c31009))))))) (q (q (q (q (q (q (w 0xd6c0054033804e 0x6a448d83dc8073 0x1d243e0880b101a 0x26841f4404f8436) (w 0xb0403440518fea 0x56c168805c80bf 0x1ff4027821b0d8a 0x1f0c0e187e0809f)) (q (w 0x1b14019805f009e 0x6a019c2c10436 0x2df41aa80b5056e 0x1443fb401b8016) (w 0x1461ab800a809f 0x2a02ec3610015 0x6fc005405f83e6 0x1c60a0800a80c7))) (q (q (w 0x2a03ac13f0015 0x7c0f5408586aa 0x24600f829c811b 0x2a04fc1e90015) (w 0xd6400540b583da 0x3661b2800a81a7 0x2a074c3630015 0x7c44d40f386a6)) (q (w 0x3e60fe800a81eb 0x2a07dc2650015 0x9a4005407b80f6 0x40e0e5800a81ff) (w 0x2ab205fc0bf0015 0x31c0054105803e 0x41e672800a818f 0x2a049c0930015)))) (q (q (q (w 0xd3c0054109850e 0x43609e800a8217 0x2a06fc0df0015 0x3b400540a5814a) (w 0xfe01f800a81db 0x2a087c2010015 0x4e400541138722 0x7600e800a822b)) (q (w 0x2a08bcb7d0015 0x231c00540f181e2 0x48e76a800a8243 0x2a02ac0550015) (w 0x14c005411d823a 0x14e00f81e68017 0x112095c01f045d 0x7c0214045803e))) (q (q (w 0x10e16087f6803f 0x22e431b8ad71315 0x60c0798067096e 0x208c1c383d100ba) (w 0x2d40eb80330582 0x75c160804f0086 0x2bc04d85ca8087 0xea027c0e3015a)) (q (w 0x240648489013a 0x89c48187bd1046 0x6c03a80710236 0x6e16080330086) (w 0x6bc04780250011 0x1d2403480d4804b 0x9fc03f85dd0436 0xce00d82c109b2))))) (q (q (q (q (w 0x943028235012d 0xee12f827f035e 0x91c0c183c10231 0x2b5c1d080e902ae) (w 0xc07b81590182 0x67c155800700f2 0xe6c0644003835e 0xc08d807100c6)) (q (w 0x5dc12f803b0466 0xe26c87bd011e 0x1e019801b0582 0x39c02383130431) (w 0x5ac055820d01b6 0x541d181f102c6 0x208c1fc89f7030a 0x1fd43fb88210fb6))) (q (q (w 0x19ec41d89350ffa 0x8c169821d0462 0x27c0bb401581be 0xb0400384d9002a) (w 0xc9418e803e802b 0xc6c1528d328037 0x2d402a81210306 0xce00380150036)) (q (w 0x15401dc0a90171 0x1d401480090ee6 0x10e04280ed0236 0x15606c80a70ffd) (w 0xa4091803b0ee5 0x41c02a811b00e2 0x8c43a989350086 0x37c3fb88230436)))) (q (q (q (w 0x54019801b0582 0x740be4029800e 0xe0400482150152 0x3ec17482bf01da) (w 0xcc0868029013e 0xb0426c80150036 0x33a003c0070046 0x33ac2e2401580d2)) (q (w 0x201200ec09b0f8e 0x9f4003402987b2 0x1efc6f787c6800f 0x1cc01c8eac8067) (w 0x54061811d0fb6 0x1b3c33d87fd0f7a 0x2fa01dc007043a 0x31a021c395125a))) (q (q (w 0x58c2738073030a 0x874118867b1076 0x46c00a8043099a 0xec3fc88210fea) (w 0x3d44134015800e 0x189c1bb84270936 0x14c41180490fd2 0x350c0628041025a)) (q (w 0x1f6c33d86f7126a 0x1a410e81270462 0x181c16084d90fee 0x1fa43fc87bd002a) (w 0xab200ac27d000e 0x3140298083074e 0x1fdc4118d43025a 0x19ec49a87f50fd2)))))) (q (q (q (q (q (w 0x1c160821d0462 0x2407881008077 0x42406e80cd00b2 0xb0426c803b013e) (w 0x4543334041802a 0x109c05a80090216 0x60c0058059019a 0x1fdc07f827901f2)) (q (w 0x1c3f482c109b2 0x9f406f809f0036 0x1e00a80410076 0x2e3e080330f85) (w 0x68a003c32f000d 0x5611888a5010e 0x32b43de802b0f0d 0x1c02f8183002a))) (q (q (w 0x28841f5401583ae 0xcdc40088070ab2 0x2c75e833f010e 0x1c0eb8027002a) (w 0xadc05e80888017 0x2c0898085000a 0x2e38c8006800b 0x1ee400ac04502c5)) (q (w 0x51c52c80870fba 0x1c37986630a6a 0x5600a816a8037 0x1400d4033810e) (w 0x1ee406b87de8037 0x20ec02b87dd0fca 0x1c00d808b0462 0x14d4019401b800a)))) (q (q (q (w 0x1f7437986630077 0x1c00287b90083 0x1e0c24480468087 0x68401b80db01c2) (w 0xffc173850f0746 0x1ee40c780430fbe 0x189c00d80050fba 0x37ec00382311076)) (q (w 0x198c0194043800e 0x1c40187c30de6 0x11629a80050086 0x229441d806f02e9) (w 0x20245038231122a 0x200c3f08045007a 0x1c31380430f86 0x10e00d8607000a))) (q (q (w 0x1160068dfb0081 0x59c14686ed00d5 0x13c07289130cb6 0x37bc28781e3006e) (w 0x1f7c1ff8969031e 0x8c441d87dd0fce 0x1c6c00680499bf6 0x1160228a07122a)) (q (w 0x14e14682f905bd 0x2024037802d0299 0x14c01d802d807a 0x198c452883b0cbe) (w 0x1f843798231044e 0x1143e188030552 0x181c00280070086 0x6e0ae80058036))))) (q (q (q (q (w 0x244c14685e3071d 0x68401b804f01ca 0xffc0c7851304ea 0x1f743f287b90fbe) (w 0x89c48182311076 0x1b140618d508077 0x244a01ec0070436 0x5402780e5048a)) (q (w 0x49c331816b0592 0x89c32f80531206 0x10c11186248087 0x35d411640438362) (w 0xa645bd80e51226 0x21ac6d381b705c6 0x201440081830606 0x3c01e80530086))) (q (q (w 0x89c32f8231114a 0x5c0f7403d800e 0xfa41c383f10c4a 0x5e10d86c50c4e) (w 0x171a022c2210699 0x39c2f186a50256 0x13c00989130002 0x86c362822302d6)) (q (w 0x1f040f182271206 0x114273851309d6 0x8c441d809b043a 0x1f0400b86250f7e) (w 0xf43df809b0f8a 0x189c00d803b000e 0x60038005004e 0x2c312823d11b9)))) (q (q (q (w 0x159c01a81d7150e 0x2e358806d0b06 0x78c6e68da30e21 0x60c0d081b7006e) (w 0x25a40c7800f0d82 0x16443ee87b90fbe 0x5e118883b0c4e 0x1e2201ac18f0085)) (q (w 0xae0c1802b1d2a 0x16ba007c00f006a 0xfa41c3819107e2 0xd611888a5045a) (w 0x9d46e683a704b5 0x91411f80350442 0x21c31280ab041a 0x26c3e0809501fa))) (q (q (w 0x189c2c8800f0f7e 0x5c118883b0c0e 0x9c00086070016 0x600281f7000e) (w 0x198c29a8033000d 0x21c003400b824e 0x49c3318014801f 0x356a00bc087002b)) (q (w 0xce5e884e3009a 0xde116804b0119 0x1a8c04885c70066 0x2ac11f8b750d12) (w 0x14d40b58163069a 0x1b94331821d0f72 0x240c11888a5024e 0xb7a019c087044e))))))))) (q (q (q (q (q (q (q (w 0x5ea01ec28d05fa 0x76c2678659165e 0x5402780e503c6 0x8c441d816b066e) (w 0x197c0c7803d1206 0x1c022c087044e 0x78c32d8e008097 0xcdc02780e5037a)) (q (w 0x89c481816b0592 0x8c441d818f09ce 0xa44058087009b 0x12e00385910096) (w 0x1c543748b77085d 0x110c1db85150e22 0xb6c41c81cd073a 0x86c3a4818705b2))) (q (q (w 0x73202ac0e50bbe 0x8b44898305037a 0xf602a803d0456 0x5ac0b1804f01ca) (w 0x86c3a481270cc6 0x240c32f8231114a 0x21c2ef8801044e 0x1c0258805100e)) (q (w 0xfcc444404b8b22 0x9d202aca7303be 0x83402a81910026 0x49c331816b02c6) (w 0x8c441d816d0ea6 0x21c02ac21b0e92 0x26c3e28ceb0f82 0x12c3df801d0f8e)))) (q (q (q (w 0x1c00d82271206 0x5a00dc001000a 0x2c01540178a6a 0x1400d80b7000e) (w 0x133c026400b83ee 0x181c2c88087002a 0xffa015c007002b 0x142417b8333029a)) (q (w 0x1dc1bc861d0c42 0x36c07087890912 0x1c118883b02d6 0x2c00380870056) (w 0x6002801b0002 0xecc0de865b0145 0x9d4104822b0026 0x600087bc800b))) (q (q (w 0xb84020400b80a2 0x6c00b88028037 0x1c000811703ae 0x144006401b8016) (w 0x400d800d8f86 0x75c08b401b800e 0x240c49a80488083 0x2042024c231044e)) (q (w 0x1f82022c049008a 0x1143038049005a 0x229415d818f00ba 0x1f72016c2311076) (w 0x14401688031bf6 0x4003801b001a 0x6e4b88230801b 0xb600586250fb9))))) (q (q (q (q (w 0x38c16d8b7700d5 0x634112816b02c6 0x240c09386630db6 0x368c1014045844e) (w 0x114116807d1aea 0x8c411388a50cbe 0x2dec5ba868309a2 0x415d8007005a)) (q (w 0x10400587dd0a6a 0x38c101400b8002 0x1c00b800a805b 0x1441a687b88017) (w 0x2abc0174017843a 0x1c0c88b770f76 0x58c01b87bf03ee 0x229409386630a6a))) (q (q (w 0x1a2404380070462 0x1ee45bd8b75047e 0x415d801700a2 0x5e003800b001a) (w 0x1c15d80510065 0x400b87c719d6 0x402e800b0f7e 0x78c0c380ba8017)) (q (w 0x6c115816b03b6 0x5e0438231114a 0x12243cf816901a1 0x3846d18789023e) (w 0x198c0b5816301b6 0xb46ba402f824e 0xaec00b402d844a 0xb40178030802f)))) (q (q (q (w 0xf145bd8b750eea 0x200400b80510fba 0x86c36280010576 0x1c00582270cbe) (w 0x3400a804a802f 0x5600380170016 0x14401580430075 0x5c0c780150c4e)) (q (w 0x1c005800d0002 0x76c0278bd0802b 0x6c115816b03c6 0x89c4818231114a) (w 0x1ee411f8bd0802f 0xaec3038051000a 0x33ac02a401b8b22 0x83400d87c5003a))) (q (q (w 0x5ac0b18017009e 0x198c15d87c7010e 0x240c11888a5024e 0x1f0404d87bf044e) (w 0xaec04380168037 0x13aa00bc7c10f7e 0x83432c8bd10026 0x198c0b58163009e)) (q (w 0x240c118883b024e 0x684275401d844e 0x2dec00e82250446 0x5c02887b9047e) (w 0x26c3e0801b0c4e 0x8c441d80150f7e 0xaec003800d0016 0x25400340018002)))))) (q (q (q (q (q (w 0x2dea000c0010236 0x78c32c87db00a6 0x38c35a822d0456 0x874459816b01ca) (w 0x21543fc400b800e 0x1b1400582d90fb6 0x2e003816b0436 0x2c4048dfb0fbd)) (q (w 0x2e1388027000e 0x2a006c05b0455 0x2005c001001e 0x9c3dc400f84e2) (w 0x3c3e180071bf6 0x2e00082830016 0x2007c0fd000d 0x94440840158506))) (q (q (w 0x5e10d8625049a 0x2b8c02384f30585 0x1e446fd84890fce 0x4945ba401b9026) (w 0xe8c6ad83db1b46 0x20243c68489008e 0x38406d800d049a 0x1440698182801b)) (q (w 0x343ed8293003b 0x49c00d86cf0dca 0x22cc0b580db01c2 0x40058015043a) (w 0x360038087000e 0x8b416d872f0ff9 0x40c03c81d7084e 0x87445980a500c2)))) (q (q (q (w 0x36c00382271206 0x9b200dc0e10f0e 0x12f40f1840d0956 0x1ff404c8d430fd2) (w 0x1d4c372801b0fee 0x5ac07280e30436 0x49c33181630236 0xa0401e401b800e)) (q (w 0x4a400d88091022 0x86c3a486b50ffe 0x87445984df002e 0x58c0b580e501c6) (w 0x21c00381270cc6 0x1c0058001001a 0x244c116400b802a 0x5617c82d9001b))) (q (q (w 0x1ef400082710015 0x87405080fc8003 0x8c3ed824d010e 0x2e3fc8001000e) (w 0x9da00bc30b03dd 0x9c4005401b80aa 0xd411080048057 0x22cc05584cf041a)) (q (w 0x614002402d843a 0x133c17b820d007e 0x2ac30387f7029a 0x874459809501fa) (w 0x5742c887f5010e 0x1a140cb800c805f 0x712006c24516ea 0x4003802b005e))))) (q (q (q (q (w 0x14e42e3402f8016 0x440488d5b045a 0x2dd400686a30026 0x46046822c801b) (w 0x240c09386e50019 0x21c10e88b3044e 0x2cc058872e801b 0x240c120816b0196)) (q (w 0x2bc1ce4013844e 0x7140004031815a 0xde0ae800a8067 0x20141a6823f0059) (w 0x21c04a80fd1016 0xe9c13a402d843a 0x91401a8bd11226 0xd341068017047e))) (q (q (w 0x1b3c3fb87f51046 0x254055821d010e 0x1c2c8802d01fa 0xbc015800b006e) (w 0x158432140178066 0x1cbc2178397088a 0x2dd436d86a30122 0xd3411f824516f6)) (q (w 0x42016c6cf1446 0x8fc5ba8bd10d12 0xb2008c8b3069a 0x198c0b180110262) (w 0x288c1138903024e 0x4c018821d0d9e 0x171c082814c8023 0x2f4432c85e50d4e)))) (q (q (q (w 0x83411f80050322 0x202c4028029069a 0x22cc04382271206 0x3f404a80ab043a) (w 0x2004006834c800b 0x3f404a80ab043a 0x44267801a801b 0x177c511800d0bbe)) (q (w 0x8743678087000a 0xac019801702ba 0x41698007005e 0x43a000c00b0b22) (w 0x32a40b180db0236 0x1c0438001000e 0x1f6c0108006800b 0x12006c15d0017))) (q (q (w 0x38400740058e6e 0x463c187b9001f 0x22cc12280150299 0x3943c5821d0c4a) (w 0x21c07e80e301c2 0x4400687bd000e 0x7c10e4011800a 0x5617f80148027)) (q (w 0x8c3de800f0f0d 0x4c003400f8022 0x24c6b340118002 0x3c24481af0392) (w 0x359c0e440138002 0x40d78093001e 0x1b04655870e802f 0x1334077814b0746))))))) (q (q (q (w 0x20408d80250012 0x20bc24383df00f2 0x3ac04987f5002e 0x4c0078001035e) (w 0x4e3de8283000e 0x3c0888239110d 0x2c3ed851b0002 0xbe400c80148017)) (q (w 0x53407180e505fe 0x1fdc3fa801100de 0x1c3ed8231114a 0xed43de800b001a) (w 0x52a002c0050f7a 0x12005c0ef075a 0x32b400e400d804e 0x1ea008c00f000a))) (q (q (w 0x6bc005800900ca 0x21c14180a5001e 0x9c40088455000e 0x8c00940098002) (w 0x24001400b800a 0x8c006800b0002 0x209c04a4001800a 0x1400080070072)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h48 h55 h59 h61 h79 h94 h95 h107 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2570633 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4153,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1072 u81 81),(R u98 Z1948 98),(R Z3015 u114 114)⟩,⟨(R u15 Z317 15),Z1229,(R u107 Z2252 107),Z3491⟩,⟨(R Z590 u16 16),Z1400,Z2643,Z3765⟩,⟨(R u82 Z910 82),(R u94 Z1552 94),(R Z2805 u114 114),Z3924⟩⟩,⟨⟨(R u65 Z127 65),Z1130,(R (R Z2059 u103 103) u112 112),(R (R Z3120 u123 123) u128 128)⟩,⟨Z400,(R Z1260 u17 17),(R Z2325 u125 125),Z3547⟩,⟨(R u15 Z621 15),Z1427,Z2681,Z3808⟩,⟨Z952,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2883 u55 55),Z3956⟩⟩,⟨⟨(R Z191 u66 66),Z1185,(R Z2115 u97 97),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z449 65),(R u18 Z1303 18),(R Z2376 u112 112),Z3596⟩,⟨Z664,Z1447,(R (R Z2726 u55 55) u61 61),Z3847⟩,⟨(R u82 Z997 82),(R u98 Z1829 98),Z2921,Z4045⟩⟩,⟨⟨Z247,Z1210,(R u107 Z2200 107),Z3335⟩,⟨(R u15 Z518 15),(R (R Z1364 u31 31) u59 59),Z2604,Z3682⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u94 Z1533 94),(R Z2776 u50 50),Z3883⟩,⟨Z1038,Z1887,Z2968,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4158,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1083 18),(R u39 Z1971 39),Z3084⟩,⟨Z329,Z1235,(R u107 Z2259 107),Z3498⟩,⟨Z600,Z1406,Z2647,Z3787⟩,⟨Z924,(R (R (R Z1630 u16 16) u30 30) u31 31),(R u127 Z2843 127),Z3934⟩⟩,⟨⟨Z139,(R (R Z1153 u31 31) u55 55),Z2070,Z3188⟩,⟨Z405,Z1268,Z2329,Z3561⟩,⟨Z628,Z1432,Z2692,Z3817⟩,⟨Z962,(R u107 Z1780 107),Z2891,Z4019⟩⟩,⟨⟨(R u1 Z207 1),Z1189,(R u34 Z2134 34),(R u63 Z3269 63)⟩,⟨Z460,(R u82 Z1323 82),(R Z2381 u112 112),Z3616⟩,⟨(R Z668 u79 79),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2739,Z3858⟩,⟨(R u82 Z1007 82),(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z4050⟩⟩,⟨⟨Z287,Z1214,(R u107 Z2207 107),Z3395⟩,⟨Z541,Z1370,(R (R Z2619 u55 55) u59 59),Z3697⟩,⟨Z814,(R u94 Z1538 94),Z2782,Z3900⟩,⟨(R Z1046 u17 17),(R (R Z1901 u97 97) u103 103),Z2978,(R (R Z4124 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1108 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3093 u59 59)⟩,⟨(R (R Z351 u79 79) u103 103),Z1242,Z2276,Z3524⟩,⟨Z613,Z1412,Z2655,Z3793⟩,⟨Z936,Z1649,Z2859,Z3939⟩⟩,⟨⟨Z175,Z1168,(R (R Z2088 u33 33) u43 43),(R (R Z3201 u30 30) u61 61)⟩,⟨(R u1 Z423 1),Z1280,(R Z2351 u48 48),Z3577⟩,⟨(R u15 Z633 15),Z1438,(R Z2697 u114 114),Z3829⟩,⟨(R Z966 u81 81),(R u34 Z1801 34),Z2901,Z4030⟩⟩,⟨⟨(R u65 Z227 65),Z1196,(R u98 Z2154 98),Z3318⟩,⟨Z497,(R u94 (R u82 Z1332 82) 94),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3620⟩,⟨(R u94 Z709 94),(R u94 Z1479 94),(R Z2750 u125 125),Z3868⟩,⟨(R u82 Z1011 82),Z1852,Z2948,Z4060⟩⟩,⟨⟨(R Z298 u66 66),Z1218,(R (R u107 Z2217 107) u123 123),Z3460⟩,⟨(R u107 Z548 107),(R (R Z1390 u95 95) u123 123),Z2624,Z3735⟩,⟨(R (R Z825 u79 79) u112 112),(R u94 Z1542 94),Z2789,Z3908⟩,⟨Z1053,(R u34 Z1911 34),Z2992,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u94 (R u82 Z1119 82) 94),(R u39 Z2021 39),Z3112⟩,⟨(R Z377 u16 16),Z1251,(R (R Z2300 u47 47) u61 61),Z3540⟩,⟨Z617,Z1423,(R Z2673 u50 50),Z3801⟩,⟨Z948,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2877,Z3946⟩⟩,⟨⟨Z185,(R Z1180 u95 95),(R u107 Z2102 107),(R u94 Z3223 94)⟩,⟨(R u65 Z440 65),(R Z1286 u81 81),Z2364,Z3591⟩,⟨Z652,Z1442,Z2719,Z3837⟩,⟨(R u18 Z972 18),Z1824,(R Z2909 u128 128),Z4035⟩⟩,⟨⟨(R u65 Z237 65),Z1200,(R u98 Z2161 98),Z3325⟩,⟨(R Z511 u66 66),Z1349,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3641⟩,⟨(R u94 Z716 94),(R u94 Z1528 94),Z2755,Z3879⟩,⟨Z1025,(R u39 Z1867 39),(R (R Z2961 u123 123) u125 125),Z4069⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1225,(R (R u107 Z2222 107) u123 123),Z3465⟩,⟨Z565,Z1395,Z2633,Z3741⟩,⟨(R u18 Z894 18),(R u94 Z1548 94),Z2799,Z3914⟩,⟨Z1064,(R u98 Z1937 98),Z2998,(R (R Z4137 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1074 u81 81),(R u98 Z1949 98),(R Z3016 u114 114)⟩,⟨(R u39 (R u15 Z318 15) 39),Z1230,(R u107 Z2253 107),Z3493⟩,⟨Z594,Z1401,(R Z2644 u123 123),Z3773⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1606,(R u127 Z2834 127),Z3925⟩⟩,⟨⟨(R u65 Z128 65),Z1132,(R (R Z2061 u103 103) u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨Z402,Z1262,(R Z2326 u125 125),Z3553⟩,⟨(R u15 Z622 15),Z1428,Z2682,Z3809⟩,⟨Z953,Z1746,(R Z2884 u55 55),Z3957⟩⟩,⟨⟨Z194,Z1186,(R u34 Z2119 34),(R u63 Z3265 63)⟩,⟨(R u65 Z450 65),(R u82 Z1316 82),(R Z2377 u112 112),Z3613⟩,⟨(R Z665 u79 79),Z1464,Z2727,Z3848⟩,⟨(R u82 Z998 82),(R u98 Z1836 98),Z2932,Z4046⟩⟩,⟨⟨Z275,Z1211,(R u107 Z2201 107),Z3337⟩,⟨(R u15 Z524 15),(R (R Z1366 u31 31) u59 59),Z2610,Z3684⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u94 Z1534 94),(R Z2778 u50 50),Z3884⟩,⟨Z1039,Z1888,Z2969,Z4076⟩⟩⟩,⟨⟨⟨⟨Z88,Z4160,Z88,Z88⟩,(R u18 Z1089 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3088⟩,⟨Z332,Z1236,Z2265,Z3500⟩,⟨Z603,Z1407,Z2652,Z3789⟩,⟨Z926,(R (R Z1631 u16 16) u31 31),(R u127 Z2847 127),Z3935⟩⟩,⟨⟨Z146,(R (R Z1154 u31 31) u55 55),Z2074,(R Z3198 u61 61)⟩,⟨(R u1 Z417 1),Z1273,Z2335,Z3572⟩,⟨(R u15 Z630 15),Z1433,Z2693,Z3823⟩,⟨Z963,(R u107 Z1781 107),Z2892,Z4024⟩⟩,⟨⟨(R u1 Z211 1),Z1190,(R u98 Z2145 98),(R u63 Z3271 63)⟩,⟨Z471,(R u94 (R u82 Z1325 82) 94),(R u127 (R u107 Z2420 107) 127),Z3617⟩,⟨(R Z670 u79 79),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2745,Z3860⟩,⟨(R u82 Z1008 82),(R u98 Z1840 98),(R (R Z2938 u59 59) u61 61),Z4055⟩⟩,⟨⟨Z293,Z1215,(R u107 Z2209 107),Z3424⟩,⟨(R u107 Z542 107),Z1375,(R (R Z2620 u55 55) u59 59),Z3704⟩,⟨Z815,(R u94 Z1539 94),Z2783,Z3901⟩,⟨(R Z1048 u17 17),(R (R Z1904 u97 97) u103 103),(R Z2989 u50 50),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),Z2011,(R Z3094 u59 59)⟩,⟨(R (R Z352 u79 79) u103 103),Z1245,Z2294,Z3536⟩,⟨Z614,Z1413,Z2656,Z3794⟩,⟨Z937,(R (R Z1657 u95 95) u128 128),Z2870,Z3943⟩⟩,⟨⟨Z176,(R Z1176 u95 95),(R u107 Z2091 107),Z3220⟩,⟨(R u1 Z424 1),(R Z1282 u81 81),Z2361,Z3578⟩,⟨(R u15 Z634 15),Z1439,(R Z2699 u114 114),Z3830⟩,⟨(R Z967 u81 81),(R u34 Z1802 34),Z2904,Z4032⟩⟩,⟨⟨(R u65 Z231 65),Z1197,(R u98 Z2157 98),Z3319⟩,⟨Z498,Z1341,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3632⟩,⟨Z710,(R u94 Z1481 94),(R Z2751 u125 125),Z3873⟩,⟨(R u82 Z1012 82),(R u39 Z1854 39),Z2958,Z4061⟩⟩,⟨⟨Z300,Z1222,(R (R u107 Z2219 107) u123 123),Z3462⟩,⟨(R u107 Z554 107),(R (R Z1392 u95 95) u123 123),Z2626,Z3737⟩,⟨(R (R Z826 u79 79) u112 112),(R u94 Z1545 94),Z2793,(R (R Z3909 u48 48) u112 112)⟩,⟨Z1058,(R u34 Z1922 34),Z2994,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u94 (R u82 Z1120 82) 94),Z2053,Z3113⟩,⟨Z384,Z1254,(R (R Z2302 u47 47) u61 61),Z3542⟩,⟨Z618,Z1424,Z2678,Z3803⟩,⟨Z949,(R u98 Z1735 98),(R Z2880 u55 55),Z3951⟩⟩,⟨⟨Z186,(R Z1181 u95 95),(R u107 Z2103 107),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z443 65),Z1288,Z2365,Z3593⟩,⟨Z653,Z1443,(R (R Z2721 u55 55) u61 61),Z3839⟩,⟨(R u18 Z981 18),(R u98 Z1826 98),(R Z2910 u128 128),Z4040⟩⟩,⟨⟨(R u65 Z238 65),Z1201,(R u98 Z2163 98),Z3327⟩,⟨Z512,Z1355,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3652⟩,⟨(R u94 Z717 94),(R u94 Z1529 94),Z2762,Z3880⟩,⟨Z1027,(R u39 Z1868 39),(R (R Z2964 u123 123) u125 125),(R (R Z4070 u48 48) u112 112)⟩⟩,⟨⟨(R u39 Z310 39),Z1226,Z2223,Z3467⟩,⟨Z575,Z1397,Z2636,Z3749⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u94 Z1549 94),(R Z2801 u114 114),Z3915⟩,⟨Z1065,(R u98 Z1942 98),Z3003,(R (R Z4138 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z1955,(R Z3017 u114 114)⟩,⟨(R u39 Z319 39),Z1231,(R u107 Z2257 107),Z3495⟩,⟨Z597,Z1403,(R Z2645 u123 123),Z3774⟩,⟨Z917,(R (R Z1628 u30 30) u31 31),(R u127 Z2837 127),Z3930⟩⟩,⟨⟨(R u65 Z129 65),Z1135,(R (R Z2062 u103 103) u112 112),(R Z3123 u128 128)⟩,⟨Z403,Z1264,(R Z2327 u125 125),Z3559⟩,⟨Z624,Z1429,Z2690,Z3810⟩,⟨Z960,(R u39 Z1752 39),Z2886,Z3959⟩⟩,⟨⟨(R u1 Z205 1),Z1187,(R u34 Z2122 34),(R u63 Z3266 63)⟩,⟨(R u65 Z452 65),(R u94 (R u82 Z1319 82) 94),(R Z2378 u112 112),Z3614⟩,⟨(R Z666 u79 79),(R (R Z1468 u30 30) u31 31),Z2733,Z3849⟩,⟨(R u82 Z999 82),(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),Z4048⟩⟩,⟨⟨Z276,Z1212,(R u107 Z2203 107),Z3339⟩,⟨(R u15 Z529 15),(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3686⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u94 Z1535 94),(R Z2779 u50 50),Z3885⟩,⟨Z1043,Z1898,Z2972,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4161,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3089⟩,⟨(R (R Z348 u79 79) u103 103),Z1239,Z2269,Z3517⟩,⟨Z605,Z1410,Z2653,Z3791⟩,⟨Z934,(R u94 Z1644 94),(R u127 Z2850 127),Z3936⟩⟩,⟨⟨Z159,(R (R Z1155 u31 31) u55 55),Z2083,(R (R Z3199 u30 30) u61 61)⟩,⟨(R u1 Z420 1),Z1274,Z2339,Z3574⟩,⟨(R u15 Z631 15),Z1436,(R Z2695 u114 114),Z3826⟩,⟨(R Z964 u81 81),(R u107 Z1792 107),Z2895,(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1191,(R u98 Z2148 98),(R u63 Z3273 63)⟩,⟨Z472,(R u82 Z1329 82),Z2488,Z3618⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z1473 u31 31) u61 61),(R Z2747 u125 125),Z3861⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),Z2946,(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨(R Z294 u66 66),Z1216,(R u107 Z2211 107),Z3434⟩,⟨Z546,Z1381,Z2621,Z3706⟩,⟨Z817,(R u94 Z1540 94),Z2787,Z3902⟩,⟨Z1051,Z1905,(R Z2990 u50 50),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4167,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u94 (R u82 Z1113 82) 94),(R u39 Z2014 39),(R Z3096 u59 59)⟩,⟨Z353,Z1247,(R (R Z2297 u47 47) u61 61),Z3538⟩,⟨Z615,Z1414,(R Z2670 u50 50),Z3799⟩,⟨(R Z940 u17 17),(R u34 Z1719 34),Z2872,Z3944⟩⟩,⟨⟨Z177,(R Z1177 u95 95),(R u107 Z2093 107),(R u94 Z3221 94)⟩,⟨(R u1 Z426 1),(R Z1283 u81 81),Z2362,Z3579⟩,⟨Z637,Z1440,Z2700,Z3832⟩,⟨(R Z969 u81 81),(R u34 Z1811 34),(R Z2906 u128 128),Z4033⟩⟩,⟨⟨(R u65 Z232 65),Z1198,(R u98 Z2158 98),Z3321⟩,⟨(R Z509 u66 66),Z1343,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3635⟩,⟨(R u94 Z711 94),(R (R Z1499 u95 95) u125 125),(R Z2752 u125 125),Z3874⟩,⟨Z1021,(R u39 Z1855 39),(R (R Z2959 u123 123) u125 125),Z4063⟩⟩,⟨⟨Z303,Z1223,(R (R u107 Z2220 107) u123 123),Z3463⟩,⟨(R u107 Z558 107),(R (R Z1393 u95 95) u123 123),Z2630,Z3738⟩,⟨(R (R Z827 u79 79) u112 112),(R u94 Z1546 94),Z2794,Z3912⟩,⟨Z1059,(R u98 Z1932 98),Z2995,(R (R Z4135 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1121 82),Z2056,(R (R Z3118 u123 123) u128 128)⟩,⟨Z388,(R Z1256 u17 17),Z2313,Z3543⟩,⟨(R u15 Z619 15),Z1425,Z2679,Z3805⟩,⟨Z950,(R u98 Z1736 98),(R Z2881 u55 55),(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨(R Z188 u66 66),Z1182,(R u107 Z2106 107),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z446 65),(R u18 Z1290 18),Z2374,Z3594⟩,⟨Z654,Z1445,(R (R Z2722 u55 55) u61 61),Z3840⟩,⟨(R u18 Z983 18),(R u98 Z1827 98),(R Z2911 u128 128),(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1202,Z2166,Z3328⟩,⟨Z515,(R Z1362 u31 31),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3668⟩,⟨Z719,(R u94 Z1530 94),Z2767,Z3881⟩,⟨Z1032,(R Z1877 u33 33),Z2965,Z4073⟩⟩,⟨⟨(R u15 Z314 15),Z1227,Z2239,Z3488⟩,⟨Z579,Z1398,(R Z2641 u123 123),Z3756⟩,⟨(R u82 Z906 82),(R u94 Z1550 94),(R Z2802 u114 114),Z3916⟩,⟨Z1069,(R u98 Z1943 98),Z3004,(R (R Z4139 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4157,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),(R u39 Z1965 39),Z3071⟩,⟨(R u39 (R u15 Z320 15) 39),Z1234,(R u107 Z2258 107),Z3496⟩,⟨Z598,Z1404,(R Z2646 u123 123),Z3786⟩,⟨Z922,(R (R (R Z1629 u16 16) u30 30) u31 31),(R u127 Z2841 127),(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1151 u31 31) u55 55),Z2064,Z3177⟩,⟨Z404,Z1265,(R Z2328 u125 125),Z3560⟩,⟨Z626,Z1430,Z2691,Z3813⟩,⟨Z961,(R u39 Z1765 39),Z2888,Z3960⟩⟩,⟨⟨(R u1 Z206 1),Z1188,(R u34 Z2125 34),(R u63 Z3268 63)⟩,⟨Z455,(R u82 Z1322 82),(R Z2379 u112 112),Z3615⟩,⟨(R Z667 u79 79),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2738,Z3854⟩,⟨(R u82 Z1000 82),(R u98 Z1838 98),(R (R Z2934 u59 59) u61 61),Z4049⟩⟩,⟨⟨Z281,Z1213,(R u107 Z2205 107),Z3341⟩,⟨(R Z536 u43 43),Z1369,(R (R Z2616 u55 55) u59 59),Z3688⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u94 Z1536 94),Z2781,Z3886⟩,⟨(R Z1044 u17 17),(R (R Z1900 u97 97) u103 103),Z2977,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4162,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u94 (R u82 Z1107 82) 94),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3092 u59 59)⟩,⟨(R (R Z350 u79 79) u103 103),Z1241,(R Z2275 u112 112),Z3521⟩,⟨Z612,Z1411,Z2654,Z3792⟩,⟨Z935,(R u94 Z1646 94),(R Z2855 u103 103),Z3938⟩⟩,⟨⟨Z172,Z1158,(R (R Z2086 u33 33) u43 43),(R (R Z3200 u30 30) u61 61)⟩,⟨(R u1 Z421 1),Z1277,Z2348,Z3575⟩,⟨(R u15 Z632 15),Z1437,(R Z2696 u114 114),Z3827⟩,⟨(R Z965 u81 81),(R (R Z1795 u97 97) u103 103),Z2897,Z4028⟩⟩,⟨⟨(R u1 Z213 1),Z1192,(R u98 Z2151 98),Z3317⟩,⟨Z486,(R u94 (R u82 Z1331 82) 94),Z2499,Z3619⟩,⟨(R u94 Z707 94),(R u94 Z1478 94),(R Z2748 u125 125),Z3866⟩,⟨(R u82 Z1010 82),Z1850,Z2947,Z4059⟩⟩,⟨⟨(R Z296 u66 66),Z1217,(R u107 Z2214 107),Z3451⟩,⟨(R u107 Z547 107),(R (R Z1389 u95 95) u123 123),Z2623,Z3733⟩,⟨Z820,(R u94 Z1541 94),Z2788,Z3903⟩,⟨Z1052,(R u34 Z1910 34),(R Z2991 u50 50),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1115 82),(R u39 Z2017 39),Z3111⟩,⟨Z363,Z1248,(R (R Z2299 u47 47) u61 61),Z3539⟩,⟨Z616,Z1421,(R Z2671 u50 50),Z3800⟩,⟨(R Z941 u17 17),(R u34 Z1723 34),Z2874,Z3945⟩⟩,⟨⟨Z184,(R Z1179 u95 95),Z2096,(R u94 Z3222 94)⟩,⟨(R u65 Z434 65),(R Z1285 u81 81),Z2363,Z3589⟩,⟨Z650,Z1441,Z2710,Z3835⟩,⟨Z970,(R u34 Z1813 34),(R Z2907 u128 128),Z4034⟩⟩,⟨⟨(R u65 Z233 65),Z1199,(R u98 Z2160 98),Z3323⟩,⟨(R Z510 u66 66),Z1344,Z2525,Z3639⟩,⟨(R u94 Z713 94),(R u94 Z1527 94),Z2753,Z3875⟩,⟨Z1023,(R u39 Z1866 39),(R (R Z2960 u123 123) u125 125),Z4064⟩⟩,⟨⟨(R u15 Z308 15),Z1224,(R (R u107 Z2221 107) u123 123),Z3464⟩,⟨(R Z559 u79 79),Z1394,Z2632,Z3739⟩,⟨(R (R Z828 u79 79) u112 112),(R u94 Z1547 94),Z2795,Z3913⟩,⟨Z1063,(R u98 Z1936 98),Z2997,(R (R Z4136 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1129,(R (R Z2058 u103 103) u112 112),(R (R Z3119 u123 123) u128 128)⟩,⟨Z396,(R Z1259 u17 17),(R Z2323 u125 125),Z3545⟩,⟨(R u15 Z620 15),Z1426,Z2680,Z3806⟩,⟨Z951,(R u98 Z1739 98),(R Z2882 u55 55),Z3955⟩⟩,⟨⟨(R Z189 u66 66),Z1184,Z2109,(R u127 Z3260 127)⟩,⟨(R u65 Z447 65),(R u18 Z1297 18),Z2375,Z3595⟩,⟨Z663,Z1446,(R (R Z2724 u55 55) u61 61),Z3841⟩,⟨(R u18 Z985 18),(R u98 Z1828 98),Z2912,Z4044⟩⟩,⟨⟨Z244,Z1208,(R u107 Z2197 107),Z3333⟩,⟨(R u15 Z517 15),(R (R Z1363 u31 31) u59 59),Z2594,Z3680⟩,⟨(R u15 Z735 15),(R u94 Z1532 94),Z2768,Z3882⟩,⟨Z1037,Z1886,Z2966,Z4074⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1228,Z2243,Z3489⟩,⟨(R Z588 u16 16),Z1399,(R Z2642 u123 123),Z3763⟩,⟨(R u82 Z907 82),(R u94 Z1551 94),(R Z2804 u114 114),Z3923⟩,⟨(R Z1070 u81 81),(R u98 Z1944 98),Z3007,(R (R Z4140 u48 48) u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
