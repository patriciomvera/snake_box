import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s1779119 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15101321431) (lf 2031736) (lf 141838208024582)) (node (lf 794653) (lf 1666395641519816786) (lf 794653) (lf 794653)) (node (lf 1396146124410372118) (lf 3424567) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 132506252353681) (lf 123155503644696) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 11476787339) (lf 1612345848116068390) (lf 138555109113976) (lf 11476787339)) (node (lf 3825606697) (lf 13872528070710125199416) (lf 3825606697) (lf 3825606697)) (node (lf 1414163272303001626) (lf 3408207) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1540279456911474710) (lf 136351119769646) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 14161207443) (lf 1630361895557480490) (lf 14161207443) (lf 14161207443)) (node (lf 1360113478899384334) (lf 16980345020) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1540280) (lf 3391851) (lf 1540280) (lf 1540280)) (node (lf 136904298930391) (lf 128655343566906) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 118209782145171) (lf 1080995317913796782) (lf 118209782145171) (lf 118209782145171)) (node (lf 63225610002451) (lf 3514795) (lf 63225610002451) (lf 63225610002451)) (node (lf 6107521035) (lf 3359103) (lf 6107521035) (lf 6107521035)) (node (lf 68725987057755) (lf 128657491050586) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 9799024774) (lf 6510321753) (lf 133056342933606) (lf 9799024774)) (node (lf 1946361873) (lf 1990834) (lf 1946361873) (lf 1946361873)) (node (lf 1515577) (lf 3391803) (lf 1515577) (lf 1515577)) (node (lf 63227757764691) (lf 136349643374616) (lf 63227757764691) (lf 63227757764691))) (node (node (lf 10470137994) (lf 15503769766) (lf 10470137994) (lf 10470137994)) (node (lf 58827026571307) (lf 2039992) (lf 58827026571307) (lf 58827026571307)) (node (lf 103366643826842) (lf 3539287) (lf 103366643826842) (lf 103366643826842)) (node (lf 999917878962176198) (lf 123157516910646) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 10470203538) (lf 15772237994) (lf 10470203538) (lf 10470203538)) (node (lf 1071953480082833550) (lf 8658067577) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1630279) (lf 3408241) (lf 1630279) (lf 1630279)) (node (lf 123159866687640) (lf 138550948364346) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 3959660571) (lf 70926083956785) (lf 3959660571) (lf 3959660571)) (node (lf 133603213631667) (lf 3490079) (lf 133603213631667) (lf 133603213631667)) (node (lf 14631395466) (lf 3473791) (lf 14631395466) (lf 14631395466)) (node (lf 51133398229021) (lf 138553095848026) (lf 51133398229021) (lf 51133398229021)))) (node (node (node (lf 13355786375) (lf 123709890961617) (lf 133056611369066) (lf 13355786375)) (node (lf 56628540203047) (lf 66528306159701) (lf 56628540203047) (lf 56628540203047)) (node (lf 12416639129) (lf 3522875) (lf 12416639129) (lf 12416639129)) (node (lf 63228026183699) (lf 119857237147676) (lf 63228026183699) (lf 63228026183699))) (node (node (lf 3154255887) (lf 66528037642281) (lf 3154255887) (lf 3154255887)) (node (lf 102266259726474) (lf 68727329366109) (lf 102266259726474) (lf 102266259726474)) (node (lf 68723570860077) (lf 3318163) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287348821) (lf 131953610063926) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 47830433718279) (lf 68727060930637) (lf 47830433718279) (lf 47830433718279)) (node (lf 62125695688721) (lf 8658034785) (lf 62125695688721) (lf 62125695688721)) (node (lf 6912794631) (lf 3391859) (lf 6912794631) (lf 6912794631)) (node (lf 1558296054712647754) (lf 128657222615126) (lf 1558296054712647754) (lf 1558296054712647754))) (node (node (lf 6107127819) (lf 13577380161131920359472) (lf 6107127819) (lf 6107127819)) (node (lf 133053122240658) (lf 3326247) (lf 133053122240658) (lf 133053122240658)) (node (lf 183623811153934) (lf 85771570872336) (lf 183623811153934) (lf 183623811153934)) (node (lf 68725987057693) (lf 131956428636256) (lf 68725987057693) (lf 68725987057693)))) (node (node (node (lf 13355901063) (lf 63229100089443) (lf 136355548954736) (lf 13355901063)) (node (lf 100067236438150) (lf 66528306077785) (lf 100067236438150) (lf 100067236438150)) (node (lf 136351858475160) (lf 3293509) (lf 136351858475160) (lf 136351858475160)) (node (lf 133055269986450) (lf 128653330300956) (lf 133055269986450) (lf 133055269986450))) (node (node (lf 3422773267) (lf 58830516477995) (lf 3422773267) (lf 3422773267)) (node (lf 4094042157) (lf 14020102025498287898684) (lf 4094042157) (lf 4094042157)) (node (lf 16980091067) (lf 3424615) (lf 16980091067) (lf 16980091067)) (node (lf 66526963769429) (lf 119859250413626) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 100615582834835) (lf 16175194287) (lf 100615582834835) (lf 100615582834835)) (node (lf 131953275027600) (lf 3326211) (lf 131953275027600) (lf 131953275027600)) (node (lf 1663051) (lf 3187075) (lf 1663051) (lf 1663051)) (node (lf 999920078253867210) (lf 138552827412566) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1812127759) (lf 132507124760752) (lf 1812127759) (lf 1812127759)) (node (lf 1499191) (lf 3457327) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 131951059927056) (lf 6510223433) (lf 6510223433)) (node (lf 138553499295962) (lf 1884262) (lf 138553499295962) (lf 138553499295962))))) (node (node (node (node (lf 1138823) (lf 14967070935) (lf 2064508) (lf 1138823)) (node (lf 204817) (lf 1666395641519816754) (lf 204817) (lf 204817)) (node (lf 101167352135846) (lf 3473719) (lf 101167352135846) (lf 101167352135846)) (node (lf 15034097808) (lf 1245208) (lf 15034097808) (lf 15034097808))) (node (node (lf 11476885643) (lf 1612345298024710182) (lf 11476885643) (lf 11476885643)) (node (lf 7046832169) (lf 13872528070710125068344) (lf 7046832169) (lf 7046832169)) (node (lf 1414163272302936090) (lf 3457359) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1540279456911376406) (lf 102266795671606) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 12013756563) (lf 15973834954) (lf 12013756563) (lf 12013756563)) (node (lf 1360112928808026126) (lf 3129472) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1540272) (lf 3457387) (lf 1540272) (lf 1540272)) (node (lf 123709622509721) (lf 131953878499386) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 101715094462601) (lf 1974385) (lf 101715094462601) (lf 101715094462601)) (node (lf 63225878437907) (lf 3547567) (lf 63225878437907) (lf 63225878437907)) (node (lf 7181262859) (lf 3383707) (lf 7181262859) (lf 7181262859)) (node (lf 53332555816989) (lf 131956025983066) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 2617368583) (lf 6510321745) (lf 136354877866086) (lf 2617368583)) (node (lf 160532187676712) (lf 16309174450) (lf 160532187676712) (lf 160532187676712)) (node (lf 66524279136309) (lf 3440955) (lf 66524279136309) (lf 66524279136309)) (node (lf 63228026200147) (lf 138548666662936) (lf 63228026200147) (lf 63228026200147))) (node (node (lf 1171471) (lf 66528037642343) (lf 1171471) (lf 1171471)) (node (lf 58827831894059) (lf 16711876792) (lf 58827831894059) (lf 58827831894059)) (node (lf 103366643761306) (lf 3391835) (lf 103366643761306) (lf 103366643761306)) (node (lf 999917878962176150) (lf 1490998) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 1237015) (lf 68727060930667) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 8658067569) (lf 1450033) (lf 1450033)) (node (lf 5839069255) (lf 3457393) (lf 5839069255) (lf 5839069255)) (node (lf 136354006220952) (lf 123159664394326) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 6107144219) (lf 13577380161132188991568) (lf 6107144219) (lf 6107144219)) (node (lf 133602945163411) (lf 3178789) (lf 133602945163411) (lf 133602945163411)) (node (lf 15705137290) (lf 3506559) (lf 15705137290) (lf 15705137290)) (node (lf 68725718605853) (lf 1835104) (lf 68725718605853) (lf 68725718605853)))) (node (node (node (lf 11208351879) (lf 123709958095064) (lf 136355146301546) (lf 11208351879)) (node (lf 56628003266567) (lf 68727597867093) (lf 56628003266567) (lf 56628003266567)) (node (lf 16711622839) (lf 3350935) (lf 16711622839) (lf 16711622839)) (node (lf 133605361377491) (lf 123155772080156) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 385039) (lf 13282196226605859799080) (lf 385039) (lf 385039)) (node (lf 128654538793098) (lf 14020102025498824900700) (lf 128654538793098) (lf 128654538793098)) (node (lf 68723570860061) (lf 3375457) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526963769431) (lf 133053121708086) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 47832447000599) (lf 68727060930605) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702673) (lf 8657969249) (lf 11879702673) (lf 11879702673)) (node (lf 14362927238) (lf 3424627) (lf 14362927238) (lf 14362927238)) (node (lf 1558296054712647706) (lf 131955757547606) (lf 1558296054712647706) (lf 1558296054712647706))) (node (node (lf 6107389979) (lf 132507191877809) (lf 6107389979) (lf 6107389979)) (node (lf 133053390676114) (lf 3309867) (lf 133053390676114) (lf 133053390676114)) (node (lf 183623811121166) (lf 119856431841296) (lf 183623811121166) (lf 183623811121166)) (node (lf 139103322218715) (lf 133055940280416) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 13356032135) (lf 57731273482311) (lf 138554572243056) (lf 13356032135)) (node (lf 126455515504774) (lf 66528306077753) (lf 126455515504774) (lf 126455515504774)) (node (lf 1531963) (lf 3342661) (lf 1531963) (lf 1531963)) (node (lf 133055538421906) (lf 133051376877596) (lf 133055538421906) (lf 133055538421906))) (node (node (lf 5570256915) (lf 1630362445917470794) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 2072796) (lf 1433647) (lf 1433647)) (node (lf 16980091037) (lf 3457383) (lf 16980091037) (lf 16980091037)) (node (lf 66526963769417) (lf 123157785346106) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 118207768879251) (lf 16040943847) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 3350935) (lf 1466419) (lf 1466419)) (node (lf 6107537483) (lf 3375485) (lf 6107537483) (lf 6107537483)) (node (lf 999920078253867162) (lf 123159932829786) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 157231907782670) (lf 16174940336) (lf 157231907782670) (lf 157231907782670)) (node (lf 1396146674501828646) (lf 3522863) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 7584096337) (lf 85772107743256) (lf 7584096337) (lf 7584096337)) (node (lf 123160135155868) (lf 1917034) (lf 123160135155868) (lf 123160135155868))))) (node (node (node (node (lf 1204359) (lf 1843297) (lf 128658296356966) (lf 1204359)) (node (lf 794649) (lf 1666395090623021106) (lf 794649) (lf 794649)) (node (lf 101167352135830) (lf 3506487) (lf 101167352135830) (lf 101167352135830)) (node (lf 16107839632) (lf 128653061865496) (lf 16107839632) (lf 16107839632))) (node (node (lf 13624369291) (lf 15973802182) (lf 13624369291) (lf 13624369291)) (node (lf 7046897705) (lf 13872528070709319761976) (lf 7046897705) (lf 7046897705)) (node (lf 1414162721943142426) (lf 3424599) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1540278906820018198) (lf 117659958689846) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 14161240211) (lf 15973834922) (lf 14161240211) (lf 14161240211)) (node (lf 792729753094504590) (lf 1958111) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1507504) (lf 3539307) (lf 1507504) (lf 1507504)) (node (lf 136903762043033) (lf 133053390143546) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 828746454143238280) (lf 62129722499121) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11289920813158069854226) (lf 3383707) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 58829979607051) (lf 3408255) (lf 58829979607051) (lf 58829979607051)) (node (lf 68725718605909) (lf 133055537627226) (lf 68725718605909) (lf 68725718605909)))) (node (node (node (lf 4764917767) (lf 6510288977) (lf 138553901154406) (lf 4764917767)) (node (lf 1368103) (lf 16309174450) (lf 1368103) (lf 1368103)) (node (lf 66524279136297) (lf 3473723) (lf 66524279136297) (lf 66524279136297)) (node (lf 63228026216531) (lf 100066027552796) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 3154255887) (lf 66527500754985) (lf 3154255887) (lf 3154255887)) (node (lf 58827026554891) (lf 16711876792) (lf 58827026554891) (lf 58827026554891)) (node (lf 1548349) (lf 3490139) (lf 1548349) (lf 1548349)) (node (lf 999917878962077846) (lf 126456051843126) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 47830433718291) (lf 68726792478797) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688749) (lf 8658067553) (lf 62125695688749) (lf 62125695688749)) (node (lf 6912925767) (lf 3482023) (lf 6912925767) (lf 6912925767)) (node (lf 1794139) (lf 1753174) (lf 1794139) (lf 1794139))) (node (node (lf 50031738724379) (lf 13577380161132188991536) (lf 50031738724379) (lf 50031738724379)) (node (lf 102266796662930) (lf 3309861) (lf 102266796662930) (lf 102266796662930)) (node (lf 5436448843) (lf 3539327) (lf 5436448843) (lf 5436448843)) (node (lf 68725987057749) (lf 126458870415456) (lf 68725987057749) (lf 68725987057749)))) (node (node (node (lf 13355835527) (lf 123709958095056) (lf 138554169589866) (lf 13355835527)) (node (lf 10847144912192706764806) (lf 68727597867061) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 136901614297241) (lf 3547567) (lf 136901614297241) (lf 136901614297241)) (node (lf 133605092909203) (lf 1277980) (lf 133605092909203) (lf 133605092909203))) (node (node (lf 96216999387275) (lf 1925227) (lf 96216999387275) (lf 96216999387275)) (node (lf 128655344099466) (lf 14020102025498824900668) (lf 128655344099466) (lf 128655344099466)) (node (lf 68723570810909) (lf 3514795) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287348761) (lf 136351656640566) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 5838659603) (lf 16175194347) (lf 5838659603) (lf 5838659603)) (node (lf 16174686383) (lf 3162371) (lf 16174686383) (lf 16174686383)) (node (lf 15436669062) (lf 3375481) (lf 15436669062) (lf 15436669062)) (node (lf 1558296054712582170) (lf 133055269191766) (lf 1558296054712582170) (lf 1558296054712582170))) (node (node (lf 837755303000948874) (lf 16175186128) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 3825639475) (lf 3408175) (lf 3825639475) (lf 3825639475)) (node (lf 183623408467982) (lf 1179664) (lf 183623408467982) (lf 183623408467982)) (node (lf 123709890977949) (lf 136354475212896) (lf 123709890977949) (lf 123709890977949)))) (node (node (node (lf 5033517067) (lf 1612345848116297798) (lf 136355683172466) (lf 5033517067)) (node (lf 126456052375686) (lf 66527500640313) (lf 126456052375686) (lf 126456052375686)) (node (lf 33539064422427) (lf 3162443) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852433491) (lf 138548935098396) (lf 7852433491) (lf 7852433491))) (node (node (lf 12013707411) (lf 1630362445917470762) (lf 12013707411) (lf 12013707411)) (node (lf 1360113478899417126) (lf 2072764) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 138551150198940) (lf 3309929) (lf 138551150198940) (lf 138551150198940)) (node (lf 66526963769369) (lf 1523770) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 118207768879239) (lf 16040943791) (lf 118207768879239) (lf 118207768879239)) (node (lf 63225610018867) (lf 3449251) (lf 63225610018867) (lf 63225610018867)) (node (lf 7181279307) (lf 3391869) (lf 7181279307) (lf 7181279307)) (node (lf 999920078253801626) (lf 1785946) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 237593) (lf 1990771) (lf 237593) (lf 237593)) (node (lf 1396146674501828630) (lf 3162419) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 7583965201) (lf 117657945423896) (lf 7583965201) (lf 7583965201)) (node (lf 138553297944732) (lf 1966192) (lf 138553297944732) (lf 138553297944732))))) (node (node (node (node (lf 1204363) (lf 53332555800657) (lf 131956831289446) (lf 1204363)) (node (lf 794641) (lf 1990866) (lf 794641) (lf 794641)) (node (lf 101167352037526) (lf 3522871) (lf 101167352037526) (lf 101167352037526)) (node (lf 1728595) (lf 131951596797976) (lf 1728595) (lf 1728595))) (node (node (lf 13624500363) (lf 15973802150) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 2040024) (lf 1400875) (lf 1400875)) (node (lf 103366643826858) (lf 3490135) (lf 103366643826858) (lf 103366643826858)) (node (lf 122610110882003) (lf 119858981978166) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 14161436819) (lf 130857655943338) (lf 14161436819) (lf 14161436819)) (node (lf 1071953480082866318) (lf 1949918) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 178126521466952) (lf 3375473) (lf 178126521466952) (lf 178126521466952)) (node (lf 136904298930329) (lf 136351925076026) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 972878684850667668) (lf 62129454063665) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 102816619585683) (lf 3408159) (lf 102816619585683) (lf 102816619585683)) (node (lf 12175328519691929477130) (lf 3441023) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 68725718605901) (lf 136354072559706) (lf 68725718605901) (lf 68725718605901)))) (node (node (node (lf 11208302727) (lf 12987084341976316444752) (lf 131957099724906) (lf 11208302727)) (node (lf 56628003282983) (lf 68727597867123) (lf 56628003282983) (lf 56628003282983)) (node (lf 66524279136281) (lf 3506491) (lf 66524279136281) (lf 66524279136281)) (node (lf 63227757748243) (lf 102265050841116) (lf 63227757748243) (lf 63227757748243))) (node (node (lf 139279) (lf 66528037642313) (lf 139279) (lf 139279)) (node (lf 10994736881380184383498) (lf 2072701) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 68723570860085) (lf 3539291) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777753) (lf 128655075131446) (lf 1777753) (lf 1777753))) (node (node (lf 3691192343) (lf 68726792478765) (lf 3691192343) (lf 3691192343)) (node (lf 62125695688745) (lf 8658034801) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839052807) (lf 3539313) (lf 5839052807) (lf 5839052807)) (node (lf 50033349713947) (lf 126458199326806) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 6107127827) (lf 13577380161132188794928) (lf 6107127827) (lf 6107127827)) (node (lf 133053390700723) (lf 3326245) (lf 133053390700723) (lf 133053390700723)) (node (lf 7315497035) (lf 83572547584016) (lf 7315497035) (lf 7315497035)) (node (lf 68725987057741) (lf 128657893703776) (lf 68725987057741) (lf 68725987057741)))) (node (node (node (lf 11208417415) (lf 123709958062288) (lf 133057014022256) (lf 11208417415)) (node (lf 127005875364007) (lf 2039929) (lf 127005875364007) (lf 127005875364007)) (node (lf 16711622809) (lf 3178821) (lf 16711622809) (lf 16711622809)) (node (lf 119861130453138) (lf 126454307012636) (lf 119861130453138) (lf 119861130453138))) (node (node (lf 792713258540826760) (lf 59930565173291) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288703019) (lf 14020102025498824769596) (lf 3288703019) (lf 3288703019)) (node (lf 12685107357) (lf 3408231) (lf 12685107357) (lf 12685107357)) (node (lf 66526426882073) (lf 138550679928886) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 5838921751) (lf 16175194343) (lf 5838921751) (lf 5838921751)) (node (lf 16174686353) (lf 3293443) (lf 16174686353) (lf 16174686353)) (node (lf 7047028807) (lf 3449251) (lf 7047028807) (lf 7047028807)) (node (lf 1558295504352788506) (lf 136353804124246) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 221207) (lf 16175186096) (lf 221207) (lf 221207)) (node (lf 7852171315) (lf 3440943) (lf 7852171315) (lf 7852171315)) (node (lf 1712209) (lf 128652524994576) (lf 1712209) (lf 1712209)) (node (lf 139103322218653) (lf 138553498501216) (lf 139103322218653) (lf 139103322218653)))) (node (node (node (lf 11476770955) (lf 1612345848116297766) (lf 138554706460786) (lf 11476770955)) (node (lf 7046766631) (lf 13872528070710125199448) (lf 7046766631) (lf 7046766631)) (node (lf 1414163272303001642) (lf 3359055) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1540279456911474758) (lf 1425454) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 12013723795) (lf 1630362445917274154) (lf 12013723795) (lf 12013723795)) (node (lf 1360113478899417102) (lf 16980345020) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 12685090993) (lf 3342697) (lf 12685090993) (lf 12685090993)) (node (lf 66526426767385) (lf 126456320278586) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 118209782161559) (lf 16040911023) (lf 118209782161559) (lf 118209782161559)) (node (lf 63225878470707) (lf 3482023) (lf 63225878470707) (lf 63225878470707)) (node (lf 7181393995) (lf 3416479) (lf 7181393995) (lf 7181393995)) (node (lf 1810525) (lf 126458467762266) (lf 1810525) (lf 1810525))) (node (node (lf 237585) (lf 63228563054643) (lf 237585) (lf 237585)) (node (lf 1396146674501730326) (lf 3408183) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 62128917192721) (lf 119856968712216) (lf 62128917192721) (lf 62128917192721)) (node (lf 15101321435) (lf 1982578) (lf 15101321435) (lf 15101321435))))))
set_option maxRecDepth 65536 in
private def p1779119 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd217bc35705ed 0xa7a211c3ed0456 0xd8416144258456 0xd8c1b042e585ca) (w 0xcce1618333084f 0x88c19dc2df0675 0x109e21383548853 0xd8c1a3442b8586)) (q (w 0xd86161827106c2 0xb0a216c0910179 0xba4170842f86d6 0x10c605580be85d3) (w 0x394175835905f9 0x4bc15a40e58116 0xc8a097c2c9052a 0x71c15642fd869a))) (q (q (w 0x10ce20082ad822e 0xc3a16ec2dd0601 0xd7c184430f85c2 0xc3e187832c886b) (w 0xc6a21bc13d0281 0xbbc0a3843985b6 0xd9e1b382c28877 0xc1221ec2df05f1)) (q (w 0xd5c19242e185c2 0xbe41a68368860b 0xc9606082f98586 0x30417dc2e305f5) (w 0xd7c1ae43298652 0x110609c8402887f 0x100a221c317028d 0xb6c1774445857a)))) (q (q (q (w 0x80416342db8116 0x111e21a82fe85df 0xcaa18fc363063d 0xb241fa436386be) (w 0xb4c1fa4449859a 0xb441da444b859e 0xbdc180444d8752 0xc06115822085ef)) (q (w 0x113e1f682d10815 0x10621b5c33506d5 0x114622583f105a2 0x16602c80e70209) (w 0xd4a073c2df0695 0x8401b42df86ae 0xd7c17f401f803e 0xb561ac82d48043))) (q (q (w 0xbae045800105d6 0xd42054c0a9015a 0x2ac061435386be 0xd441af833688a7) (w 0xd2621f8348866f 0xc241a8c35f05e9 0xf1c05583a0887f 0xb8e17183108743)) (q (w 0x3ea188c0910445 0xd341a14447888e 0x48222ac30d0687 0x1154091445781be) (w 0xd7c1a04455847e 0x47a22dc2ff08b3 0xd441a0445d85c6 0xc761ac831c8683))))) (q (q (q (q (w 0x9ba15cc24b0571 0xd5c19c43518496 0xbde17b80bc8673 0xa8a010c0210655) (w 0x10f405f4357836e 0xb5418b4359861a 0x22a16ac1470002 0x96c12243178876)) (q (w 0xb9e1af82e68877 0xa8e16184270545 0xd8c1b24427851e 0x3f20e8c2c303a2) (w 0x63406f81d30042 0x56c0b082d48043 0x764012816a82b7 0xb9c195416183b6))) (q (q (w 0xcae1b482c285cf 0x1ac0ea434d869a 0x1fc1bd436982be 0x3a4144436f86de) (w 0x3f4170832688bf 0xc8e1a6832285c3 0x502230c17b04d5 0xd9416144638276)) (q (w 0xd741afc35f06cb 0xc9a232c2b506bb 0xc9e0d182c306d6 0xaca1b5c1370281) (w 0xc6c0a3446786ba 0xc9e02b83268637 0xb8c1b64469829a 0x6a2235c2c3024a)))) (q (q (q (w 0xc54183446d82aa 0x6a400c81aa860f 0x6ae08481448033 0xd2a00cc01908d9) (w 0xd2e1358315869a 0x26a1a6c42b0849 0x5e0818105002e 0xb1a236c42b0549)) (q (w 0x8ac10e446f84aa 0x11ce12d82c688e3 0x54a23ac05701f9 0x54e11282270036) (w 0x48c184c35f0611 0x11de199820e86bf 0x752092c0730249 0xc640a3447980e6))) (q (q (w 0x51c21c82f08633 0xbc619a832c828f 0x914121802702d1 0xc26184812082d3) (w 0xaaa196c1ff058d 0xf402442ab8226 0xcd61678424807b 0x2212c4410889)) (q (w 0xb6400042d785ae 0x22e176808a8003 0xb5a161c36d0585 0xcc418c42d78662) (w 0x6189800085b3 0x5d2176c1390579 0xbf40eb81a500f2 0xd9c1958363060a)))))) (q (q (q (q (q (w 0xd8c190431386ca 0xc860ef82148633 0x742198c36306c9 0x11c14441d182be) (w 0xd7415b4197832e 0x8e01180b286db 0x9ba059c129024e 0xbc41b44439862a)) (q (w 0x95c1634445885e 0x11f60f5836888f7 0x5c2222c1eb0889 0x61c145447f8646) (w 0x10e612584388517 0x1206065812d0285 0x6aa0adc19102b5 0xb6419e41918196))) (q (q (w 0xcf6000833e8357 0xc5a19fc24b08c9 0x9c218bc25304a2 0x42414d81450196) (w 0x120e06c814488cb 0xd1c1aa84650549 0x502232c355053e 0x4440a04485825a)) (q (w 0x50a244c137090f 0x121415b448b8196 0x11de0bd8476891b 0x119a247c18703a1) (w 0x2841504491851e 0xaca050c23104e2 0x1040cd42b38496 0x50a020c1ad0352)))) (q (q (q (w 0x96c121449381ae 0x9bc05c82b4892b 0x125e06b81448173 0x5c2159c28f0565) (w 0x1140cc449982b2 0x8c094449b83ba 0x1140b581dc8047 0x1e0b08199000e)) (q (w 0x262022c0cb04ed 0x4a611382250036 0x1560c780550349 0x5860f681b1041d) (w 0x90a0b5c1170289 0x126c0ec418f82b2 0x6c608b81408333 0x49c095804301e1))) (q (q (w 0xd9c16f82808087 0x49e0c5815a81e3 0xada095c197050d 0x4c04c415b851e) (w 0x754173807a8027 0x6340d0419780e6 0x896187812283bb 0x82140c0db0205)) (q (w 0xa4c18b402180a6 0x1b40e94295852a 0x126e0e181ac85cf 0xc5a24ec15f03a9) (w 0x39224fc22f0462 0x1c416b40e58072 0x57c12042d780de 0xe601c80a88943))))) (q (q (q (q (w 0xad219bc3370505 0x2ac1f744a3849e 0x111c09044a58776 0x10fe21f811e888f) (w 0xbaa1a0c341047d 0x1002047c093011e 0x37c07d42eb8552 0x10fe21f80c2894f)) (q (w 0x2f408f808d0501 0xa0a140c2fb05c6 0xbb407644a98432 0x12ae1448287008e) (w 0x30a256c14d02e5 0x24419242f985f2 0x12be042838a864b 0x1182258c17b02e1))) (q (q (w 0x1174161446185a6 0x31412f809c88bb 0xc640b8409d818e 0xc6612e82c6818f) (w 0x12ce0f081e30739 0xdfe1f381bd06fd 0x12cc1c881f107d1 0xa60148036896b)) (q (w 0x126a01bc22b04d9 0x57c23f449b8402 0x96012807488ff 0x66c020800502a9) (w 0xb2c125834a800b 0x1d6055823c8083 0x11241fb82d10841 0x864214832a8697)))) (q (q (q (w 0x11260c682e68853 0x12de0d981b70701 0x12dc1c481b507e9 0xf2c0de837c836b) (w 0x12ee0a682208973 0x6d60da84b907ad 0x3ca25ec34704d5 0xfe0838103007e)) (q (w 0xb1a079c1c9054d 0xb4c191410384be 0x10f400e80be897f 0x78418e832b02ce) (w 0xccc0b0820f0886 0xc54169826f04a2 0x12fc0b881730296 0xdaa0b0c17b05a6))) (q (q (w 0x4441d54167822e 0xc5625b84b8841f 0x56a18ec2cb06a1 0xb2c15c415b8592) (w 0xcce12a82768573 0x109a1a6c2cf0699 0xb4c23b43518592 0x28616780a0884f)) (q (w 0xaca221c2cf08c9 0x96c0b442b3859e 0x11de0ef821288cb 0x108225bc219043d) (w 0x2c225cc40d0456 0x9141218027804e 0x10ec01384948163 0x10ee0898400804f))))))) (q (q (q (q (q (q (w 0x100a082c05f0209 0x125620083ff051e 0xa1a25fc22b0541 0xd2418e44c18326) (w 0x6dc0ee43498572 0xcde19b821e83bb 0xd76164835d02b5 0x10bc178828b03a5)) (q (w 0x3f606f80fc8517 0x10c2261c0690721 0xbaa1a0c0ab0682 0x2ac22a44c5852e) (w 0x131e0af83da88ab 0xaea261c0730985 0x4fc13d82a70422 0x3ea264c2bd098a))) (q (q (w 0x864048807508b6 0x95c094445b81be 0x5bc0ce81aa8997 0xa0c0ab80a30466) (w 0x87c1118241050a 0x864055845b017a 0xc0c1a1833b087a 0x37c07d82ff06a6)) (q (w 0x13041ff416f8122 0xaec0b781fb033b 0x4ec09f833307f6 0xeac084829704c6) (w 0xa9c0e483f90226 0xbb41de81170992 0x2ec26582bd098a 0x9da0d5c4c50226)))) (q (q (q (w 0x7261cf80d504b2 0x24425341ab8356 0xbfe1ac81228447 0xcce1da80910815) (w 0x5d21acc2cb0655 0x13160a6845b8066 0xbde04882f701f5 0x132610180570795)) (q (w 0x10c41d780910809 0x92c03a44cd8182 0x133e069814280eb 0xa82112c22503a9) (w 0x7b416c442b8856 0xd1c0bd831c85b3 0x7b418d44d185ca 0x7bc16c44d383de))) (q (q (w 0x2fc005809483df 0x42c16d400b817a 0x56423c4095821a 0xb6614a826a821b) (w 0xb1a16dc0d50285 0x7bc045447984b2 0x7be07383588117 0x12fa26ac0df0611)) (q (w 0x36c14444bf859e 0x1e603c810089af 0xa5222ec0ab08b9 0x11c07644d9819e) (w 0x137601980c289b7 0x89203dc2e900f5 0x8ac1b042e982be 0xbfe05582fe89bf))))) (q (q (q (q (w 0xce4188c14d0621 0x138e019839e89c3 0xdb2272c2cb07e1 0x10f426e436d83c2) (w 0x2fa273c1010606 0xa1c1ff44e98066 0x2440a6842889d7 0x7ee0fd82ba89db)) (q (w 0xc22277c03302e5 0x1bc16a44f181b6 0x13ce1d0841280df 0x49e0ea812703a5) (w 0x128225dc0910975 0xb1405844f58156 0xa1c26d828889ef 0x24405584dc89f3))) (q (q (w 0x27c19e823289f7 0x8740b181790126 0x131425680550852 0xcec17e8219029a) (w 0x27e1b383050656 0x5e4049818905a9 0x10a40cf816302ba 0x6cc26284ad00aa)) (q (w 0xc1419582fd029a 0x2ac092405586ce 0x4960f183688127 0x576038816503ad) (w 0xfec0b2c0df0125 0x10420bcc3bd0756 0xf141d9840909f6 0xd9421a81790313)))) (q (q (q (w 0x5020bcc2c305f6 0xe7c0bc819f8272 0x1334040838e82f3 0x51409d80cb0066) (w 0xe7c16182fb0282 0x80c1e541e3833e 0xfcc1f683db09da 0x5e40f183ef0752)) (q (w 0xb8c0494179873e 0x8640af8241068a 0x8ce06f80ab03c7 0x139a19ec2d30762) (w 0xd1610183cd00ae 0x2ac06f833d07c6 0xb4c1d880910786 0x105c203840f033e))) (q (q (w 0x78a19ec2d30356 0xf9a0f1c44d01be 0xe8406f81e3068a 0x67c168844d078e) (w 0x113c1998413083a 0x5e41cf82d1067a 0xf6c26484e682f3 0xcce0cf83ba83c7)) (q (w 0x37c0f182330751 0xccc1d480910156 0x5e41f783f307da 0x88c2024179873e) (w 0x9020f1c3c1075e 0x34116815f0152 0x87c07080dd078e 0x10a407d84a701fe)))))) (q (q (q (q (q (w 0xd9c19c82dd0122 0x3610c836508b2 0x86400684f50745 0xeb2006c36508b2) (w 0x78c00683bf02ca 0x10d41b382dd0312 0x3616182fb06ca 0x15c0b2c2030799)) (q (w 0x129c07f83b90467 0x1541e643338122 0xe9c1da80330406 0x15c1e640558666) (w 0xf7c11980fc8667 0x78c02a83bf075a 0xb7417d800d0312 0x88a006c3670586))) (q (q (w 0xfcc1f683bb05ba 0x3600683670752 0x104c20e816f078d 0x15416883ea80ab) (w 0x34226844b089e 0x5e4084811705da 0xcc1924055873e 0x4020b7c1450196)) (q (w 0xf8406f82030666 0x27c1e641018782 0x57c1d380330406 0x2ac10c80750482) (w 0x5bc1d183af076e 0x62414b836508b2 0x117203ac2c305f6 0x101420480df090a)))) (q (q (q (w 0xdb204fc3bf075a 0x10541478101090a 0x4061b382dd0826 0x11ac12081cf0509) (w 0xd9c16f80ab01be 0xa0a0b7c36508b2 0x78409382410072 0x5440af810b0536)) (q (w 0xb7c0b783c70792 0x55c1b2845906c6 0x86410f80a50852 0xe604883670672) (w 0x37c061807908d5 0xbec1b382dd0156 0x13b40b240798586 0x40401c80790772))) (q (q (w 0x23c26e40398122 0x93c0b180f501c6 0xa3c11e82410506 0xed41db80ab0432) (w 0xb7c01c83a3075e 0xbec1b2845906ce 0x1d400681890586 0xe616182fb013e)) (q (w 0x12dc03ac0810731 0x1e61b383390122 0xe94101847d074d 0xe3410c821d029a) (w 0xce403c83af076e 0x1e61b2836306ce 0x1e603c8081072d 0xc6c12681250739))))) (q (q (q (q (w 0xec0c580ad0002 0x7440ea82410476 0x11641b1815102be 0x6259821906ca) (w 0xee048842906d6 0xcc1e980450649 0x11616283d70456 0x4d406180e10151)) (q (w 0xa3c15b80330506 0xfa41c884b5045a 0x544022820307ce 0xb7c172835b09da) (w 0x86416182fb06ce 0xec022c0910852 0xdac048842902ae 0x36c09680b28077))) (q (q (w 0xa3c0f88283056e 0xec1da83b7071a 0xd6c03c82a90432 0x1d41b382df05ca) (w 0xe7c02a803906d6 0xa3c0f8848c8077 0xec205840d072e 0xdac15482e506b6)) (q (w 0xee1cf80550072 0xd8c1b5847d0735 0x6cc234407586ca 0x1d41f2820307aa) (w 0x10742048411083e 0xe4154803b0766 0x10a01cc055073e 0x2011c1370046)))) (q (q (q (w 0x24410f842902ae 0x11410c83670672 0x3ec10f80db0046 0xd9c19c82dd0122) (w 0x45c00683fb0432 0xe7c02a80390212 0x101a000c039041e 0x11fc258817704ea)) (q (w 0x80c1ef803302be 0x10341a881b3079e 0xbf41fd80010816 0x45c02a82c50656) (w 0xffc1cf80390212 0x29c09b80428003 0x11f412083bb0726 0x11641ed84c702de))) (q (q (w 0xf2c1b2820306c6 0xfb41fb84ed0432 0x41f783a907e6 0xaa2000c055073e) (w 0x41a5800d822e 0xb14094400180aa 0x122c21840018002 0x104a011c12d0066)) (q (w 0xe620a840f0356 0x1002000c4f90001 0x21c1b8403b85a2 0xbb400040438102) (w 0x1561668402808b 0x1d616982cd0835 0x103a03cc13d0285 0x9d2047c3c30156)))))))) (q (q (q (q (q (q (q (w 0x29606b809f8306 0xb1405282c504ed 0x2b626883fc814b 0xff41ad81f10571) (w 0x11041fd82e5072a 0x1d40a1812d026e 0xfec05684028167 0x29405980cb00ea)) (q (w 0xc72000c0450002 0x41f54045869e 0x48c03483948003 0xc3421e84e8815b) (w 0xfec1de80ab015a 0x32c0a0812d08c6 0x41cf8111028a 0x125c162809e815b))) (q (q (w 0x11204fc0010222 0x2ac1fe828102f6 0x4b41de83fb0806 0x1160a280cb0282) (w 0x2b4000839f0222 0x2ac21f409f813e 0x125c1b58042815b 0x2ce04f80010222)) (q (w 0x27c0008111033d 0x7c40bd83488187 0x100c1fd839507fa 0x5040a2812d0196) (w 0x2cc061811106d6 0x61f58001013e 0x4dc0a1409f89ee 0x30e16281688167)))) (q (q (q (w 0xe52071c08706e9 0x4061f580f58102 0x402092c09f06d6 0x6cc0b04127826e) (w 0xcc10183cd07fa 0x109420083eb0186 0x49c2458117046a 0x27c1cf8001024a)) (q (w 0x2141c14001814a 0x214040837a813f 0x2ec000809e814b 0x35c1fe4125840a) (w 0x4d61a883fe824f 0x424201840108be 0x58612a80b082af 0x4d620181350801))) (q (q (w 0x10520b1c12508dd 0x11b20b2c3c90156 0xac425e416f8456 0x8ac1a6842705ca) (w 0x11741de417982f6 0x38c06b80448313 0x1160928473028a 0x1ae1c7806b0771)) (q (w 0x17c082803d00cd 0x58c05d8482807b 0x5ec26f83f880cf 0x51406581270802) (w 0x19e03382a9008a 0x504096818907f5 0x11405d801701b6 0x1cc174404580ce))))) (q (q (q (q (w 0x114088838280cf 0x121c1c14045810a 0x3d402280850276 0x3d61258466808b) (w 0xe52092c4a907f1 0x11404f80810912 0xde1678036808b 0x10e2040c1130551)) (q (w 0x125409241638596 0x49606d83fb07fe 0x9b40bf824b06ed 0x7cc095417f84e2) (w 0x76407580248313 0x85a012c28d03b6 0x20c1b840eb8396 0xe0c03e83948317))) (q (q (w 0x8a20e7c137033f 0x44424141d98292 0x78e02283ea83b7 0x4d41c181b70799) (w 0x73c107c1410212 0x11cc1fc421d8802 0x6bc1fd834d043f 0x77c15a82130496)) (q (w 0x1254172835d06b6 0x4b420083fd0806 0x8741ff81110282 0x72c109421d83c6) (w 0x100c096835d03be 0xffc20081e3041e 0xfec01383f88397 0x6bc093824b066a)))) (q (q (q (w 0x56c15a81df0426 0x4b41ad8355051e 0x2ec0f181db0806 0x5140a0821d05ca) (w 0xffc20081cb0222 0x56e0e78140804f 0x62e1b7807d0315 0xcc21880b107f5)) (q (w 0x2ec0fa821504e6 0x662058c3bd0196 0xf740bb80330932 0x77c0f582fd042a) (w 0x100c200835d0656 0x4b41b5839507fe 0x1141f5813d0333 0x73e0e581110282))) (q (q (w 0x564139824707f5 0x75c10a8237014e 0x1cc0ef80f106be 0xf741ae82b5031a) (w 0xffc1de8403092a 0x4b40e783cd0162 0xd941b182e506b6 0xfac0cc832b087a)) (q (w 0x4440a08145008a 0x20420080270396 0x2c60f982ba804f 0x63417381df0575) (w 0xd941b180b107ba 0xf341de83ff072a 0x50409c813b03c6 0x7dc1ca4199804e)))))) (q (q (q (q (q (w 0xe0c03e82bf0397 0x664022811107d6 0x7416a41cf804e 0x134028835f03d2) (w 0x77403682e703ae 0xd8c1b38305031a 0x2c41ee401d86ca 0x8bc148801d009b)) (q (w 0xe540db846d0546 0xffc1fe8383077a 0x4ec20083cd07d6 0x4440e7812d0272) (w 0x9c02281990212 0xd7c036804c803b 0xef41ca83fb0156 0x4b409c813b02c2))) (q (q (w 0x2ec00e83eb057a 0x760408027008a 0x8fc005816d028d 0x2e12580ab063a) (w 0x2c013c21f07f5 0x8c4115822f0526 0xa8c073843d0686 0xef40db835908da)) (q (w 0x10041e683fd0706 0x44408480f90806 0xde12580368017 0x50422f80cb0015) (w 0xdd2026c01d0286 0x10f4218802d805a 0x32c1de83fb0656 0x11bc22f84930286)))) (q (q (q (w 0xef2026c01d009a 0xfea028c01d08be 0x14416182810156 0x13409f80cb025a) (w 0xc1403b81a4828f 0x5341848367030e 0xf341de83f9050e 0x51c239801701b6)) (q (w 0x7405d813f08be 0x2a03bc04d025a 0x7403b814508be 0x48c09780e48017) (w 0xfec125845d0156 0xd9421a82e506b6 0x48c07b80e4828f 0x5941c5835708ba))) (q (q (w 0x10040a383d9082a 0x9f407c80cf019a 0xd540888109025a 0x117c1b2843505ca) (w 0xff400e804d028a 0x33603b80510016 0x39618a842308d9 0x6dc07bc16f07f1)) (q (w 0x51408881090706 0x5dc0df82d881f3 0x8ac07582a50542 0xd5407c837d079e) (w 0xd6417280e501ce 0x3960a281110212 0xe2c25c81b708d9 0x44408480e507b2))))) (q (q (q (q (w 0x2c0678401028a 0x3342398077008a 0x135c22e400b87fa 0x74237812d07f6) (w 0x2e02680510016 0x1361e881b70709 0xfac028c1890575 0x2e005801d008a)) (q (w 0x7604b825f044d 0xe7a03bc03707f1 0x5fa066c00b08f2 0x34c1f583f90456) (w 0x3da067c1450196 0xb941a380cf0212 0x2c1cf8401036a 0x33c25783f6819f))) (q (q (w 0xff4005839f0632 0x32c03b83fa819f 0x5dc0204077828a 0x5bc0d7804d042e) (w 0x1dc08483f90456 0x33c20182e5068e 0x2c1cf83190802 0x39c03b404d87fa)) (q (w 0x100c1fe840106b2 0xc6400e804d0222 0x136066800b073e 0xfdc14784230855) (w 0xfec24a833e819b 0xe0403e8392819f 0xfc406683f480fb 0x8ac1fc40cd87e6)))) (q (q (q (w 0x49c072c4950542 0xb941aa80d90802 0xd7206cc15b0212 0xffc20181af08ee) (w 0x50c096840102ae 0x56c08480d9019a 0x33622f839f008a 0xfe41fd803707f9)) (q (w 0xb941a380378196 0x3662018401028a 0xb941aa80e507f9 0x36421d80d90212) (w 0x336066831908be 0xfe41158219066d 0xfec1ff83fd092a 0x41c04680db0802))) (q (q (w 0x44408280e900be 0x19206cc04d019a 0x41c04d800f0092 0x36418c811100be) (w 0x334088805906d6 0x7bc01b4049809a 0x51401bc40307fa 0xde4041838680b3)) (q (w 0xae410383ea80cb 0x5dc0a18217025a 0x5bc020835b035e 0xdc02c810905ca) (w 0xfe420183fb0456 0x1b424e403787fa 0xde01b840080b3 0x9aa066c049086d))))))) (q (q (q (q (q (q (w 0x8ac150827109b2 0xd5410b817701b3 0xb940d781bf068e 0x3961fc838302de) (w 0x334088810907d6 0xdc18c839f008a 0x922066c40307fa 0x77c0fa83dd021a)) (q (w 0x29c0bb83eb042a 0x39c140836304e2 0x8ac1ac82c306ca 0x32c0a0812d008a) (w 0xe7c1de83f9028a 0xfac00d849a81d3 0x26e02f81070136 0x26c074812700c9))) (q (q (w 0x1961cf8045028a 0x44408480e5073d 0x1941f583fd0632 0xe7c022804d019a) (w 0x100c02480370632 0x4b406740378802 0x12601b84730282 0x1960a281270905)) (q (w 0x12603280490805 0x84c0ef80f50805 0x12541fd83eb035e 0xe7c022813507fa) (w 0x42401b847300cb 0xcc17f40498092 0xfec1de813300d2 0xe7c03c80cb072a)))) (q (q (q (w 0x124239845f0806 0x1e601b8103006e 0x4dc0a0810900c9 0x1e401b847308be) (w 0x1154240834080cb 0x92c019807302be 0xff420183fb07ba 0x12423984c1077a)) (q (w 0xdc0268065073e 0xf201bc0370206 0x5a01ec1110386 0x61c00c4017824a) (w 0xfe40d7821901e2 0x4d41fd83ff092a 0xd941a980170212 0x11ec01b804d08de))) (q (q (w 0x8c1af4017806e 0xb0c17d80ab00e6 0x8c26083dc8047 0x117c1cf83bd07f6) (w 0xdc026801708de 0xbb400bc03708f2 0xde15e80168047 0x4ec0f1803d033d)) (q (w 0xe7c0058017006e 0x960f98024806f 0x9201ec0db0125 0x6cc1f540258326) (w 0x10a024c3cd0802 0x5040a2813b01a6 0xfe4200816f0212 0x5c01b83eb07fa))))) (q (q (q (q (w 0xf72026c0490087 0xe540ef81f30892 0x5040bb813b042a 0xb9408482f10886) (w 0xef41ff816f085e 0x1961e680510456 0x4440a280cb06c1 0x6dc10b838302ee)) (q (w 0x8ac0268065035e 0xff41e6840107f2 0xc02026c023002e 0x6b40838149011a) (w 0xd9c19c805f0222 0xfe420081bd0706 0x10c0d783fd07d6 0x23425b4043809a))) (q (q (w 0xfe01f83fb07fe 0x66a02fc4c30611 0x6a4109806103e6 0x11b40a481af035a) (w 0xfc10c810908e2 0xce411583fb07fe 0x36c02f403f86ce 0xa24260812d0276)) (q (w 0x17e0b781090282 0x7dc1ee80590729 0x6bc10984c103be 0x10bc178803f00be) (w 0xfe41fd83bd0802 0xdc02683190046 0xfe1fe8043002e 0xf72021c1e3073d)))) (q (q (q (w 0x86412080b102be 0xfec05583f907fe 0x94261404d88de 0x50c096813b0246) (w 0x13401984310196 0xd9417d82e308b2 0xfec1de80ab0586 0xe7c005846f0086)) (q (w 0x11e401f8023002e 0x40c01b400b807e 0x704153400b8016 0xb3c164841a802f) (w 0xb2416584188047 0xde0278382804b 0x1cc0e9403f8756 0xbc063849c8087))) (q (q (w 0xfec1ba807302be 0x85c0bb818107ba 0xcc4021404d83be 0x13e24082b88087) (w 0x8fc24e811d0571 0xb941a182f106b6 0x92c1658359085e 0x13c18e405982be)) (q (w 0x17e278828a809f 0x132030c0ab00cd 0x136100846f0402 0x10a032c09105f1) (w 0xb341f54043830e 0x4b424980e280cf 0x1340ef83eb00be 0x136026806700e6)))))) (q (q (q (q (q (w 0x17e043849306e5 0x136201804d07b9 0x77c1fe805907f5 0xa640204059809a) (w 0x1060bd842701ea 0x6202cc05907b9 0x940ef84650086 0x3b2033c059009a)) (q (w 0x75203cc289032a 0xd941b181df031e 0x19c1628073004a 0x1361ee804d00b2) (w 0xcbc171803d0511 0xa1a01ec073093a 0x13202cc2ab00f2 0x1082026c403054e))) (q (q (w 0x2c07640238046 0xa240ca82c900cf 0x46c0e082870802 0xa1a03cc1f9009a) (w 0x100c0268079034e 0x1e62478286809b 0x24e1f7803d07b5 0xe6168803d0071)) (q (w 0x57c055812d0449 0xfec01ec2bd00da 0xf9a04dc3dd072a 0xe604982d10072) (w 0x13423c809b073d 0x654033409383be 0xa1c20082cf0512 0x24c033c11b07fa)))) (q (q (q (w 0x26e09d82bc8127 0xfaa049c093009a 0xb441f7403b8076 0x46c1cf80ab09e6) (w 0x24c2378066818f 0x1f6052807c80cf 0x24e03382010201 0xa1a052c13b05b5)) (q (w 0x3360ef80438086 0x3340528039073d 0x80402682af03be 0xe6131809300ce) (w 0x80401c805f07b5 0x134049813b00ce 0x10e22880428073 0x21c00084cf06e5))) (q (q (w 0xf6c1f1842706fe 0x8040ef80390086 0x134049813b00ce 0x9da01cc0670186) (w 0x16401c404381aa 0x123c1fd40598236 0xff202fc1df050e 0x2141c44067884e)) (q (w 0x7140e0807c810f 0x13404d80590072 0x8e01280228073 0xf241e382c900f1) (w 0x9601c81df0782 0x9cc08c81c3042d 0x80416381430282 0x9409b845f03f2))))) (q (q (q (q (w 0x5c0fc402583fa 0x17a012c3dd004a 0x5c1ee80250046 0x80418c402583f2) (w 0xe41de404d804a 0x13602681f88073 0x166100846f0049 0xdaa02fc25b0251)) (q (w 0xd9c16e80fb0212 0xe7c144809101b6 0x9402f83f90756 0x8c0fe804d0072) (w 0x7e401c845f00b2 0x13941fb4023802e 0x8c0fc402580ea 0x62011c03905da))) (q (q (w 0xbfa002c023000a 0xb840d0402380da 0x24419481a28073 0x14c01c404d80a6) (w 0x44c0c380db0756 0xf341c182890212 0x7040e382a9050e 0xe61ff82a7035e)) (q (w 0x32c06b802d0099 0x20413d814d0756 0x8441fc83cd0706 0xab412b81af0382) (w 0xb61538259073e 0xb415381c1000d 0x7fc01c827d04aa 0xc40264007865a)))) (q (q (q (w 0xb2c201402d829a 0x95c13c403187fa 0x1660c681d6809b 0x1ba03ac0db08e9) (w 0x79c0f281d702ba 0x7440a7814b06c6 0x1be0af831306ca 0x30c1ca844507f5)) (q (w 0x1e60ff836b07ba 0x4ac037818d07fd 0xf34165816907f6 0x1ba03ec3fd07ba) (w 0x4dc267406f831a 0x26e0bd81628127 0xc42052c2f100b1 0x45407940cd8676))) (q (q (w 0xb1402140cf8552 0xaec0ef80670087 0x4ec0fd82030092 0x6f42134067857a) (w 0x4440b4807681cb 0xb140f080e50706 0x100c1ac80e7039a 0xe7c0e483fd003a)) (q (w 0x1de1cf80670802 0x124201817907f1 0x33c0338401003a 0x2ec0e483fd05a6) (w 0x20403b401d87d6 0x2ec00e820307ba 0x4043401d87d6 0xe7c1f5804505a2))))))))) (q (q (q (q (q (q (q (w 0xeea00ec081003a 0x11627980c705a2 0x512033c17d02e5 0xb3c200407781a6) (w 0xb24201408787fa 0xea067c401018f 0x4e406740e58356 0x3a616784de81cf)) (q (w 0x362020c2d10081 0xb3c0b740d98592 0x3ce164849081d7 0xd2a07ac1310945) (w 0x3de00e800b01ca 0x3dc228801d0015 0x2c0f980c6803b 0x31e200801d03fe))) (q (q (w 0x740ff80cf0015 0x21a063c0c70576 0xdd207bc0330392 0x6dc075402f805e) (w 0xf3404b838307f2 0x44420081c907fa 0x34c03b80c90212 0x804162802b0176)) (q (w 0xbc00e80f70016 0xb1413a402b89c6 0x11bc03083fa812f 0x85407381df077a) (w 0x740c080970016 0x31c1ee8493025a 0x1e420140618392 0x67c2438111027a)))) (q (q (q (w 0x1e6067801d0016 0x32c1de802307f5 0x514096813902c2 0xe0a011c0bb0282) (w 0xe5401181110112 0x31c03c837507ba 0x8e0e480610056 0x4b409d80cf06bd)) (q (w 0x121c04183828057 0x724055802b00f3 0xae011806106ea 0x2260e480bb02c1) (w 0x2241fd80730055 0xae06383dd077a 0xdd4015813700f1 0x1f2011c0610046))) (q (q (w 0x2c015c2c50402 0x7417680870806 0x72030c023018e 0xae06380230056) (w 0x14600e820100a1 0x1e61ca807f06e9 0x10bc0af80a507fd 0x100c1fd807300a2)) (q (w 0xf3406183bd07ba 0x74100802b010e 0x760308023018e 0x8c00e80870015) (w 0x130c035400b8102 0x10c043401d85da 0xcc1b2839f055a 0x57c24e819706c6))))) (q (q (q (q (w 0xbb41fd8057077a 0x77c06183ab07ba 0x74100800b079a 0x67a00ec1ff03ee) (w 0x7615d801d03ee 0x1941b3823909c1 0x8e0a6832302ea 0xb5c03982f3015d)) (q (w 0xc9403d80b700e2 0x6e4213402b80ca 0x254151404383da 0x252028c253052a) (w 0x10c269849f0172 0xd1c085817b084e 0xd5414f822f06b6 0x70410b406185ca))) (q (q (w 0x1c600e831880d7 0x6ac04782d30949 0x592022c39f008a 0x2ec02283bb059a) (w 0xef2022c3fb0156 0x1ce17683fb0156 0x1ee03981c1019d 0x1f607f80cd0605)) (q (w 0x14c1fc80910432 0xe41c183ab0996 0xc40e380bb0016 0xf341fd8109019e) (w 0xfe203fc07300f6 0xe0c1ba84cb005a 0x71c01884970756 0x1ec1e681af0176)))) (q (q (q (w 0x51406580730016 0xb603980cf00fe 0x864048805300f9 0x45c1d583f90706) (w 0x33a03dc00b0212 0xb60168073054e 0x1ce07080dd0151 0x6ac02ac05507d5)) (q (w 0x1f4176834a80fb 0x1fc176802480ff 0xfe2016c02d008a 0x4241d584cb05ee) (w 0x36c01680bb0016 0xb241da40458196 0x1140a0407f876e 0x1160a182bd0062))) (q (q (w 0x3b40778047050d 0x20600580478272 0x3bc09b816b033d 0x114005803904fa) (w 0x2c03f4089819e 0x4fc15480ce80ff 0x11404080450112 0x20402a80e50103)) (q (w 0x2c02380248113 0x9602280810112 0xb742168191094d 0x47c186830b087a) (w 0xffa022c09101be 0x1fc02280478512 0xeaa03fc025005a 0x2c03f8039008a)))))) (q (q (q (q (q (w 0xef40968055005a 0x4dc08b818a808b 0x1140738045028a 0x2c26583f8808b) (w 0x11605d804500ff 0x1ec1e6820100d5 0xfec01c804d028a 0x11402a8181019e)) (q (w 0x2ec03f40458286 0x13404883aa809b 0x12841ee404d8016 0x116401c8219000e) (w 0xfec1fc80bd05ea 0x2ec00584cb009a 0xb402280550196 0x1160728039819e))) (q (q (w 0x7dc0a180d700f1 0x13601c80450582 0x77c0f9803d07b9 0xfec1de83950576) (w 0xe402681390276 0xf60188039808a 0x4241544045857a 0xff416983ea809b)) (q (w 0x524134817280ab 0x10f417e8229017e 0x47c056830d011a 0xfec14483ff01be) (w 0x2c1de83fd0756 0x4b401c8025005a 0x984022803d0272 0xb1c01980390176)))) (q (q (q (w 0xc401c8055003a 0x2c25540258072 0x1b40268446805b 0xef4048812d01be) (w 0xf741fc81cb05da 0xffc1d582bb057a 0xc400e8473005a 0xc201cc0250016)) (q (w 0xe601c803d8162 0xe412a800702d1 0xe60438007804a 0x9405d82ed02c1) (w 0x1e00380cf0072 0xec003805500fa 0x3540434007800e 0x96003839f0286))) (q (q (w 0x34c1c1808306e9 0x1c1cf80250362 0x1c41cf40258286 0x841e64039800e) (w 0xe0c17783ff00da 0xe541d583bd07ba 0x5ac02a803d005a 0x4e409d800b0356)) (q (w 0x42412e802503be 0x86003839f028a 0xaec01080390075 0x115c18780588043) (w 0xffc0ac83cd00da 0xb412182ef07ba 0xeac1de8055007a 0x97401080d5072a))))) (q (q (q (q (w 0x4b4003839f0016 0x8601281390276 0x484016c4d707fd 0x127419782e308ae) (w 0x77c0f983dd00da 0xfec09d8395025a 0x8615d80250042 0x6ac02a40398076)) (q (w 0x2c1d580210072 0x860128139077a 0x8401880070391 0xf7403783fa800f) (w 0x740ff80c30806 0x7fc095401d800e 0x741ff40218402 0x1c137401d8042))) (q (q (w 0x9600383268043 0xb0a018c00705c9 0x1c1b34039800e 0xf600383648077) (w 0x3c2022c0070655 0x9f424a404d800e 0x166003832480ab 0x192035c00709a9)) (q (w 0x1c07a4065800e 0xae003802a80db 0x142011c0070045 0x1c0304051800e) (w 0x186018835a800f 0xae2034c06900d5 0x35c0c1406180c2 0x110a035c27504ee)))) (q (q (q (w 0x1d4023406f8062 0x1c61d5803b05ba 0x11e02384db09d5 0x11a03ac4710801) (w 0xef400583ab00d2 0x4ec1ca812d05da 0x3a40134069857a 0x1a4201820d009e)) (q (w 0x59c06584270802 0x24c1c181430002 0x8140808085026e 0x784018835b068e) (w 0x607180690806 0xfe418d809501b1 0x11cc1288253073e 0x80c1fd80f30632))) (q (q (w 0x6e40dd804f033a 0x2c1d5820d0092 0x10040348403040a 0xd6c1aa8347084e) (w 0x600083dd0062 0x134c06580510041 0x4dc118822f0286 0x82410583950886)) (q (w 0x34200800103e2 0x100c00583ab013e 0xff4018834700d2 0x8bc036808a8003) (w 0x100402a8041025e 0x118404d80a306b6 0x11c1de8031068e 0x100c125800b0002))))))) (q (q (q (q (q (q (w 0x3f2010c3fd00d2 0xaa40068109007e 0xeac01c83070042 0x2c0008047077a) (w 0x9e006809e8043 0x100c1d5800706a1 0x1a401380550802 0xff40058001008e)) (q (w 0xa7418b8460800f 0x100c02183ab0216 0xc41a383550142 0x4023806900aa) (w 0x6ec1fe817b0016 0x1e0138401000e 0xfe4046825b044d 0xc1c00384bf094e))) (q (q (w 0x154018803906aa 0x841fd80270802 0xff400083bd008e 0x6034800b0756) (w 0x1e000820500d5 0x6410c81870099 0xa3c1a881af0092 0xb140348403040a)) (q (w 0x95c1fc825507f6 0x6614b8001000e 0xc1c00c802d01f5 0x95c1fc80910072) (w 0x9641cf800b0756 0x42400cc001000e 0x400684970802 0xfc07f400d81c6)))) (q (q (q (w 0xe418380910212 0x9641cf825707f2 0x2c1d58001000e 0x43c00c4001801a) (w 0x341c1800105d6 0xf32000c00b0756 0x14c1e64007833a 0x42408c80ff002e)) (q (w 0x2c00083eb0756 0x12dc003400d8706 0x2c1d580910976 0x2340ec81a28033) (w 0x341e681af00a6 0x10cc00b82a70706 0x2c1d5840105d6 0x3ca006c00107d6))) (q (q (w 0x5c0ce84010642 0x5c41e6817704ca 0x9540ac83fd098a 0xbf40ff82450492) (w 0x1940538059008a 0xe7c019805f07f2 0x2c1d5800107d6 0x12c24d80368043)) (q (w 0xeac0a481510056 0x41f5839f0066 0x2c02f83f9046a 0x17c1fc814d079a) (w 0x9ec1fe40278016 0x884277817704ce 0x11417e803b0672 0xeac02c80cb0122))))) (q (q (q (q (w 0xae005839f0066 0xf7405880210805 0x17c1fc802b004e 0x8600083eb0016) (w 0x86c02a80730505 0xeac00c819d045a 0x2c01d82df0672 0xfac00b840102a2)) (q (w 0x2cc1ca40198002 0x100c00c83dd08fa 0x32c1e683bd05da 0x8c032802b08a6) (w 0xcc1d5809100b2 0xf41b1803905f6 0x841fd800b073e 0x50c09b80288033))) (q (q (w 0x32c06883bd06ea 0x3c06084530006 0xcc04680990026 0xfec1cf803905f6) (w 0xfe426583fd0042 0x1a007c00b0032 0x77c0d782b3004a 0x2c410a82170806)) (q (w 0x116c0bb815f07ba 0x3c114814909de 0x4a400683fd058a 0xfec00c83f90996) (w 0xc1c18282fd0042 0xe401d804506b6 0xfac1cf83ab0062 0x40c003c00b0002)))) (q (q (q (w 0x3600083eb0402 0x31401481370169 0x3e00380d3099e 0x85c18f81af0885) (w 0xdd40c2817d00ce 0x6c00a8011001e 0x8040a481550006 0x10041158263046a)) (q (w 0xfe400083eb002e 0x6bc0374003801a 0xdd40c2817d042e 0xfac00b84010402) (w 0x272007c2630002 0x18c0048035003e 0x46424d805b00ba 0xc007807701a6))) (q (q (w 0x1004003800b0456 0xfe400083eb002e 0x11e40034003801a 0x2400183fc8013) (w 0xe00083eb0402 0x1c001831907f5 0xe00083eb0402 0xfac1008319000d)) (q (w 0x40c002400d8002 0xfac10080070162 0x18420140058002 0x133c0ef812d000a) (w 0x1c0e1802f0426 0xfac100800907fa 0x341fd80030002 0x46403b802e800b)))))) (q (q (q (w 0x5c003800b000a 0xe001800107d6 0xc003825f02a5 0x85c0d78024800b) (w 0x12b40bb814d0756 0xbf41e6800507f2 0x2c00083eb008a 0x741f5400d8006)) (q (w 0x600183cd0002 0x2c03b810900e1 0xbc00183cd000e 0x32007c001001a) (w 0x1d2006c001005e 0x6940d7827f054e 0x42402b802508ea 0xff4007800d00ee))) (w 0xfe40a680010012 0xc1c1828339000a 0xc1e680390076 0x583ab000e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779119 : (runProg 5 (evenMask 217) (s1779119,get4 s1779119 0) p1779119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h95 h96 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u103 := (R u39 Z1958 39)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u97 := (R u114 Z4090 114)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s1779119 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u127 Z2414 127),(R u114 Z4150 114),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u16 (R u15 Z781 15) 16),(R (R Z2933 u59 59) u61 61),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3575,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z2057,Z3931,Z2057,Z2057⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2619 u55 55) u59 59),Z4167,(R u65 Z232 65)⟩,⟨(R u18 Z981 18),(R Z3093 u59 59),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3682,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R Z2193 u47 47) u59 59),Z4032,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2726 u55 55) u61 61),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z3227 u118 118) u125 125) u128 128),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3803,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨Z2255,Z4060,Z2255,Z2255⟩⟩,⟨⟨Z554,(R Z2855 u103 103),Z554,Z554⟩,⟨Z1251,Z3337,Z1251,Z1251⟩,⟨(R u39 Z1867 39),Z3880,(R u39 Z1867 39),(R u39 Z1867 39)⟩,⟨Z2332,Z4128,Z2332,Z2332⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u16 Z2448 16),Z4155,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u16 Z788 16),(R (R (R (R Z2960 u113 113) u122 122) u123 123) u125 125),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1394,Z3591,Z1394,Z1394⟩,⟨Z2067,Z3938,Z2067,Z2067⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z2644 u113 113) u116 116) u123 123),(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨Z1027,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z1027,Z1027⟩,⟨(R (R Z1496 u95 95) u125 125),Z3724,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2217 u123 123),Z4041,(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z2751 u113 113) u118 118) u125 125),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R Z1180 u95 95),(R u63 Z3265 63),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1746,Z3827,Z1746,Z1746⟩,⟨(R (R Z2271 u100 100) u106 106),Z4064,(R (R Z2271 u100 100) u106 106),(R (R Z2271 u100 100) u106 106)⟩⟩,⟨⟨(R u15 Z621 15),Z2879,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1274,Z3465,Z1274,Z1274⟩,⟨(R (R (R Z1900 u97 97) u102 102) u103 103),Z3884,(R (R (R Z1900 u97 97) u102 102) u103 103),(R (R (R Z1900 u97 97) u102 102) u103 103)⟩,⟨Z2338,Z4132,Z2338,Z2338⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2472,Z4159,(R u65 Z118 65)⟩,⟨Z935,Z2968,Z935,Z935⟩,⟨(R u96 Z1426 96),Z3596,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2083,Z3951,Z2083,Z2083⟩⟩,⟨⟨(R u39 Z310 39),Z2665,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R Z1070 u81 81) u86 86),Z3194,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1509,Z3756,Z1509,Z1509⟩,⟨Z2224,Z4046,Z2224,Z2224⟩⟩,⟨⟨Z521,Z2767,Z521,Z521⟩,⟨Z1192,(R u63 Z3270 63),Z1192,Z1192⟩,⟨(R u39 Z1765 39),Z3835,(R u39 Z1765 39),(R u39 Z1765 39)⟩,⟨(R (R Z2297 u47 47) u61 61),Z4119,(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z633 15),(R Z2884 u55 55),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z3506,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R (R u39 Z1982 39) u47 47) u55 55),Z3896,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩,⟨Z2345,Z4137,Z2345,Z2345⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2499,Z4163,(R u65 Z129 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z3085,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3639,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2114 u97 97) u106 106),Z3956,(R (R Z2114 u97 97) u106 106),(R (R Z2114 u97 97) u106 106)⟩⟩,⟨⟨(R u1 Z423 1),Z2719,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u18 Z1087 18),(R Z3201 u61 61),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u96 Z1530 96),Z3787,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2235,Z4055,Z2235,Z2235⟩⟩,⟨⟨Z541,(R u127 Z2841 127),Z541,Z541⟩,⟨(R (R Z1231 u84 84) u86 86),Z3327,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z1852,Z3866,Z1852,Z1852⟩,⟨(R Z2323 u125 125),Z4123,(R Z2323 u125 125),(R Z2323 u125 125)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z2910 u116 116) u128 128),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1341,Z3540,Z1341,Z1341⟩,⟨(R u39 Z2016 39),Z3914,(R u39 Z2016 39),(R u39 Z2016 39)⟩,⟨(R (R Z2376 u102 102) u106 106),(R u114 Z4142 114),(R (R Z2376 u102 102) u106 106),(R (R Z2376 u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z2420 127),(R u114 Z4152 114),(R u65 Z24 65)⟩,⟨(R u16 (R u15 Z782 15) 16),(R (R Z2934 u59 59) u61 61),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3577,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R (R Z2059 u100 100) u102 102) u103 103),(R u114 Z3933 114),(R (R (R Z2059 u100 100) u102 102) u103 103),(R (R (R Z2059 u100 100) u102 102) u103 103)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2620 u55 55) u59 59),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z983 18),(R Z3094 u59 59),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3684,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2195 u47 47) u59 59),Z4034,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z2747 u113 113) u118 118) u125 125),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3806,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,⟨Z2256,Z4061,Z2256,Z2256⟩⟩,⟨⟨Z599,Z2859,Z599,Z599⟩,⟨Z1254,Z3339,Z1254,Z1254⟩,⟨(R u39 Z1868 39),Z3881,(R u39 Z1868 39),(R u39 Z1868 39)⟩,⟨Z2333,Z4129,Z2333,Z2333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u16 Z2450 16),Z4156,(R u1 Z100 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2961 u122 122) u123 123) u125 125),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1398,Z3593,Z1398,Z1398⟩,⟨Z2070,Z3939,Z2070,Z2070⟩⟩,⟨⟨Z300,Z2652,Z300,Z300⟩,⟨Z1038,(R (R (R Z3120 u122 122) u123 123) u128 128),Z1038,Z1038⟩,⟨(R (R Z1497 u95 95) u125 125),Z3735,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2219 u123 123),(R u114 Z4043 114),(R Z2219 u123 123),(R Z2219 u123 123)⟩⟩,⟨⟨Z512,Z2755,Z512,Z512⟩,⟨Z1182,(R u63 Z3266 63),Z1182,Z1182⟩,⟨(R u39 Z1751 39),Z3829,(R u39 Z1751 39),(R u39 Z1751 39)⟩,⟨(R (R Z2273 u100 100) u106 106),Z4115,(R (R Z2273 u100 100) u106 106),(R (R Z2273 u100 100) u106 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z2880 u55 55),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1277,Z3488,Z1277,Z1277⟩,⟨(R (R (R Z1901 u97 97) u102 102) u103 103),Z3885,(R (R (R Z1901 u97 97) u102 102) u103 103),(R (R (R Z1901 u97 97) u102 102) u103 103)⟩,⟨Z2339,(R u114 Z4134 114),Z2339,Z2339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2484 u80 80) u128 128),Z4160,(R u65 Z126 65)⟩,⟨Z936,Z2977,Z936,Z936⟩,⟨(R u96 Z1427 96),Z3613,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2102,Z3952,Z2102,Z2102⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z2673 u50 50),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z3198 u61 61),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1510,Z3758,Z1510,Z1510⟩,⟨Z2229,Z4047,Z2229,Z2229⟩⟩,⟨⟨Z522,Z2768,Z522,Z522⟩,⟨(R u96 Z1216 96),(R u63 Z3272 63),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R (R Z1794 u97 97) u100 100) u103 103),Z3837,(R (R (R Z1794 u97 97) u100 100) u103 103),(R (R (R Z1794 u97 97) u100 100) u103 103)⟩,⟨(R (R Z2299 u47 47) u61 61),Z4120,(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z634 15),Z2895,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z3524,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R (R u39 Z1983 39) u47 47) u55 55),Z3908,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩,⟨Z2358,Z4138,Z2358,Z2358⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2597,Z4164,(R u65 Z130 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z3086,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1447,Z3641,Z1447,Z1447⟩,⟨(R (R Z2115 u97 97) u106 106),Z3958,(R (R Z2115 u97 97) u106 106),(R (R Z2115 u97 97) u106 106)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2721 u55 55) u61 61),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1129,(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),Z1129,Z1129⟩,⟨(R u96 Z1542 96),Z3789,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2240,Z4056,Z2240,Z2240⟩⟩,⟨⟨Z542,(R u127 Z2843 127),Z542,Z542⟩,⟨Z1235,Z3328,Z1235,Z1235⟩,⟨(R u39 Z1854 39),Z3873,(R u39 Z1854 39),(R u39 Z1854 39)⟩,⟨(R Z2325 u125 125),Z4124,(R Z2325 u125 125),(R Z2325 u125 125)⟩⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R Z2911 u116 116) u118 118) u128 128),(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3543,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u39 Z2019 39),Z3918,(R u39 Z2019 39),(R u39 Z2019 39)⟩,⟨(R (R Z2377 u102 102) u106 106),(R u114 Z4144 114),(R (R Z2377 u102 102) u106 106),(R (R Z2377 u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2435,Z4153,(R u65 Z25 65)⟩,⟨(R u16 (R u15 Z784 15) 16),(R (R Z2938 u59 59) u61 61),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3578,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R (R Z2060 u100 100) u102 102) u103 103),Z3935,(R (R (R Z2060 u100 100) u102 102) u103 103),(R (R (R Z2060 u100 100) u102 102) u103 103)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z2641 u113 113) u116 116) u123 123),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z985 18),(R Z3096 u59 59),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3719,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2196 u47 47) u59 59),Z4039,(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2748 u113 113) u118 118) u125 125),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1176 u95 95),(R u127 Z3260 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3809,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,⟨Z2259,Z4062,Z2259,Z2259⟩⟩,⟨⟨(R Z612 u80 80),Z2875,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1259 u17 17),Z3341,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z1872,Z3882,Z1872,Z1872⟩,⟨Z2335,Z4130,Z2335,Z2335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u16 Z2453 16),Z4157,(R u1 Z103 1)⟩,⟨Z917,(R (R (R Z2964 u113 113) u123 123) u125 125),Z917,Z917⟩,⟨Z1403,Z3594,Z1403,Z1403⟩,⟨Z2076,Z3944,Z2076,Z2076⟩⟩,⟨⟨(R u15 Z308 15),Z2656,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1039,(R (R (R Z3123 u116 116) u122 122) u128 128),Z1039,Z1039⟩,⟨Z1500,Z3739,Z1500,Z1500⟩,⟨(R Z2221 u123 123),Z4044,(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨Z516,Z2761,Z516,Z516⟩,⟨Z1186,(R u63 Z3267 63),Z1186,Z1186⟩,⟨(R u39 Z1763 39),Z3830,(R u39 Z1763 39),(R u39 Z1763 39)⟩,⟨Z2276,(R u114 Z4117 114),Z2276,Z2276⟩⟩,⟨⟨Z628,(R Z2881 u55 55),Z628,Z628⟩,⟨(R (R Z1282 u81 81) u90 90),Z3495,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u34 Z1906 34),Z3886,(R u34 Z1906 34),(R u34 Z1906 34)⟩,⟨Z2341,Z4135,Z2341,Z2341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2485 u80 80) u128 128),Z4161,(R u65 Z127 65)⟩,⟨(R Z941 u17 17),Z2978,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1430,Z3620,Z1430,Z1430⟩,⟨Z2106,(R u114 Z3954 114),Z2106,Z2106⟩⟩,⟨⟨Z329,Z2700,Z329,Z329⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z3199 u61 61),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1519,Z3763,Z1519,Z1519⟩,⟨Z2230,Z4048,Z2230,Z2230⟩⟩,⟨⟨(R u15 Z525 15),(R u127 Z2834 127),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u96 Z1217 96),Z3317,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R (R Z1795 u97 97) u100 100) u103 103),Z3858,(R (R (R Z1795 u97 97) u100 100) u103 103),(R (R (R Z1795 u97 97) u100 100) u103 103)⟩,⟨(R (R Z2300 u47 47) u61 61),Z4121,(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨(R Z665 u79 79),(R (R (R Z2906 u116 116) u118 118) u128 128),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R u18 Z1290 18),Z3538,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R (R u39 Z1984 39) u47 47) u55 55),(R u114 Z3911 114),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55)⟩,⟨Z2359,Z4139,Z2359,Z2359⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z2615 u55 55) u59 59),Z4165,(R u1 Z213 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z3091,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1455,Z3661,Z1455,Z1455⟩,⟨(R u34 Z2125 34),Z3960,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2722 u55 55) u61 61),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1551 u86 86) u90 90),Z3799,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2242,(R u114 Z4058 114),Z2242,Z2242⟩⟩,⟨⟨Z547,(R u127 Z2847 127),Z547,Z547⟩,⟨Z1239,Z3333,Z1239,Z1239⟩,⟨(R u39 Z1855 39),Z3874,(R u39 Z1855 39),(R u39 Z1855 39)⟩,⟨(R Z2326 u125 125),(R u114 Z4126 114),(R Z2326 u125 125),(R Z2326 u125 125)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z2912,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3553,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u39 Z2021 39),Z3929,(R u39 Z2021 39),(R u39 Z2021 39)⟩,⟨(R (R Z2380 u102 102) u106 106),(R u114 Z4146 114),(R (R Z2380 u102 102) u106 106),(R (R Z2380 u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2446,Z4154,(R u65 Z28 65)⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R (R (R Z2959 u113 113) u122 122) u123 123) u125 125),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3579,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2064,Z3936,Z2064,Z2064⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2642 u113 113) u116 116) u123 123),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1023,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),Z1023,Z1023⟩,⟨(R (R Z1495 u95 95) u125 125),Z3722,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2197,Z4040,Z2197,Z2197⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2749 u113 113) u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1179 u95 95),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3826,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2268,Z4063,Z2268,Z2268⟩⟩,⟨⟨(R Z614 u80 80),Z2878,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1273,Z3462,Z1273,Z1273⟩,⟨(R Z1877 u33 33),Z3883,(R Z1877 u33 33),(R Z1877 u33 33)⟩,⟨Z2337,Z4131,Z2337,Z2337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2456 u47 47),Z4158,(R u65 Z117 65)⟩,⟨Z924,Z2966,Z924,Z924⟩,⟨Z1404,Z3595,Z1404,Z1404⟩,⟨Z2080,Z3945,Z2080,Z2080⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z2664,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z1048 u17 17),Z3177,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1507,Z3741,Z1507,Z1507⟩,⟨Z2223,Z4045,Z2223,Z2223⟩⟩,⟨⟨(R u15 Z518 15),Z2762,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1189,(R u63 Z3269 63),Z1189,Z1189⟩,⟨(R u39 Z1764 39),Z3832,(R u39 Z1764 39),(R u39 Z1764 39)⟩,⟨Z2294,Z4118,Z2294,Z2294⟩⟩,⟨⟨(R u15 Z631 15),(R Z2883 u55 55),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z3496,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u34 Z1911 34),Z3895,(R u34 Z1911 34),(R u34 Z1911 34)⟩,⟨Z2343,Z4136,Z2343,Z2343⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2486 u80 80) u128 128),Z4162,(R u65 Z128 65)⟩,⟨Z961,Z3071,Z961,Z961⟩,⟨(R u96 Z1439 96),Z3632,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2112 u97 97) u106 106),Z3955,(R (R Z2112 u97 97) u106 106),(R (R Z2112 u97 97) u106 106)⟩⟩,⟨⟨(R Z400 u80 80),Z2707,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u18 Z1077 18),(R Z3200 u61 61),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u96 Z1529 96),Z3786,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2233,Z4049,Z2233,Z2233⟩⟩,⟨⟨(R u15 Z531 15),(R u127 Z2837 127),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1228 96),Z3325,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u34 Z1802 34),Z3861,(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨(R (R Z2302 u47 47) u61 61),Z4122,(R (R Z2302 u47 47) u61 61),(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨(R u16 (R u15 Z725 15) 16),(R (R (R Z2907 u116 116) u118 118) u128 128),(R u16 (R u15 Z725 15) 16),(R u16 (R u15 Z725 15) 16)⟩,⟨(R u18 Z1297 18),Z3539,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2011,Z3913,Z2011,Z2011⟩,⟨Z2371,Z4140,Z2371,Z2371⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z2616 u55 55) u59 59),Z4166,(R u65 Z226 65)⟩,⟨(R u18 Z974 18),(R Z3092 u59 59),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3680,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R Z2191 u47 47) u59 59),(R u114 Z4027 114),(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2724 u55 55) u61 61),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z3226 u122 122) u125 125) u128 128),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u96 Z1643 96),Z3800,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2243,Z4059,Z2243,Z2243⟩⟩,⟨⟨Z548,(R u127 Z2850 127),Z548,Z548⟩,⟨Z1248,Z3335,Z1248,Z1248⟩,⟨(R u39 Z1866 39),Z3875,(R u39 Z1866 39),(R u39 Z1866 39)⟩,⟨Z2329,Z4127,Z2329,Z2329⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z2932,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3574,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z2031,Z3930,Z2031,Z2031⟩,⟨(R u127 Z2411 127),(R u114 Z4148 114),(R u127 Z2411 127),(R u127 Z2411 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779119 ok1779119)
