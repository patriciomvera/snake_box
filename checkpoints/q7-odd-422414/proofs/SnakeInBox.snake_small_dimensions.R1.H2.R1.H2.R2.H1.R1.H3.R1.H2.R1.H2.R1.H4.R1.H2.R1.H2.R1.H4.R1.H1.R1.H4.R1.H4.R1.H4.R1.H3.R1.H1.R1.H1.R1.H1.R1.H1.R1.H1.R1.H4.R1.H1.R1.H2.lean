import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2570574 : Store4 := (node (node (node (node (node (lf 155655) (lf 1360112928808026126) (lf 1540279456911474758) (lf 3482023)) (node (lf 385039) (lf 1089973376620331187) (lf 1135028616360984732) (lf 3539279)) (node (lf 1946378251) (lf 68723570860077) (lf 130307900137643) (lf 102264245534736)) (node (lf 127005338427527) (lf 7315628109) (lf 134156727763122) (lf 1966192))) (node (node (lf 13355786375) (lf 35737416622097) (lf 66526426882133) (lf 3227941)) (node (lf 5570224147) (lf 170427993604118) (lf 1612345848116068390) (lf 3514795)) (node (lf 120409073868939) (lf 1745097) (lf 132507057873101) (lf 102265050841116)) (node (lf 1384585) (lf 183623408467982) (lf 139104664576181) (lf 1384585))) (node (node (lf 5033287691) (lf 132504104607919) (lf 1558296054712647706) (lf 3244337)) (node (lf 1677910023) (lf 12953493657) (lf 66528037642343) (lf 3178861)) (node (lf 12953297041) (lf 7047028807) (lf 16040943791) (lf 128655075131446)) (node (lf 129204361732267) (lf 63228026216531) (lf 136905574121688) (lf 129204361732267))) (node (node (lf 86321394720907) (lf 32439284424723) (lf 1810525) (lf 3350935)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 1117024664621465768) (lf 3424633)) (node (lf 56628540153895) (lf 6107521035) (lf 1085498367919390896) (lf 128655746220096)) (node (lf 4094042157) (lf 1089990970819895442) (lf 8658067577) (lf 4094042157)))) (node (node (node (lf 1204363) (lf 131403384971407) (lf 122610110882003) (lf 3457291)) (node (lf 95667176464522) (lf 4094074931) (lf 63229100089443) (lf 3342675)) (node (lf 3959644179) (lf 68723839311901) (lf 1071986469458690218) (lf 131951059927056)) (node (lf 1035923583082487942) (lf 13758980237) (lf 2007157) (lf 128658296356966))) (node (node (lf 11208417415) (lf 62126769446957) (lf 66526426767385) (lf 3162407)) (node (lf 12013707411) (lf 12282290327) (lf 128108608643239) (lf 3424615)) (node (lf 14832345243) (lf 6912811079) (lf 130307900154029) (lf 1277980)) (node (lf 32438747504683) (lf 5436416017) (lf 1135043461982863540) (lf 32438747504683))) (node (node (lf 10403029131) (lf 132503030833297) (lf 122610379350219) (lf 3391797)) (node (lf 3691175955) (lf 16711688361) (lf 13282160193960348811304) (lf 3375473)) (node (lf 12886179984) (lf 15638012103) (lf 62129722695729) (lf 105565599039546)) (node (lf 102816082649227) (lf 12470512451469814947858) (lf 14020102025498824900668) (lf 102816082649227))) (node (node (lf 112711552966797) (lf 11289668611578937106450) (lf 12839352759550854397980) (lf 3473729)) (node (lf 963853893275631750) (lf 12550815914) (lf 1925227) (lf 3219847)) (node (lf 56628540137479) (lf 129206375243915) (lf 64329148424243) (lf 138551351017536)) (node (lf 15906218155) (lf 6241853525) (lf 8658034753) (lf 15906218155)))) (node (node (node (lf 1543626759) (lf 1071953480082833550) (lf 122609976631447) (lf 3359007)) (node (lf 44533509398543) (lf 1482931) (lf 133606435250403) (lf 3539287)) (node (lf 6107389979) (lf 1441222253865304112) (lf 1941613) (lf 102264782405656)) (node (lf 3288670217) (lf 14832738445) (lf 68727597867061) (lf 131957099724906))) (node (node (lf 92919001325703) (lf 91882494649641645356941328) (lf 119311441666201) (lf 3244331)) (node (lf 14161207443) (lf 12282405017) (lf 127008828350631) (lf 3309929)) (node (lf 157231907782670) (lf 118210990497927) (lf 139104127393965) (lf 138548935098396)) (node (lf 58827831894059) (lf 131955422757064) (lf 2039929) (lf 58827831894059))) (node (node (lf 11476787339) (lf 132504104607889) (lf 122610245066955) (lf 3473719)) (node (lf 5838659591) (lf 1116992775226982552) (lf 132506789404841) (lf 3391859)) (node (lf 160532187676712) (lf 15638143177) (lf 13577380161132188794928) (lf 128655343566906)) (node (lf 837765199746654346) (lf 133605361361107) (lf 139104597410012) (lf 837765199746654346))) (node (node (lf 3154255887) (lf 133602945179827) (lf 121510733389981) (lf 3178821)) (node (lf 1261056275853262868) (lf 102816283967642) (lf 1630362445917470762) (lf 3359103)) (node (lf 100617059377319) (lf 128656552321162) (lf 1666395641519685682) (lf 1785946)) (node (lf 1062946280693907596) (lf 16443416787) (lf 3195139) (lf 1062946280693907596)))) (node (node (node (lf 4764917767) (lf 62125695688749) (lf 972895731106496662) (lf 3490079)) (node (lf 7674638247921714299016) (lf 30239992635415) (lf 1892455) (lf 3490139)) (node (lf 102814874558603) (lf 1581233) (lf 68727060930637) (lf 126454038577176)) (node (lf 15637749927) (lf 5033746447) (lf 139104933028083) (lf 133057014022256))) (node (node (lf 900812294652559497) (lf 106114751783081) (lf 977398781112287384) (lf 3440943)) (node (lf 46732801122323) (lf 16711688375) (lf 1044962122311188646) (lf 3441003)) (node (lf 19193315342) (lf 117661167575174) (lf 16175194347) (lf 117659958689846)) (node (lf 10994736874783114616842) (lf 1728595) (lf 1693423836756508760) (lf 10994736874783114616842))) (node (node (lf 13624500363) (lf 63225610018867) (lf 999920078253867162) (lf 3391803)) (node (lf 100615582834835) (lf 33539064487963) (lf 136905372803273) (lf 3539315)) (node (lf 12081004712) (lf 1663051) (lf 132507057856721) (lf 138550948364346)) (node (lf 1417261) (lf 133605361344659) (lf 139104597410012) (lf 1417261))) (node (node (lf 122891) (lf 133603213631667) (lf 1135028616763703500) (lf 3342661)) (node (lf 14563877013) (lf 68723839311931) (lf 131407546245323) (lf 3473791)) (node (lf 127005875314855) (lf 6241755211) (lf 134706483585203) (lf 133055537627226)) (node (lf 26941189316623) (lf 16443416725) (lf 3293443) (lf 26941189316623))))) (node (node (node (node (lf 141838208024582) (lf 97318524510351) (lf 1540279456911474710) (lf 3514795)) (node (lf 96216999387275) (lf 1089971177462849682) (lf 14967070935) (lf 3162451)) (node (lf 3959660571) (lf 68723570860061) (lf 131407411962059) (lf 119856431841296)) (node (lf 127005875298439) (lf 14027432139) (lf 1099011914909499570) (lf 1982578))) (node (node (lf 10134610055) (lf 62126769446959) (lf 66526426882121) (lf 3260709)) (node (lf 3422773267) (lf 1396146124410372118) (lf 1612345298024710182) (lf 3162467)) (node (lf 837755303000948874) (lf 1745101) (lf 132507057873069) (lf 105563585773596)) (node (lf 1908905) (lf 1712209) (lf 139104933028053) (lf 1908905))) (node (node (lf 2885902347) (lf 132503030849681) (lf 1558296054712582170) (lf 3162419)) (node (lf 3691192343) (lf 16711688373) (lf 62129454243881) (lf 3244397)) (node (lf 12953264273) (lf 7047159881) (lf 16040911023) (lf 131953610063926)) (node (lf 102815948431499) (lf 50033618214931) (lf 2072701) (lf 102815948431499))) (node (node (lf 95118293049483) (lf 63225878470707) (lf 68725718605909) (lf 3375425)) (node (lf 118209782145171) (lf 1414163272302936090) (lf 1080992019110232232) (lf 3449251)) (node (lf 30239724199943) (lf 7181262859) (lf 1085498367650955440) (lf 131954281152576)) (node (lf 7315267629) (lf 5973385299) (lf 8658067569) (lf 7315267629)))) (node (node (node (lf 9799024774) (lf 792729753094504590) (lf 122610110881991) (lf 3211543)) (node (lf 95667176464518) (lf 4094074901) (lf 194620672491619) (lf 3424599)) (node (lf 6107127827) (lf 68723570810909) (lf 1071986469458493610) (lf 136349106503696)) (node (lf 1035927981128999046) (lf 14832771277) (lf 68727597867123) (lf 131956831289446))) (node (node (lf 13355901063) (lf 35737416572945) (lf 136903762043093) (lf 3211559)) (node (lf 14161191059) (lf 100617327796375) (lf 128108608413863) (lf 3457383)) (node (lf 14832345229) (lf 6912925767) (lf 139104396091597) (lf 126454307012636)) (node (lf 58827026571307) (lf 7583965201) (lf 1117027414004367540) (lf 58827026571307))) (node (node (lf 11476770955) (lf 106114751733905) (lf 122610379350171) (lf 3359031)) (node (lf 5838659603) (lf 16711688345) (lf 13282196226605859799080) (lf 3457393)) (node (lf 12886147216) (lf 13490512009) (lf 70926084186161) (lf 119859250413626)) (node (lf 129205167055019) (lf 12470512453668838203410) (lf 14020102025498824769596) (lf 129205167055019))) (node (node (lf 918820095555379338) (lf 11289920813158069854226) (lf 139103053766869) (lf 3506497)) (node (lf 963870386017198226) (lf 12550815898) (lf 59930564976683) (lf 3375485)) (node (lf 10846928735012546469894) (lf 129207314768011) (lf 63228563054643) (lf 1753174)) (node (lf 11879686285) (lf 7852466261) (lf 8657969217) (lf 11879686285)))) (node (node (node (lf 2617368583) (lf 1071952929991475342) (lf 122609976533143) (lf 3408159)) (node (lf 9731956877) (lf 16443154611) (lf 15705358563) (lf 3359067)) (node (lf 85232590957988797898440714) (lf 175930450911292) (lf 68727060930667) (lf 117657945423896)) (node (lf 7046832169) (lf 15906480269) (lf 66528305913909) (lf 133056611369066))) (node (node (lf 110512261111943) (lf 106114751783085) (lf 136903762043033) (lf 3309867)) (node (lf 12013756563) (lf 16711606453) (lf 1071984270166999238) (lf 3342697)) (node (lf 157231907782670) (lf 127007083520135) (lf 1080994218401956012) (lf 1425454)) (node (lf 58827026554891) (lf 114912656949392) (lf 13872528070710125199448) (lf 58827026554891))) (node (node (lf 13624270987) (lf 7084346957107568115856) (lf 122610245066907) (lf 3506487)) (node (lf 5838921751) (lf 1116998272785121432) (lf 136904835915977) (lf 3424627)) (node (lf 1417385) (lf 14564270217) (lf 13577380161131920359472) (lf 131953878499386)) (node (lf 1053937981860438154) (lf 133605361377491) (lf 16980541676) (lf 1053937981860438154))) (node (node (lf 139279) (lf 102816485367955) (lf 139103053766813) (lf 3195205)) (node (lf 1261056275853262856) (lf 35738222026805) (lf 1630362445917274154) (lf 3383707)) (node (lf 96218610196615) (lf 128657491845258) (lf 1666395090623021106) (lf 126458467762266)) (node (lf 1433647) (lf 14832836821) (lf 3227907) (lf 1433647)))) (node (node (node (lf 4765048839) (lf 35737416622121) (lf 999917878962077846) (lf 3522847)) (node (lf 1812111379) (lf 1396146124410372118) (lf 57731273482279) (lf 3539291)) (node (lf 120407060603019) (lf 696397) (lf 13429734148749316948012) (lf 128653061865496)) (node (lf 1450153) (lf 183623811153990) (lf 136905641320661) (lf 136355548954736))) (node (node (lf 1138699) (lf 97318524493969) (lf 1117012018828214424) (lf 3457327)) (node (lf 954862087250813074) (lf 12282306713) (lf 1071984270166769830) (lf 3457387)) (node (lf 157231907782670) (lf 126457260597382) (lf 16175194343) (lf 119858981978166)) (node (lf 10994736881380184383498) (lf 50033618231379) (lf 136905641238745) (lf 10994736881380184383498))) (node (node (lf 7453250302387237781643) (lf 32439150206995) (lf 999920078253801626) (lf 3473723)) (node (lf 118207768879251) (lf 33539064422427) (lf 136905372803241) (lf 3342709)) (node (lf 1368103) (lf 6107537483) (lf 1085498367919587536) (lf 119859653066816)) (node (lf 3288703019) (lf 1089990970954121427) (lf 3129472) (lf 3288703019))) (node (node (lf 3154239499) (lf 133602945163411) (lf 995415378645057692) (lf 3440975)) (node (lf 1777817) (lf 33539064504349) (lf 131407546245291) (lf 3506559)) (node (lf 127004935774343) (lf 7315497035) (lf 133605898215603) (lf 138553095848026)) (node (lf 1360113478899417126) (lf 1761367) (lf 3326211) (lf 1360113478899417126))))) (node (node (node (node (lf 1138823) (lf 131403519221931) (lf 1540279456911376406) (lf 3547567)) (node (lf 96216999387271) (lf 1089973376486105234) (lf 14967062742) (lf 3277139)) (node (lf 6107144219) (lf 35738221977629) (lf 131407411962027) (lf 1179664)) (node (lf 819750800968704134) (lf 14832738507) (lf 1099011914909499570) (lf 2031736))) (node (node (lf 11208351879) (lf 62125695688721) (lf 66526426882073) (lf 3309861)) (node (lf 5570256915) (lf 12282388647) (lf 131407277777123) (lf 3309923)) (node (lf 981870491076804746) (lf 14228750536) (lf 139104127639757) (lf 117658213859356)) (node (lf 15637749897) (lf 7583965261) (lf 139104933028021) (lf 15637749897))) (node (node (lf 5033385995) (lf 106114751766673) (lf 1558295504352788506) (lf 3277107)) (node (lf 5838675991) (lf 16711590041) (lf 66527500755017) (lf 3342701)) (node (lf 10470228112) (lf 14027399367) (lf 1080995317913796782) (lf 136351656640566)) (node (lf 129205167038635) (lf 63228026183699) (lf 68727329366109) (lf 129205167038635))) (node (node (lf 95118293082253) (lf 63225610002451) (lf 68725718605853) (lf 3408193)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 1117020816129196200) (lf 3539321)) (node (lf 56628540203047) (lf 129207314784459) (lf 1085497268139327664) (lf 133053792796736)) (node (lf 11879686315) (lf 6241820755) (lf 8658067521) (lf 11879686315)))) (node (node (node (lf 1105927) (lf 1071953480082866342) (lf 122610110881943) (lf 3490073)) (node (lf 95667109314694) (lf 7852236853) (lf 194621209362531) (lf 3473751)) (node (lf 3959644171) (lf 68723570745373) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 1384489) (lf 15906513101) (lf 66528306159701) (lf 136354877866086))) (node (node (lf 13356032135) (lf 62126769446953) (lf 119311441764505) (lf 3309863)) (node (lf 10403111059) (lf 100617260679318) (lf 131407143526599) (lf 3539303)) (node (lf 990878240020267148) (lf 6912794631) (lf 139104396091565) (lf 128653330300956)) (node (lf 58827831877675) (lf 132505178579089) (lf 1135041812513849524) (lf 58827831877675))) (node (node (lf 13624254603) (lf 132504104607913) (lf 121510733439131) (lf 3408183)) (node (lf 47832446984211) (lf 16711491737) (lf 136905372803303) (lf 3482023)) (node (lf 105563586494608) (lf 14564335817) (lf 13577380161132188991568) (lf 1523770)) (node (lf 129204361715851) (lf 120410953392339) (lf 14020102025498287898684) (lf 129204361715851))) (node (node (lf 918828892453707914) (lf 11289920815357093109778) (lf 121510733455517) (lf 3522881)) (node (lf 963870386017198214) (lf 12550750362) (lf 58830516477995) (lf 3391869)) (node (lf 10847144907794660253702) (lf 128657491853515) (lf 1666395641519816786) (lf 126458199326806)) (node (lf 15906250925) (lf 14564368595) (lf 3162371) (lf 15906250925)))) (node (node (node (lf 4764852231) (lf 1450033) (lf 999917878962176198) (lf 3440927)) (node (lf 14026940559) (lf 2007221) (lf 16242229475) (lf 3391835)) (node (lf 102814874558611) (lf 1441222253865304112) (lf 62129722712141) (lf 119856968712216)) (node (lf 11879653543) (lf 8707854109071898132620) (lf 13724936101522781667380) (lf 136355146301546))) (node (node (lf 110512261177481) (lf 97318524526737) (lf 136903762026649) (lf 3359023)) (node (lf 14161240211) (lf 12953510057) (lf 1071984270166999206) (lf 3359083)) (node (lf 19193348118) (lf 127008023044231) (lf 1135037413930401964) (lf 102266795671606)) (node (lf 58827831861259) (lf 131955422757008) (lf 1693423836756607080) (lf 58827831861259))) (node (node (lf 11476885643) (lf 1466419) (lf 122610245001371) (lf 3522871)) (node (lf 47832446984199) (lf 1531963) (lf 136904835915945) (lf 3473779)) (node (lf 1482921) (lf 15638012041) (lf 111225898279994892218925104) (lf 133053390143546)) (node (lf 1053944578930204810) (lf 120410953375891) (lf 16980541660) (lf 1053944578930204810))) (node (node (lf 3154255887) (lf 133603213615283) (lf 139103053717661) (lf 3227973)) (node (lf 1253527) (lf 35738222026797) (lf 1630361895557480490) (lf 3408255)) (node (lf 127005338443943) (lf 1679437) (lf 134706483716307) (lf 128657491050586)) (node (lf 26941189349415) (lf 16443449557) (lf 3260675) (lf 26941189349415)))) (node (node (node (lf 9597689991) (lf 26941189333009) (lf 999917328870719638) (lf 3178789)) (node (lf 1812127763) (lf 170427993702438) (lf 1612345848116297798) (lf 3342685)) (node (lf 120409073885339) (lf 178126521466952) (lf 13429788193594314162220) (lf 131951596797976)) (node (lf 11879653513) (lf 183623811153934) (lf 136905641320629) (lf 138554572243056))) (node (node (lf 1812062219) (lf 132503030849705) (lf 1794139) (lf 3506479)) (node (lf 1237015) (lf 16711606441) (lf 1071983720075411622) (lf 3506539)) (node (lf 10537345169) (lf 5436416071) (lf 16175194287) (lf 1490998)) (node (lf 102816082665643) (lf 63228026200147) (lf 16712114409) (lf 102816082665643))) (node (node (lf 15944059559947) (lf 63225878454323) (lf 990912328639266970) (lf 3506491)) (node (lf 100615582834823) (lf 32439015923739) (lf 132506789159081) (lf 3252619)) (node (lf 30239724216359) (lf 7181279307) (lf 1085498367919587504) (lf 1572928)) (node (lf 4094009387) (lf 981902380739747986) (lf 1958111) (lf 4094009387))) (node (node (lf 3154239495) (lf 133603213598867) (lf 1135028616763703452) (lf 3457359)) (node (lf 1269787) (lf 68723570860085) (lf 130307900334283) (lf 3539327)) (node (lf 100617059360903) (lf 6241787981) (lf 134156727894226) (lf 1884262)) (node (lf 1360113478899417102) (lf 48934106587159) (lf 3350935) (lf 1360113478899417102))))) (node (node (node (node (lf 1204359) (lf 96218744414351) (lf 1540278906820018198) (lf 3383707)) (node (lf 79174434898054) (lf 1482805) (lf 1859683) (lf 3293523)) (node (lf 50031738724379) (lf 68723839311925) (lf 1071986469458690250) (lf 128652524994576)) (node (lf 1035927981531660455) (lf 15906480331) (lf 133605831098546) (lf 2064508))) (node (node (lf 13355835527) (lf 35737416605713) (lf 66526426865689) (lf 3326245)) (node (lf 5570453523) (lf 12282388631) (lf 128108608643271) (lf 3342691)) (node (lf 981886983751221386) (lf 1630279) (lf 139104127639725) (lf 119857237147676)) (node (lf 1400875) (lf 7583965257) (lf 139104664330421) (lf 1400875))) (node (node (lf 80396297311661228071944203) (lf 132504104607917) (lf 122610379350227) (lf 3309875)) (node (lf 47832447000599) (lf 12953395353) (lf 66528037642281) (lf 3285391)) (node (lf 12886179992) (lf 14564270279) (lf 1974385) (lf 138550679928886)) (node (lf 129204227498123) (lf 12470404365078758055954) (lf 14020102025498824900700) (lf 129204227498123))) (node (node (lf 112710479126669) (lf 63225878437907) (lf 68725718491165) (lf 3440961)) (node (lf 819738705199775878) (lf 102816351084699) (lf 1117024664621220008) (lf 3187075)) (node (lf 56628003266567) (lf 120410282221707) (lf 1990771) (lf 136352327729216)) (node (lf 11611234445) (lf 7852433491) (lf 8658034801) (lf 11611234445)))) (node (node (node (lf 1006706695) (lf 1071953480082866318) (lf 122609976631495) (lf 3244315)) (node (lf 1187857) (lf 11363716799950764785684) (lf 194621209395299) (lf 3490135)) (node (lf 6107127819) (lf 1581121) (lf 1071985919098699946) (lf 100065759117336)) (node (lf 3288670247) (lf 15906611405) (lf 66528306159669) (lf 138553901154406))) (node (node (lf 7305658333200028598407) (lf 62126769446929) (lf 136903762043081) (lf 3162411)) (node (lf 12013723795) (lf 12953510069) (lf 131407143526567) (lf 3178857)) (node (lf 1812127759) (lf 127008023060679) (lf 132507057627309) (lf 131951865233436)) (node (lf 32438747488267) (lf 132505178546321) (lf 1135043461982617780) (lf 32438747488267))) (node (node (lf 10403045515) (lf 132503030800529) (lf 121510733373595) (lf 3424567)) (node (lf 3691175943) (lf 864791196094234776) (lf 132506789404873) (lf 3539313)) (node (lf 434221) (lf 15638077641) (lf 13577380161132188991536) (lf 126456320278586)) (node (lf 129205167022219) (lf 133605092925651) (lf 139104664527069) (lf 129205167022219))) (node (node (lf 1171471) (lf 102816619602099) (lf 139103053766861) (lf 3547567)) (node (lf 1253401) (lf 102816283967642) (lf 1630362445917470794) (lf 3416479)) (node (lf 10847144912192706764806) (lf 119860459298954) (lf 1666395641519816754) (lf 131955757547606)) (node (lf 15906218125) (lf 14832804051) (lf 3187075) (lf 15906218125)))) (node (node (node (lf 2617434119) (lf 35737416622125) (lf 999917878962176150) (lf 3473695)) (node (lf 14026940553) (lf 1499191) (lf 16242262243) (lf 3473755)) (node (lf 120407060603027) (lf 175930450911280) (lf 62129722712109) (lf 1245208)) (node (lf 1384615) (lf 5436399631) (lf 13724936103172250435636) (lf 138554169589866))) (node (node (lf 900812294652502150) (lf 132503030849709) (lf 136903761928345) (lf 3408175)) (node (lf 14161436819) (lf 12953510041) (lf 8781695141208057757862) (lf 3391851)) (node (lf 19193348110) (lf 126458200129735) (lf 1135039063399170220) (lf 105565330604086)) (node (lf 10994520702001000833034) (lf 131955422724240) (lf 1693423836756607064) (lf 10994520702001000833034))) (node (node (lf 13624369291) (lf 32439284441139) (lf 999920078253867210) (lf 3359035)) (node (lf 84023517546404981246148614) (lf 33539064487979) (lf 128108608430249) (lf 3506547)) (node (lf 1482925) (lf 8560262142083443769480) (lf 132507191877809) (lf 136351925076026)) (node (lf 1053944579064422538) (lf 133605092909203) (lf 16980476124) (lf 1053944579064422538))) (node (node (lf 3154239499) (lf 102816619585683) (lf 139103053652125) (lf 3293509)) (node (lf 1253525) (lf 35738222026781) (lf 131407546245347) (lf 3441023)) (node (lf 100616656707719) (lf 5436448843) (lf 134706483716275) (lf 131956025983066)) (node (lf 26941189349391) (lf 16443482325) (lf 3285391) (lf 26941189349391)))) (node (node (node (lf 11208302727) (lf 62125695688745) (lf 1777753) (lf 3195173)) (node (lf 3422740499) (lf 170427993702422) (lf 1612345848116297766) (lf 3318163)) (node (lf 120409073868947) (lf 1679561) (lf 139104396091627) (lf 138548666662936)) (node (lf 15637815465) (lf 183623811121166) (lf 139104664576213) (lf 138555109113976))) (node (node (lf 2885804043) (lf 106114751783057) (lf 1558296054712647754) (lf 3522863)) (node (lf 1677910035) (lf 16711606425) (lf 1908841) (lf 3539307)) (node (lf 12953297049) (lf 5973286983) (lf 16040943847) (lf 126456051843126)) (node (lf 96218878664843) (lf 63227623530515) (lf 16712114393) (lf 96218878664843))) (node (node (lf 24740957921293) (lf 63225475784723) (lf 999919527894007962) (lf 3522875)) (node (lf 118207768879239) (lf 1414163272303001642) (lf 136904835670185) (lf 3375481)) (node (lf 56628003282983) (lf 7181393995) (lf 8892402629997261095088) (lf 126456722931776)) (node (lf 7315234859) (lf 1089988771796639890) (lf 1949918) (lf 7315234859))) (node (node (lf 122887) (lf 837769598330101906) (lf 1135028616763637916) (lf 3490127)) (node (lf 1946378259) (lf 33539064438813) (lf 130307900334251) (lf 100065222246416)) (node (lf 127005875364007) (lf 7315529805) (lf 134156727894194) (lf 1917034)) (node (lf 1360113478899384334) (lf 47834326425623) (lf 3449251) (lf 1360113478899384334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cca3d0c3d30829 0xc923d1c705044a 0x1bcc30847a5869a 0x18e23d4c6630f4f) (w 0x13043c247ab8dc6 0x1bcc33147ad8efa 0x1ec608881348f5f 0x19b23d9c0ad05d5)) (q (w 0x180c335466d8c0a 0xbaa3dac619062e 0x1b8c37047b781fa 0x1ee6088874c8dc3) (w 0xc923ddc4910965 0x1bcc31a47bd8862 0x1f0626085b28f7f 0x180c3e1c6fb0bb5))) (q (q (w 0x4e43e3c6190f8b 0x181c37885da8f93 0x1b7a3e6c6df0f97 0x1bcc32b47cf8de6) (w 0x16de3e685b68fa3 0x128c3e9c6010d55 0x1f5e0cb82ac8fab 0x18d23ecc6df0b69)) (q (w 0x1f3c32547db8f5e 0x1f760e582e88f9f 0x139a3efc7cd0b69 0xf4c22b47e18332) (w 0x1bc437986c88fc7 0xc92378c5db0aa6 0x181430d47e5872a 0x4443f3c1370c37)))) (q (q (q (w 0x84a3f4c5db0dfa 0x5940fd47eb8396 0x3f40d382ec8fdb 0x18d409b87ef83fa) (w 0xbb2308c6070c22 0x9e4174463581fa 0x1fce11183168fe3 0x1fd631d86cd0c2d)) (q (w 0x4da3fbc0df0835 0x6c40fe47f98222 0x1ff613e800a8ff7 0x1874321c6e70c85) (w 0xc423ffc15104d6 0xa542d7431185f2 0x87c263854e9003 0xd141a6841a9007))) (q (q (w 0x201e1a2833a900b 0x142a404c2370ab9 0x148c405c20f00a6 0x4da406c1c1046e) (w 0x1edc09b480f8fea 0x204631d86010c2e 0x9fa409c0c30271 0x7a42e948158522)) (q (w 0x1f463e88662902f 0x156a40cc13f0eb9 0x18ec0ff481b8a3e 0x207609c86170c02) (w 0x177a40fc5990b01 0x147c28348218a72 0xc543d481389047 0x209e1608158904b))))) (q (q (q (q (w 0x19f2414c4d90b81 0x1a8433f482b8d9a 0x193a416c63d0cff 0x1bbc33245ff8bfe) (w 0x46c005482f8dda 0x1bcc3494117822e 0x1976301865c8d27 0x184c418c6ef0cb1)) (q (w 0x197632e86989067 0x1d2a41ac5e50f0d 0x4640054117822e 0x45e08b8837822a) (w 0x176a349c6930dd5 0xb1c41346f78dee 0x10b621687bc9073 0x18ea3dec17f0419))) (q (q (w 0x1bcc325483b8c02 0x1bce3e782a08c97 0x194a41ec64b0cc5 0x1864150883f8c06) (w 0x1a2e371868a9083 0x211620288438c2a 0x1a42423c5ff0c29 0x1f1c09848498c0a)) (q (w 0x21363e586629097 0x1b3437c484f862a 0x7fc428c5db0c76 0x18fe302863e90a7) (w 0xab242ac68b0cf5 0x11bc192485782fe 0x216e37786ec90b3 0xb82301c6030c31)))) (q (q (q (w 0x181e33186070cae 0x56232bc23902b1 0x2114099485d8466 0x9b42fb864490bf) (w 0x19c418e45f78c46 0x5442fe86268c47 0x189e02782128bfb 0xba2430c25505d5)) (q (w 0x2196175886380aa 0x1ccc433c1c90015 0x21ae0e5820c90d3 0x15fa436c1cb0a15) (w 0x1244284486f8b32 0x21ce377869490e3 0x21d62f285e10ecd 0x170243bc5430bbd))) (q (q (w 0x20ac30b48798b32 0x1e1243ec39f10f7 0x179c3c2487f8bc2 0x220e29585609103) (w 0x22163ae85e90f09 0x221e0ba84d10975 0x212632a88490809 0x4e2327c7ab0c9d)) (q (w 0x185c09c47ab90fa 0x4e231dc63b0c02 0x1b8c33d4845908a 0xbe417b87308cf7) (w 0x222e26084a09113 0xbb23dac7b50271 0x189e2ee81c90c4e 0x1dc2446c4890efd)))))) (q (q (q (q (q (w 0x158a447c729020a 0xd3c2724807900e 0x1bea448c5610aba 0x186630c88938d42) (w 0xba2440c8810f01 0xd442b1489584de 0x18043654897869a 0x1e1c23287709133)) (q (w 0x6c4171489b8e52 0x55c168489d8606 0x88418b489f82a6 0x228e37186d29143) (w 0x158c2ae838d0a69 0x1ad2453c1a3114b 0x66c12946b58f5e 0x22a60cb81868f5f))) (q (q (w 0x20be2e5882f0625 0xbaa455c25505d1 0x181c18948ad8522 0x193e32782008c0f) (w 0x1874457c6e70bd9 0x6cc458c1510006 0x1bbc36848b38356 0x22d60d882008da3)) (q (w 0x80431e86030261 0x7f43ed83148263 0x17bc2f680028fb7 0x17be2c585708bdb) (w 0x1f3e15087cf0b71 0x18da45bc1e503a9 0x1f4417148b98dde 0x1816302865e8fa3)))) (q (q (q (w 0x128a32fc58b0b95 0x180432848bb82ca 0x15402b850e917b 0x144029850e917f) (w 0x230e28f85089183 0x1742300c6010cd1 0x180436546698b12 0x16242ea4601862e)) (q (w 0x21662358858918b 0xf5422f48c788ae 0xfd42d548c9823e 0x20f641e829e9197) (w 0x19a2466c2930ba9 0xbb2334c56d0a22 0x1c438248cf889a 0x234e36686ba91a3))) (q (q (w 0x1aaa32dc4f50cb6 0x98c17046ab917a 0x23560d884f2917b 0x193446bc6ef0d6d) (w 0x236e1f883de91b3 0x13bc36986e30d71 0x181416f46d38ada 0x237e267855a91bb)) (q (w 0xa7235bc8b90d6d 0xfdc2eb48b982ca 0x1a0e373868291c3 0x117a471c5130b99) (w 0x144c2a848e587a6 0x1b8e37186a891cf 0x16d2474c1970311 0xb420e46f38de6))))) (q (q (q (q (w 0xfcc19248eb8052 0x23be016841a91db 0x1162478c347082d 0x67c27248f3870a) (w 0x116247ac55b0ac2 0xab247bc32507e6 0x54c16948f984aa 0x170414a85ac91f7)) (q (w 0x1d7c24487608b5b 0x19a633484ee91fb 0x138a47fc291059d 0x13ca271c5c10346) (w 0x22bc338490191a6 0x124a338c31d0006 0x22c2457c5430a82 0x15fa481c25704c2))) (q (q (w 0x9e41564905890e 0x242613c82f0920f 0xc92485c3f50ba1 0xd1c19c4035806a) (w 0x11f4191847e921b 0x11fe1e9841688fb 0x15f2487c42d0fed 0x10bc2e0491187ee)) (q (w 0x68c2e044df89be 0x23c6478841c9227 0x2622fbc5f702a1 0x21c248ac38b0722) (w 0x39400548718a7e 0x23cc22f491781c6 0x2466062813491e7 0x184a48dc2790b0d)))) (q (q (q (w 0x162c2db491d8dde 0x248643986f4923f 0x19c2491c5db087e 0x12ea1adc35b06c2) (w 0x15f2492c34f068a 0x20cc17149278922 0x115c02b83709253 0x211c09c492b88b2)) (q (w 0xc24189492d853e 0x15e42d5492f8bca 0xe3c29a49318526 0x13d416e85729267) (w 0x24d6126855c85bb 0xda49bc51309dd 0x684010c0210696 0x24ee26685629273))) (q (q (w 0x1ec434ac91d0d29 0x19c248ec1110886 0x176a1ddc3c30776 0x1be636683c38df2) (w 0x110a49ec4bf0ac5 0x24ca49fc35f020a 0x24ce2b1855b03da 0x1aee35d86cd0d2d)) (q (w 0x25061af84f5087e 0x225c2ae852f0649 0x251614982e89287 0x4da4a3c1030269) (w 0x20430cc5db0c32 0x15b435086d69293 0x9e42bf494b8d32 0xa7c41f868e929b))))))) (q (q (q (q (q (q (w 0x253e3e38134907f 0xa7a4a8c0730f91 0x210c09c4953908e 0x73c48449558806) (w 0x5e426884b49213 0x256637a85da92af 0x2576376895b8dde 0x4444a7495f8b92)) (q (w 0x176c449868e92c3 0x258e1958893880a 0x1bd24b2c33b0831 0x171a376c6ed0dde) (w 0x19e418e46f592ba 0x1f163e286988cf3 0x1a3a4b3c5590b81 0x34c449468f8d42))) (q (q (w 0x176c37685cc9127 0x25a60e787fc8ddb 0x176c17286050df9 0x1956337865492d7) (w 0x19be2ed829f0dfa 0x25b620a802b082d 0x25be4b6833b0829 0x1534365c6f90d95)) (q (w 0x25ce069813492e3 0x1bee37d85e30bb5 0x12723e6c7cd0b71 0xac15649758982) (w 0x65c25a402b897a 0x15fa4bcc4d512ef 0x177a4bdc59d04e2 0x19d418e497d8a7e)))) (q (q (q (w 0x25fe069829e8ceb 0x12cc25a802d0671 0x12cc3f084bc9303 0x19664ad86588fc3) (w 0x13342e0495b85c6 0x26162cc85d09307 0x10624c3c11105c9 0x4442214989864e)) (q (w 0x19de33b831c9317 0x15f24c6c36508ad 0xa4c2d7498f890e 0x4da4c8c57d0b0e) (w 0x264e33e86cd0c2e 0x115a34cc6a10d31 0x48422f499587e6 0x19f637c867c932f))) (q (q (w 0xb8237cc53911e9 0x1641b746598cb2 0x1aa24ccc5090a0e 0x2f420c467b8cf6) (w 0x248422046a9864e 0x266e08389218bb6 0x156a4cec32b0735 0x1cc09b499f899a)) (q (w 0x239624188e49343 0x20323e0c5e70f81 0x179c401480d8a7a 0x17e62fc80029007) (w 0xa2fdc5fb0005 0x17cc00145f18be2 0xe2fa80028be7 0x542023c609008d))))) (q (q (q (q (w 0x187c0a845f58c3a 0x187631081508c13 0xa3a0a8c62502a1 0x19cc18e428f8c92) (w 0x176e37e85da863b 0x11a147c6ef051d 0x1a8430640478d9a 0x187e37386a28c1b)) (q (w 0x18ba310c6e70c51 0x1ba42f846258dce 0x182637486088be3 0x17ca18ec6e90639) (w 0x1b7430e45f38dba 0x18a636e86748c3b 0x1a1a001c6c70005 0x1a7c2fc462f8d3e))) (q (q (w 0x192634f86768bf3 0x24c22fdc6610bf5 0x1794188466187e2 0x101c09783a08ce7) (w 0x21cc345882b088a 0x19d64ac86f70786 0xf0c415835f1339 0x1a1e15388148cef)) (q (w 0x19ba34fc0270675 0xd7c22246a18186 0xbdc18946a38222 0x1b361af89228d8f) (w 0x1b761ee80b70afd 0x24b2373c38f0ac1 0x1540e946e980e6 0x1bf602a81248ddf)))) (q (q (q (w 0x1102491c0b505d5 0x256443989318f6e 0x1b2e3658550933b 0x191a4d1c695026d) (w 0x20fc20149a58bf2 0x269e1958400907f 0xe824d4c0730271 0x4144b9485590aa)) (q (w 0x26b629588f49357 0x161a488c3ef1221 0x1ba24d7c57f07e2 0x264c1d046e981a6) (w 0x26ce29d85de9363 0x156c2b181ed0a69 0x17343498442936b 0x26de1818465020e))) (q (q (w 0x24fa4dcc59b1305 0xee44c749bb88ca 0x26f64268316931f 0x25824dfc7c5127d) (w 0x17ec34449c18186 0x270e1dc85808d13 0x2716483817905a5 0x1cc4c9c9930739)) (q (w 0x1cc1d58992938f 0x241612a89049393 0x1b2a4e5c4cd1265 0xe1c2eb46cb8a26) (w 0x3f41dc8458939b 0x274613c82ea939f 0xd6a4e9c3d70839 0x30c4a749d5878a)))))) (q (q (q (q (q (w 0x2766426892e93af 0xb0c4edc2c902b1 0x277e426831293bb 0x14da4f0c0bd129d) (w 0x279628789e383d2 0x2a4f3c0bd0835 0x16242b649e9804a 0x27b632486b093d7)) (q (w 0x18624f7c6d10ad9 0x234c34649f180e6 0xcac244840109de 0x217a4f9c3c106be) (w 0x268242fc32b00e6 0x3143e449f58206 0x27e62d185d093ef 0x27ee1dc835908ad))) (q (q (w 0x213a4fec5230ab9 0x119422049ff85f2 0x3f44304a01820a 0x252e4a5843e9407) (w 0x141a502c0270839 0x11dc1924a07870a 0x17f43624a0988ea 0x242e1f9890a8d8b)) (q (w 0xf82505c5130b8d 0x283620d84150162 0x12ca28dc6c30a35 0x283e197853b099e) (w 0x156a508c32f0965 0x1572509c349068a 0x1fda50ac561069e 0x14fc3dd47f7866a)))) (q (q (q (w 0x285e12885628f77 0x14fc50cc4910a0d 0x167c1e7857c9437 0x287e2d0857e943b) (w 0xdf61be83790735 0x141a510c38706e1 0x206a511c52106ca 0xc9c20d481b8a72)) (q (w 0xe041bc84ee944b 0x28a61978414944f 0x282a515c4830bbd 0x46c4724a0b8b16) (w 0x28be2c4857e945b 0x28c625e83490969 0x28ce2ea857905d5 0x266251ac11d05d5))) (q (q (w 0x28de2488a19070a 0x106a51cc5770ba5 0x284c20a4a3b866a 0xd341a8881a947b) (w 0x290612a829e947f 0x14e428f8a3f1479 0x168413a857e947b 0x29162ba85d29487)) (q (w 0x73c523c11905d9 0x291652289989493 0x14da491c0b71245 0x292e2878507038a) (w 0x1532526c1c505d9 0x283228cc3a50a32 0x2802527c321068a 0x1f22500c61310e6))))) (q (q (q (q (w 0x14ac2eb4a51817a 0x2d41b8845a94a7 0x295649583df0012 0xc92517c487145d) (w 0x278a236c47108da 0x11c6283850f071e 0x18c630e86310371 0x19a24f1c02d0309)) (q (w 0x116422d83b906b2 0x12d44f184b28cd3 0xab4148828493c7 0x272e29d89ca94af) (w 0xc9252cc4d90649 0x284252dc42f0856 0xd1c4c04a1189a6 0x10d419249818966))) (q (q (w 0xfdc2d64435886e 0x1e922d6c4cd1306 0x175a3d2c3f30716 0x14941924a5d8a4e) (w 0x298617c831294bf 0xa0a531c5a50ba9 0xba4532c2ed0166 0x29a629f849494cf)) (q (w 0x29ae2fa8625036d 0x29b637b88a30ad9 0x1062537c2770559 0x9bc1754a718772) (w 0x29d607e894e94e7 0x29de26d819b0ab9 0x94a53cc51f0a72 0xef44ea4a7b83ca)))) (q (q (q (w 0x29f61e089a693ab 0xba253fc5bf0afd 0x2a0e13c8a81838a 0x161a542c97913c5) (w 0x9242b243d987b2 0x2a260618134950f 0x2a2e1c7838708ad 0x296a546c46f1309)) (q (w 0x2a3e1e984831516 0x1602548c38b0649 0x177a549c59d04ea 0x2a3c5464a958a8a) (w 0xc1c1894a8d94b6 0x2a5e2cc85d2951f 0x261254cc52d0ba5 0x216454dc3250a56))) (q (q (w 0x1b742be4a9d87a2 0x2a7e243850c8dbb 0x2a86248853f1421 0x4da551c00501cd) (w 0x149c2e94aa581fa 0x2aa61248560954f 0xc92542c2bf1509 0x17624fcc85913f2)) (q (w 0xc8423d4aab8cc2 0x8a411685fc955b 0x2ac60698138955f 0x1752559c38511d9) (w 0x38c20b4ab588e6 0x166c2be4ab787ae 0xc9255dc3cf1573 0x242e28f8a3f1216)))))))) (q (q (q (q (q (q (q (w 0xbc255ec4d11269 0x1a5409d4abf84fa 0x2b0e32282689583 0x2a162ee84cd1509) (w 0x1f82562c1b509e9 0x14ca563c4b306a2 0x1ff41754ac98646 0x3141e089549597)) (q (w 0x197632e82e292ab 0x1702566c0c70541 0x30c48e4acf8b9e 0x272608289c895a3) (w 0x174a569c0c31259 0x19fc35e4ad58b42 0x4144d189ba95af 0x4144d1893e95b3))) (q (q (w 0x2b6e0f685d29347 0x110256ec1a709e1 0x12443f04adf820e 0xa4058800a8fc3) (w 0x2b860e482ec8163 0x143a571c1a703f9 0x8fc1084ae58922 0x2ba618185cc95cf)) (q (w 0x2bae084810d0bf5 0x2bb610b821b0be9 0x2bbe085810f0bf1 0x220a578c2f30625) (w 0x86c0a84883875a 0x4741764af3842e 0xfd41f6857c95eb 0x2be6042821095ef)))) (q (q (q (w 0x83a57dc1cb05d9 0xfb41ee4afd846e 0x84445b821295ff 0x116c05a8456916f) (w 0x211606288449603 0x29f2581c1750969 0xba242ac32b10aa 0xe1c1b74a7d84ea)) (q (w 0xbaa582c50f0a12 0x7b42eb4b0784fa 0x2c2e0cc818a9613 0x279650c849113c9) (w 0x286613a859d0afd 0x8324c7c98f126d 0x2cc1744b0d82ea 0x41409b4b0f85da))) (q (q (w 0x2c4e21987169623 0x127a58ac85908b1 0x2c420d4b178dc6 0x1aac25140b1882a) (w 0x54c11b88908d57 0x2c6e49b87869633 0xeca58ec1e90a69 0x23cc47b4b1f8706)) (q (w 0x116c1f78a9091ef 0xa4c13f4a9188be 0xcea590c5870afa 0x107420b8b23868e) (w 0x161a593c3d5164b 0xa4c2c34b2987a6 0x161a595c3d30afa 0x2cb61e98b2b04fe))))) (q (q (q (q (w 0x1572597c53d0bbd 0x9040a64b3183d2 0x12f40cc8184829b 0x6c43bf4b338966) (w 0x2cde3d68780966b 0x14da59ccb350e99 0xcbc1924b3b871e 0x2cfe3e08784967b)) (q (w 0x2d060b3815f1161 0x174c5a1c38f08f5 0x8943804b458baa 0x2d261318570968f) (w 0xa725a5c63f03f5 0xd2420d4b4d84c6 0x140c4ca4b4f86a2 0x105c0138b228a07))) (q (q (w 0x107c5124995883a 0x13ec33085d2944b 0x12f2591c2ed05d6 0x16d25a8c025004e) (w 0x23da5a9c6e10b16 0x23de20e8417065e 0x15f2188c2210621 0xfbc22d4b558b32)) (q (w 0x1df25abc99707be 0x16043c14b5982ca 0x24f61d1893c96b7 0xbf612b82fd05bd) (w 0x23e25aec5310bad 0x144c2e448f982b6 0x17402f88b096bf 0x17e244856e80bb)))) (q (q (q (w 0x156a5b0c5991299 0x14942e94b6389b2 0x13e422885de96cb 0x233e46785d489f3) (w 0x13ec2ef84470ba9 0x1b7440a85d3119e 0x15f405b8b6514b6 0x13ee57b85990afe)) (q (w 0xa44467caa702b1 0x16642bf84fb1226 0x14241c3850e89f7 0x18ee31d8200870f) (w 0x154a5b2c32b073d 0x21441004b678756 0x2dae04087c896d3 0x5944294b6d8186))) (q (q (w 0x2d665ac873c90a7 0x1fca5b7c32b1089 0x7142864b718bd6 0x10e416681590a52) (w 0x2dce148831f06ca 0xba21cc0fb0871 0x20ac1d0806f01d6 0x107c19584010d1a)) (q (w 0x1504454877d0ed6 0x11441b585df0016 0x1a3605b83b906b2 0x1cf4454c8b90e65) (w 0x2dd620086910caa 0x1df43b5841f0656 0xd4c3468a4b0a82 0x2dcc21c8347086e)))))) (q (q (q (q (q (w 0xee412a84fb07a6 0x15f405b881515ee 0x178c37b43538afe 0x22a42ff87810f0e) (w 0x177c2a0873d0efa 0x13ec1a986dd0812 0x2bdc2bf857d04aa 0x144868b3286a7)) (q (w 0x40c394443983a2 0x1dac2f188928d1b 0xc9c39e87810f0e 0x7340058181097a) (w 0x13540ac82750872 0x279428789810a52 0x102436e84511436 0x2dc27d897d0a7e))) (q (q (w 0x2bdc20f857f0afa 0x30c3da435386a6 0xc940cd88968873 0x143c50c81c502b2) (w 0x1b745118451102a 0xd4c41085390812 0x15fc2be80b715ee 0x14e4291850886a7)) (q (w 0xbb402b836e88a3 0xc941e8850f121b 0xa440ac81c5070e 0x15fc05b88151226) (w 0x24b24c0c57d06a6 0x13e436e4a4b81a6 0x17ac3ce44f98afa 0x13e41e9890c96e7)))) (q (q (q (w 0x143c28489810642 0x56440a81c5070e 0x2dc1a989130522 0x1cf227cc57f0afa) (w 0x2f43998081125a 0x138c5a7854104aa 0x20540e284510a7e 0x2dc489829102b2)) (q (w 0xd4c2e0857f0afa 0x1daa1a9c4f90bba 0x1ccc040873d1496 0x95427c854106a6) (w 0x23742ed43538afe 0x6dc2fc863289f3 0x217611c885c836f 0x27a246ec5dd1255))) (q (q (w 0x2436107820d009e 0x6f44c0c2ed161e 0x11341f783e093d3 0x174c1fb85aa96ef) (w 0x5625bdc5d716f3 0x3741564b7d837a 0x14f458c40dd82fa 0x15fc4d788009633)) (q (w 0x2e0629e820c96ff 0x12f25c1ca310671 0x124425a4b858922 0x2e2605a8580970f) (w 0x2e2e0cd81970419 0x2de62938b7914b9 0x16aa5c6c3270979 0x205c0f488e191c2))))) (q (q (q (q (w 0xe3c29e8532971f 0x205c2ea85d303a6 0x84c0e088b69723 0x2e562968b189727) (w 0x15040e085270a11 0x2e660de82ec972f 0xba25cdc5410bbd 0x23842d44b9d8522)) (q (w 0x2386457857e8b53 0x225a5cfcb4f09c9 0xa441564ba18a76 0x2e9628f855c9747) (w 0x2c925d3c35f0739 0xc9c1d04ba987ae 0x117c47983709757 0x2ebe0be82ac975b))) (q (q (w 0x12ea5d8c5411609 0xa0c1754bb38a7e 0x2ede0e182ec976b 0x124a5dac8ad1769) (w 0xbb25dcc5390a76 0x14c4724bbb83ca 0x1f7613a87dc80a7 0x72c5dec38f0a65)) (q (w 0x2ec25dfc5d50ba6 0x15043f54bb18396 0x2f060e5850e8fd7 0x2e2a4e1c5891385) (w 0x2e245834bc38396 0x174c5de85d49713 0x105c4b680e6977b 0x2f1e0b98af8978b)))) (q (q (q (w 0xec25e4c0850415 0x2f2e1c6834f0ab2 0x2f3601180290421 0x216423d4bcf8bba) (w 0xfdc504838b17a3 0x7a42eb881717a7 0x2f5e0e0845097ab 0xed61da831f076d)) (q (w 0xbaa1dbc3230765 0x2f66149894500aa 0x17740f481ed0419 0x84402881d497b7) (w 0x65c0a98b8b17bb 0x13042a74bdf8336 0x147c2eb4be18446 0x237e29d88de97c7))) (q (q (w 0x175a5f2c38b08f5 0x15725e9c5d317a6 0x48a5f3c4cd0a76 0x14ec272412380ae) (w 0x174a5f4c5610aca 0x147c2e94beb8b4a 0x256446b84f097db 0x110a5f8c1b117df)) (q (w 0xebc1924bf386be 0x19ee33d849c97eb 0xf8450680070675 0x178c289897097ef) (w 0x2fe60d884f092e3 0x2fee1a883470f75 0x7fa47bc48311ed 0x18fc34d4bfd905a))))))) (q (q (q (q (q (q (w 0x504025806c97ff 0xd2e18f834b0132 0x1d72600c87f0f0d 0x1f541e14835906a) (w 0x109438747d58912 0x109438b4c038e8a 0xa12603c785180b 0xa161498579016e)) (q (w 0x1daa604c3b90b0d 0xd244b74c0b980e 0x1441064c0d882a 0x202e0e6880a80a3) (w 0x842028c0510421 0x2292607c19f0332 0x9cc1754c1189b6 0x304e0ba815884e7))) (q (q (w 0x72c4a24c158926 0x305e1238158928b 0x2d45bb4c19849a 0x1e8624187a096ef) (w 0x21b2511c5391445 0x14ec4cf486d8a82 0x3016602876a933f 0x221a55ec53b1579)) (q (w 0x178c47348878a76 0x197e2f0865e91cf 0x2c32471c5e311c5 0x14e45d24b0d8a86) (w 0x2ebe0728bae974b 0x2a3a527c34d149d 0x55c5bc4a8f8bc2 0x2f862f38be096f3)))) (q (q (q (w 0x2372405c5411015 0x54c60848dd8a82 0x247e2f0891e9823 0x22a417c5e5105d) (w 0x3b2044c089000a 0x1462045c0eb000e 0x9f45c440eb8bc6 0x14662f38a0a81db)) (q (w 0x2792188c5e50621 0x14fc51b49e58a7e 0x1f8629f87e09417 0x14ca4ffc5e513fd) (w 0x16bc2bf4a3783d2 0x8c5024b89935e 0x306e0be8a56940b 0x127a417c309105d))) (q (q (w 0x7a40ea4c1d8912 0x56260fc20d00a2 0xc7c29a4c21855e 0x26de1af89b68a6b) (w 0x842611c32b0941 0xe0c1b74c2582b6 0x30a61dc8b24984f 0x2242615c33b0835)) (q (w 0x30b629e817f02e2 0x139a272c53509c9 0x74229ac4b51462 0x30be284850700b2) (w 0x14da618c3ab0e09 0x1e52619c509070e 0x12f261ac7890982 0xd7c27a4b839706))))) (q (q (q (q (w 0x30e61f88416986f 0xda61dc0ad0249 0x4a40a2435586aa 0x30fe08a82ea987b) (w 0xba2620c04f05d9 0x1bbc1754c43854a 0x311e0ab8895188b 0x2f962b0859f17c9)) (q (w 0x13d25bfc27916fd 0x14b42eb46bb8d76 0x14b42d48a989893 0x31360f482e89897) (w 0x13c627cc430415 0x314e137815898a3 0x31563ce858b0f31 0x4920eec1dd14d5))) (q (q (w 0x29ae58782ed00ae 0x260262bc4c10b69 0x161a62cc1cb0a82 0xf4c2be4c5b816a) (w 0x317e1e9896c98bb 0x3fe08080ff0bf5 0x265a080c11d08b5 0x29a42864c6186d6)) (q (w 0x2ddc2ea4a698a16 0xd1c4764c638cc2 0x2de2476c417083a 0xf72632c1c50fe2) (w 0x2b242d54c67889a 0x12ea564cbbd16f6 0x31a624988af066a 0x29aa635c2951591)))) (q (q (q (w 0x7b45bd4c6d889e 0x7b42844c6f9592 0x13944524c339866 0x17844ae865e89cb) (w 0x11044e185ca8cbf 0x1f0c3e586990dd6 0x270e1d1839e92bb 0x1f3e21280c70f9d)) (q (w 0x562638c263053d 0x31d61598c73857a 0x31de3e1867f0741 0x239602a805911c9) (w 0x15c463cc6d112b1 0x31f603987e898f7 0x56263fc1bd161d 0x2f4c2b04c81856a))) (q (q (w 0x321608187269907 0x1852643c1370ff2 0x1dc2644c56f1146 0x4446424c8b86be) (w 0x32362968158990b 0xa72647c2c90586 0x23660b28bf911b2 0x2362648c35f1239)) (q (w 0x278a46cc2630912 0xf9c4f64c938a76 0xd040c984cb06f6 0x128c27a85730ade) (w 0x6c446c81fb093e 0x234c3e9883b0912 0xa7432686d10ca2 0x230a0fdc16504c6)))))) (q (q (q (q (q (w 0x133464948c38a72 0x15742de8a9891b3 0x27b664789dd048e 0x27b64f6853d0e65) (w 0x32563898ad30e71 0x95464a8a4b0e79 0xecc1758081149e 0xae423d81410252)) (q (w 0x168c4f68a970596 0x15941c5855d0bba 0x277412385d30b7a 0xebc42c4c95991e) (w 0x16f42b282cb028a 0x27741238c8f0ba6 0xa8264acc9508e6 0x9642ff874f1682))) (q (q (w 0x24b430a826304ca 0x30c38942658272 0x32443bc471381a6 0x1c4c13287930eaa) (w 0x7c40eb803b0e7a 0xd14239812b141a 0x7641d981450102 0xe2c23081f3152e)) (q (w 0x5041d78bd083af 0x177429d838b03ae 0x168c2ae8ba50aca 0xae42e985bd0b7e) (w 0x323c4ee82470596 0x323c2eb8c9513da 0x940ea820e83af 0x1ce2132c18b000a)))) (q (q (q (w 0x1c4e389870f018a 0x1ce60b280c30e31 0x1d560fe87f50ff1 0x20723bcc1651699) (w 0x20b41ce479382ca 0x1c43aa49ed83fa 0x2d2e5a585da97a3 0x1d163a281650f19)) (q (w 0x2f42647c0710ff1 0x14ec25a4c918362 0x23cc4768458992b 0x1e8264bc48307a6) (w 0x1e8264cc34906a2 0xf0a1a6c345069a 0x2041d04c9b8bc6 0x327e06982a0993b))) (q (q (w 0x2f82650c1031511 0x84a5f0c2230c02 0x16244824ca3832a 0x1b8c2da829d093e) (w 0x2d9a482c6e10bfe 0xc52300c7050c02 0x9841514ca58446 0xb8402181b8994f)) (q (w 0xe4c29b41b985be 0x36c06f800a9953 0x20d42d288849957 0x32be0408138995b) (w 0x17e2658c0c30e2d 0x34c3b54cb380ee 0x24bc3944cb58906 0x2d261e08b48996f))))) (q (q (q (q (w 0x9fa65cc51317f1 0xa941064cbb8012 0x70c3f84cbd85d2 0x330613c8580997f) (w 0x23ea661c0af082d 0xeac36548fb82ae 0x19742214cc58bc6 0x331e0bf8bda8cbb)) (q (w 0x13ca664c1730421 0x2abc36d4ccb834e 0x8d411d8158999b 0x33461b5850e999f) (w 0xba20b6c01702d9 0x4540054cd38392 0x33560e6820e822b 0x2e0a66bc8d309e1))) (q (q (w 0x4342f64cd996a2 0x146e30e851a99b7 0x33765f381e91149 0x337e11e823702b1) (w 0x1962670c41f1371 0x8bc5b34ce38222 0x161c4d783dc96cf 0x339e0ca818a99cb)) (q (w 0x13ae2e684eb0885 0x2c32674c06f0421 0x20cc09d4ceb97ba 0x33c2f6483385c6) (w 0x33be2688ba499db 0x14b42eb8a151411 0x33ce2f489bc99e3 0xc5433187a71341)))) (q (q (q (w 0x285442c422f845e 0x33de0128b0a99eb 0x4da67cc4470b01 0xb643374cfb8f4e) (w 0xf9c2cb4cfd929e 0x165e0f485d687cf 0x196267fc5990ba9 0x8544de4d0184c6)) (q (w 0x14f45d28bde9a07 0x179c62b4d058346 0x342650a8c829a0f 0x3282685c10313e1) (w 0x33c09c4d0d8c06 0x34462438bf89a1f 0x127c25183410995 0x225c1c783249a27))) (q (q (w 0x4bc1514d158ac2 0x28bc2e44d178402 0x42466d4a2f97f2 0x58c0ae85f519b7) (w 0xb7c17e8d170602 0x181432a863f12d6 0x32467642fd8bb6 0x33b6247849e8603)) (q (w 0x6bc0b1815d1205 0x6c427c4d178352 0x15bc1f3857289f3 0x187c36d848b07cf) (w 0x13ea245c5f50bfa 0x249446f4d198922 0x21642ea4d1b8a76 0x32ce03e8cb29a3b))))))))) (q (q (q (q (q (q (q (q (w 0x1a9268fc0b704fd 0x1752690c48d1966 0x14e42b04d238b3e 0x3452693c51f1a4b) (w 0x125c25c4d1587e6 0x1fd40fe4bb39766 0x34a61af898a8feb 0x34ae0f281ed0a15)) (q (w 0x15842b1852f14b1 0x2fd61d68bf494b3 0x6c416f4d2d94b2 0x93c124815885bf) (w 0x34c6124814a9a5f 0x174a682c23d1a09 0x28545e94d33852a 0x34de51189f89a6b))) (q (q (w 0x34e60ab85a51779 0x287a3f9c84d0fe5 0xfac2ca484d84e2 0x14721f5c5b50b72) (w 0xebc2b145958d8a 0x235c27a45b9899e 0x1acc68946c592b2 0x2043fc4d138bfa)) (q (w 0x34f603887fa9a77 0x315a1ecc27b07b1 0xd7c46a4d3f8bd2 0x176c30d8d3a91ab) (w 0x9b64d2826c9a83 0x12124d2ca7505d5 0x4742424d4387f6 0x291e0e48a469a8b)))) (q (q (q (w 0xbb26a3c847193d 0x4b26a4c1bd1a8a 0x44a6a5c2ed03ce 0x2ac2089c5f30c1e) (w 0x69c31d45f38102 0x35360f482ec8c1f 0x1cf46a288610dd1 0x1c440e46e987f6)) (q (w 0xaec6a581589a8b 0x352e175826f01ee 0x22846a7c7a9026d 0x5646a4873300e2) (w 0x352c07e82bb0562 0x1d741fd88350dd2 0xa7a6a5c1490e0a 0x1e9c32589731406))) (q (q (w 0x1cf4069892f0cc6 0x35463c3875d0e52 0x1d74394883513b1 0x352c09e89d98f0e) (w 0x7e410887329a97 0x354e10a806f02b6 0x1cca6aac0a304d9 0x8ac18b4d5796d6)) (q (w 0x34c4a989729ab3 0x24861e0892092a7 0x142a412c0711049 0xcac45d45298a52) (w 0x1cca6aec6e31ab7 0x35860408d5f9732 0x14a26b1c9490e65 0x8844124529838a))))) (q (q (q (q (w 0x35960698b6a904b 0x35825eccbd902b1 0x254c525815901fa 0x1cf412a82c70582) (w 0xb2c60089a49ac3 0x352c39e80d31ac2 0x12ea4d2cd4b056e 0x2043994d4b89aa)) (q (w 0x35a609482ea9acf 0x11f46b5c44b05d5 0x4f43824d6d9ad2 0x1ba66a886e91adf) (w 0x35463e586631141 0xaec0ac8d490e66 0x1d741fd813d0e0a 0x20d4374826f13b2))) (q (q (w 0x3582374c9a51ada 0x178c3c049d9856e 0x112c4ec82ea9a93 0x2694374813f08fa) (w 0x269611a820e8dd3 0x20410049d9837a 0x7f26b0c6511076 0x2045254d6d8102)) (q (w 0x1c3e525870e9ae3 0x32ba228c1c508a1 0x5c41084d73818a 0x66c1084d758476) (w 0x2d0c54b4d7782e2 0x244c0ac4b4399fe 0x35ee03887089af3 0x28246beca530649)))) (q (q (q (w 0x35c2f8860a9aff 0xaec158815881af 0x36066a887048c17 0x2992571cae305d1) (w 0x2c3a532c15703d2 0x360e141800903a6 0x36160b2832b0fa9 0x175a622cc4505d1)) (q (w 0x33e44c24d6b9ad6 0x93c2ae4cf98b32 0x2daa6c3c5dd09b6 0x121439e8d89996a) (w 0x1f6a6c5c73307f6 0x29626c6c22100ea 0x2a640f285a31a6a 0x363e2ee8d4d05da))) (q (q (w 0x36466c7844b1891 0x36446c9c2c502b1 0x1d742f58781059a 0x362e3748d8b1a86) (w 0x117402c850103a5 0xbac2eb86611a9a 0x2bd4239811d0baa 0x365626e85629b23)) (q (w 0x219428f8c4d03a5 0x88c3c08d6b05d2 0x34c49687b504aa 0x350c3ae873d0102) (w 0x1ccc3748d8b110a 0x1642808a209b17 0x28861b5850a8a03 0x2dea6cbc2bf1b15)))))) (q (q (q (q (q (w 0xbac0ac82791a9a 0x366e05e8b6a9b33 0x1e143c08be10ef9 0xa9424b85350eba) (w 0x14440f48c4d0fe2 0x112c2eb8c4914ba 0x22142ee8d9902b2 0x365c6a182bb0562)) (q (w 0x2f8637487331b16 0xe7a6a1c1531b31 0xe2c1d94d8b8102 0x1b026cbca150ac2) (w 0x36043ae4d998bda 0x25226cec8350e66 0x367e3b58483111e 0x1ccc5f08d9d027a))) (q (q (w 0x186c5524d9d906a 0x368e40781fc9b43 0x2852646c2cd1919 0x4a45048d8f0f5e) (w 0x17ac3c08c8d0bae 0x1ccc2ee82c51b02 0x363e6ce81490eba 0x221445086110cc5)) (q (w 0x1c1403a82211b1e 0x11ea308c7330eba 0x9242d18561075a 0x17746248a990a5a) (w 0x120c44786189b1f 0xb346c781589b4b 0xb146d285eb0f02 0x1dac3ae84830102)))) (q (q (q (w 0x33d42eb4d8f827a 0x22146cf4cf58bba 0x3674308813d1b1e 0x33ea308cbe10e66) (w 0x20925f0c66301fa 0x1c143a682f901a6 0x20d43b587870e7a 0x33ee6b2873c904b)) (q (w 0x1dfc40d83271385 0x1df43fd84cd0976 0x56c0b2883b1056 0x2ac4110881d0c2e) (w 0x1cf43828cb50f02 0x2043a68cfb0bd6 0x20943b585dd090a 0x5945fe8b64904b))) (q (q (w 0x184441287329387 0x2ff667d8732904b 0x147c3c1825519f1 0x20c43bf88bd05c2) (w 0x251c41986130362 0x1e0404082f70206 0x17ac39e8729196a 0x12145fe88350e9a)) (q (w 0x1dac3998825027a 0x221467d48258c22 0x209641287330ed6 0x1d72419ccfd13bd) (w 0x95432c4825904a 0x2ff60d8896a917b 0x4f439481030c31 0x94e0cf825299f3))))) (q (q (q (q (w 0xbdc394813d1b01 0x33e43824cfb909e 0x1d340408cfb0442 0x56267cc6110e66) (w 0x2aa62ee8c8d1552 0x209467c82bf1109 0x285458f48258eba 0x177428f850b1a4e)) (q (w 0x33ee16d81fc99f3 0x3464179848b0f05 0x57468b877d05c2 0x6a43bf873d02ca) (w 0x6a615f85b10f0e 0xc440d48885062d 0x1b4441d866303fe 0x1e9c64887551062))) (q (q (w 0x34ec11086130c2e 0x1d343b887050222 0x120c30887330102 0xe8c1ce41a9904a) (w 0x29e42858aa906b2 0x22142ee82c5191a 0x1f0c41a85eb0f02 0xb8c0d381b10efe)) (q (w 0x185c30188311056 0x20469d82f70c26 0x1d343b88729111e 0x184439981a9027a) (w 0x6a63ae88250906 0x562188cc4d02b1 0x3112245c31114ca 0x1c092461184ea)))) (q (q (q (w 0xa4c0ac4825800a 0x14003812694cb 0x1584129855a9553 0x11dc5ae42538bba) (w 0x220e2ee8882991b 0x185c12a883b15c5 0x2b8e0698ab1125a 0xa8a648c5e90fe5)) (q (w 0xa542d4464f8c9e 0x149c1b7850a8b53 0x120c2ee8c8d038a 0x345e27f82e899fb) (w 0x25de2ee81a312ed 0x336268ccc8b0efd 0x17745824cd98bba 0x3596541860a960b))) (q (q (w 0x275622189d50881 0xbaa611c1651845 0xf042b94d8184ea 0x2dc40a4d8f84c6) (w 0x15fa6cec57d0afe 0x174a6cfc57d1a3e 0x28e417445a98b52 0xba412a82a29473)) (q (w 0x25a64b483869b4b 0x262a4c3c1b1130d 0x2a35dc1b10d76 0x1a4c2e34da784f6) (w 0x36ae0f281589b53 0x9340ac4dad833e 0x36c644781369b5f 0x1de2245c48b16f5))))))) (q (q (q (q (q (q (w 0x1e0c3be874d0bfe 0x5623bcc6f70e7a 0x122c3bc88811896 0x6a416582c70582) (w 0x4fc394448b8e66 0x21cc3b889bb0ef3 0x36143b589590906 0x1cf43c1877d0f0e)) (q (w 0x122c39981a90efe 0x36141658c009b0b 0x4da245c1a90916 0x2045884d858206) (w 0x36243b84db38e52 0x176c30d813f1b66 0x362639981a90e7a 0x30042f18a850f01))) (q (q (w 0xd7c4e44a858f0e 0x16a429688389393 0x362454282cb1102 0x122e0d484970916) (w 0x1d3c3a98c570ead 0x2a160ab8bbc8eaf 0x184612386111831 0x20e42968d971891)) (q (w 0x35aa308c5dd0c22 0x50c30843118622 0x240c1b180468c23 0x98410e816300ba) (w 0x7f410081e105f6 0x20c441d82e305ca 0x40c09b86130c2e 0x50c39487050102)))) (q (q (q (w 0x6a43a681b1027e 0x11e39e877f0e66 0x1dc42418ae30ed5 0x18443c087a31392) (w 0x11c39e877f0916 0x204382813f0e52 0x17639981a90286 0x1dac2418ad90ee1)) (q (w 0x20402e87870dd2 0x1dfc023813f0e52 0x6a2023c7330352 0x2d1c3a9405d8286) (w 0x4fc4fa8728843b 0x6a415b80468917 0x1846088895a808f 0x33e46938a1517a9))) (q (q (w 0x147c0a1831902b2 0x1ba616082c70bba 0xd642c58a1b0f05 0xe8c25f839d0b6a) (w 0x1574448882b0dbe 0x148c1e187cb0ac2 0x1e140ac8081048e 0x17743748c010f0e)) (q (w 0xb1c1658733008e 0x1c12374c1a90582 0x4fc3a687291a16 0xb2c374888100ba) (w 0x2b94448405d8352 0x148c5338a6b0dd3 0x27d62ee8159038a 0x148c22a86e914cd))))) (q (q (q (q (w 0x17740ac8a4d038a 0xb2c16382c113ea 0x91c41c46e9827e 0x1740d480470dd2) (w 0x27d64f887048dd3 0xb2c4408ad98286 0x11c4138a4d01fa 0xb1c374805d0352)) (q (w 0x122c38240478352 0x1ba663e877080bb 0x11e0d482b7008d 0x6a60ab85a11779) (w 0x2b8e17588650249 0x2af25a3c5dd12f1 0xcac3c54bd58a3e 0x31f669d877698af))) (q (q (w 0x175a67cc0bd1aad 0x7a450d4be597ca 0x3144a34a1b95ca 0x1c366b9870c95cb) (w 0x2fca122c24502b1 0x1b72685c1370d2a 0x1c44aa46dd95ee 0x312e0ab8c4a92ab)) (q (w 0x362629c851f185d 0x32026cbcaf71321 0x4443bd4db3855e 0xe2c23c4db58eb2) (w 0x2dfc25784929b6f 0x23da257c9070572 0x2cc52b82ad016e 0x1e5a47bca57055a)))) (q (q (q (w 0x311a6dcc7590362 0x20145e94c4784de 0x56429682470aca 0x75c5cf8bb9109a) (w 0x20925cfc5df0a76 0x10ea6ddc129089a 0x10741a384ad143a 0x2b6c5de4dbd882e)) (q (w 0x10741a3843a95b7 0x13043e64347882e 0x232c61c85aa9b7f 0x21364268c809197) (w 0x1fc42a28a830a0a 0x175c6dd800a9873 0x232c47685d49b77 0x37060948a4c9197))) (q (q (w 0x9346e1c4d11149 0x124c5bf4dc582a6 0x36ea6e4ca831b8f 0x246c17581e9016a) (w 0x36ee13c8cbf0fe2 0x1bac46b8255145d 0x28be3e5895909f2 0x372e39081050e95)) (q (w 0x227630988311139 0x1e643c88c5500bd 0x2d7e2c58b5e9b9b 0x2a6e7c5130de9) (w 0x4a41764dd1839e 0x1c9c46a872c9ba7 0xd1c2818af69bab 0xd52281c3d318be)))))) (q (q (q (q (q (w 0x7bc65441a5834a 0x317e2418c5e86ab 0x2eda4abc53b12ad 0x14fc50d4bb78232) (w 0x91612582449437 0x2d9a2dcc53b0b71 0x17746bb4b678bd6 0x35de0eb8c4a9953)) (q (w 0x350a3d9c0af0f65 0x2edc67e4d4382ae 0xd2e1a2834a99fb 0x1b2a636cc6d05d9) (w 0x92469646cb8bc6 0x375e44a81589a5b 0x1e2a1dbc321076d 0x5626ecc79b1b9a))) (q (q (w 0x2ddc4764ddb83d2 0xf4c2818b249bbb 0x377e6bb8db28a07 0x28ba6f0c5130efd) (w 0x2152517c3030a26 0x1c5a42ac7711916 0xadc2ed861b1ae6 0x37960a087049bc7)) (q (w 0x378c3b54de780e2 0xbb415a8dda9bc7 0x25f43be4de996f6 0x1c45884deb8efe) (w 0x37be3d687cc9bdb 0x41c3b94df1980a 0x21543be4df38e56 0x21563b587830efe)))) (q (q (q (w 0x37d60b8854110d5 0x1e0a6fbc2770015 0x5126fcc787123e 0x48408e800b010a) (w 0x6f463f8c4f05da 0x5fc2a185349bf7 0x375e0e58dd69bfb 0x1c12561c0031585)) (q (w 0x13944484dff80e6 0x3806597873289cb 0x15042844e039bc6 0x1e146f887809c0b) (w 0x1ccc43b8df1856e 0x20846e34e079bc6 0x380e7018e069b8f 0x1dfa703c7a30f01))) (q (q (w 0x1e0c3c0878716be 0x162c3d687de96bf 0x1e0c3c087850f0e 0x124c6238b889c13) (w 0x2a0c6d94e0b84f2 0x279a705ce091c16 0x2dfc70449e7864e 0x1d347058b9b0926)) (q (w 0x1c1404887f89c17 0x1ca2048c1410ee2 0x144c048889b15d2 0x16d42c48c5d12e2) (w 0x186c36f86eb0a9e 0x326c2ed87cb1132 0x124c70185131c16 0x1e1c3bf84c11c12))))) (q (q (q (q (w 0x2463c287810efa 0x33b24b8c1c1041d 0x19242fe86a502be 0x10a421385910cf2) (w 0x36fc0ec85b501d6 0x1df40ac87170f5a 0x22643e987cb0dbe 0xabc27485671936)) (q (w 0x2e6c39982b5056e 0x1e1c3c080911c12 0xc2c2fe40918f0a 0x1bac33c880316be) (w 0x10a421384670d92 0x247c0ec8dcf0f96 0x1c5c0ac85130b16 0x3ae3bf87290f06))) (q (q (w 0x3aa0afc0fd1341 0x1e1c15a82b7055e 0x1e04048897d0e66 0x3ac15a8dfc81d7) (w 0x3ae048897d092e 0x38c0ac8cbf0015 0x12bc15a8c4701ca 0xc2e4be85df0a86)) (q (w 0x1ca43a68a2f0efd 0x3ac185873312fa 0x1e1c3c08e030122 0x3312075c09110ee) (w 0x1dfc3c087050f46 0x2444be81410f0e 0x28a419240eb81d6 0x119e02889168617)))) (q (q (q (w 0x1e14048887701d5 0x107c6cd84168123 0x1b442b683b9123e 0x1dfc4ac858b0912) (w 0x1e1c399877d0f06 0x1e140488e031042 0x1dc2075c0911366 0x256c12a81071652)) (q (w 0x1dfc18181b109f2 0x124c3a687870e52 0x37b438044af8e66 0x12ba27cc74b0e42) (w 0x2446e38e031042 0x325c3b844af81d6 0x4dc64780fd0e03 0x1f0c3e48603017a))) (q (q (w 0x5043a6870500e2 0x3ac6e38733095e 0x5ba075c0911c06 0x18243ff862b0002) (w 0x784144818f0003 0x1fec4c382e30402 0x185c418883b0362 0x3aa257c1110c26)) (q (w 0x303a075c0911366 0x2cbc07547ff80de 0x378c39940918122 0xa9c63188ca81d7) (w 0x54c2988ddb05d2 0x311c6f48ac916f6 0x28a65bc8db29197 0x232e04880eb1196)))))))) (q (q (q (q (q (q (q (w 0x2444658c390bbd 0xad46258c20945f 0x1546dd81d295d3 0x9e43f8849305d6) (w 0x2445178ae91042 0x31bc1028894945f 0x302c6fd8854840b 0x5646ed8c4f00de)) (q (w 0xabc15b82b516f6 0x215651780910632 0x2de46eb82391be9 0xa9c6318994912b) (w 0x37a46ed82e9189e 0x81415782b516f6 0x225442a88950bbe 0x3082102c091145e))) (q (q (w 0x320242ac2b5172a 0x1fc42498a1f037a 0x21541028b9b04f2 0x2a52102c091145e) (w 0x261a42ac0911452 0x2f4281489584aa 0x186c69d81390ee2 0x2a9c2c485b50dca)) (q (w 0x1e140ac87ad0102 0xadc15a874d0f02 0x1ccc6f18a95055e 0x24442a85df040a) (w 0x1b965ee820c8a07 0x1e1442acdbf0ef9 0x11cc33449958f02 0x253c394877101fa)))) (q (q (q (w 0x106c05e89470f62 0x1b44371849d064e 0x256437b860311ae 0x1eb43c184890f86) (w 0x107c3a6877d0efe 0x140c6f88b9b132a 0x128a334c2050122 0xee4193857311f2)) (q (w 0xe6a251c4170836 0xc9c3118c8b074a 0x105c20d85ed07a6 0x2f405f80c100f2) (w 0xe6e0818947026e 0x3f408880bd0e01 0x50438289f112a2 0x109c214839b0e52))) (q (q (w 0x180c33f82b70e2e 0x2e6c3a6877f0f86 0x8143348785083e 0x1e044ca85031be2) (w 0x377c15a8b9e840b 0x8140488de31b36 0x32bc399439b8e66 0x814597839a8a07)) (q (w 0x245c2ba841c840b 0x2e440758dbb095a 0x1fc4175805503a6 0x25f42ef88cb04f2) (w 0x23da075c091040a 0x80405e877102b6 0x18fc0408b6b0ff2 0x6c43e185db0c06))))) (q (q (q (q (w 0x34ea1cdc7330e9a 0x2257c081095e 0x40c17182e505f6 0x1e8c10c81410e52) (w 0x20c441d81fd043e 0x4e431d86130c2e 0x1dc41e98dbd017a 0x177c15b8081095e)) (q (w 0x1d340d8839b0ace 0x1ccc6f187811bd6 0x81424c829701d6 0x26cc10288770122) (w 0x5c40284001840a 0x83c48680528123 0x20c66a405391ca 0x16041fa834681d7))) (q (q (w 0xf5c55b827b01c6 0xe6e4748906840b 0x295a334c3f70b01 0x29ba380c2ad016e) (w 0x37dc17548cb91d2 0xfae66683ea91d3 0x334247bc0ef068d 0x160247cc541039a)) (q (w 0x11cc22c4995879e 0x28be0378a509453 0x30aa528c54101d5 0x2c941f0832107da) (w 0x26b64d6832487c3 0x24252bc35f1755 0x312c6c44091847a 0x2ba62918b18952b)))) (q (q (q (w 0x208a474cae111d1 0xd41ab4b198a72 0x2cc62d403589ba 0x2d7e2448c368167) (w 0x30225d5c91108f1 0x19ac1894bdd84aa 0x84c0cd8b7c8cd7 0x7241784c098422)) (q (w 0x26562cf8994981f 0x9ec610c3d70b0d 0x240908b569857 0xd9e1b3845696af) (w 0x274a593c0e3164d 0x274e24b800b122e 0x153a1b3c3671255 0x69c534454f8446))) (q (q (w 0xe141c78506988f 0xc8c1e8892a989f 0xfb61f6892a98b7 0x22e63a188b90f15) (w 0x15fa631cb3d0f41 0x304247fc91311fe 0x23642668c95032a 0xfbc1fb8582991f)) (q (w 0x2ae05580ba8b07 0x1e7264ac51f1331 0x1dea65fc5e70bc2 0xdb2662c79717e6) (w 0x1f145f9436d870a 0x334660f8560999b 0x2043af87930e6d 0x144c2f189b68f27)))))) (q (q (q (q (q (w 0x1c8c3ad87610ed2 0x178c3cd49b78ec6 0x2b9c3994cd58bc2 0x1102573c06f0102) (w 0x1ec434a8ced8222 0x371e1db8db69b77 0x1dfc38b8c8b15a1 0x30c4a84ad18e7a)) (q (w 0x377e04088529baf 0x13cc5f982db11c5 0x1f2c46986990dd6 0x144c2f18c9b0f86) (w 0x326e03a89ec85b7 0x2572694cd290eed 0x257608388bd917a 0x11e26f1c1111179))) (q (q (w 0x33b26f4c31f0642 0x37ae1dc87c58f8a 0xbe441a84611bc5 0x2da60b28b689bc7) (w 0x2eaa6d3c0851b4d 0x2eae5058491071e 0x1b9a6f1cde30eb9 0x378c3b846e78716)) (q (w 0x272c4dc8db69bc7 0x3336666877e9b6f 0x379630d89a11bc9 0x11843bf8bf30d36) (w 0x34f43994ded8222 0x85412882410e0a 0x378c6f6847c9a7b 0xe2c1c786f89be3)))) (q (q (q (w 0x106405e813a9bf7 0x176a701c3270732 0x1b9a6f2c1111bca 0x11f2704c3851a56) (w 0x38366f18e0b9bca 0x383e29c83190dcd 0xfdc2c0825515a5 0x36ec1dc8e0f08f2)) (q (w 0x1c1438b80730186 0x11f42308141027e 0x383443f82b90e7a 0x259243fcde31be2) (w 0x1dc26f8c007015e 0x1d8243fc78710fe 0x21cc45e8bf305f2 0xd7c16d48bd92b2))) (q (q (w 0x118408888bc85b7 0x2576181895c917b 0x21cc3bf82db1a51 0x21fc2308cd512b2) (w 0xbe43ae42db8ee2 0x38361eb827e9a53 0x11844b783b919d9 0x2eac4ac88731bd2)) (q (w 0x384643f8cd505b6 0x121c3be8e0312e9 0x110c1dc835908e2 0x17743c081110882) (w 0x176c30d84611c22 0x1bdc371895910e6 0x21fc66a82db1756 0x22f216dc7710f0a))))) (q (q (q (q (w 0x34a42e544719756 0x216c6f484e30b12 0x21fc230847112b2 0x2bc34342db85b6) (w 0x144c6d48bf288e3 0x238c3498bf28b97 0x178c2f287628d27 0xb6e43f82db117b)) (q (w 0x238e2e084a70af9 0x121c30288950afd 0xd7c5f986bb0d36 0xb0c706469b8222) (w 0x1aee15c857d0afe 0xb6a44ac11113e9 0xb6e43f8d491c16 0x1dc243fc8e30829))) (q (q (w 0x1e7a16dc78705b6 0x37843c049f5997e 0x34a629c8d14997f 0x36a623e8ded0ee1) (w 0x378a6f0c13f0875 0x69c5e84da99b52 0x1c1428582150e66 0x50429c8d29165e)) (q (w 0x1dc46f285e30f02 0xe2c1c78da9070a 0xb6c1f9847d08f2 0xd7c49b4bd19bc6) (w 0x37b669d8770926f 0x2040fe863d0c06 0x34a410a82410e66 0x1e042f18de49a53)))) (q (q (q (w 0x69c6f18d290ee2 0x2acc1c78da90a16 0x11f46f484790f4a 0xb6c1f98bd10bba) (w 0x2b7c39642db8f0e 0x2b7e4ac88730d9a 0x1dfa487c331121d 0x322c4c54bd18d9a)) (q (w 0x2bc2c34d298efe 0x34a26d4c4171642 0x378e230895910e6 0x8426f2c771110a) (w 0x331c2e94e038486 0x37f40ac82ad0aee 0xac407082bb02fe 0x210409a4e0b808e))) (q (q (w 0x384e12185b89c23 0x385628f85391429 0x38543c087ad07d5 0xc4c18b82f3042a) (w 0x11ea1f5c7850b86 0x282c248838f143a 0x1ca417b89de9c2f 0x173c6f589269c33)) (q (w 0x249e16d84611416 0x1f2c33686df07d5 0x386450489270bb6 0xb6c2b388850eba) (w 0x2ab21f5c7711bca 0x29c46764927863e 0x1f0c4b08699017a 0x29c62d081589417))))))) (q (q (q (q (q (q (w 0x106a4cdc99b0e51 0x205443784a701ea 0x21fc1eb8147057e 0xb6c1f585990b82) (w 0xafc0a34aad85aa 0x15fc1eb88151bcb 0x1664556849312de 0xb5416d83eb124e)) (q (w 0x15fc1eb8686955b 0x134c5a78493181a 0x170416a8aad1412 0x1a1e16d83eb0b32) (w 0x1802556c3ef1685 0x18063ae87810bd6 0x2f45a1cdbb0ee1 0xee45568a09169e))) (q (q (w 0x1184343897d181a 0xb6c1f585990b82 0x1044238881e8d0f 0x37ae1f78b44955b) (w 0x38666ce84a70832 0x386270dc8e30831 0x2ab42cc85c11bca 0x28745a24de585aa)) (q (w 0x37962cc8de50926 0x1a6e3bf869b0ee1 0x2b6c1068e198e66 0xa941488159102e) (w 0x134c249857f1b3a 0x11846f28a0909b2 0x16642e0891305aa 0x1a1c2ee82db07d6)))) (q (q (q (w 0x138c28f8a968d0f 0x37962cc89271c2e 0x1d743c085eb1415 0x282426c83490ee2) (w 0x16642e086871bca 0x1a1e16d846107d6 0x37962308b2f1c31 0x238270cc4610d35)) (q (w 0x21dc2ef896f1c1a 0x22040008e190e66 0x1a1c6f28a8505aa 0x38342be4e1985b6) (w 0x21dc2ef849311c2 0xc2e18584929c1b 0x3876190831f0afa 0x378a70cc9271c31))) (q (q (w 0x387e6f28de39102 0x121c70f8bf10ee9 0x383413f87330afe 0x379454288810002) (w 0x14445048e1d07ae 0x1a1c16d8e190ba6 0x68c2b24bf185aa 0x305c3734de597d2)) (q (w 0x3792706c53b157a 0x173c5e98c199832 0x1a1c16d8bf10b42 0x22045b54e19924e) (w 0x25bc05e88770e66 0x220456f4e1d882e 0x118470e83b90ee2 0xc2c6d44adf9c32))))) (q (q (q (q (w 0x2b7e4938ade8617 0x1dc259acb350e65 0x80431b887319da 0x1cf40408165166a) (w 0x2cbc50787330efa 0x1dc444087c49b53 0xee42ba8da90f8b 0x167c16a84610616)) (q (w 0xb6c56f8a0908ee 0x91c2b2430b97e2 0x30341a281591b53 0x2b0270cca0f082a) (w 0xee43b88ced0222 0x2e7c05e80811c32 0x2ee459782b50e66 0xc2c00085df1102))) (q (q (w 0x173c2d08adf1412 0xb6c343846117e2 0x106c0148b328617 0x14fc248832f1462) (w 0x1dc4440899a9583 0x249c70b896f0772 0xb6c18584611042 0x291451e83249337)) (q (w 0x4ea51ec51f0a72 0x1f0c30181110102 0x1ccc20b80bd0ee2 0x11dc23a8a3d1102) (w 0xc2c16d8b9b1336 0x2b7e34c8cec948b 0x28f452283b90f89 0x11844cd847708ea)))) (q (q (q (w 0x1572185c2db0616 0x106425384b1183e 0x2654148827f015e 0x904373847b1222) (w 0x383423d47c58bba 0x266e2cf85cf0b42 0x1f14522c7330d36 0x161a3e2c2d508c2)) (q (w 0x1f142498b211be2 0x29123e2c92705aa 0xe2c37389ad0482 0x11843e283ef08f6) (w 0x249c16d85dd0d0e 0x2f4c37c47c58616 0x2e7e70b8a458a3e 0x1f1649382db0f8a))) (q (q (w 0x44439e8a890e2d 0x4443e1860315b2 0x1a1c3e287711102 0x118409f8ad08f8b) (w 0x160256cc6870f8a 0x6140578abd0b9e 0x106425d802901ce 0x11c2ee84cf065e)) (q (w 0x2b6656c877097e3 0x174c126824714e1 0x33b628f8e1514e3 0x220439e89c10e2d) (w 0xb6c5048ced027e 0x204061813a9c1b 0x4ee39e87170222 0x1f1456c8e0d0ee1)))))) (q (q (q (q (q (w 0x2f4c66847c58d0e 0xad40bf815917b6 0x1b9c23d89110926 0x249c2ee8241055e) (w 0x266c5e988f495b3 0x1ccc34d89270b9e 0x177416a846115b2 0x249c16d8b9f05b6)) (q (w 0x266e6f1877091eb 0x1c14588802d15cd 0x282c4f8861b0676 0x44444087290bb6) (w 0x385c49385dd08c2 0x1a1c3e288f51336 0x23d63b8830b05b6 0x9041578cf102b1))) (q (q (w 0x8543aa499b856a 0x2042e78a09142a 0x1ccc2308b350d36 0x23d42ee87c51336) (w 0xc2e16d830b0d0e 0x1dc234dcced1411 0x1a1c16d869b0616 0x220444a430b91ea)) (q (w 0xc2c34388f50282 0x2ab420c430b8ee2 0x129c19283ef082a 0x2a5c249838f09a6) (w 0x1aec1618159154e 0xc2c2cc85c11226 0xc2e16d82d50d0e 0x1a1e4938e171bf5)))) (q (q (q (w 0x6340ac824717d1 0x234c2d088d50b2a 0xbfc17d8697168a 0xe3c083865d17e6) (w 0x1ca459a8c8b06ea 0x1e943bf892708f6 0x170c2308b2f0e66 0xb6c1f5830b07e6)) (q (w 0x90402342fb8a8e 0x249c23d843b0dce 0xc2c1f982fb0bba 0x1a5409d42fb87d6) (w 0x4ee59787331a52 0x213217fc52d1b51 0x11844d9813b0926 0x34a45ff8d3c8277))) (q (q (w 0xbfc09d85dd112e 0x10b419287a506a2 0x118417d84770efe 0xb6c1f5830b07e6) (w 0x11dc343413b9bc6 0x385c6f742fb9216 0x1e044408785083e 0xb6c185813b05f6)) (q (w 0x28245fd885486eb 0xbec440878106ea 0xc2c20f813b0f0a 0x2d1209dc77105b6) (w 0x4ec16d859907e6 0x10bc16d8a090616 0x355a09dc30b0276 0x17a43b442db8186))))) (q (q (q (q (w 0x263a17dc8750f3e 0x373c36688d70b12 0xe6a185c35f12b2 0x27d21bac90711de) (w 0x41454443eb99aa 0x1c8450084f88cbb 0x268a27cc74b0eb2 0x2da439b46bb8102)) (q (w 0x10ea3aac0810ebe 0x1e7e6f483f31396 0x35a4176827516f9 0x21363a687c58252) (w 0x14ec6e3893309a2 0x21d66618bc490ab 0x225629d81531b85 0x213642a8243109a))) (q (q (w 0x213246aca471595 0x562426c47d0276 0x6f413a8335110e 0x23be17682eb11aa) (w 0x29ec3738b1d0ac1 0x16c3fb87fc91eb 0x24cc26888f505de 0x52c044874d008e)) (q (w 0x14ec1b6813b1b8e 0x16e23e812b0252 0xdb619283ef0cd1 0xba334cd030dce) (w 0x25c04a84a91b36 0x1ff42b0855d066a 0x5644888bb71a9a 0x34bc3738895064a)))) (q (q (q (w 0x14ec3ae866904ea 0x1d3439988350252 0x11f46f4813b00b6 0x23bc3a6405b909a) (w 0x25e23e81290276 0x69c0fe82210e09 0x1d343ae885105da 0x1ccc0408733106a)) (q (w 0xe2c3cf813d012e 0x4ec02d83f308f2 0x2be202dc47d0252 0xee44c440978302) (w 0x60c07289068cd3 0x274402a81148fef 0xe2c3cf484d8fe2 0x36dc1f9843308f2))) (q (q (w 0xee417d8bd08f3f 0x244423084931322 0x1d32428c05b0926 0x337c37348ef8276) (w 0x14f44778a1908f2 0x214402d84931222 0x17fc12a88a891eb 0x2f441dc86f70b0e)) (q (w 0x20d4249877d0e7a 0x1df46ef873c9153 0x16c23088a89217 0x39442648a991ea) (w 0x16f449985dd06ea 0x22a413c894d14fe 0x23d447784790716 0x124c488847d10a2)))))))))) (q (q (q (q (q (q (w 0x215202dc77100b6 0x11e448884930282 0x4ec120853d0dce 0x311413a815890a3) (w 0x4a44e8889e90ab 0x37144d9804710aa 0x1fbc22048558a76 0x25641e188731076)) (q (w 0x379410a87330102 0x300423c838b071e 0x24444c883b91bd2 0x118447788550926) (w 0x1fbe23e805b10a2 0x1cf438b8dd70e09 0x30c30782ec90ab 0x1cf438b812902ca))) (q (q (w 0x1ccc040813f0efa 0x4ec428879f0e9a 0xae402d847d0fde 0x16e3b8805b0fde) (w 0x456523811511a9 0xba40d389410efd 0x1e7e18587808c1f 0xbec23087870efe)) (q (w 0x104448347ef80b6 0x13545be821290a3 0x60420c84bb0046 0x2a4c08a8543066a) (w 0x15ec243860e8047 0x8e23080230772 0x7c411a82150c01 0x12fc26a8159037a)))) (q (q (q (w 0x135608a818118d2 0x183e2a181751a95 0xe3c1c88a9309a9 0x21dc0118a5b0812) (w 0x60425e40238e9a 0x4541c8c543066a 0x16c09d874d0046 0x2a011c47d0fde)) (q (w 0x2dc226ac7fd187e 0x1d743c089370d6a 0x1ccc24387870efe 0x1e1a35ac05b0046) (w 0x21d417548a9997e 0x23d63fb884c91ab 0x1c141af8c311935 0x23fa499c77f0f02))) (q (q (w 0xb345e289418af2 0xbb43fe81c302b2 0x286441b8b0705d6 0x250417549898e9a) (w 0x25b451d80df0252 0x1d3447a874d1312 0x25065db815891eb 0xa420c85791ad1)) (q (w 0xcd43fb84bd11fe 0x2d1c4a084d50e9a 0x286447a85dd008e 0x20421c44d58e9a) (w 0x1cf43c087170446 0x30c65748f58eba 0x263e3a1871d1313 0x21344cdc8f50e65))))) (q (q (q (q (w 0x266a4e5c8350866 0x10cc41a89cb0fee 0x272e13c8a7e9337 0x1ad43a6899b09a9) (w 0x11f409d87ef0046 0x1d4a011c77100b6 0xfac3a887590616 0x12ec0d184e689ab)) (q (w 0x1d3408a83350302 0x4fc46a44e78a86 0x1ad41f98de08d6b 0x2f4235ac2eb0af6) (w 0x1ad448889910772 0x213441b83eb08c2 0x1fbe0a088548d6b 0xfac42686b5008e))) (q (q (w 0x16c6f484e709aa 0x11f401184610276 0x54c09f82d08d6b 0xbac0e9827511ab) (w 0x1fdc002812905da 0x139c230813b09aa 0x16c011847d1bd2 0x13563b886b50276)) (q (w 0x24ca273c2c90f89 0xbb40d387810f46 0x139c39981290282 0x13543b8874d09cf) (w 0x16c23e813b0046 0xfac2308bd08047 0x244402d89910772 0x8e3b880230926)))) (q (q (q (w 0x178c3a884610615 0x1da2185c7590ea6 0x138a1f5c8bd16e6 0x1e7a26ac96f0af2) (w 0x16c3bf878707d6 0x4ec18584e708c2 0x1dc4011805b08fa 0x16e40987108047)) (q (w 0x33cc185c2151301 0xe3c1c2886c87d7 0x20c6e3856289cf 0x83c0b9800b1616) (w 0x2ba40ac823d1702 0xfac3b146b58a82 0x1aa414f47118f36 0x17fc3be873d12ea))) (q (q (w 0x1e1417d86f70dc6 0x21744c042fb8e22 0x9d413e86b505f6 0x33042c0848704aa) (w 0xfbc1fb891107e6 0x15045d584e708f2 0xbee47780230396 0x95410081a705d1)) (q (w 0x1d0c45c81650102 0xfcc4b746a98f16 0x15ec49846b587de 0x21cc230896f0772) (w 0x854679471192b2 0x1d543e684bf0abe 0x3004388841f0f0a 0x142c28381a70a72)))))) (q (q (w 0x11e41c5838f070a 0x14e46f488ef0d6a 0x8c5d582fb0e66 0x19bc39c829c8abf) (w 0x1c4639e86f70bfe 0xfbc1fb858104aa 0x157c0238dfb08f2 0x30046f482fb0e66)) (q (w 0x1be22afc0231756 0x5041768dc709fe 0x37ec23c89110252 0x37a4477847d0abe) (w 0x2afc0231756 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1117014766332076160),(1,220453289410566),(16,109412682498185),(17,9298253516516758339799),(21,71939609680746622754275463),(26,4888595568657767060404891605606545),(35,14966702233),(40,1071953480082833547),(41,601710798259604159010306146443),(45,10552375363259330912270),(46,1288135606568878139),(47,13651113095330943262770),(68,11678122127),(69,117659959230615),(72,8892402600856377434251),(75,8781690607368437637255),(85,954879131560116373),(88,8191327264457341853834),(89,133605830647955),(107,25993897478173524536410118),(110,824256600088977543),(117,8781708621766947119243),(118,134156727574675),(127,224852074258438),(128,8191345281055143190685),(137,27202970889757340920266758),(138,1094477525533565062),(139,707150362641645626),(145,914332989407846546),(152,1734183115005513351182),(157,1094496220117393467),(166,8892127876879786115216),(168,222104838832168),(175,19194404881),(182,10847144907794660253719),(210,128103306305670),(212,1139544312495554741),(219,17531121683048928624328710),(220,777516413555760094553181634604),(235,139104932995265),(238,18438258805648117498970122),(253,297140370178357800864439525423),(258,74962366933644158732271763),(270,8855274904080005603375),(279,4722875425365692727313),(290,106114953126033),(297,596758433787095266784433242256),(306,39549279527957141547062042993867686055),(310,34456525915544701164929030),(313,102816485163155),(322,134704335896755),(327,15385107008019447037972),(365,95666102001689),(366,7505387856700126030729720984199195),(367,11585037196439035723823),(381,76171477315278418061484207),(382,38690238179429178918953002),(383,9335137996364538454189),(384,213858702778378),(389,1071959527396818993),(392,76472786324873304572575912),(398,216059672625224),(419,74961592138866218084008086),(421,497712046973484638866670493838),(422,1094495120404390089),(425,9187577560622870315190),(426,138554573168781),(429,3357685765020355543046),(435,8634076146574324023435),(438,1094496219177746610),(442,4929195053208780138374133886337174),(446,183624683593798),(451,1071985919098724522),(456,1040455773166362759),(461,73450729886136376067539078),(474,16107839632),(475,14295900304),(477,27506272503542194532073478),(481,3473536),(492,1094498968963309715),(496,599232500440088165882096926854),(499,921139219441970303187357696050),(501,8781492448434741780545),(502,70730351792736862870347980),(534,119311441690777),(538,136903761952921),(540,4722659247085215490062),(552,1085496717980688557),(563,71939019191277631579668631),(566,121510733349021),(568,12483715223),(574,138553297944732),(575,8966117539351138853014),(581,1288135606568181777),(593,61484056457401133789705074582578061410),(599,34458333921665899053891631),(618,5050921702712394309446002382799027),(623,1121530462063894697),(625,9187577558973267247304),(626,5111781311226268831380319266767016),(627,1058467422225785007),(629,63145347830456800377835441619514777626),(636,623987673119892091971343695919),(637,9335174031210683580598),(640,15906463915),(641,19194560534),(652,114852565094406983399596124),(653,33853944816841031007174696),(660,8781708637711678005421),(666,74962256325246109491724454),(679,111225898279994892218802223),(687,5111781311830842363098686503174235),(705,1094498969097773234),(714,37480832969660159670714408),(715,139102986281131),(724,139104865894636),(726,76171514204273961841959128),(731,70376865300568),(732,1085494517279621265),(741,316950433269073898224441057306),(749,3539072),(758,213856219643910),(759,13651153631026661179442),(760,216055242899462),(761,157236001693743),(762,213308745809960),(763,34456525915544702910005266),(764,222652312666118),(765,224851335921670),(766,224853617901608),(767,3449143),(768,1080969473349713968),(769,3514655),(770,3547451),(771,4722659249834732961818),(772,216057524879400),(773,12282331289),(774,3514649),(775,1121523314097250473),(776,576510784109502506),(780,8590147598),(781,3547423),(782,218256548134952),(783,3187043),(784,3186983),(785,213310893555784),(786,3186987),(787,1004405532986228875),(788,218258695880776),(791,3318099),(792,32038452888361113923944458),(794,12550750235),(797,211692274780913678),(799,3547439),(801,3186995),(804,222656742391880),(805,3383607),(807,16624574905800796888285198),(810,3547447),(811,869293696008708268),(812,576493741612089370),(813,1418692713071067178),(814,1288079524898250777),(815,563016481593065532),(816,136355885244595),(820,972895727079022663),(821,235304078811196),(822,3547457),(823,70372435574806),(824,3099395317538511470598),(825,1441220604597854256),(826,4722776358269995270214),(827,4722848424660730306640),(828,224306009833544),(829,1508763056686776390),(830,2744448),(831,3514703),(833,3187027),(835,42041866005991375639139762230770901148),(836,186368428949510),(837,3449175),(838,10469466139),(839,3514711),(841,37783101309053563839152154),(842,2842911),(844,3514715),(845,76473524293741835787444381),(847,126457260597391),(848,70372435574809),(849,1558304301049856059),(852,767614107111789761051579252783),(853,1400676115538296870),(858,8486502194534135013576),(859,2973999),(861,481935743770812445),(866,576519582752784426),(867,1441222253865295901),(869,563012083009585200),(870,576519582350270546),(872,3416435),(873,35063092006408789468790858),(878,9003105606939157668054),(880,3449209),(881,3449191),(882,71939720181063231424790694),(883,1085498366912733360),(884,119855357845521),(886,576529479028670524),(887,1053937981860438171),(888,576522881690370096),(889,38690090862208706373009430),(890,576529479565672540),(891,3440768),(892,74962293209729256948105416),(893,28723617905),(894,981878737481195666),(896,8929174493463661822102),(902,10552240255272455888924),(903,6715299437805748551694),(904,8486322012610049228847),(905,117659959230487),(930,9150620988537844391975),(938,69520318997290987234385962),(939,931005871798895159291025457210),(956,12953264156),(969,69520318997255801788555286),(976,1094495120471548102),(977,95667176218673),(978,14832836817),(979,3383583),(980,2629919),(981,43985162911758),(982,136354877808745),(983,864788446912544912),(984,157236270161942),(985,12550594707),(986,576496489652731918),(987,12550815771),(988,12482994203),(989,1094503917638443206),(990,8781690611216795689130),(991,3383599),(992,13872496542763753201752),(993,3506304),(994,8966113018156573589661),(995,2351232),(996,8590114830),(997,3383424),(998,70376865202264),(999,38690090808156164995727385),(1000,1445688469694529562),(1001,3481959),(1002,4722884455657577693222),(1003,100617260703894),(1004,1855553423341944936),(1005,38688024574640084908064782),(1006,1094503914618134703),(1007,70376865300584),(1008,74962367014719950362837190),(1009,8966117539901095993546),(1010,71334740879533037279838348),(1011,29058351118),(1012,70374851567630),(1013,1058448728514674830),(1014,11142297321521979711530),(1015,869294794177970304),(1016,133603213631658),(1017,70376328011823),(1018,1292559484488859662),(1019,8966158069546815512711),(1020,157236270161934),(1021,11142315338119512449038),(1022,1094477525801844870),(1023,1071984816164249615),(1024,138555110105300),(1025,13577348635934796931113),(1026,999917328803635350),(1027,72846562326922064265871494),(1028,8892402629997260824749),(1029,1062978716488294539),(1030,1085496714558021771),(1031,20334198798),(1032,166588562423822),(1034,102266796662930),(1035,139104596893867),(1036,10537345088),(1037,1139543212648366288),(1038,216198623187353614),(1039,1139547611231568050),(1040,16175161566),(1041,9335137999664885547210),(1042,119857237680263),(1043,106114416181401),(1044,1121530463808848073),(1045,3481935),(1046,2744623),(1047,563013731270271005),(1048,3416379),(1049,576496490391199766),(1050,16913006721),(1051,102814874558598),(1052,12953419929),(1053,3481903),(1054,176475307655190),(1055,3247018815224130453526),(1056,157783609884694),(1057,2810143),(1058,396364600662237198),(1059,2547999),(1060,1400667868462891030),(1061,70370489188366),(1062,1094477526070435974),(1063,70373106745392),(1064,73450471757835527735664806),(1065,4722830383871055749134),(1066,100065759854720),(1067,1040432131183337622),(1068,139103053766856),(1069,3416445),(1070,106114953126063),(1071,3800425643781877055505),(1072,12550619187),(1073,102816283844747),(1074,12550815883),(1075,842269349062525062),(1076,842267148361449518),(1077,8781708627814328426662),(1078,1062978718233223343),(1079,1139547611231699122),(1080,1094504467595583658),(1081,3416411),(1082,67103352950441142543343768),(1083,15503966383),(1084,1139547611231748312),(1085,2744607),(1086,157785287868430),(1087,616567893005273942676473569490),(1088,16644964481),(1089,9335137991416534663313),(1090,16644571265),(1091,1085494517078286505),(1092,1134992872366907451),(1093,13208413754460270542886),(1094,128650578813027),(1095,14631010331),(1096,74962293218737005958398120),(1097,576509136654090295),(1098,9298244509318174343337),(1099,1085498366644265136),(1100,3481969),(1101,138553096110173),(1102,86745039725285669549088794),(1103,136351657074840),(1104,1441222253865197585),(1105,3449203),(1106,76171219038350535755694252),(1107,76171219038350531997565097),(1108,138554573144173),(1109,12550750259),(1110,12550840474),(1111,16040878255),(1112,1918659564040838266886),(1113,32340684347767820887670790),(1114,11142315338119445266446),(1115,71939720181062681064751242),(1116,93700606493217118994448431),(1117,13208332681418425950255),(1119,1071985919098314891),(1120,1071985919098216587),(1121,1139543212648317098),(1122,16980344949),(1123,9335052420824927125704),(1124,8191340775256492564627),(1125,69520134534379144305860742),(1126,139102986346675),(1127,1139544861915381928),(1128,9664061455),(1129,3481963),(1130,9150454355355659247773),(1131,3416427),(1132,75264524642109965081100456),(1133,1103514963975757970),(1134,8818534579561804955823),(1135,1085497268072218825),(1136,1099011915781652655),(1137,75264635376620353927921863),(1138,1094495120404078731),(1139,13577366650333239574576),(1140,842273747377537158),(1141,999917328870465671),(1142,8191349782456284315798),(1143,1094496220117393594),(1144,999917328870744214),(1145,999919527894032538),(1146,8855301946574799634479),(1147,74961592138866218083991577),(1148,1058470171944280203),(1149,136352328163480),(1150,8634112159971199967296),(1151,616567893005251421378190950552),(1152,1914089222441615402),(1153,17833685210871661313736710),(1154,1042418960044743255793500348454),(1155,1094477526070509718),(1156,8966176068551893532811),(1157,1035927978443669551),(1158,8781442908838840983698),(1159,8191322754810601742471),(1160,133605831188693),(1161,136905573990569),(1162,8154384215269987958920),(1163,118209782145162),(1164,157236001456153),(1165,1094498968359362743),(1166,414381198463688726),(1167,68727597850712),(1168,4722884447410435317786),(1169,14161502355),(1170,1071983718934585510),(1171,121510666248348),(1172,1292566082363932698),(1173,8634076146574324023500),(1174,30239925387278),(1175,175930249584669),(1178,8892402629997260972201),(1179,13356005721448725102683),(1180,13355909257),(1181,9187564047074940551344),(1182,1085498363892015185),(1183,1558304301117038621),(1184,842272097640358027),(1185,72846562326914918312706221),(1186,1103511113872875695),(1187,157234122432534),(1188,8590319642),(1189,35063091961364546388115530),(1190,1099011914909311159),(1191,8590147606),(1192,8590114833),(1193,47832447205402),(1194,34759975017706603029930001),(1195,1085494518957400233),(1196,3408000),(1197,576493741612023834),(1198,73446966471072129072193565),(1199,576529479565672508),(1200,70374851567638),(1201,576517383058546710),(1202,69521204589670402100478086),(1203,9187577559523492823249),(1204,601710798849949524908637053062),(1205,576493191252230170),(1206,999917878962176135),(1207,8486502191785355919560),(1208,8781708621766947348622),(1209,157236001693722),(1210,13208413754460270772294),(1211,127008761438377),(1212,1121527164602957993),(1213,1121529913046130869),(1214,15772475614),(1215,170430141227058),(1216,1071959527463968938),(1217,1121530463808970968),(1218,1139547611231781084),(1219,11585037213481465954351),(1220,157233854144537),(1221,1558296054712582203),(1222,8670969634721743126733),(1223,10552618574138192035887),(1224,9298276039463033012434),(1225,43985431379982),(1226,1139544310817661106),(1227,8191340772507713495179),(1228,8781713157805590659276),(1230,6899883994675963191378),(1231,1121528814205984976),(1232,19193348113),(1233,481935743770664974),(1234,8781438404139701903502),(1235,1540287703315832914),(1236,19193315345),(1237,1288079527045947421),(1238,626472622171621152805172674760),(1239,133605831123122),(1240,40686628061198),(1241,16175128798),(1242,76171219038350535755956428),(1243,623994323983066653078063677499),(1244,9187573055923462799573),(1245,1558314197728321565),(1246,8590467120),(1247,576519582350270493),(1248,576510784042360857),(1249,31133049948863736691679246),(1250,5030639290387257434695406313472150),(1251,43985431379985),(1252,508965587872096273),(1253,9187573047676185829559),(1254,139102986543307),(1255,999920078252826651),(1256,133603213631642),(1257,579424553117143850369313489030),(1258,104576326562183575138156550),(1259,70372435378201),(1260,8781492448434943303822),(1261,136902151143596),(1262,16711688364),(1263,8590467132),(1264,10134487066),(1265,71939646596776408078729384),(1266,76171292834334579537576138),(1267,999917878961037335),(1268,1071959527463968941),(1269,1666466560019808338),(1270,2951812344557387202574),(1271,1878064824006230098),(1272,8590147601),(1273,34760602292582301121052759),(1275,70374582853646),(1276,9335174027361318961352),(1277,999920078252826699),(1278,8892402629447505019053),(1279,68723839295536),(1281,12549775387),(1282,999917328870269063),(1283,8781713157805590683853),(1284,139103053611165),(1286,73148203422957272563351750),(1287,1085494518957662409),(1288,9187550532427432255689),(1289,1085498367919333575),(1290,1085498367919333552),(1291,8892402627796627103889),(1292,1121529913046163637),(1293,1094503917571096749),(1294,1139544311555875029),(1295,1139544311555596466),(1296,8781713157805120503947),(1297,1085496717980950733),(1298,999917324843294791),(1299,1630361895557636173),(1300,9335052420824926757018),(1301,15973703895),(1302,8966104026352293486731),(1303,10134610048),(1304,1071983720075436198),(1305,9335146996966924705946),(1306,120409074057373),(1307,1080994218401956011),(1308,9335147005764091469994),(1309,8523395679932774531207),(1310,5132051341429416913487285288861900),(1311,1139543212648243401),(1312,170436315242518),(1313,1139544311555645621),(1314,9335169526511544615112),(1315,102816082534539),(1316,129205166907531),(1317,47832447205390),(1318,129205167038618),(1319,8929224050653896777929),(1320,1058442681200550027),(1321,139104395952333),(1322,599233709365916789913845137612),(1323,1504311684130103310),(1324,75264524673627467636146349),(1325,136903762043084),(1326,139103993299117),(1327,1139541013624946888),(1328,1441222257891876923),(1329,139104932823221),(1330,134702188298408),(1331,1089973926376145066),(1332,1090000867967975594),(1333,981896331747737756),(1334,576524531696156754),(1335,842273746773524627),(1336,9335147008513474568369),(1337,102816619602074),(1338,10402922518),(1339,1121528814340243625),(1340,1139547611097555113),(1342,133603213615274),(1344,129205167079597),(1345,1094503914618151085),(1346,1139544862251368629),(1347,8892393620597372199057),(1348,157233853972505),(1349,1067475172176052429),(1350,9335174031209609765079),(1351,1441220608355999797),(1352,8191340771957957787802),(1353,1121529911972421813),(1354,626472622208528154501192302766),(1355,139104933011692),(1356,139104597450925),(1357,76473745663681218024734920),(1358,76473745663681217957617864),(1359,1062978718233084003),(1360,9187573052624927908041),(1361,819738705199775883),(1362,19194404878),(1363,139104597401773),(1364,119859250946183),(1365,9335169523761758757043),(1367,1842034374364004401),(1368,157236001693710),(1369,121510599155912),(1370,139104597270685),(1371,8966117537701804040339),(1372,1121529913046376658),(1373,1121529913046393045),(1374,1085497268072095913),(1375,1094477525197996179),(1376,4929207435329477451757677033472174),(1377,17531416866987303042629638),(1378,13355924648406880313355),(1379,74962256325246109492125894),(1380,76473708765688922161709228),(1381,1094477524124123270),(1382,1396163716931960857),(1383,9335174027911947329752),(1384,70730204047610645324718139),(1385,30239925411854),(1386,139104530301109),(1387,2974031),(1389,1139544862251368625),(1390,1630397080600928354),(1391,1932094823784398907),(1392,102816082509963),(1393,981887535050621074),(1394,1288077326143430681),(1396,9150670557278186627245),(1397,224854087524358),(1398,1747432393037717551),(1399,222657211752454),(1400,1441222253865295925),(1401,1819489987075645487),(1402,120409073991837),(1403,133605831155925),(1405,129205167055002),(1406,8892402596458196713614),(1407,981904030141407378),(1408,999920078253801619),(1409,8781695141208057569449),(1410,8670987650769452613770),(1411,133603213394067),(1412,139102986313901),(1414,1040428282691272873),(1415,12550750355),(1416,157236269916174),(1417,136903762042904),(1418,9335052420824927109274),(1419,1896072624640639014),(1420,1139543212648317130),(1421,13356577678601401155658),(1423,114912589840528),(1424,8966135548799832473746),(1425,76473708752175372957081754),(1426,8486502191235264069766),(1427,69521425968616432762773638),(1428,1094498968963571890),(1429,1094498968963571893),(1430,73450582456316567458594962),(1431,16175055023),(1432,8892402627794479456427),(1433,71939609680754869359984774),(1434,128654537875499),(1435,136355549855849),(1436,128655343083563),(1437,1135039063399309484),(1438,1040449725651321031),(1439,13873068499916429254744),(1440,31131758528153741401669642),(1441,981835301805056022),(1442,1139544860774793372),(1443,1121523315976691881),(1444,111829918476942290041921591),(1445,576487143736950822),(1446,1396179110363324454),(1447,1049460773398061206),(1448,1071983720074961031),(1449,15532735039543343734888),(1450,1139547611231699154),(1451,73148203427459771806474379),(1452,126456051392551),(1453,134154512908402),(1454,139102986543277),(1455,13355960682153648021546),(1456,9335174031210079281335),(1457,9187564047075276095689),(1458,1504258906229702670),(1459,1657386792259166225),(1460,4722830383870988599310),(1461,8590319638),(1462,70372435550233),(1463,463919145969459214),(1464,175929444278319),(1466,450662766373457300218016481330),(1467,133055739748507),(1468,1139547061408850093),(1469,1139547061408858292),(1470,842272098110234792),(1471,9298276039463032807607),(1472,1085464278964977830),(1473,8781690634858845749382),(1474,8966189605742276296870),(1475,8966189605742343676070),(1476,9298276039463032750258),(1477,130853629149353),(1478,1071983720075149383),(1479,9335169527057608974507),(1480,9335151511013455913098),(1481,71937949244090909535092874),(1482,9335169526511208620205),(1483,1139539913509036205),(1484,102816082665626),(1485,15772401839),(1486,12550840490),(1488,1085494518353567920),(1489,100617462005910),(1490,1139543212648366256),(1491,1504261105521393678),(1492,73450730043779953600913542),(1493,9298253517067185266906),(1494,8634076146023963771018),(1495,968374537145409671),(1496,8670987648018593210506),(1497,1089998668676251814),(1498,1089973926375932050),(1500,16175194339),(1501,102816216883354),(1502,1139544862251368620),(1503,76473561182699992212930731),(1504,8781708649256550097071),(1505,1071985916481233065),(1506,67103352950441142543122578),(1507,8781442908838773792903),(1508,6494042137350181625991),(1509,15906709713),(1510,1071953480082710663),(1511,1004399485672153223),(1512,1053912687723634770),(1513,139104060317896),(1514,9335137998015349399721),(1515,1085496717980590253),(1516,1103484724587069579),(1517,1067475718978773158),(1518,133605830058035),(1519,1071985366658310313),(1520,21543215118),(1521,139104396075228),(1522,5132056293794258397812073830940828),(1523,1121528814205984944),(1524,74962293209714411527602344),(1525,139104932954293),(1526,139104597450987),(1527,576520133112774698),(1528,23112704508907111558495007633233518647171171664046),(1529,1558304301117038618),(1530,132505379938449),(1531,4908912643605202259445476209877192),(1532,13355929156955920621615),(1533,1094503917571219657),(1534,4722848400468722704410),(1536,16913465473),(1537,9150404799260976144438),(1538,117657945710681),(1539,136349643120727),(1540,8781492451183856763022),(1541,136353804386393),(1542,8597218688323234226386),(1543,842270998598467723),(1544,76171514199768713148104873),(1545,1040430481714544807),(1546,8634098642579275219111),(1547,1085473625149415592),(1548,74962293209714411527741620),(1549,73146875099735434166681735),(1550,13208386729564038815782),(1551,71939831077705953421156518),(1552,1094498968694833299),(1553,13208337187767973240879),(1554,1071953480082636839),(1555,119860794843274),(1556,8486502191231237406803),(1557,1094498968694874259),(1558,74962293209700666021634215),(1559,71939794188743396533059756),(1560,9664602193),(1561,76171182144862937689759914),(1562,9150639029324163661929),(1563,1630361895557619754),(1564,5132051341127333068551268915929262),(1565,981870491076845706),(1566,121506437988496),(1568,102815746875531),(1569,102816619511975),(1570,1053945129088696492),(1571,1090000867967975467),(1572,139104395952301),(1573,1139547061408899245),(1574,130304678707373),(1575,1071985919098855629),(1576,56524034368044644707819659),(1577,842273747646120104),(1578,9298249016208954138736),(1579,1080990361923018823),(1580,129205167063215),(1581,8966171584196203208917),(1582,1099011914909573335),(1583,1094495120471548039),(1584,8670969634171383144587),(1585,73450766923757856256327884),(1586,9335169523209788121261),(1587,8154424767462272884882),(1588,70730720759141332610760839),(1589,76473708779200820958544044),(1590,995407130629849244),(1591,76473708765688922161709233),(1592,1396179110363324438),(1593,136901480054956),(1594,16711606444),(1595,70373710807054),(1596,3039360),(1597,576524531696025650),(1598,10552618593926716547119),(1599,102816082665619),(1600,106115154477228),(1601,9335137999664952443056),(1602,119857236893723),(1603,1288149350664855566),(1604,1292596872448065586),(1605,14630608971),(1606,139101979648157),(1607,5111783787106347402141422176354478),(1608,66528037314607),(1609,72846340961487379959759016),(1610,76473450493254742402875596),(1611,1094495120403939478),(1612,1094502817254269129),(1614,183623408468015),(1615,170430141227046),(1616,1288061932712206361),(1617,8781447412438468468878),(1618,11806492730053185994799),(1619,11437247068317056942099),(1620,1004403333962997902),(1621,118207768879242),(1622,134703060787329),(1623,19193520150),(1624,10200997911),(1625,222654258888719),(1626,122610243788823),(1627,175932330451009),(1628,109412398870107956040917039),(1629,837769598330101899),(1630,8781492452833191387306),(1631,131957099831405),(1632,1099011913835569335),(1634,104581381609640741120475162),(1635,8744797145060078903469),(1636,8781442908838773768327),(1637,1630397080600928330),(1638,1053912687723634714),(1639,98967926202513),(1641,102816284008587),(1643,1914089222441812010),(1644,8523413698179507732623),(1645,213858971246598),(1646,5111783787106347402141972267663531),(1648,9187573055923462774873),(1649,576510784109502514),(1650,8966135553199758000274),(1651,1035927981732978822),(1652,1071953480082833423),(1653,4827792911429812183138106617438374),(1655,9335137998015349260457),(1656,9335137999660925690013),(1657,8120705072),(1658,9335137998564568555696),(1659,1049465169229701263),(1660,11678179456),(1661,91276150149420264703877134),(1662,76473229064760865743806621),(1663,139104933011676),(1664,4722884429816101527578),(1665,11879317569),(1666,1139543209359564969),(1667,1693419988130340967),(1668,1139543212849725616),(1669,481935743770640398),(1670,1932076679426187289),(1671,157233853874183),(1672,13356465085861937504303),(1673,7261399777570449922909246547361830),(1674,8892402621749917253808),(1675,1067482319538315442),(1676,15705260107),(1677,1085497268072161446),(1678,139104597270728),(1679,950361788171845811),(1680,4206317070396749398031),(1681,139104530170069),(1682,1085497268340654256),(1683,1139543212648169648),(1685,1071985917487882413),(1686,9187564047073665196177),(1688,1085473075192242328),(1689,16980476085),(1690,9335137999664952516784),(1691,626472924403067052012930293960),(1692,1139547611030438069),(1693,157236270161967),(1695,13872496542763753201729),(1696,70374851567663),(1697,9335169496821240537242),(1698,216198623187353617),(1699,157785757507622),(1700,16107184253),(1703,21542158350),(1704,70373106638865),(1705,130845172359183),(1706,34456525915544701768908806),(1708,1441222253865148433),(1709,13208332681419566800943),(1710,15532622434706970304559),(1711,102815948292142),(1712,170977212579878),(1713,11677990938),(1714,1094503914618151065),(1715,1425423),(1716,121508585685149),(1717,9335115473419337425074),(1718,166029477404714),(1719,10537345040),(1720,47832447205423),(1721,157236001628185),(1722,8781474434036165386382),(1723,1139543762806513837),(1724,1121530462130831532),(1725,1080943082922696719),(1726,1139543211641569480),(1727,1139543211104600221),(1728,133603213615258),(1729,599233708074473546525510582444),(1730,157234122432526),(1731,9187564045974891733137),(1732,76473450479738993033724076),(1733,183623811121199),(1734,4722659249833927589905),(1735,111829881506892948957519927),(1736,9335169514413695025309),(1737,136900741759129),(1738,8892402614602017669289),(1739,9298276039463033053394),(1740,200662080110598),(1741,10134487087),(1742,1099011914909302966),(1743,9003105606937009897652),(1744,29059407886),(1745,216198623455821838),(1746,11437823592292419944470),(1747,73448995856160250357997706),(1749,98967926169768),(1750,128105185681579),(1751,1085473625149415596),(1752,157244793782286),(1753,12953510060),(1754,1135026965348057115),(1756,9298212957725321977899),(1757,414381199000559638),(1758,42041866005990771028660504276531085462),(1759,576527280341049432),(1760,1058467421017710749),(1762,76171219038350535688724649),(1764,76171477315283363783172269),(1765,981886983817609243),(1766,7505115548279785466268318564147250),(1768,1058448728246075526),(1769,121508585619613),(1770,896339318646545811890508259356),(1772,7505115550093248009750285254524978),(1773,130304208887976),(1774,73148203436467520950984854),(1779,106113408557071),(1780,138553297944777),(1781,9335151501116777848988),(1782,157244792987695),(1784,69521204589670402100715667),(1785,8486484144393913065499),(1786,8670811988390934077609),(1787,842273747645841542),(1788,138554706436184),(1790,74962256293718160435437736),(1791,1179663),(1792,16175054894),(1793,8892402596457726746766),(1794,1062978719843737770),(1795,131953073455153),(1796,8892402629446767059117),(1797,5132063721434457185073231388139673),(1799,1085496717645291713),(1800,30239120113686),(1801,1085494517279613073),(1802,1139543212648112304),(1803,626471110792954175489398464668),(1805,616567893005273939377871536278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570574,get4 s2570574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba41dc85051321 0x118417580fd0882 0x1d1464886a88e73 0x20ec37b85ff053a) (w 0x1ce439982550786 0x1cf44ac88730bbe 0x127a354c6b51802 0x13040b281a7153e)) (q (w 0x1d7c3b387370eaa 0x1bdc37186a90ec6 0xe3c1c287331802 0x37a447786b508f2) (w 0xbec2af80231756 0x29c1b0826c8d53 0x20dc2208443001a 0x159c18382eb01fa))) (q (q (w 0x1e1c3ae831304aa 0x1f2c38888730cc6 0x1aa40238c0112b2 0x11f409d84610e66) (w 0x8c5d582fb11de 0x263c3d1890a84db 0x1f0c30187330282 0x157c6008361827e)) (q (w 0x11f413680231756 0xfdc660426d85f6 0x35a423e42fb87de 0x9b6477826d04f2) (w 0x25bc26a83b91339 0x5943a14441906a 0x10cc47a44d58f16 0x1ccc41a84610882)))) (q (q (q (w 0x25bc2ba84e28883 0x9b441084408abf 0x1ad423c88ef09ce 0x11060118de91756) (w 0x1e0448581410f45 0x1ce66a487868d53 0x2e6c41087330d52 0x8c5d5847d0882)) (q (w 0xfdc48987c48883 0x1aa6273847914b6 0x1d5639e8b6d0e2d 0xfdc5498913059d) (w 0x18fc6b6479f87de 0x69c37382150bb6 0x1f161c783850a16 0x11e23dbc2750f6d))) (q (q (w 0x1e7e41a879f0f8a 0x2a4c1298d8702b1 0x1e942048529071e 0x1e7c2ee8ab314b6) (w 0x11f435480470e66 0x11042ee874d1bd2 0x94e09d802304da 0x11e452d83f709c5)) (q (w 0x20d43aa46a99bd2 0x1aa427380470e66 0x9b409d874d04a6 0x4ee22080231756) (w 0xfbc1fb8a931af1 0x36ba129ce0f08f2 0x1e942048d151526 0x94e2ee8dc104a6))))) (q (q (q (q (w 0x1ce435484e706c1 0x110409d88ef04a6 0x8c5d5826d08fa 0x94e29c8e088277) (w 0x3744286436198ea 0xdd42af8ab701ca 0x272c28287f08883 0xe3c6f485df0882)) (q (w 0x11e41b084e7070a 0x9b45d5813b05f6 0x14a463a43618046 0x11e41c283610bba) (w 0x8c13688ef05f6 0x2b02011c7710276 0x2104657413b97f6 0x195405e8a4084db))) (q (q (w 0xee42ed88ed0b0e 0x30da1b0c4610d9a 0x234c24383eb034e 0x1b341dc83c30afa) (w 0x1ca44df877e87d7 0x11843b888850883 0x1106220877088f3 0x9b223ece170045)) (q (w 0x594482455f8186 0x2dc43be87ad0cce 0x1aa63c087850ccf 0x1ccc343873d110a) (w 0x8c35a8b9b08f6 0x1d56493847908fa 0xedc1b7824301d5 0x3ae28f86f910da)))) (q (q (q (w 0x11ec0758047028d 0x8c2ee89270d0e 0xc2e185831681d7 0x2f43f5869f0831) (w 0x192c14e829f02b6 0x9540e5830b0cc6 0x11ec1f7899507e6 0x1774493802309ce)) (q (w 0x192c35487328c97 0x1d54075873d110a 0x1d7423c847d11de 0x1e14648878081d7) (w 0x21dc39989b308f3 0x1dc41b0877e8c97 0x11dc249888506c3 0x1cf4325802301d6))) (q (q (w 0x123c35588b88c97 0x17e417786a504aa 0xc9c01d81cf0232 0x10c4487841b0016) (w 0x324476871d07ae 0x9b405e80c3019e 0x159c333878b02ca 0x4ec3c2873d09d2)) (q (w 0x192c51e8b9b0e66 0x2824442847508ee 0x1d7401180eb11de 0x6f45ed8a388077) (w 0x133c26b81a902b2 0x4540c0839118d2 0x4ee2af87168233 0x26f410a85b910a9)))))) (q (q (q (q (q (w 0x192e30d86be8863 0x1ccc023843108f1 0x1dc2218c8850232 0x2f3c20c83b917a2) (w 0x2e540ac823d112e 0x124c52185dd08c2 0x16243ec44798662 0x1e043d683eb0f96)) (q (w 0x22143b8877f0f0a 0x199e042802e87d7 0x454442847907d5 0xec2ee8a090862) (w 0x118447780eb0046 0x11e60b2855e87d7 0x1c422afc7890e36 0x1a1e44286cd17ba))) (q (q (w 0x1a1c3b984790e29 0x1d0223cc4930abe 0x11c23c873b0d0e 0x10c424983eb0e66) (w 0x23bc01d8a0908c2 0xc5a1f5c02301d6 0x654109806f1a9e 0x85407e827502b2)) (q (w 0x72c4c082ed05d2 0x135c0ac4431910a 0xcbc24887bb1486 0x198c3df8d6c88f3) (w 0x8540d3831709af 0x177428f8e150a16 0x157c354873c8abf 0xdbc218873308f2)))) (q (q (q (w 0x11dc1f58a4919fa 0xec50485dd110a 0x1d7401180eb11de 0x724412800a8077) (w 0xf5c2bc82e905d6 0x25bc07d843a81d7 0x21dc35a8b4501d6 0x2ef2075c02311de)) (q (w 0xe3c60c43eb913e 0x1514521847b0716 0x8c2ef84930d6a 0x110644084408863) (w 0x118407584311366 0x3ae49388ef0076 0x10c628284f71471 0x11e61eb857915c5))) (q (q (w 0x11e44b788390875 0xe3c1c2850d038a 0x2874493847b168a 0x177c075847d0862) (w 0x3ae011803b11de 0x39c1a888eb0971 0x15dc2bc8dbd10ea 0xfac0948b0705d6)) (q (w 0x4fc4d9832f0bbe 0x59409d43519412 0x1ccc1f5c77d0e7a 0x3ac1a88b2f09ef) (w 0x1416011803b11de 0x141444083610e79 0x3ac1a8849308ee 0xd4647780230076))))) (q (q (q (q (w 0x18543708b370b65 0x2f431d8caf0e8a 0x15f4476841f0b12 0x2c8c04081a710ea) (w 0x220409482ed05d6 0x2e6c41084310e66 0x11dc09f83510a7e 0x23bc01d85df01d6)) (q (w 0x2046d840eb8046 0x1ccc6c586810c36 0xe8c04a83270422 0x13440cb8a170976) (w 0x11ec4ca827502b2 0x227c0a283190dce 0xec23084410bba 0xd46075802311de))) (q (q (w 0x11ec1c589ad0881 0x11841a88493143a 0x3ac49385dd0046 0xd864f4883886a3) (w 0x21741b044318482 0xd4402384310352 0x177401188ef0076 0x2b4c38b41a981d6)) (q (w 0x332412a806f0e7a 0x2e5452181591ad2 0x45408c82410926 0x6a450480eb0bba) (w 0x46601188ef0076 0x2fc46ed824d1741 0x9d42bb857b0ba6 0x283c0948d6905da)))) (q (q (q (w 0x3ac08c873307d6 0x23bc01d81a91412 0x22043f741198046 0x4fc01d81a90232) (w 0x217208cc03b0352 0x72c174898104ea 0x1ecc4b241a98bba 0x2b8c21d882507ae)) (q (w 0x2621a8c99505d6 0x142c027838f0762 0xbb453581250092 0x13fc2e94361924e) (w 0x313c23d43b18aee 0x6841b043eb943a 0xec40a288cf048a 0xd4413a827d0aee))) (q (q (w 0x11c2ee83eb124e 0x249c23e8a450352 0x3ac01188ef0076 0x9d432b41a98232) (w 0x9160e582e91302 0xd4652184ff1a65 0x10441ab8199005d 0x26642e7857d0812)) (q (w 0xbb41da80890762 0xcc401981290282 0x35a413a87fd02b2 0x292434d8a0908ee) (w 0x4640d48cfd048a 0x23bc01d80eb0bba 0x272438240338046 0x1dc4394877f0f02))))))) (q (q (q (q (q (q (w 0x166435a8b448077 0x3ae49380230066 0x10cc0758deb10fd 0x8c0198599028e) (w 0x2a5c0f6898081d7 0x11c4898159037a 0x17740a38433058a 0xcc2cc88ef01d6)) (q (w 0x209407340eb8046 0x2d1427183ef1c36 0x376c1768b0f124e 0x296c48982c30596) (w 0x3ac0eb85d3071e 0x8c019859911de 0x46607a8b4e81d7 0x4642ee8981008d))) (q (q (w 0x2b6c51b849311fe 0x296c2e084d309b2 0x4a417741198b32 0x149c27f815904ea) (w 0x11dc26f811909f6 0x374a08cca090b32 0x137c08c82c31bb6 0x16640758a971412)) (q (w 0xce01188ef0066 0x30ac4e886fd0fe1 0x4662ef8bb901d7 0x6a64e880550fe1) (w 0xbbe3fb82458016 0x9121b0c03311de 0x9e41b08545175e 0xcc47781190bbe)))) (q (q (q (w 0x274c2568b248233 0x8141eb80d91856 0x177c08c80070012 0x34cc0ac41198066) (w 0xb4a1d8c23706c3 0x13441d880471a66 0xbec37389ad0ab6 0xec61c7838b0bba)) (q (w 0x2b2c4e280e30249 0x1fdc7058d330352 0xfae17d847b071e 0xec41f5849301d5) (w 0x8c08c892708f6 0x3ae01988ef05f6 0x74c47d8047121d 0x1fc40d48baf064a))) (q (q (w 0xbec0758477109a 0xcc01188ef04f2 0xdd4072824481d7 0x139c30582050876) (w 0xbec4938e1708f6 0x23bc07580231506 0x4a44e841198066 0x46601988ef0232)) (q (w 0x245c48381770735 0x142c69981cf02b2 0x11ec1c7838509ce 0xcc54182fb1c2e) (w 0xb4a102c5dd0046 0x241c6b2817706a2 0x81442687f101ca 0x8c07588ef0232))))) (q (q (q (q (w 0x10ec20c40eb8066 0x29bc15b84930962 0x2b8c23c80e31856 0xbec13c8b45124e) (w 0x9e401180eb1ad2 0x30e208cc03311de 0x72c2ef882112fa 0x8120bbc27905d2)) (q (w 0x9e408c81771ad2 0xcc01180eb11de 0x33041eb82ee81d7 0x2a0c63a41198b32) (w 0x23bc5b081190926 0x8e011803301d6 0x8c4b786b517ed 0x2ebc071800a8067))) (q (q (w 0x95430340eb855a 0x56208cc17f055a 0x5de2ee8b8b173a 0x1cca102cc090e65) (w 0x1a3c2024245841e 0xbee30d813885df 0x2a6a1a8c24714b1 0xe821bac5991052)) (q (w 0x35521cdc32b0cf6 0x166c48943b180fe 0x10c6421840687d7 0x11063b68a4b0e7d) (w 0x1d2c3a889a30e41 0x11f6012818a88f3 0x12b65c08cf7041d 0x139e20b87b31789)))) (q (q (q (w 0x2df2282c2c314cd 0x143616485050586 0xe7a2afc9ef0c25 0xa54167465793ce) (w 0x1a1e09681468cf7 0x4b234dc4330295 0x120c593469f83de 0x1aa629e8afc8d4b)) (q (w 0x1c4355c7f50271 0xf9405286708d6b 0x1be629d893a8dcf 0x1be237ec5a31305) (w 0xc5a388c99f03da 0x26c09a471b8cda 0x4ca04dc0bf01e2 0xd64623473f81fa))) (q (q (w 0x11a23a2c39d03fa 0x11c2ef44698d3a 0x1d56042814a8d3b 0x11123b6c08313b1) (w 0x47c242479f90e6 0x17740c1802a8f7f 0x1f162e988348057 0x118442c86bb0ee1)) (q (w 0x175c39987290efe 0x79411b8c8d070e 0x16640ac8325092a 0x136c3e285a50b46) (w 0x15844cf855b16c6 0x1e0441a88850bba 0x27e235dc75d0bd6 0x174a1d6c3af075a)))))) (q (q (q (q (q (w 0x29da3ecc835195a 0x1fbe2f587810bba 0x8dc3fac0470295 0x2fd43ec87ef02b2) (w 0x1aec44288350b46 0x34d43ae85eb0f02 0x1aec2f587810bba 0x20d42e9875d106a)) (q (w 0x1bc04082048d77 0x1e942ea42058bba 0x1d742f5878112ce 0x1f6644286bb106a) (w 0x1d3446b8add14cd 0x2b4c09c82630c26 0x1cf43c180730186 0xb343be87170912))) (q (q (w 0x1c141a284b3057a 0x2fd41928783092e 0x16942d1859902b2 0x22142ee85590fb2) (w 0x1dfc295852d0a22 0x1d742f587810a3e 0x158a3ecc8350d76 0x1fbe2ee84db0336)) (q (w 0x2a22409c2cd1b25 0x1ca4447893f0d2a 0x216450484610ee2 0xacc26c85d50e7a) (w 0x40c4a946958b82 0x1d343c1882984c6 0x111c39482eb0b02 0x175439e84730896)))) (q (q (q (w 0x221441a82910566 0x296c3b58485195a 0x147c3bf8cad0d2a 0x14b429588130e2e) (w 0x20d435d85eb0f02 0x56234ac75d110a 0x14b43ec86950fde 0x1aec3ae85eb0f02)) (q (w 0x2b9234ac885106a 0x212414f46bb8c36 0x1f6625d8255064e 0x1e523f7c3c10889) (w 0x366428e48438912 0x215634a85de9093 0x21b611b8b310d51 0x21d6039887d1351))) (q (q (w 0x21f62e08cad02b1 0x21fe3c085eb0eb9 0x1dfc3c181fb0e79 0x2e7453341fb8efa) (w 0x22f62eb88349173 0x7ea467c9550e2d 0x6b442448eb98ea 0x166436e41b5836a)) (q (w 0x20d43b889f30f06 0x1b763b58885083e 0x295202cc05916ad 0x2052477c5990b9e) (w 0xa4405b8159057a 0x221441a886f0afa 0x151c44285b111d6 0x1ccc5dc85390a76))))) (q (q (q (q (w 0x23ae3a6887f0a7a 0x299a02cc0591721 0x14b402c8b9d18e6 0x221443f853911de) (w 0x2dd202cc695106a 0x15f44a682550772 0x23bc475805910de 0x107c41a86950a5a)) (q (w 0x14f45dc8539110a 0x14ec3be876b0656 0x322409b405990fe 0x1f12475c25501fa) (w 0x16444288f58b7e 0xc7c190842f0dba 0x14ec3be8bb9110a 0x21fc42a85390efe))) (q (q (w 0x23fe2df888480b3 0xc9436e83f307d9 0x23fc3e2852b14b6 0x221441a869500b2) (w 0x1dfc29d877d1772 0x16643f88550a72 0x221402c851111e9 0x15b43f386d880b3)) (q (w 0xee407e85890912 0x115c54885d10efe 0xe3458f86951446 0xedc54d87830766) (w 0xfb6442883510fe 0x8021f9c38d0bad 0x98c41f46dd905a 0x129625284928f8b)))) (q (q (q (w 0x1702416c0c510e9 0x21564c1883f981a 0x21d6295851f1255 0x1df42c484890da5) (w 0xc841ef8a0f0b82 0x125c3c1877f0a22 0xd64442805910f2 0x147c29583710012)) (q (w 0x1642e043df906a 0x20d423785d68da7 0x168c5fb83da91eb 0x32541c288bc87b7) (w 0x22f641a85390a0e 0x2c541ac80fd1325 0x20470048ff88ae 0x1592485c87f0d2a))) (q (q (w 0x93c43e4931959e 0xc9426c89310492 0x21fc442846f08d6 0x24c243ec83500b2) (w 0x11ac19284d90f5e 0x16443f888508de 0x1d323d7c87d106a 0x21fc2a38a6703f6)) (q (w 0x1c920fdc8850b62 0x1b8c30184a30e1a 0x18f405e81030da2 0x1ad46d186370c72) (w 0x16434a81b10ff6 0xbb2251c4891216 0x128c3a682e911d6 0x2a642c481fb057e)))))))) (q (q (q (q (q (q (q (w 0x12243d7815703ca 0x1a5439989b30efa 0x1dfc3c184731216 0x24c410a88791036) (w 0x11bc235832509b2 0x1c1402c887f110a 0x2d8a0fdc83510fa 0x13640fd853d159e)) (q (w 0x21fc237846b064a 0x7ee41a888500b2 0x2f406988050ed5 0x9b634a816504da) (w 0x26a2251c32b1059 0x105405e83b90abe 0x1c5c251876b0836 0x1224136873d057e))) (q (q (w 0x1dfc29e877d0e66 0x1a5470a855d17ce 0xd1441a88790f06 0xebc38285c10b12) (w 0x221443f84d90746 0x155c2ef426d80b2 0x7ec2e085cf04da 0x11bc235832509b2)) (q (w 0x221443f80590d2a 0x208452a41fb906a 0x1a5418f832106ea 0x16444281fb106a) (w 0x23d4192426d90fe 0x17040ac85a30a5a 0x221415e88350566 0xfb21bac87f00b2)))) (q (q (q (w 0x15643be8495075a 0x23fc54e8375099a 0x242c442887f04da 0xe8c41a81fb0d2a) (w 0x260c2cc88da875b 0xd643be8b0108ae 0x185c415839d16ca 0xe8c1d6873d1562)) (q (w 0x221443f80590d2a 0xfec0fd88351216 0x206c29588ee875b 0x260c37e84cd133e) (w 0x101c4fd83a087db 0x185430b868b1056 0x26c2251cab101a6 0x115c58a835901fa))) (q (q (w 0x156628f8d368aaf 0xd643568da108b5 0x1dfc244839b093a 0x2a743c184950ab2) (w 0x9b41ba84bf0aae 0x1df419584a30e7a 0x1641fd83ad07da 0x1a54485888510fe)) (q (w 0xe82136c83503f6 0x106c22d832706b2 0x4e409b80bd01fa 0x1b6436a861b1056) (w 0x122458c877e86eb 0x15b424389b30efa 0xe6e43f88350d2a 0xe6a1d6c5d51069))))) (q (q (q (q (w 0x21d419283b907be 0x1e0c2de85d70a56 0xeb42c485a30b32 0x164136876b06ea) (w 0x1a54485888510fe 0x1cf20fdc83503f6 0x221415e890b1562 0xe8c40d8d1884db)) (q (w 0x185c4158b650742 0x242c41a832b04da 0x221443f84db03f6 0x25e453c849684db) (w 0xdd626d88790a76 0xdd43b5826d0ef9 0x20d402c887f110a 0x4e443d83a084db))) (q (q (w 0x1cf43bf80c306be 0x283438b83270ee2 0x29e448985a3059a 0x7ec485869504da) (w 0x21fc26d8879057a 0x9b641a888500b2 0x17521bacc4902b1 0x20d41ba8835195a)) (q (w 0x1daa1bac26d10fe 0x22121cdc3c1141a 0x2fb43bf43ad8da6 0x1364504888f1a16) (w 0x221443f8835075a 0x11840fd87711216 0x342c3bf43ad86ea 0x2824192888f04a6)))) (q (q (q (w 0x7ec3b8890b10fe 0x5641ba85a308c2 0x20d444283ad0b4a 0xe6c4a543df84da) (w 0x284c695848706b2 0x1a5429c8ba5117a 0x11840fd877100b2 0xdd42e785a30b12)) (q (w 0x1e0c13685a502b2 0x136441a83ad0b32 0xe6e43f888507be 0x1dac5278bbb1261) (w 0x1df4244894b0782 0x162402c86951366 0x1e0c13685a502b2 0x166443f83df09b2))) (q (q (w 0xd7c4428835075a 0x342c088874d01fa 0xdd4230839b0efe 0x1660fd87711216) (w 0x1d743a686c70e51 0x147c5e941fb80b2 0x141c1c1899884db 0x14f411b89e886eb)) (q (w 0x14b412985d68707 0xe6e63c856e84a7 0x25721d6c19f09c1 0x7044d243df88ca) (w 0x177442e821087db 0x155e34784068947 0xe822acc0590f85 0x4ce33f813307fe)))))) (q (q (q (q (q (w 0x304439842913a9 0x4144a78959123e 0x24041e143ff88ca 0x134429d85628abf) (w 0x6f411989808b9f 0x192e32589368c7b 0x257a33dc67b0b81 0xa82289c5130bc6)) (q (w 0x135c5b8469583f2 0x7b462c44d78446 0x1c362c48bbc8da7 0x11f6107847d0419) (w 0x1fca392c0b70505 0x2e3c45c47af8bd6 0x201604f85f68fe7 0x34fa2fbc2890bed))) (q (q (w 0x12245f7482d8b12 0x22b428f86ee906b 0x157a377cd33173a 0x2cc633455f86be) (w 0x159243ac2eb0b0e 0x2d41ee487d97ea 0x8021eec3ef089a 0x1bc09b487f9166)) (q (w 0x440d688b0910b 0x253c09b82e3007e 0x256441887c30c06 0xe9c1d28678807f) (w 0x22f60cd8daa835b 0x3c0f0828b1161 0xc5c04d80f10322 0x1bb2007c13901e6)))) (q (q (q (w 0x162c37a409b85f2 0x3ce2488b0481e3 0x48e22b812308b1 0x6f40ac82951779) (w 0x6460b88c430396 0x310a145c17d11d1 0x31544174457837a 0xacc3b180ed0f36)) (q (w 0x1cbc3ce82af052a 0x2c08f877708ca 0x115c629815910c6 0x1cbc0c8879d02e2) (w 0x6460be828b106e 0xd7c3b786990fdd 0x4843bb83e10f86 0x1504474879101fa))) (q (q (w 0x1448387990a86 0xa2e0c886270012 0xa2c109804f11d1 0xa2e0c881c9000a) (w 0x16442e8c5105d9 0x644156826f0516 0x18f4640428b8392 0x220400043e18bba)) (q (w 0xf8615c826f07c2 0x31bc37b88a31bb1 0x1e9c31a89a088af 0x83410a83170cc6) (w 0x3024042870900b2 0x9dc005826f0322 0x11661f087630516 0x15bc146837b0b29))))) (q (q (q (q (w 0xc4c27884f50b86 0x234c1138dcd0912 0x26f43c588a30cda 0x63437b85db0786) (w 0x1e4424b8c5316a2 0x11640d381cb037a 0x1e6460480850e12 0x9dc005826f04aa)) (q (w 0xf843b180590516 0x89e0c889070f36 0x228c6ec826f1591 0x150c1f080590dee) (w 0x64448382270a82 0x2214105445984aa 0x6f4176845701fa 0x15043e1860308b2))) (q (q (w 0x64448382270a86 0xf8402c826f04aa 0xbb40af8708844f 0x26f410a820b010a) (w 0x1d8c02c87c30c06 0xaf40ac81bd07c2 0x9dc005826f044e 0x64415681910516)) (q (w 0x3e007831282bf 0xf430686030cc6 0x1f243e187cb129e 0x3aa0c8c76300b2) (w 0x1bc3b7820b0392 0x2f40c887c9084a 0x66c0af82a70552 0x1c743cd82b500b2)))) (q (q (q (w 0x2e72113c60b02b2 0x10940c8428b8392 0xabc14580eb0ede 0xaa405e879b044e) (w 0x182c38e815f054e 0x6f4174419198ea 0x57c1538191044f 0x64602c895882bf)) (q (w 0xa2e393898b0e41 0x2202154c13f0e2d 0xf8602c8c011aee 0x1d740fd82f70fa1) (w 0x25aa212c72905aa 0x11cc0a2445784c6 0x8cc0de8cbc88b3 0xbcc0a844658bba))) (q (q (w 0x1e448185f905c2 0x253c09b80c9019e 0x1642ed86050c36 0xbcc2fa4635861e) (w 0x19bc097830105c2 0x1642ed86051206 0x1644de4301861e 0x78401f46ed861e)) (q (w 0x3243768635029e 0x1642ed861b026a 0xb5c189403f861e 0xc3c02c818f053a) (w 0x47c4918bac829f 0x11cc080418f8012 0x18d60d389ec8203 0x150410781950fd5))))))) (q (q (q (q (q (q (w 0x10c455846f58396 0x1e9468a443181a6 0x1c9e2a08bc08e13 0x366a1cdc4890735) (w 0x2dbc38b472f80b2 0x1f223b7c77d0ed6 0x1cbc399477791a2 0x1e66446877c8e5f)) (q (w 0x3a652d843501d1 0x153a02fc05f0e59 0x1643ae87811152 0x1dfc68587708a9f) (w 0x21ec64e472d8102 0x30c43c047a5995e 0x20be45f82ec8fa3 0x186242ec5dd039e))) (q (q (w 0x25040a3486381fa 0x9bc15e82bf0572 0x1c6c367854e90f7 0x302c6fc87848a9f) (w 0x9e415c86cf808e 0x163c459488d88ca 0x2fc40185b509e2 0x1b2436f88d30182)) (q (w 0x1eb43e583c3129e 0x1c5c3c0877f0f32 0x14d439987850f06 0xf84288849701fa) (w 0xae42d48b791a86 0x11c0a985dd054a 0x200e13c8d7708ca 0xd6c2f7866918ed)))) (q (q (q (w 0x228c20f8429084e 0x3437b85b7017e 0x1dc4005858b16d6 0x1e143c187870e2e) (w 0x1ca44a08c010102 0x1e1c38b877107fe 0x120c39987850f06 0x9dc13c8255111a)) (q (w 0x1194023815304de 0x200c15c8c01054e 0x9dc1378c8084ef 0x9de062876a84df) (w 0x18ea1ffc1cb1c09 0x11940ac46698102 0x1e0a232c2b5055e 0x200e6e4877d106a))) (q (q (w 0xac24188371135 0x159c07884970d9e 0x7143bf88030f0e 0x36cc17481a705d6) (w 0xae15c826f08ca 0x1e0c5c4848717dd 0x1dfc0d388a90056 0x36cc17481c5055e)) (q (w 0x18ea015c2b904de 0x12c4037841904ee 0x241c465891502b6 0x10ec01b80b50166) (w 0x2b8c61d8145104a 0x167c6b4892708f6 0xc442e98b7b0bae 0x7940f481a710ca))))) (q (q (q (q (w 0xabc17582b70e2e 0x11946d982e9056a 0x241a13bc2b904de 0xc465c484a913c2) (w 0xc443c1858b0fbd 0xac2ae8891097e 0x3f42ee82770f0e 0x36cc17481e503d2)) (q (w 0x9bc15782eb0572 0x9dc600402b856a 0xae43c282b90056 0x8a015c4650e66) (w 0x30b2137c5dd1456 0x9de251820f03d2 0x17b421384290c45 0x1e42af85150f9a))) (q (q (w 0x69c0e087710efe 0x2fc008820f0906 0x2b944a3806f0ed6 0x2fe3a685dd1b0a) (w 0x1f3460284830dd1 0x2fc39481410e0a 0x1e143a687ad0f8e 0x1daa05fc2330e2e)) (q (w 0x1dc4188c48313ee 0x5fc251806f0fd2 0x1e0415b8717017e 0xac3a681571102) (w 0xaa439440bf8572 0x180c3e48d85018a 0xaa6015874d0f86 0x8cc0ab85dd04ed)))) (q (q (q (w 0x30042968cf484ef 0x120c3b582a9084f 0x2fc13b806f0466 0x2f9454c42a98572) (w 0x30041f08cf10a5a 0xd7c4c944298bba 0x1fa43a644658efe 0x1dc413b806f0056)) (q (w 0xae405f82a90852 0x351205fcdb30466 0x37b213bc7050f46 0x1d3404083110f8e) (w 0x220439980470e2e 0xaa601580bf0572 0x36cc12384270bb5 0x1c5c1548d730c36))) (q (q (w 0xae4241876b008e 0x1f0a188c0bf0e66 0x180c64082470852 0xae418887711a76) (w 0xac3a682a90e66 0x2fe157802b817e 0x30ea154cb350e99 0x1cca188c85719a6)) (q (w 0xeac1cf4427846a 0x10a645681588757 0x2d445c944a3832e 0x5fc2a18b83000a) (w 0x1b3e0de89dc8a2b 0x4a463646e9841e 0x1f3617482ed119a 0x1f7e0ac81710dc9)))))) (q (q (q (q (q (w 0x1dea401c89d026d 0xb84221828b0606 0x321c309883110e6 0x3004000428b990a) (w 0x21d4226802285c3 0x246c29685d713a2 0x1d9241ac279135e 0x1643b0875f0736)) (q (w 0x1d960ab8a668737 0x522446c46f14a5 0x14f42b146678cce 0xc842d18d1c913b) (w 0x1e4443e87069197 0x227243ec2230442 0x11bc6ee489d89b6 0x2044088200919b))) (q (q (w 0x167c1e885809023 0x236e05f805891a3 0x1f8a048c53d0121 0x14fc5c347e38906) (w 0x23ae29d8dc491d3 0x2982352c0070d49 0x17ac65248ef8bca 0x25e2a180968bd7)) (q (w 0x243a47ac5431605 0x17a46ac48ff863e 0xffe36983fe9203 0x37c2256c53d0959) (w 0x55c37746d3816e 0xd619080348ddf 0x23322c1c58310e9 0x85443e48758896)))) (q (q (q (w 0x2336568877090fb 0x24121edc5bb07b5 0x16418a45e98bd2 0x15041074315861e) (w 0x179c6df49058396 0x242e29c8c948bcf 0x26a078c5e101e1 0x24029409b8bca)) (q (w 0xd61d7803480a7 0x172a2f0c53b191d 0x55c3f945cb8bc6 0xf6e2cc83da8bc7) (w 0x10c22f2c43318bd 0x1602218c32b00e6 0x1fce17585d507ba 0xba487c121181d))) (q (q (w 0x4c6aa49158112 0x327c4bf8305007a 0x19541898ab112e6 0x33a2009c66d0c36) (w 0x15d420a4923842a 0x13cc35b82009263 0xabc2968c809267 0x175249dc8810bae)) (q (w 0x40158947852a 0x2fc170402b9276 0x2fc597402b8056 0x187432082309277) (w 0x319424988348463 0x2fc000461d9896 0x187464046419102 0x190405f89b305c2))))) (q (q (q (q (w 0x1aec348461d855e 0x1dac605832b0802 0x1c5c2c38b290772 0x302c040876e8803) (w 0x198415383470d77 0x1df423987290802 0x244454c874d0e66 0xac4d9849307c2)) (q (w 0xadc49d861d1042 0xb84157800102b2 0x1aea170c641017e 0xf8415b82e10046) (w 0xabc399802b02b2 0x2fc4d980011276 0x30da000c2b50c82 0x1cca015c4450ad6))) (q (q (w 0x2fe037808112e2 0x2157c80f03fd 0x4444e340018572 0x1fd215ac7711916) (w 0xad438242b78002 0xae62cd88e2856b 0x321c170c6030ab1 0x4241889b08f2)) (q (w 0x1d7446d866a868f 0x14446ea43e18002 0x235c1f082f70bae 0x1d3464386130c06) (w 0x43ae826f0906 0xc4a1a3c733068e 0x222464387a70cc6 0xf86187805908f2)))) (q (q (q (w 0x226c3ae80011199 0x226c1f0840188f2 0x2ec446086f487c3 0x56426888f488f3) (w 0x32ec5c4459b97ae 0x7041ff8b9701e6 0x12442cd81591bfa 0x1584613850a8c3b)) (q (w 0x148c0e0880d046e 0x1ff44ca83248c83 0xcd460f80510a56 0x5d42ae8895065e) (w 0x1774268823d110e 0x1aee42e8bb08cc3 0x83a37ac5371331 0x1fd6460876f9866))) (q (q (w 0xdd42b08dad0ab5 0x2c82290c3870a42 0x3cc00488bf05da 0x1a0431f8201034e) (w 0x173c1d18081073e 0x1eec0ad8195064e 0x564268895711d2 0xf3c2cd85230e66)) (q (w 0x177419184831332 0x204145874c8b37 0x187409687331136 0xdbc0a988bf10ba) (w 0x279429b835506b2 0x26bc12a826f0b36 0x15f41fc8a1d1576 0xc8c2418999079e))))))))) (q (q (q (q (q (q (q (q (w 0x33e420c459b8bba 0x14460833b041e 0x14dc0f681e9160a 0xf3c50e8abb1802) (w 0x177419184831332 0x14de57b83210b36 0xcec30ecd9b0831 0x3004582880d800a)) (q (w 0x20340e8480f8906 0x20360f98c01101e 0x2c15380270831 0x8f40b880910422) (w 0x287413c880d0e66 0x166c36983cf1576 0x56457b8321135e 0xc8c4cc85370a46))) (q (q (w 0x802406c4830bba 0x203e2ed863f16b2 0x20d638a80c30e75 0x69c407c081101d) (w 0x2c12471cc01110f 0x238c417c5dd105e 0x148c0ac84790e66 0x1062471c5dd1332)) (q (w 0x238c590493b81ce 0x166c3698537101a 0x2bdc19183210906 0xf3c55d89af143a) (w 0x14de35087168647 0xb4604459b8e7a 0x1a8606f8419004e 0x17743138ce71301)))) (q (q (q (w 0x1a84005880d8392 0x1a8636985dd008e 0x166a471cc010b35 0x300412a8b210d42) (w 0x1b4c50e83cf1576 0x1a8657b8321135e 0x1d343ae82f919c5 0x1b4e60087870ee2)) (q (w 0x2aec350800104f2 0x287424189af04aa 0x252e032812c8d43 0xd1a4aacdb51989) (w 0x10024abc7330102 0x1de2200c30f0906 0x439e853707be 0xbe432c47798e9a))) (q (q (w 0x1d3408887790eba 0x26bc12a87870ee2 0x28742418abb1802 0x26ec08a87288cb3) (w 0x1f0c02386990722 0x1dfc3b8873d0a6e 0x2aec60082550f0e 0x9e435084830646)) (q (w 0xc8e50e89af0cb2 0x106229bc5dd12d1 0xc942bc832f158e 0x196613785dd0baa) (w 0x1a862be85bb0831 0x18f44a0876d0291 0x5260ac80470bba 0x67e47a819f1619))))) (q (q (q (q (w 0x2c02381c90292 0xc2c3ae414984fa 0x1dfa185c63d00b2 0xe841928c8b0a6e) (w 0x2ccc0408327065e 0x20ac331830b0e66 0x223c09a86170f4e 0x17740ac89410386)) (q (w 0x9f400583230906 0x1cf40a487170186 0x7240cf430b84f2 0xa7c32986030a06) (w 0x52438b80c30616 0x9e412a873d0016 0x262438b414984fa 0x18542ff829a833f))) (q (q (w 0x1cf438b80c3033e 0xc2e552812c8537 0xcd425e815b0535 0xe4402387330bba) (w 0x52612a82790292 0x3ca14dcc4d0bad 0xe462ee88bf038a 0x1a5c4698ccb05d1)) (q (w 0x32fc3bf835f088a 0x13341c887710f0e 0xbac07e829b0b5e 0x12cc25e819902b2) (w 0x161c2bf83b9081e 0x9bc24185dd0292 0x16f42bf41498646 0x17742c3840f0966)))) (q (q (q (w 0x133c44089588723 0x2d74222832510e6 0x1d343bf81111916 0x5642ee84b30ee2) (w 0x177425e84b30332 0x297424183b9081e 0x6640ac83911712 0x161c20784b3097a)) (q (w 0x524191826f0bba 0x13e4040828a8333 0x4b404c889b0517 0x21c429381ed1796) (w 0x23040e38359009a 0x52a1c8ca1b117e 0x140e096804f0132 0x7b40f78bcb12ae))) (q (q (w 0x14de000804704de 0x7c410a8081055d 0x14dc09680fd00aa 0x255c031873304de) (w 0x2ec0d2839102b6 0x5640c1800b0646 0x5fc023873302f2 0x12cc1eb827f097a)) (q (w 0x66412a83b9081e 0x1774241826f0292 0x14d4155865880ab 0x54c2ee852d0a62) (w 0x69613785990bae 0x1774155c5bd0969 0xe4635084b2855f 0xabe2be82a5055d)))))) (q (q (q (q (q (w 0x16bc0d2897702b1 0x15f40cc8323055e 0x22042cd41a580aa 0x32144948c86855f) (w 0x68c5ae81588a6b 0x177451884b5064a 0x35f229bc32304de 0x11c1574697941e)) (q (w 0x2d7432c42af82ea 0x14dc34b82af02b2 0x954191826f0b32 0x69459080af0afa) (w 0xabe0cc814900aa 0x10021c8c5dd0721 0x7c2200c06f1136 0x81e04382070126))) (q (q (w 0x1d4c39081050b95 0x4163a587590ea2 0x79c096889b119a 0x9bc2ee8207041e) (w 0x4b420042078906 0x81c6ed81ef041e 0x120c2ee82cf0466 0x181a103c18504de)) (q (w 0x41464289b71112 0x4b2200c7391136 0xb2c200806980d2 0x81e1378483040e) (w 0x2022079c1c101e5 0x12ac07982070a5e 0xaac24185dd030a 0x28440ac83250722)))) (q (q (q (w 0x2bc1578991168e 0x1c00480b30152 0x15f42c481a51642 0x5240cc825500aa) (w 0x266202ac3230bba 0x1d32033c06706aa 0x1dc439e87171382 0x1ce40a4c48301e7)) (q (w 0x5640e0847c8333 0x44411741a58bba 0x20643a6870505f2 0x1ce43b887870f02) (w 0xe242834207827a 0x30ca117c5dd0726 0x3ca155c5dd117a 0x1aec15581a5059a))) (q (q (w 0xaae39c80550906 0x1ccc39c8055110d 0x2c1442e80f2855f 0x120c1558047055e) (w 0x221c39942ab8e72 0x367c42e86bb160a 0xc8c24182ab0b5e 0x31ca155c73900aa)) (q (w 0x25345828801038a 0x22fc34342af90ba 0x177437a81d1045e 0x11c05d800104de) (w 0xc8c1558c2b055e 0x49c343422f8906 0x9bc11781c703ce 0xabc02380bb0002))))) (q (q (q (q (w 0x120c19182ab1856 0x22fc0268686838f 0x2ec0e38b050a1e 0x9bc24185dd008e) (w 0xaac0008c2b0646 0x216c2e38786838f 0x4da117c7390c26 0x1f1a157cc871b96)) (q (w 0x7043b743558e72 0xabc0378ca902b2 0x1aec15585dd06aa 0x49a1aac483038e) (w 0x19c0964389917e 0x9bc05d83550296 0x177461583890646 0x40e384830d76))) (q (q (w 0x1fd458240678556 0x19c15d81590382 0x120c2ee82ab038e 0x253415e85ae80cf) (w 0xaae01a814a838f 0xb241928a5b0662 0x148c0ac8323008e 0x19c2ee85211332)) (q (w 0x9f42c343558906 0x3004407438987ae 0x71c1c4800b06aa 0xc8c58281d1034e) (w 0x2664291815900aa 0x1ccc24185dd0a42 0x222429a41c780ce 0x103c16482aa83a3)))) (q (q (q (w 0x367c59085af0812 0xc944cc852302b2 0x242ee80670a42 0x71c0e780470646) (w 0x74427c42ab8906 0x102420780350102 0x26421aac4830772 0x1d740968355057a)) (q (w 0x73c02582ab0002 0x22fc399826f034e 0xc9402380090176 0x148c0ac8323038e) (w 0x120c2ee85211332 0xd4145404b80ce 0x9541dc8409081e 0x226c15e8b891322))) (q (q (w 0x1ccc1378909025a 0x11c00480bb117e 0x148c0ac8323064a 0x19c24185211332) (w 0x12c287804d06b2 0x9fa026c1c70bba 0x52a13fcb8905da 0x103c01a827f0592)) (q (w 0x11c00488bf0812 0x148c0ac8323064a 0x19c24185211332 0x71c02685dd0096) (w 0x10640cd8806806b 0x39c01a899114b6 0x2419284dd009a 0xc8c02381c7000a))))))) (q (q (q (q (q (q (w 0x2664291815900aa 0x120c03385dd0a42 0x22745fa814a806b 0x367c2d782cd0592) (w 0xd423c823d0646 0x14844cc852302b2 0x12e2ee848300ce 0x30ac00582bb0ea9)) (q (w 0x5c410880010122 0x56401a823d0096 0x120c29089990a46 0x1b4a01ac5dd00ce) (w 0xaf45bf8b8904aa 0x214448d404b8002 0x10441538586809b 0x12e241804a80cf))) (q (q (w 0xcec03183450a05 0x1a419240638016 0x9bc0318aa90662 0x2ec000848300aa) (w 0x12c0108c2b0646 0x16fc15f84010832 0x15f44c881590b12 0x401a83230906)) (q (w 0xab412a804d0096 0x8443aa800a8043 0x18e00085dd00a2 0x43c082230a9d) (w 0x12fc03187330eba 0x236c01a85c1057e 0xa1420480011856 0x18e156804d0042)))) (q (q (q (w 0xed4034c3570fc9 0x7540f3801d0123 0x307c1b9800b010a 0x11c0288211041a) (w 0x103c03182d309c2 0x120c2ee80210812 0xd402a832304de 0x1340258c2b0002)) (q (w 0x224460f80468043 0x52a031c5dd05a6 0x56403182bf1a5a 0x15419185dd0042) (w 0x1340258001006a 0x11c0008d308043 0x1e9c1854063846e 0xc5c0408663068e))) (q (q (w 0x236c13787330eba 0x8d40a541c78002 0x85400080bb038e 0x13c09341c783d6) (w 0x71c15f86d284ff 0xab412a802102b2 0x424180350646 0x86026804b1856)) (q (w 0x1e02026c0650295 0x19c01041c78446 0x22dc0df82128043 0xa16000814680cf) (w 0xc8c145c2bf0b5d 0xa96152857e854f 0xa160108285054e 0xc8c14582a50041))))) (q (q (q (q (w 0x4b40df81268517 0x20c0054127841e 0x13411a81268107 0x40be814b0106) (w 0x624554812c824f 0x17740ac804d024e 0x402a826f0906 0x2ec14280210096)) (q (w 0x13661583230516 0x5f40d388110e65 0x56c4a0800b0fe2 0x334c0c4412784f2) (w 0x27440938125104a 0x12c010804d04f2 0x8602a84831856 0x296c1ab84bf0c01))) (q (q (w 0x10241ab404b876a 0xc940258991075a 0x7ac0f683b5072a 0x27a44ec8383042a) (w 0x1362ee826f0c7a 0x7ac0f682350121 0x41464284248123 0x1a41da813d1136)) (q (w 0x11f40d381e903ce 0x21b2048c1530122 0x24433d41058bba 0xb2c079409182a6) (w 0x177408287390122 0x10242de848304de 0x16242d780071642 0x141b9804d1b3e)))) (q (q (q (w 0x7c012802d0906 0x840a981870316 0x7e1918055006a 0x1363bf82b50e99) (w 0x177403340918746 0x367c2de85ae80cf 0x1cca093c3230042 0x626037808100ce)) (q (w 0x9fa142c8350f91 0x22a4117428b8166 0x8bc0c482ae845f 0x49c2ae422f9136) (w 0xf840238bdb046e 0x120c2ee822f0312 0x367c2c4801f006a 0x2441a841278042))) (q (q (w 0xd424185dd0332 0x16bc16581270282 0x24619180211b3e 0x260038009010d) (w 0xf5c09680a90b0d 0x9bc03280850106 0x81a032c4830516 0x120c032814b046e)) (q (w 0x24401a801f00ce 0x3dc0964083824e 0x20c10681e701ef 0x19c14580650296) (w 0xd413784830bba 0x1960488127003e 0x20e05d80a91841 0x164032804701e5)))))) (q (q (q (q (q (w 0x19601084830122 0x5146968739101d 0x79c1688733025a 0x177417681a7037a) (w 0x54c010805504de 0x20e191808300ca 0x20439981bd0425 0x8144c9409180de)) (q (w 0x2a41d183508153 0x16439c8c011a32 0x275c38b40a98bba 0x1862093c73d0177) (w 0x3f405485dd0122 0x120c01a83230106 0xeb2041c065003e 0x10b419280690096))) (q (q (w 0x7401383b5072a 0x7ac11a8237010e 0x11f410982150466 0x2f6c31381bd06e6) (w 0x7c0328083008e 0xc8c13785dd02a6 0x84241803500aa 0x7e0cd8158803b)) (q (w 0x22a42af404b803a 0x19639c87710efe 0x1774025820d034e 0x12e0238483006a) (w 0x1b3437085c50b69 0x1e142af83b90dee 0x12fc0d389911802 0x8f4452820d1822)))) (q (q (q (w 0x1dc40ac87870efe 0xd419185dd0096 0x12e023801d0906 0x844106808510d1) (w 0x1a60f981590476 0x20e02c82c91801 0x2dac38280690e65 0x1c5c061808312a2)) (q (w 0x177402581590e7a 0x12e1c4801d0042 0x74025819702b1 0x44401f875c8097) (w 0x1cf43a6818d0592 0x16bc3b881590efe 0x8400e804b1b3e 0x761918483006a))) (q (q (w 0x6c404080c30261 0x11c399871716b2 0x1cf43a6811117be 0x17740ac87710efe) (w 0x9bc62480550906 0x26144484021803a 0x17740a9852d00c6 0xd600e805504de)) (q (w 0x15841d18bf50099 0x2fd46ca403f8bba 0x56415b85dd064a 0x17743ef803f0a56) (w 0xd4241801d0646 0x8401a801f0042 0x7413785d48043 0x88c63e8756806b))))) (q (q (q (q (w 0x1bdc30186e1137a 0x1f7c399875d0ab2 0x446d85dd0336 0x15401a858902a6) (w 0xfe15e80210906 0x120c46d87e90ee1 0x18e3e382ae8097 0x12e037804b0e99)) (q (w 0x12c107804711f5 0x7b46ed80010bba 0x9bc67f81590bae 0x16d201fc01d007e) (w 0x1e04025c7850f5a 0x1b842c480699102 0x2a644080550dee 0x7401f8d9f0b32))) (q (q (w 0x1b8402540218042 0xfe44087810dee 0x242a025c0a91b3d 0x1bc65440a98a42) (w 0x1d346a087e90e66 0x149c0ac81318ee2 0x120c05488811332 0x14942eb414b8bba)) (q (w 0x2a4137804b0296 0x1774241801d0042 0x8600e826f19fe 0x12e00e826f19fd) (w 0x2432054c08115a5 0xbc4092804f1946 0x5cc01886668297 0x52c0e4800b0313)))) (q (q (q (w 0x841c484830bba 0xd42bc840f0822 0x2214017414b808e 0xbac0b9803101fa) (w 0x1f0c301814b022a 0x11c207841100b2 0x45601a85790042 0x120c08a813f15c5)) (q (w 0xd42bc80210712 0xe242418ae2822b 0x164093414b8042 0x24520c6c2eb01fa) (w 0x65611c8195033a 0x1dc20ccc881024d 0x2e941d1819d88ca 0xbc03781990ac6))) (q (q (w 0x6540cb81a30342 0x3f4005818d0282 0x4540a582eb10ca 0xe24241801d0bba) (w 0x103c208804b0042 0x241a01ac0350af2 0x842088035032e 0x2fd41a283b2806b)) (q (w 0x4562ae85630a56 0x52e1a283f30649 0xc7c29981cf105d 0x6720c6c0050676) (w 0xbb407e87811862 0x9bc0a580990102 0x177460487330646 0x74c0108483003a)))))))) (q (q (q (q (q (w 0xc9460483930a4a 0x6343fe8331004e 0x15419185dd022a 0x7401085870906) (w 0x1c5c1028ad28297 0x37c010818d8e7a 0x8448d858704aa 0xe24005814b0832)) (q (w 0x11c07341958042 0x10640ca80050c4e 0x68c0d085d70296 0x74137819b032e) (w 0xd448d81530712 0x1ff401040358042 0x135c3c040e78b0e 0x6564de875c8297))) (q (q (w 0x20320ccc86305d9 0x39a092c125104a 0x10340c480e78812 0x49417681c90816) (w 0xe2401a84091236 0x496010848300aa 0x6620c4c1531071 0x66603780590406)) (q (w 0x260417380f90259 0xbc21683930332 0x291c073803102e6 0x102c2068189024a) (w 0x175c01a84090b0e 0x1774010826f003a 0x14cc11e88968063 0x11e4018843b063e)))) (q (q (q (w 0x8419184830bba 0x175c01a81530096 0x632018c26f003a 0x8448d8255032e) (w 0xc402384090b0e 0xa6c0ac4031806a 0xd413c82d0806b 0x7b423e4035808e)) (q (w 0xa6c0de82790bae 0x12c018803502b2 0x177402a801d0042 0x30c44e3401d84de) (w 0xd64010c7810e0a 0x19044f482351a56 0x3f40ac84830bba 0xb42018c01d0926))) (q (q (w 0xbb413c8031008e 0xbb407e8d628063 0xd7c01040359802 0x8d4025c7710efe) (w 0xd44f4838300ab 0x120c2ee80310922 0x742bb85d502b2 0xc617680fd04de)) (q (w 0x138a01ac05502b1 0x15c1b7831f0d36 0x8d401a84911a56 0x17744f4863d0706) (w 0x742bb81590906 0xd601882ed01fa 0x15842858049184d 0x126123852303e2))))) (q (q (q (q (w 0xe4206840b005d 0xc7c0a084e30112 0x15c1b78a6b0016 0xe602382ed0906) (w 0x170427183490c39 0x1ce401c852914b6 0x12440c382cf0092 0x15ec0ac84830bba)) (q (w 0xbb42ea827904fa 0xd439980470062 0xe6137801d0aee 0x1dfc3c0864b033d) (w 0x1263b887870e7a 0x91c4a140558906 0x260c266842b059e 0x1ccc01c849300aa))) (q (q (w 0x17740188035008e 0x175413c8159090e 0xc6137801d0aee 0x1ccc0248be711c5) (w 0x7a46d58493008e 0x120c01881c5037a 0x9e412a8159090e 0x9bc00e85770baa)) (q (w 0xd60ac8a810063 0x300411380470175 0xbac07e826f0536 0x1c443c040398e7a) (w 0x67446b83a3126e 0x1ccc0cf80810c26 0x89c3bf8771008e 0xbac07e84870072)))) (q (q (q (w 0x1e1c241801d0926 0x56439e826f0536 0x1cb201cc0350062 0x20dc18887331136) (w 0xbac07e80390fee 0x564018829b0906 0x7401a849304de 0xd624881a48063)) (q (w 0x13416883a30e21 0x40a0813f0042 0x322c3b8874d0222 0x30044ac40218efe) (w 0x23344c582cb10e6 0x1dfc64580211136 0xd424987710e9a 0x400e81590466))) (q (q (w 0x30da010c0310906 0x37b40d8861311ae 0xe63b8874d0efe 0x16c39a4049890e) (w 0x1363e187e90c06 0x2c5c30a40558002 0x1df43a68b591bda 0x148c123855d097e)) (q (w 0x2043b880550e72 0x124424180010bba 0x8402387330092 0x740ac84870906) (w 0x218062 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(4,9866182799),(7,6491079259500535909039777599635466),(9,1072094763853616483907611844637),(14,1094498969232007348),(15,12081045676),(16,76171292757762388205666472),(17,133605495619799),(21,7343088965789655503639749220188186),(24,8966122040749796524200),(25,69521425977625283500105928),(26,4929207434120588372489564816007336),(28,1053962172055175215),(29,1080992568060379280),(31,136355549855860),(35,14966702233),(37,1080992568060280858),(38,6863008534123609022478),(40,1071953480082833547),(41,73451025178174335816687755),(44,1572993),(46,1288135606568878139),(47,916146356987535491015058538524),(49,981886983818182670),(50,1135039063197958186),(51,70730388533078430749868174),(52,1693489815441162356),(65,16912818305),(69,117659959230615),(72,1071959527262568463),(75,1040428282691068039),(77,563009333223759931),(84,30239925592089),(85,954879131560116373),(88,8191327264457341853834),(89,133605830647955),(95,1071985915743019023),(107,25993897478173524536410118),(110,824256600088977543),(116,9187455941986816770182),(117,7932924208295196278922),(118,134156727574675),(120,563016481593196636),(121,981886985563209856),(123,990878240020308108),(127,224852074258438),(128,9335052420824390131869),(130,8892375601248845799566),(137,27202970889757340920266758),(138,76473450493253092195754160),(139,707150362641645626),(140,4685689757393953524971057843757082),(145,67103500542408130997485714),(147,100065759723546),(152,8228229743860090478720),(153,129667846083137943130816526),(157,83566575083558),(164,8228216233061141119104),(165,131945757794346),(166,8892127876879786115216),(167,792375319292005981896594251817),(168,222104838832168),(175,1080966727188471920),(182,10847144907794660253719),(187,1004405532986278058),(196,12953395353),(198,67404514345553243231420466),(199,1053964373293752467),(200,3408064),(202,12885950512),(206,1053962164941045774),(212,133603213631627),(214,224307956056145),(218,2515296122368783587787465577086982),(219,17531121683048928624328710),(220,777516413555760094553181634604),(227,131945757810735),(232,76170370118735055328460814),(235,139104932995265),(238,18438258805648117498970122),(253,175934746869916),(270,8855274904080005603375),(280,33852284366665173325643792),(290,1071953479747092526),(297,1139543212648145069),(306,39549279527957141547062042993867686055),(310,1139543212648177864),(311,133605629862103),(313,102816485163155),(315,6420115518122826711062),(319,981886983751221391),(322,8043600154841020317710),(327,15385107008019447037972),(333,1139531664554606765),(340,128655344123947),(343,1288149352678916110),(348,75264598429080764441837767),(365,95666102001689),(366,7505387856700126030729720984199195),(367,11585037196439035723823),(368,2351296),(375,1932092624492609558),(381,29058318350),(382,38690238179429178918953002),(383,9335137996364538454189),(384,160950038792278780000107315206),(394,175926223011888),(398,216059672625224),(421,497712046973484638866670493838),(422,1094495120404390089),(425,9187577560622870315190),(429,3357685765020355543046),(432,139104060014760),(435,8634076146574324023435),(438,1094496219177746610),(442,8781713157805590659281),(446,183624683593798),(449,132503701938349),(451,1071985919098724522),(452,1094498968694907027),(461,73148646198845036336513074),(469,1504264402646474766),(472,34456525915544701768949770),(475,14295900304),(477,27506272503542194532073478),(481,3473536),(492,1094498968963309715),(493,5132066197918740406719914658390216),(494,121510397894811),(495,8965694149300729634845),(499,921139219441970303187357696050),(501,1121529912375287977),(502,8781708621217057087630),(511,1058470169796796589),(531,97318390079534),(532,102815881298074),(534,119311441690777),(536,463918595878346769),(538,136903761952921),(540,4722659247085215490062),(544,8486466144289054670862),(552,1085496717980688557),(555,4722884429266077171738),(556,1139532216457691280),(563,71939019191277631579668631),(564,15052962048396000591900),(566,121510733349021),(568,12483715223),(574,71939572589096243238879400),(575,8966117539351138853014),(581,1288135606568181777),(593,102815881289882),(594,131407344902371),(598,72846377850447738093035690),(599,34458333921665899053891631),(618,8855473083357954695207),(623,1121530462063894697),(625,9187577558973267247304),(626,5111781311226268831380319266767016),(627,67103352950441142878912664),(629,63145347830456800377835441619514777626),(635,126456052433048),(637,9335174031210683580598),(640,15906463915),(642,9187568525932603293866),(646,9187568525932603293871),(649,563013732679901244),(650,69823804974938738677637293),(652,114852565094406983399596124),(653,33853944816841031007174696),(683,1932092074401251350),(684,3506368),(687,576520133112717354),(705,8966135554849025515698),(714,37480832969660159670714408),(715,139102986281131),(717,100065759723570),(724,139104865894636),(726,76171514204273961841959128),(731,70376865300568),(732,1085494517279621265),(743,1085494517749383337),(749,3539072),(752,623997044324487282064853745838),(753,9335169527058078810285),(754,9187573043827760636039),(755,66528037625944),(756,1042418959786412277015595376678),(757,1441214007528095791),(758,213856219643910),(759,13651153631026661179442),(760,216055242899462),(761,157236001693743),(762,213308745809960),(763,34456636623030742931537938),(764,222652312666118),(765,224851335921670),(766,224853617901608),(767,3449143),(769,3514655),(770,3547451),(772,216057524879400),(773,12282331289),(774,3514649),(775,1121523314097250473),(776,576510784109502506),(780,8590147598),(781,3547423),(783,3187043),(784,3186983),(785,213310893555784),(786,3186987),(787,1004405532986228875),(788,218258695880776),(791,3318099),(792,32038452888361113923944458),(794,6309146801864008130574),(797,211692274780913678),(798,1071962826737049773),(799,3547439),(800,8892402629446565486765),(801,3186995),(804,222656742391880),(807,16624574905800796888285198),(810,3547447),(811,100953497265085985509793806),(813,1418692713071067178),(814,1288079524898250777),(815,563016481593065532),(816,601711705507443275628719497385),(820,25841342136342),(821,235304078811196),(822,3547457),(823,70372435574806),(824,3099395317538511470598),(825,1441220604597854256),(826,4722776358269995270214),(827,4722848424660730306640),(828,224306009833544),(830,2744448),(831,3514703),(833,3187027),(836,186368428949510),(837,3449175),(838,10469466139),(839,3514711),(841,37783101309053563839152154),(842,11437229050620616556559),(844,3514715),(846,15973335193),(847,8744747577974642131092),(849,1558304301049856059),(850,1035948325248360595),(852,1085463729074946190),(853,216198623455789070),(858,216198623455789073),(859,2973999),(861,8670987650769452753071),(866,576519582752784426),(867,1441222253865295901),(869,563012083009585200),(870,576519582350270546),(871,1121502422638125227),(872,3416435),(878,1508731716511252494),(880,3449209),(881,3449191),(882,71939720181063231424790694),(883,28110587807869520008265734),(884,75264413790487296104325262),(886,532528),(887,1139543209426722990),(888,576522881690370096),(889,38690090862208706373009430),(891,3440768),(892,1121528813870252208),(893,28723617905),(894,9335174030110903435477),(896,8929174493463661822102),(900,1085498366912831664),(902,1139542662824951925),(903,6715299437805748551694),(904,1121528813870252205),(905,117659959230487),(909,238052857880624),(914,1089987120515678387),(915,1058470170803527855),(918,1053962165746524186),(919,12886327447),(924,16913399937),(927,157240564826126),(930,6775072596552106299562173097435150),(946,1089973926376087722),(955,79173427519510),(969,69520318997255801788555286),(972,128658296430691),(975,1878051077896093722),(976,1094495120471548102),(977,95667176218673),(978,40686628233238),(979,3383583),(980,2629919),(981,43985162911758),(982,136354877808745),(983,7583834159),(984,157236270161942),(985,12550594707),(986,576496489652731918),(987,133603213615131),(988,12482994203),(989,1094503917638443206),(990,8781690611216795689130),(991,1004420377198420115),(992,13872496542763753201752),(993,3506304),(994,34759864332735813171732502),(995,2351232),(996,8590114830),(997,3383424),(998,1139522318705795242),(999,38690090808156164995727385),(1000,16107307089),(1001,3481959),(1002,4722884455657577693222),(1003,100617260703894),(1004,4827787959669396742116144352518166),(1005,38688024574640084908064782),(1006,1094503914618134703),(1007,589330187723301519778324537516),(1008,74962367014719950362837190),(1009,1094495670428688586),(1011,29058351118),(1012,70374851567630),(1013,1058448728514674830),(1014,11142297321521979711530),(1015,12765664862997775466522),(1017,9335151513211137122482),(1020,157236270161934),(1021,11142315338119512449038),(1022,1094477525801844870),(1023,1071984816164249615),(1025,37782879731927154038095886),(1026,34456525915544702910005271),(1027,72846562326922064265871494),(1029,1062978716488294539),(1033,16711516313),(1034,102266796662930),(1035,139104596893867),(1036,10537345088),(1037,1139543212648366288),(1038,216198623187353614),(1039,1139547611231568050),(1040,16175161566),(1041,9335137999664885547210),(1042,119857237680263),(1043,106114416181401),(1044,517961789863288861),(1045,3481935),(1046,13873054991866326212673),(1048,3416379),(1049,576496490391199766),(1051,102814874558598),(1052,12953419929),(1053,3481903),(1054,176475307655190),(1055,75264635318068610969821394),(1056,157783609884694),(1057,9150638968851158327395),(1058,396364600662237198),(1059,2547999),(1060,307042983687456023622700843014),(1061,70370489188366),(1062,1094477526070435974),(1063,70373106745392),(1065,4722830383871055749134),(1066,75264635367608206870896850),(1067,1040432131183337622),(1068,139103053766856),(1069,3416445),(1071,3800425643781877055505),(1072,12550619187),(1074,12550815883),(1075,842269349062525062),(1076,842267148361449518),(1077,8781708627814328426662),(1079,1139547611231699122),(1081,3416411),(1082,76473487310172899324944534),(1083,15503966383),(1084,1139547611231748312),(1085,1121499123834839179),(1086,584378429263391017159820189743),(1087,6125552635188981368508883293814790),(1088,16644964481),(1089,9335137991416534663313),(1090,19194306586),(1092,1134992872366907451),(1093,13208413754460270542886),(1094,139104395944141),(1095,14631010331),(1096,74962293218737005958398120),(1097,576509136654090295),(1098,9298244509318174343337),(1100,3481969),(1101,138553096110173),(1103,136351657074840),(1104,1441222253865197585),(1105,3449203),(1106,76171219038350535755694252),(1107,76171219038350531997565097),(1108,138554573144173),(1109,12550750259),(1110,12550840474),(1111,16040878255),(1112,1918659564040838266886),(1113,32340684347767820887670790),(1114,11142315338119445266446),(1116,133053457809578),(1117,13208332681418425950255),(1118,12081045675),(1119,1071985919098314891),(1121,1139543212648317098),(1122,16980344949),(1123,9335052420824927125704),(1124,8191340775256492564627),(1125,139104932815061),(1127,45943424306368812276899857),(1128,1139544311086096562),(1129,3481963),(1130,9150454355355659247773),(1131,3416427),(1132,75264524642109965081100456),(1134,8818534579561804955823),(1135,1085497268072218825),(1136,1099011915781652655),(1138,1094495120404078731),(1139,13577366650333239574576),(1140,1094503917638443174),(1141,9298244509318174482601),(1142,8191349782456284315798),(1143,175930249584699),(1144,999917328870744214),(1145,999919527894032538),(1147,74961592138866218083991577),(1148,1058470171944280203),(1149,136352328163480),(1150,8634112159971199967296),(1151,999917328266371207),(1152,1441218405574451217),(1153,17833685210871661313736710),(1154,1058448728581857422),(1155,1094477526070509718),(1157,9335137998015014060236),(1158,8781442908838840983698),(1159,986391134678147211),(1160,133605831188693),(1161,136905573990569),(1163,118209782145162),(1164,157236001456153),(1165,1094498968359362743),(1166,414381198463688726),(1167,68727597850712),(1168,4722884447410435317786),(1169,1071952929722081295),(1170,1071983718934585510),(1171,121510666248348),(1173,8634076146574324023500),(1174,30239925387278),(1175,175930249584669),(1176,74055672591455035493900486),(1177,32644945066118975328665614),(1178,8892402629997260972201),(1180,13355909257),(1181,534855084482612888824553029766),(1182,1085498363892015185),(1183,1558304301117038621),(1186,1103511113872875695),(1187,16980345013),(1188,8590319642),(1189,8117346601489736564881),(1191,8590147606),(1192,8590114833),(1193,47832447205402),(1194,104581381609640745281486940),(1196,3408000),(1197,576493741612023834),(1200,70374851567638),(1201,576517383058546710),(1202,69521204589670402100478086),(1205,576493191252230170),(1206,999917878962176135),(1207,8486502191785355919560),(1209,157236001693722),(1210,13208413754460270772294),(1211,127008761438377),(1213,1121529913046130869),(1214,15772475614),(1215,170430141227058),(1216,1071959527463968938),(1217,1121530463808970968),(1218,1139547611231781084),(1219,11585037213481465954351),(1220,157233854144537),(1222,8670969634721743126733),(1227,8191340772507713495179),(1232,19193348113),(1235,1540287703315832914),(1236,19193315345),(1237,1288079527045947421),(1239,133605831123122),(1241,16175128798),(1242,76171219038350535755956428),(1244,9187573055923462799573),(1248,576510784042360857),(1249,31133049948863736691679246),(1254,139102986543307),(1255,999920078252826651),(1256,133603213631642),(1261,136902151143596),(1262,16711688364),(1263,8590467132),(1265,71939646596776408078729384),(1268,1071959527463968941),(1269,1666466560019808338),(1272,8590147601),(1278,8892402629447505019053),(1279,68723839295536),(1281,12549775387),(1282,999917328870269063),(1283,8781713157805590683853),(1284,139103053611165),(1287,1085494518957662409),(1289,1085498367919333575),(1290,1085498367919333552),(1292,1121529913046163637),(1294,1139544311555875029),(1295,1139544311555596466),(1296,8781713157805120503947),(1298,999917324843294791),(1299,1630361895557636173),(1300,9335052420824926757018),(1301,15973703895),(1302,8966104026352293486731),(1303,10134610048),(1304,1071983720075436198),(1305,9335146996966924705946),(1306,120409074057373),(1309,8523395679932774531207),(1311,1139543212648243401),(1312,170436315242518),(1313,1139544311555645621),(1317,47832447205390),(1318,129205167038618),(1320,1058442681200550027),(1323,1504311684130103310),(1325,136903762043084),(1326,139103993299117),(1327,1139541013624946888),(1329,139104932823221),(1330,134702188298408),(1331,1089973926376145066),(1332,1090000867967975594),(1334,576524531696156754),(1335,842273746773524627),(1336,9335147008513474568369),(1337,102816619602074),(1338,10402922518),(1342,133603213615274),(1346,1139544862251368629),(1347,8892393620597372199057),(1348,157233853972505),(1349,1067475172176052429),(1350,9335174031209609765079),(1351,1441220608355999797),(1353,1121529911972421813),(1354,626472622208528154501192302766),(1355,139104933011692),(1358,76473745663681217957617864),(1360,9187573052624927908041),(1361,819738705199775883),(1363,139104597401773),(1365,9335169523761758757043),(1367,1842034374364004401),(1368,157236001693710),(1370,139104597270685),(1372,1121529913046376658),(1374,1085497268072095913),(1375,1094477525197996179),(1377,17531416866987303042629638),(1378,13355924648406880313355),(1380,76473708765688922161709228),(1382,1396163716931960857),(1385,30239925411854),(1386,139104530301109),(1387,2974031),(1391,1932094823784398907),(1392,102816082509963),(1393,981887535050621074),(1396,9150670557278186627245),(1397,224854087524358),(1398,1747432393037717551),(1399,222657211752454),(1400,1441222253865295925),(1401,1819489987075645487),(1402,120409073991837),(1405,129205167055002),(1407,981904030141407378),(1412,139102986313901),(1414,1040428282691272873),(1415,12550750355),(1416,157236269916174),(1417,136903762042904),(1421,13356577678601401155658),(1426,8486502191235264069766),(1428,1094498968963571890),(1429,1094498968963571893),(1430,73450582456316567458594962),(1431,16175055023),(1433,71939609680754869359984774),(1436,128655343083563),(1437,1135039063399309484),(1438,1040449725651321031),(1439,13873068499916429254744),(1440,31131758528153741401669642),(1441,981835301805056022),(1444,111829918476942290041921591),(1445,576487143736950822),(1446,1396179110363324454),(1449,15532735039543343734888),(1450,1139547611231699154),(1452,126456051392551),(1453,134154512908402),(1455,13355960682153648021546),(1458,1504258906229702670),(1459,1657386792259166225),(1460,4722830383870988599310),(1461,8590319638),(1467,133055739748507),(1469,1139547061408858292),(1472,1085464278964977830),(1474,8966189605742276296870),(1477,130853629149353),(1478,1071983720075149383),(1481,71937949244090909535092874),(1482,9335169526511208620205),(1483,1139539913509036205),(1484,102816082665626),(1485,15772401839),(1488,1085494518353567920),(1489,100617462005910),(1491,1504261105521393678),(1492,73450730043779953600913542),(1494,8634076146023963771018),(1495,968374537145409671),(1496,8670987648018593210506),(1497,1089998668676251814),(1498,1089973926375932050),(1500,16175194339),(1502,1139544862251368620),(1503,76473561182699992212930731),(1505,1071985916481233065),(1507,8781442908838773792903),(1508,6494042137350181625991),(1510,1071953480082710663),(1513,139104060317896),(1514,9335137998015349399721),(1515,1085496717980590253),(1516,1103484724587069579),(1517,1067475718978773158),(1519,1071985366658310313),(1520,21543215118),(1521,139104396075228),(1523,1121528814205984944),(1524,74962293209714411527602344),(1525,139104932954293),(1526,139104597450987),(1529,1558304301117038618),(1530,132505379938449),(1532,13355929156955920621615),(1533,1094503917571219657),(1534,4722848400468722704410),(1536,16913465473),(1537,9150404799260976144438),(1539,136349643120727),(1540,8781492451183856763022),(1541,136353804386393),(1542,8597218688323234226386),(1544,76171514199768713148104873),(1545,1040430481714544807),(1546,8634098642579275219111),(1547,1085473625149415592),(1549,73146875099735434166681735),(1550,13208386729564038815782),(1551,71939831077705953421156518),(1553,13208337187767973240879),(1554,1071953480082636839),(1555,119860794843274),(1556,8486502191231237406803),(1559,71939794188743396533059756),(1560,9664602193),(1561,76171182144862937689759914),(1562,9150639029324163661929),(1563,1630361895557619754),(1565,981870491076845706),(1566,121506437988496),(1568,102815746875531),(1570,1053945129088696492),(1572,139104395952301),(1573,1139547061408899245),(1577,842273747646120104),(1578,9298249016208954138736),(1579,1080990361923018823),(1580,129205167063215),(1581,8966171584196203208917),(1582,1099011914909573335),(1584,8670969634171383144587),(1585,73450766923757856256327884),(1589,76473708779200820958544044),(1592,1396179110363324438),(1593,136901480054956),(1594,16711606444),(1595,70373710807054),(1597,576524531696025650),(1599,102816082665619),(1601,9335137999664952443056),(1605,14630608971),(1606,139101979648157),(1609,72846340961487379959759016),(1611,1094495120403939478),(1612,1094502817254269129),(1614,183623408468015),(1615,170430141227046),(1616,1288061932712206361),(1619,11437247068317056942099),(1621,118207768879242),(1623,19193520150),(1624,10200997911),(1625,222654258888719),(1626,122610243788823),(1627,175932330451009),(1628,109412398870107956040917039),(1635,8744797145060078903469),(1638,1053912687723634714),(1639,98967926202513),(1643,1914089222441812010),(1644,8523413698179507732623),(1645,213858971246598),(1646,5111783787106347402141972267663531),(1648,9187573055923462774873),(1650,8966135553199758000274),(1653,4827792911429812183138106617438374),(1655,9335137998015349260457),(1657,8120705072),(1661,91276150149420264703877134),(1663,139104933011676),(1664,4722884429816101527578),(1665,11879317569),(1666,1139543209359564969),(1667,1693419988130340967),(1668,1139543212849725616),(1669,481935743770640398),(1670,1932076679426187289),(1671,157233853874183),(1672,13356465085861937504303),(1673,7261399777570449922909246547361830),(1675,1067482319538315442),(1677,1085497268072161446),(1679,950361788171845811),(1680,4206317070396749398031),(1681,139104530170069),(1682,1085497268340654256),(1683,1139543212648169648),(1685,1071985917487882413),(1686,9187564047073665196177),(1692,1139547611030438069),(1699,157785757507622),(1704,70373106638865),(1705,130845172359183),(1706,34456525915544701768908806),(1709,13208332681419566800943),(1710,15532622434706970304559),(1711,102815948292142),(1712,170977212579878),(1715,1425423),(1717,9335115473419337425074),(1719,10537345040),(1720,47832447205423),(1722,8781474434036165386382),(1723,1139543762806513837),(1725,1080943082922696719),(1727,1139543211104600221),(1728,133603213615258),(1729,599233708074473546525510582444),(1730,157234122432526),(1732,76473450479738993033724076),(1734,4722659249833927589905),(1735,111829881506892948957519927),(1736,9335169514413695025309),(1739,9298276039463033053394),(1742,1099011914909302966),(1743,9003105606937009897652),(1746,11437823592292419944470),(1747,73448995856160250357997706),(1749,98967926169768),(1756,9298212957725321977899),(1757,414381199000559638),(1773,130304208887976),(1779,106113408557071),(1782,157244792987695),(1785,8486484144393913065499),(1786,8670811988390934077609),(1787,842273747645841542),(1791,1179663),(1792,16175054894),(1793,8892402596457726746766),(1794,1062978719843737770),(1795,131953073455153),(1800,30239120113686),(1801,1085494517279613073),(1802,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec19780f50831 0x167c249832505a2 0x33fc29385310aea 0x401085d70baa) (w 0x8600e815904de 0x83c2588a2f0831 0x376c5ed8575085a 0x17742eb85d50a62)) (q (w 0x124c023802100b2 0x2c24137801d02b2 0x12a024c15904de 0x8d43b8874d0222) (w 0x19b4477404b846e 0x158445484ef0d7e 0x1e1c3bf835f0746 0x69c32d82e280ab))) (q (q (w 0x1540ce806f041e 0x1d741af82f90222 0x1dc43c3874d0efe 0x18a02ac4870096) (w 0x1bc2418059027a 0x216c2e6895480b7 0x1d34444861310e6 0x16444d875d055e)) (q (w 0x16c004890d01ee 0x376c0f7820f00de 0x9bc2ee80550a22 0x8402380490096) (w 0x120c00e81590062 0x156618839c8093 0x37fc02c87810cfa 0x190411a8d2b06b2)))) (q (q (q (w 0x17740238049006a 0x8400e81590906 0x12621c8716806b 0xe7202dc73d0eba) (w 0x2ee277808995ae 0x20416d804d0e29 0xd407940e78e66 0x8402c80310906)) (q (w 0x9bc67f88fa806b 0x1ccc11a870481eb 0x198c3d38ded1342 0x85408887870ce6) (w 0x109c38140f78eba 0x4dc4d08081017e 0x191c13581b881f7 0x17b42fc8aed0c66))) (q (q (w 0x85405f81390182 0x43427481d90bba 0x27fc17c8af10212 0x1dec3a5875b01f6) (w 0x180c3e586630bba 0x1642ed86050f86 0x1fa407b80be81f7 0x2fe3a680590bba)) (q (w 0xa5c2b3871701f6 0x3de249848301ea 0x4640bf804b08cd 0xe408882f90e66) (w 0x1dc43c3874d0eba 0x177407a80f70922 0x3d602c84870906 0x4b43ae81d10e99))))) (q (q (q (q (w 0x79c19a841901f2 0x144106800b034e 0x1bc13f85d10096 0x19c2bb857b04f6) (w 0x1244663817f10ae 0x11c13784830bba 0x1644ef404b81c2 0x1d6a033c2f90042)) (q (w 0x2fc3a540e1817e 0x12c24980e100ce 0xc401080f50906 0x19e00e803502b2) (w 0x124c03380bf0ef5 0x8401a80f50096 0x120c00e81590062 0x3d4025849314ba))) (q (q (w 0x5640188021006a 0xab2010c01d04de 0x5c46ba89171b4e 0x2f1a018c0210bba) (w 0x18a01ac23b0bba 0x2afa025c05918b2 0xa12031c1cb106e 0x1d2a033c0590fd2)) (q (w 0x120c02c8067009a 0x120c0258063027a 0x294401a800b0062 0x842018c0210476) (w 0x1774018806f032e 0xfaa018c0210476 0x137c52f40358856 0x9bc2cc8985006a)))) (q (q (q (w 0x3f457d40358042 0x1cc3f489f10e9a 0x16424187710e0a 0x124427b40318062) (w 0x12e018801d008e 0x1cf2026c1c70eb9 0x1d7402680498092 0xc4397404d80b2)) (q (w 0xc602580210fae 0x12c01882790261 0xc602c80210906 0x241c3ef80390e65) (w 0x121c24185dd0336 0xc4249817902a6 0x12ea01cc021003a 0x5e401c84130346))) (q (q (w 0xc424980210bba 0x12bc39a4039803a 0x652025c73b0e82 0x322c362406380b2) (w 0x2e2c0d380678efe 0x16424384830bba 0x2fe00e80310042 0x2fc023804d0e65)) (q (w 0x2fc39980810072 0x1343308d66809b 0x84018801d0926 0x17542bb8c44817f) (w 0x225410a805a81c3 0x854024405b80b2 0x198401c804700b2 0xc400e8493009a)))))) (q (q (q (q (q (w 0x9f449d40498042 0x2e840bd8c450af6 0x14ac08a83250976 0x1242b1855d076e) (w 0x11c02d84d10bba 0x124c02686610072 0x7401081530062 0x220c69183248093)) (q (w 0x1d74024824f0b72 0xe413780bf00b6 0x124c0268661008e 0x1260108031003a) (w 0x124025805901cd 0x1343308733008e 0x124c24c80390042 0x159c2418031003a))) (q (q (w 0x1dfc64580ba8063 0xe8c39985110102 0x124c55e86610b9e 0x8412684870906) (w 0x9b201cc031003a 0x2e0427b40499c2a 0x65c0d1893509fe 0x8401c8491049a)) (q (w 0xc400085dd003a 0xe60188021058e 0x17742498c1519d5 0x624010404d82a6) (w 0x22040a4805b8062 0xc400080350072 0x175c2bb8d16806b 0x7413780350baa)))) (q (q (q (w 0x69c4408066806b 0x3842cc8239161a 0x121c13784830baa 0xe4018802102a6) (w 0x19e00e80350926 0x39a026c2390099 0x1ccc02582c91102 0x124c24c8067009a)) (q (w 0x742418567006a 0xe401880010042 0x26a4382401d80b6 0xe63948141006b) (w 0x30c3e186030cba 0x20c3b8873d0e2e 0xc4000805b003a 0x1f2200ec4830042))) (q (q (w 0x5043ae8cf31aa6 0x197415080350e52 0x1f0c30187170186 0x1d72010c6f70bfe) (w 0x1edc3a64031996e 0x82025c8ef026e 0xc42ee873d027a 0x120c3b887cb0cc6)) (q (w 0x1cc025404d8f0e 0x743ae804d0e0a 0x180c3e586630f0a 0x13660087870f86) (w 0xf7c3bf87dd0e99 0x226c394888f17e6 0x84023804d027e 0x177439e87c30d32))))) (q (q (q (q (w 0x1e1c6008785003a 0x3aa010c4830ee2 0x6a4426873302fa 0x23bc025874d0102) (w 0x1f0c33186030062 0x43ae82710f96 0x30043c38021003a 0x842d085d48043)) (q (w 0xec2010c01d04de 0x253c33787c9021e 0x1cf438b80c31382 0xb0c1598059058a) (w 0x8400e82870ace 0x143a00ec4830ee2 0xbba010c5071bb6 0x12e3298031864e))) (q (q (w 0xd4a026c36b1459 0xbb202dc59d12f6 0x21cc27540678412 0x1f2c4ac86110dd6) (w 0x8944e140838222 0x12244ba40bb80ea 0x1ecc57140bf8656 0x39e2cc891281c3)) (q (w 0x912075c6030265 0x3d62ee806f0102 0x34c30189a10dfd 0x31c207bc94f0f86) (w 0xeea07cc6150bfe 0x39c0ac40fb80fe 0x46641282ec81cf 0x6442ac80eb0f3d)))) (q (q (q (w 0x31ea075c08106be 0x4961e089211406 0x4c6003801d1751 0x1ee0d7807b16d1) (w 0x13ba066c0cd194d 0x1be2099c37706fe 0x28c209ecbe7071a 0x741978bfb0162)) (q (w 0x348a058c53f0922 0x742ef414988ea 0x5ce4758c1682e3 0x5e63a884890e9d) (w 0x15f41f7844d08f5 0x254c39e417b8baa 0x205417680fd030f 0x132a0cac76b04aa))) (q (q (w 0x13b46ae41998d66 0x19f41d08b690dee 0x14fc5c2419b8656 0x120c1e98a04833f) (w 0x147c503890a834b 0xcb433841af8a72 0xf141de8c370086 0x2fcc1d08133067a)) (q (w 0xd7c5d386cd0912 0x1a641e188d31056 0x9b440d41338f86 0x1b7c59f877c8373) (w 0x1e6458d41c78f96 0x1caa0e8c7810efe 0x1daa0e9c78f0612 0x1c143b88783119e))))))) (q (q (q (q (q (q (w 0x7be347840283db 0x80e47787a90f61 0x7c2102c0071835 0x2742103c317042a) (w 0x9e448d8ce5016a 0x6f411b8b80816b 0x365c4b6422582fa 0x8be0228d54844f)) (q (w 0x6c43fd87ed1a41 0x32cc5b4848c8477 0x87c2fa81510c3e 0x6c465c823b0432) (w 0x8ee1e087c4843f 0xc941a28931141d 0x2a8429d801d136a 0x26e44c18879064a))) (q (q (w 0x8f6266813d14b6 0xc8421583cf12dd 0x30c3d84245803a 0x9ae0a0875c849f) (w 0x296c19282b90829 0xe0c452426d803a 0x3104043426f8a7a 0x6f45c086a9004a)) (q (w 0x1ffc5888728804b 0x4fc41385db0c36 0x3004012826f0a7a 0x9bc012882709b6) (w 0x60441b40258b86 0x3f409b806f0422 0x227c2728c010f8e 0xa44175853d0346)))) (q (q (q (w 0x68c000802505a2 0x940a285c304de 0x1334367847c804b 0x14f400080251822) (w 0x1e0a012c5c304de 0x2a24076861516a6 0x1c5c3c2888f10d2 0x170c60081f30e7a)) (q (w 0x2e040ad8e10810f 0x1c5c44780870186 0x139414a80970e7a 0x12fc00089dd02b2) (w 0x940a1853d0282 0x170c21e826f0346 0x227c26684ac810f 0x50c0008087037a))) (q (q (w 0x962e1826f004a 0x1cf438b87cf0f09 0x15046198c58810f 0x30c35a426f8396) (w 0xa1629c869c84ff 0x42c4a780a10889 0x299a143c7c30d32 0x40e587270f9a)) (q (w 0x844701814c8517 0x961208024829b 0x215a152c5a70ba9 0x69c10542a78522) (w 0xab62668cdc8557 0x349a157c3f90d3d 0x16441940498092 0x43ae42b5861e))))) (q (q (q (q (w 0x2c06c88fa856f 0x1f0a06cc00103aa 0xd6416e40318062 0x28a423983b908b6) (w 0x97c1df857283ab 0x1b0436185ed0c52 0x64c2a4851d0b2a 0xd04020801503c6)) (q (w 0x18fc60e82011696 0x1b441e187d30bb6 0x1224362837b12b2 0x97e2c5851283c7) (w 0xae603986571351 0x1e0a162c5111a21 0x13ec3c1419f833e 0xb4e0d882fc859f))) (q (q (w 0x98c12b8261043d 0xf0c169863f11a6 0x2ca43c1421f8bb6 0x115c4e78c7a84c3) (w 0x25dc43b42d384c6 0x2ef216dc49705a2 0x4740ce42dd98d6 0x158c1d18095028a)) (q (w 0x1fcc14a82d10346 0x18f44ee800102e2 0x260417380fd00de 0x2204425419d98b2) (w 0x27740ce80fd00de 0x5c400087130c7a 0xb46000873c833b 0x1dac12a870f15a6)))) (q (q (q (w 0x674175800102e2 0x16843f9419d80de 0x128c0cb82e702b2 0xb8c0ce821085c7) (w 0x67631e898102e2 0x2b4c601885f0dfd 0x1c4c3878441010a 0x3f402782550ffa)) (q (w 0x1bc104806705d2 0xcda027c5430ed6 0x175c0178533063e 0xb9c05985830016) (w 0x2b4c601884480cf 0x1bfa042c76b0e1e 0x302c202420980e6 0x8244bf86530d1e))) (q (q (w 0x4389876b010a 0xbc19383370696 0x19c17582550ffa 0x166441c80010116) (w 0x5640d08197177a 0x13c10581c91486 0x2ef40ac8599032e 0x290c29e8c591072)) (q (w 0xbe0008543115e 0x6f463f819505d1 0x672017c001005e 0xbe017863d1072) (w 0x56453e85a1177d 0xbc12082390466 0x4842428b9a805f 0x112c4be404f95f6)))))) (q (q (q (q (q (w 0x1254027800b0232 0x72c0948b0f0516 0xbc2ea8bbd15f6 0x220407b404f8482) (w 0x169411f80010ed6 0x90414982eb01fa 0x13e11c8159009e 0x22b44a3844b0909)) (q (w 0x2408e8bb480cf 0x84404a8485028a 0x5640d181970ac6 0xb7429e8b2f00ce) (w 0x143445c88390396 0x260178001009e 0xbc00481bd0ec9 0x6340c740098002))) (q (q (w 0x2043d5402f8002 0xce41a280990fa2 0x15145d983271272 0x23401784850bbe) (w 0x43998713000e 0x2d6413b402f8012 0x1354327404f8e66 0x1ccc0278d7b0e86)) (q (w 0x70c6bb802e809f 0x205c2de81c503ce 0x55c0f48b7b0596 0x1c0c282eb04aa) (w 0x43b281e5176a 0x1212017c1530012 0xccc00540679ad6 0x56c08f88591766)))) (q (q (q (w 0x69c040863b0e5a 0x1c4c39980fd08c2 0x70c03385df0a8a 0x175c0e280091aee) (w 0x2dec16588170b7a 0xbc173815703d2 0x227a017c0010eca 0x19e00088170b32)) (q (w 0x177c4a78bb91101 0xf7439e80d30b0e 0xbac17481e90bae 0xbc3b5818704aa) (w 0x41658009008e 0x1c140388a4a810b 0x3f417582550e7a 0x24399876b010a))) (q (q (w 0x61a038c0010286 0xbb417480fd04aa 0x1dac017807100ce 0x1c64ee802f8002) (w 0x1cf438280bb0f01 0x2163e887330efa 0x18540d385ff1b49 0x2040b281390c76)) (q (w 0x168413a87f28117 0x2ee0008712811b 0x1014348861b1311 0x302c399877d0656) (w 0x2ec004876b00e2 0x3dc045871881ef 0x1cf405d80090e66 0x1f64622408b8002))))) (q (q (q (q (w 0x12e205dc53b19de 0x9542bb829f0096 0x12e6228bbd05ba 0x16a427f8031096d) (w 0x12c29f88e91172 0x65c0d180bb1102 0x22b2018c0010496 0xc4440815914ea)) (q (w 0x22c1688c0b0e26 0x1dac004802f00e2 0xc40ac86ef0002 0x243b58c0b0e26) (w 0x22c0008071005e 0x36440f6403185a2 0xc400481450e66 0x12e04680711816))) (q (q (w 0x93426881970175 0x243b5804b02b2 0x302c04582d1005e 0x12e000871300e2) (w 0x1ccc38988810eed 0x2400080710096 0x34c39e40318062 0xbc41c80308097)) (q (w 0xaa435a8704805f 0x129443c40318e66 0xe3c0948a5b02f6 0x5c42cc8a9719fe) (w 0xbc1768d3914ce 0x16400087391102 0x22e59c81a700e3 0x2ce42ff88ab053d)))) (q (q (q (w 0x1854657408d834e 0xb4402c408d811a 0x3de16587168177 0x4da08cc0591802) (w 0x594040829d108e 0x22e400e89b30efa 0xba4176825501fa 0x2ec04680d30ed6)) (q (w 0x16400081a70116 0x34c05d408b9672 0xc7c2958c82811b 0xa042f18d8282f7) (w 0x61e14880590002 0x1df40b28d610539 0x164000873d0a76 0x5c46b8876a831b))) (q (q (w 0x75c39e8187031a 0x95404581f30002 0x7420b418780b2 0xa7c063876b14b6) (w 0x121c27886bf0caa 0x11c440a80b716aa 0xe3c2888ddb00e2 0xa4412a8cff152e)) (q (w 0xb24000873d0efe 0x16444082cb0e2e 0x504061804e816f 0x120c4f1833b124e) (w 0x16f420c84170bba 0x376c40b85d70b7e 0x14140ac80070f66 0xa041418725005e)))))))) (q (q (q (q (q (q (q (w 0xb2c38b80b7092e 0x61c440873d0592 0x95404581f30002 0xb92027c0590522) (w 0x2a405d40b78206 0x16460082cb0e2e 0x1012027c04f04aa 0x2494193832519c2)) (q (w 0x2072054c15b0976 0x327a0c3c7170186 0x1ae432a868b0152 0x13c43b587130d7e) (w 0x4f4288823d0596 0x15742b18487092e 0x13342f082c302e6 0x2a602c80010a76))) (q (q (w 0x2a43be81650cd1 0x7cc045877f1802 0x2a605d87170186 0x2a605480ef0231) (w 0xc9208cc5870f05 0x14b42958159054a 0x40ab88d4827b 0x4f42eb417383ae)) (q (w 0x1640b8802e831b 0x6862b38b7a832b 0x4ee0b282c70275 0x439e8abd0efa) (w 0x4ec39e41c380b2 0x13ca09dc0590002 0x23431d40898112 0x24941a6815b0ed6)))) (q (q (q (w 0x1dc4468832503cf 0x22c040808906be 0x14ac288877f009e 0x173c1d1853b0386) (w 0x934054813b0efa 0x1cfc22e413b80b2 0x186c38b83f10186 0x11ac34081430baa)) (q (w 0xc9c08a839f076e 0x16412680010e7a 0x80435b84f0822b 0x1dc20f6c1650912) (w 0x2241ac835f022a 0x13442e784b30746 0x2040f6877d0a76 0x144409d8783092e))) (q (q (w 0x1dfc045824d0386 0x16400080a90e7a 0x2f4c42c813c822b 0x125c649877c8277) (w 0x1cf40f9856703da 0x1643bf808b0002 0x1b745b241c3822a 0x1dac0f3877d02ca)) (q (w 0x1cf40e18783069a 0xd7c3b8813b0002 0x1dfc04583a30112 0x79e054811500b2) (w 0x161c3b583b90861 0x1df40e18783069a 0xd3c0f3853b1772 0x1dc409d83af0e0a))))) (q (q (q (q (w 0x22c1d1808906be 0x439e877f009e 0x2260548059022a 0x16141dc808d080d) (w 0x12fc17f81590b42 0x2ca43b5832b1846 0xd7c34586e30ee2 0x80449987830c72)) (q (w 0x124c3be816503da 0x1cf43bf804f0116 0x2a402c81150002 0x121c649408d8112) (w 0x7f431b88d709e2 0x7cc2678563042a 0x454000877f0116 0x23429d808900b2))) (q (q (w 0x19fc5c683a08277 0x13cc49986bd02b6 0x6320e1c53b06be 0x125c0e1877110b2) (w 0x2a43bf808b0ace 0x636046813b022a 0xc940ac824702f5 0x70e02c89af143e)) (q (w 0x2fa40bd836d0279 0x1afc31f81fd042a 0x1e0c0e1848709e2 0x23429d813b031a) (w 0x1dfc027808b0112 0x2a402c81d7022a 0x16412383608113 0x45404080890a22)))) (q (q (q (w 0x35dc1b0408d8152 0x8a09dc56700b2 0x1c14218876b1652 0x161c3be81430772) (w 0x56429d8bb9113e 0x1e0c56a85d71a12 0x224288808d0276 0x439e81150102)) (q (w 0x16405481d7009e 0x22416488808113 0x95c118408d80b2 0x2a60ac875303b2) (w 0x1d3427983631205 0x235c054854b0432 0x5740b181390c26 0x30c569863b0d56))) (q (q (w 0x22c1878145011e 0x4044873d0efe 0x34e4046871700b2 0x16404488810596) (w 0x21bc1628a96811b 0x87435f82630f06 0x30c569803105f6 0x13c0f9808d0282)) (q (w 0x1c5c000873d0efe 0x16404488810596 0x16fc5bb84e68063 0x7a440b80670bae) (w 0xbc17482eb188a 0x444082cb0062 0x22402781f300b2 0x28a439440318bba)))))) (q (q (q (q (q (w 0x224018873880cf 0x121c2b581188063 0x224440408d8772 0x2a60f98544811f) (w 0x2592018c0810061 0x278c0708927104a 0x16fc2de812916ee 0x205c24b8d6b0536)) (q (w 0x65417585df03d2 0xb24000802f05d2 0x3e412740e180b2 0x120c3b881158186) (w 0x5c43c185df0233 0x16416587170062 0x193441880b68277 0x2de063826318e2))) (q (q (w 0xee423084471685 0x4f640f8cff0bbe 0x2dc4968de70e51 0x31c09e878304c6) (w 0x3843a6813b0ed6 0xb0c16581590e2e 0x22c0f980590592 0x23c05d8031009e)) (q (w 0x7ba018c0890e72 0xd6431a404f8772 0x1572044c5070a12 0x56412385230b7a) (w 0xc429c82c90586 0x91c4fe408b80b2 0x162047c53900b2 0x2b343b540b793ba)))) (q (q (q (w 0x2084356801d0caa 0x3862438495093e 0x2d3432887d31845 0x22c00083530f06) (w 0x1c5c07084510e9a 0x12fc3be81650596 0x148c1238be7011e 0x16405b80310176)) (q (w 0xc421e83748117 0x4f624188208277 0x1dac09e813b0ee1 0xb2c38b80e10116) (w 0x349425f877d02ca 0x91c291808f17ce 0x16429c80bb016e 0x45410e408b8062))) (q (q (w 0x4a40408a4d030e 0x16fc01989270282 0x5943b88aa70bae 0xc439c897d0efa) (w 0x164000808b0e7a 0x2612019c0b701de 0xcc07b408f8046 0x1ce402c808f0f06)) (q (w 0x149c05b40338116 0x22c39c80310066 0x23e0e285048067 0x1e0c05b81190e9a) (w 0xcc023801d0e2e 0x439e803103e6 0x4047403380b2 0x194a047caa70b32))))) (q (q (q (q (w 0x23c3a68b4d1a1a 0x175c3c184730e52 0x1c5c55385270b32 0x59439c82cb016e) (w 0x120c018897d0efa 0x4045873d0066 0x20a439e403380b2 0xbc3a680010ed6)) (q (w 0x2a9c2cc87830066 0x149c2eb84730e52 0x22c39c80590062 0x2d2456f86d6811f) (w 0x118404787710782 0x16242cc85d70f06 0xc439e8aa70a4e 0xbc3a680010ed6))) (q (q (w 0x22c02c87390066 0xa1421d4033816e 0x2fb41fb81f3147e 0xc4440851f0bae) (w 0x1daa045c0331802 0x2f406980470836 0x7cc13f86b50e2e 0x1c1410a80010e7a)) (q (w 0x129c045804904a2 0x142c0d381b91046 0x2fb41fb8325070a 0x147c29c80590bae) (w 0xc40198c011102 0x18fc4158744811f 0xe8c10a86d90daa 0x2b54047808111be)))) (q (q (q (w 0x147c024824702b2 0x300402c803117aa 0x30ea070c0331102 0x2f6420c84830252) (w 0x1d34017897d05d6 0x15bc2b682630772 0x16242eb80010e7a 0x2b543c18bed14ca)) (q (w 0x2f54024824702b2 0x23c509808b00b2 0xc429c8c010a3e 0x22e07080331102) (w 0x20404584870111 0x85404788df0746 0x300428f85390092 0x22601988810062))) (q (q (w 0x3f422784430ee1 0x30bc31b82eb10e6 0x91c12687ed14ca 0x1245f68461042a) (w 0x439e81f30bae 0x2243be851f00b2 0x208c1ac88c3034e 0xcc60088810a72)) (q (w 0x29c4024408b8062 0x147c044808b092a 0xc401988811802 0x14f4684403180b2) (w 0xc439988810482 0x8ec3c1403380b2 0x302c2c080c70e9a 0x439e876b005e))))))) (q (q (q (q (q (q (w 0x342a044c71700b2 0x1ccc120809900de 0x22e3bf80590062 0x384404580951849) (w 0xbac43280fd00da 0x30c04b874d006e 0x5c40a28783022a 0x28241f787710112)) (q (w 0x439e832510b2 0x14ac120853d0092 0xb0438b82950522 0x1ccc02c852d02b2) (w 0xcc23088810062 0x30c48e874c806f 0x249c1af812905d6 0x1dfc000873d0ee2))) (q (q (w 0x1c5c14882410092 0xc439980590582 0x384c22c84611102 0x14b40ac82c1006e) (w 0xc439980590066 0x56414a85d51102 0xde44080330a5a 0x1ccc0008265183d)) (q (w 0x1062036c0590062 0x40c58bcd005a 0x1ccc29e80590482 0x22140a6402d8062) (w 0x13c435f861b005a 0x2ddc09487090912 0xbac2ea878301fa 0x69c0368009032a)))) (q (q (q (w 0xa5401b877d08fa 0x40ac82910582 0x16412080490efe 0x144401887330a7a) (w 0xb644080330a5a 0x1ecc39288070831 0x30f45da82eb000e 0x65400480010e12)) (q (w 0x90429e8563012a 0x1e02c80310e66 0x1c2ea83b70b55 0x158c60482db012a) (w 0x6240d18197032a 0x12401681551a0a 0x444082410a7a 0x1e02c80310e66))) (q (q (w 0x159c08a850d0e99 0x439e80310e66 0x290440f402d80b2 0x36ec30a83b90bfe) (w 0x1184038874d049e 0x1e0c2cc8cff102e 0x1cf438b80c3005a 0x75c164800102b2)) (q (w 0x16400382cb0586 0x9544708c1e805b 0x56c14f8599152e 0x3e470885ff0f06) (w 0x1d3465081030c2a 0xb2c38b80c30466 0x1ccc1648d3902b2 0x1c0eb873d0062))))) (q (q (q (q (w 0x1c2019c0590002 0xde0188733037a 0x83c2b883b911b9 0x2b4c326806f0da2) (w 0x14c40f4826318e2 0x17542eb87830b12 0xcc394847319fe 0x1c5c06180370e9a)) (q (w 0x34e40ac82330596 0x4016873d0ee2 0x75c01887330592 0x1a016c059000e) (w 0x1aa003c05913ba 0x175c0958093070a 0x83c0f8880b0a16 0x1c11981c10a4e))) (q (q (w 0xc4399802d0a82 0x367c3c1400780b2 0xce4208138805b 0xca01bc0071801) (w 0xdc16587170186 0x83c0378b8102b6 0xc439982410a7a 0x1c39c80bb00b2)) (q (w 0x1e003873880d7 0x1b60b081691205 0x16f40de80011b39 0x2f9c249853d0aba) (w 0x1c02c824103d2 0xc439981c1006e 0x56c5c9407180d6 0x2b4c3e9806f183a)))) (q (q (q (w 0x6fc63882630ca2 0x7043bf81bd0e9a 0x1df429e855d097e 0x30c12081e917ce) (w 0x1ccc03582cb0e2e 0xdc05d80590062 0xc403887828063 0x2dc01b4007800e)) (q (w 0xc63e38007800e 0x3ea01bc0070bb5 0x27c202cc3a7074a 0x1c30c406b800e) (w 0x226098878280e3 0x1d8a045c0070f91 0x23e3b4876104be 0x1ef2049c0071291))) (q (q (w 0x1c37840958bba 0x2de61a87908133 0x1e0a02dc49100b5 0x9c43c140bb87a6) (w 0x3be13a878281c3 0x1e0a07cc57d0f05 0x1ff43c140fb8922 0x4662b38496822b)) (q (w 0xa0a094c007062d 0x16643c1412b8ace 0x4ee2cf87828263 0x16d20a6c0070b65) (w 0xf443c14161800e 0x61e2bc878282f7 0x15520c4c0070aa1 0x1c2a6418b800e)))))) (q (q (q (q (q (w 0x65600385c8831b 0x1e0a0d1c2790f05 0x9ec3c141bf84fa 0x71600383128387) (w 0x1ed20f3c0070aa5 0x159c24a41ed800e 0x7f648d878283e3 0x224a104c0070cdd)) (q (w 0x28743c1420b800e 0x8663dd8782841f 0x1f2a10ec0070ce9 0x1c2db4231800e) (w 0x8e600386f68467 0x1f0a11dc00712b1 0x1c1e1424b800e 0x93e00386cc849b))) (q (q (w 0x1e0a128c00712d5 0x1c4a742579222 0x9c62b385ac84cb 0x1e0a13ac7a10f05) (w 0x2a743c14277951a 0x9ee519878284f3 0x1f6a13ec7e10f05 0x2cb43c1427f800e)) (q (w 0xa0e59587828503 0x1e0a142c3530f05 0x1c3ea428b9432 0xa960038a6c8537) (w 0x1e0a076c0ed0f05 0x31743c142a990de 0xb162b38c4a8587 0x1e0a163c56718a9)))) (q (q (q (w 0x159c56442c9952e 0xb6e549878285a3 0x1e0a171c8e50f05 0x325c3c142e5869a) (w 0xbbe0038c7685d3 0x1e0a17dc56714d1 0x1c42742fd9932 0xc4667f87828617)) (q (w 0x2282189c0071695 0x1c4294317800e 0xcc60038b6a8647 0x3632199c00712b5) (w 0x1c4a84337800e 0xcee2b38a668673 0x35da19ec0071a01 0x1c6a843458ace))) (q (q (w 0xd261ec8782868f 0x2a521a5c0070cd5 0x1c4b0434d8ace 0xd462b38700869f) (w 0x1e0a029c0530f05 0x8c3c140b38166 0xd4e0038b688047 0x1e0a1aacc5b0f05)) (q (w 0x6a43c143578fc6 0xd8663187828353 0x1c6a1b5c5e90f05 0x159c5d9436d800e) (w 0xdce2b388b886df 0x1e0a1bacb550f05 0x1c363437f90f2 0xe3e0038456871b))))) (q (q (q (q (w 0x258a007c007001d 0x1c3794391800e 0xe5600386c48727 0x19da1cfc0070abd) (w 0x1c00943a1800e 0xe6e2b3839a8027 0x1e0a1d2c9d10f05 0x1c63d43a78bca)) (q (w 0xec62b38874875b 0x1e0a1d9c5670ec9 0x39c3c143b59572 0xede00389de81cf) (w 0x2ff2041c0070105 0x1c2cd43bb800e 0xf0e00387e8877f 0x1e0a00ec01d0f05))) (q (q (w 0x1c079404d809a 0x49e003812681e7 0x4921c4c3890f05 0x1c03d4125800e) (w 0x5c60b8878280f7 0x1e0a1e2c0071a05 0x2c43c141498292 0xf3e6c087828163)) (q (w 0x3332043c007010d 0x1c09943d1800e 0x9b613687828267 0x8120cdc0070335) (w 0x11fc3c142058ace 0x81e003820687a7 0x1c920e3c007038d 0x8f43c143d78ace)))) (q (q (q (w 0x89e1138782847b 0x1e0a122c2450f05 0x6943c140b5816a 0xa1e0038286834b) (w 0x87a0f1c00703c5 0x1c169421f800e 0xb4e2b382dc800f 0x1e0a0cec19d0f05)) (q (w 0x261c3b0405b80b6 0x2d9a16ec75b0e92 0xd7c01543d98f5a 0xf7e0a988a68057) (w 0x5821f0c0bb1759 0x122466b43eb8b16 0xa341d643ef849a 0xdc302825d05be))) (q (q (w 0xb7e2608c1c84bb 0xe6e39b82630735 0x2d6a1ddc2630775 0xee407c43f184aa) (w 0xd5e1b2835681f3 0xfce332885b0329 0xb22200c3b70eb9 0xb942ad44038a5a)) (q (w 0x8c4331440585fa 0x36ac0f5875d040e 0x55c5dc8a15048e 0x7ae42c852d02a6) (w 0x1d9a103ccf30eb9 0x1ccc103870b068e 0x8541248247046e 0x10263e9824c8493))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc3be80810335 0x1592205c76b0e66 0x1d425f8705075e 0x1df411c819b06d6) (w 0xa5c3ae877f16b2 0x14f429d840a8337 0x14b41248a151c2a 0x20f4094424990b2)) (q (w 0x95439982150f26 0x2f417f85650a7a 0xb942028261141e 0x7405d88ed05fa) (w 0xa5c42c81eb0492 0x14b42eb846f0a5a 0x15920f5c52d0592 0x92626c852d078a))) (q (q (w 0x8dc39980750645 0xc5c3994075842a 0x1c1403a8d090a7a 0x1d743be824917ea) (w 0x19b4296885908d6 0xb960f58345006e 0x2a1a17ec3c50eb9 0xbf45f342ff875e)) (q (w 0x7ac1a2852d05ca 0x7ac162852d0bae 0xb960ab81a083d7 0xc94684853b0335) (w 0x12429685d30276 0x8c2eb413b8e66 0xc8e26c82fe8337 0x14b41918a091891)))) (q (q (q (w 0x2f9c11b88d88647 0x9243ae434582a6 0x9266248a0903ae 0x1dfc1918dff174d) (w 0x6bc126882b0ee2 0xc8e29682c903e2 0x34ac0c28005184d 0x282411b81191a36)) (q (w 0xc8c29d8be7068a 0x54c14b82490746 0x312429682c903d6 0x1daa124c2c5030b) (w 0x1d741e2819b0276 0x9242eb847703d6 0x4ee0c28b950a5a 0x8c25f8c230ed5))) (q (q (w 0xc5c385419b85fe 0x8e433686e30336 0x1d9c3c68d7f006e 0x7ac5ca87330276) (w 0x9242eb8149030a 0x854103413b8a5a 0x1e146bf853b142a 0x9240a481850276)) (q (w 0x2fa209dc1730a5a 0x54c2eb892717a6 0x7ac12381d70a5a 0x7dc09941498276) (w 0x118429e8733186e 0xf1437685d71a12 0x234c29687510e96 0x344a099c1eb049a))))) (q (q (q (q (w 0x6160b281738436 0x14f40cdc1bd08f9 0x61439941f782a6 0x151c37683c503ee) (w 0x8e437181d9052e 0x174c2c4856f04b2 0x8e4451852d0266 0x616129890a8267)) (q (w 0x342469680750e0d 0xf6c60640758a5a 0xc4c43e84d90b76 0xecc09281a70ed6) (w 0x1ccc0b280750bba 0xe0c23085890b46 0x5e43ba85d70ba6 0x14b414b81330912))) (q (q (w 0x7ac0f881850b62 0x30dc0d3833a80eb 0x1d243b084890ec2 0xa5c0c280750eb6) (w 0x93446981f102ae 0x1dca03ac1eb0292 0x1cac2eb8461127e 0xb140c280750f12)) (q (w 0x4ec296823b10e6 0xcf203ac1f103d6 0x37cc395875f05ee 0xdc336838c824b) (w 0xe6a0bcc0750267 0x69c46185d30b12 0x5e43ad8107071e 0x7ac0a4852d052e)))) (q (q (q (w 0x17a083c07503e2 0x14b42e98589030a 0x8e44518125020e 0x4ec0f8807504c6) (w 0x175a02fc1eb0292 0x133408c81b9124e 0x17c172852d068a 0x4ec0f5852d052e)) (q (w 0xe2c17e8be880bf 0xb241fb892708f6 0x52402f85d70ba6 0x54c29681eb0276) (w 0xa7c0b6829c80bf 0x41e269837e80eb 0x98405980af05d1 0x16241f840af8502))) (q (q (w 0x4960d383ee8167 0x83466c81c10231 0x5fc0ac85dd0422 0x5262ab824a8277) (w 0xa820b6c0e50409 0x9942ff810d00da 0x7dc3a682390412 0x1b60ec873d0efa)) (q (w 0x2e04037815b0065 0x30c03682ad0d52 0x1cf44ee82cb0e2e 0x75c120853d0002) (w 0x1ca455a87708067 0x56c70881030222 0xa5438b80c30dca 0x1d345ef81590582)))))) (q (q (q (q (q (w 0x1cf402f82410a7a 0xe7c3b8406d8002 0xdcc2418511034e 0x240ce88771a12) (w 0x1dfc02f806d1072 0x4120853d0e7a 0x51404b886682f3 0xa444568a35023e)) (q (w 0x27a44c08159104e 0xf7c3c380250ee2 0x9629e824102f2 0x4442c580af0ee1) (w 0x30c3b58e110726 0x56c2548717010e 0x56437284bf0582 0x1e14000873d114a))) (q (q (w 0x5e41ef87870066 0x943a6853d0482 0x1dac0698338810f 0x20a0a2c73d1456) (w 0xc0c0a287711136 0x4fc0a187290e0a 0x943a68087113e 0x14f43bf81790f0e)) (q (w 0x1392012c0010066 0x1b4448847d03d2 0x90429e800117be 0x1392036c0250066) (w 0x1444092408387be 0x20e40ce8d091302 0x1df403681f70106 0x14f41208033004a)))) (q (q (q (w 0x672012c0010efe 0xce4ee883905a6 0x20e41df822f024d 0x69c43384f3001a) (w 0x16442c580ed1302 0x1b8446b8d070b12 0x1e1c45482390476 0x1e044ee87850066)) (q (w 0x1df416a877f004a 0x66a006c3190002 0x418c800d02a6 0x1b2c0a087d0801b) (w 0x54418681e10e52 0x1924316807504b2 0x17fc24c81f306f2 0x1e04000873d0472))) (q (q (w 0x13cc0d3837280db 0xd0c1f484c700da 0x3c412f891f02c2 0x235c11c86e10b16) (w 0x1b63c080010476 0x1bc03ac0c30115 0x1e1416586e90e2e 0x1dfc000873d00da)) (q (w 0x944548787001a 0xf3c609821080db 0x25cc55880fd00de 0x177c31e801d0ed6) (w 0x92c301800d00da 0x1b2a036c0010e7a 0x1b410a823f0fa2 0x943c3877f0f02))))) (q (q (q (q (w 0x1c14039805480db 0x15411f803280ab 0x120c1258c8b0cfe 0x1b400488770c7a) (w 0x1dfc0128781001a 0x180c08180388013 0x1dac069824b04ca 0x243a680010e7a)) (q (w 0xd3c5158770801b 0x50c02e40338e9a 0xcc30180c30e2e 0x1d34000873d0496) (w 0x49a004c009001a 0x5040a187290206 0x122c658400d8002 0x180c00687050672))) (q (q (w 0x439e874d0496 0x1cf403a8716801b 0xce38280730002 0x19e40e3858d0f09) (w 0xd74194841f0866 0x1541d582b905d2 0x2f406780fd01fe 0xce403586030cfe)) (q (w 0x2064394803b0496 0x1c143e880730066 0x943c0873d061e 0x150c3be85dd0efe) (w 0x15ca019c0010012 0x1e645d683b910c2 0x228c00685dd15c2 0xe600485430472)))) (q (q (q (w 0xe241748aa307c1 0x49c07e888f0072 0x2400688af0bba 0xcc0a181410002) (w 0x26ac01c83ca8067 0xc394888f0d0a 0x1e403f80fd0282 0xf8c05286030e0a)) (q (w 0x1bec19c808b04ca 0xcac3c383910292 0xcc3b5802f01a6 0x242a1877d001a) (w 0x439e80250f02 0x29434483ca8013 0xcac1c8814907c6 0x22c132803d00fe))) (q (q (w 0x246416c897e804b 0x248c09c4033838a 0xe6336861b0252 0xee3c3802f0eb9) (w 0xafc38b80c503d9 0x1e4087813680ab 0x1b6011831080bb 0x1d61fa84750bb1)) (q (w 0x20e38b80c304c9 0x2f22043c01d0909 0x6040f840ed846a 0x3fe3f5800b0e4e) (w 0x21aa092c5dd1785 0x8b409441278bba 0x5064d9827c8273 0x60c0a085bb0509))))))) (q (q (q (q (q (q (w 0xcd40588219033e 0x3ec00e80051476 0x219c1398158800b 0x53200ec2ed1732) (w 0x2c6262849d067e 0x19c20a0c1af17c5 0x10fc222803d06fa 0x108c210835b05de)) (q (w 0x40c03541458782 0x5e638287290e9a 0x8540d380f51b09 0x92c18583330c06) (w 0x67a0c1c2f70206 0x160028029066a 0xa608f81210015 0x2220c2c14302f1))) (q (q (w 0x180c2f940ad815a 0x36c20b419b8496 0x8cc0598208833b 0x67e24183d28167) (w 0x23220d7c54107d9 0x120c1f041b98906 0x75e67d8314838f 0x2ba0f0c0d30115)) (q (w 0x289444541ed8712 0x77c0db41f78bce 0x6de1af8c3709de 0x24a0efc4091839) (w 0x15a40f7420781fa 0x31c11982090496 0x269c2c480f883df 0xd8c56240f98f82)))) (q (q (q (w 0x2e412d828e841b 0xc7430482f30b26 0x2e60b5862b0be2 0xd4a10cc0930e65) (w 0xcac177422f8102 0x7360e68a208467 0x1be438882b3003d 0x5641fc894a803f)) (q (w 0xaf44c186fd04e2 0x7c5fa82b30856 0x71200fc483010e 0xa8a123c2690512) (w 0x195413186ed1aa6 0x69c07a4249806e 0x92c3018137071e 0x1c1411f875c84a7))) (q (q (w 0x11c039825b8dda 0x94c04183c3042a 0x403142538222 0x94c138c73d04bf) (w 0x85424180870ee2 0x8b43c0427d8e9a 0x17b40a085f50dda 0x7c401582670efe)) (q (w 0x69c3c3817f04a2 0xbd417982f90422 0x1bc03c807f01ea 0xf0c1db869911a6) (w 0x4442ee824b049a 0x94c39e80010eba 0x9f424180870ee2 0x1d3408882190e9a))))) (q (q (q (q (w 0x1e62088c4830ee2 0xa343c3856f0282 0x2bcc12383b7060e 0x228c0608aef0c8e) (w 0x8c411c808b0cc6 0x1c1438b801f03e2 0x88c11080470f02 0x44416a808703e6)) (q (w 0x3f4000875d052e 0x120c3b8810b111e 0xaf44f48158803f 0x29cc2ee801f0e66) (w 0x7e088807101fa 0x1df210ccb9902b1 0x1dfc0d3897716be 0x54c6fa81770232))) (q (q (w 0x5ba0a9ca730432 0x5842b782010936 0xbb4123858f034e 0x2bbc316864715e6) (w 0x11c10d87170182 0x228c46981530e66 0x22c336863f0dbe 0xdc1188239049a)) (q (w 0x3f4085801f0f0a 0x120c3b8808700e2 0x1d7414b811105aa 0xe5200fc25f0002) (w 0x1dfc0bf835f0f32 0x1ccc0d381cb0422 0x7c037808101ea 0x120c3b880870bba)))) (q (q (q (w 0xac14e401f8222 0x1cf43b881a70efe 0xac07e82728057 0x25c0ba800b02b2) (w 0x1dfc1af83950f32 0x69c0de81c902b6 0x3d410889050e0a 0x1dc42ee806f00e6)) (q (w 0xdc32a824b0d32 0x72015c24d11a6 0x12f200ec1750302 0x49c08c877f14ae) (w 0x6da00ec5dd003a 0x7c435d877f0f32 0x33c06480fd003a 0x1ccc015808b026e))) (q (q (w 0x934469867f05aa 0x1cf4125860300ba 0x11c38b401d8ee2 0x180c00e81f31312) (w 0x21c00f873d0496 0xcc200ec1110906 0x1c5c138801f8186 0x7410a8733008e)) (q (w 0x1d741e2801c8057 0x8fc03140718002 0x8544d0825a8183 0x92c301802b003a) (w 0x223c09f80628217 0x120c00e82150216 0x30c060803480c7 0x92c30180630e2e)))))) (q (q (q (q (q (w 0x85401580710e7a 0xda4695401d803a 0x18e23683568057 0x1c610888bd0425) (w 0x30600e88f10649 0x277206dc0db0111 0x1141ca410b8c7a 0xad43a641118086)) (q (w 0x1c2093c75d0e7a 0x22c399806f032e 0x12120a9c5dd0662 0x21ec6fb4175803a) (w 0x6f60de873282ef 0x84616d84531159 0xa60bb802905d5 0x564667859701e9))) (q (q (w 0x1e1a07ac2b308e6 0xd407a817791de 0x180c33187290e66 0x8c40c1808b0662) (w 0x1d74605874d0496 0x1dac38b80c50002 0x5f404840f5803a 0xcc401487330116)) (q (w 0x31407a82b302b2 0x1c5c60585dd02ea 0x1ca2014c01d0ed6 0x40c124803504d6) (w 0x92c041808b0c06 0x1dac06385dd0e9a 0x2e642144035803a 0x20c399809181fa)))) (q (q (q (w 0x1cf406380350662 0x743b587170052 0x55406281528053 0x1c5c00e876b0052) (w 0x2162043c0870053 0x31e188837f09a6 0x9aa07ac0f5010d 0x195439487050066)) (q (w 0x40c03986030cc6 0x22c1258231006e 0x743b580c50106 0x54c07a40338e9a) (w 0x302c019873d0566 0x743b58717018a 0xcc407e8d5e8067 0x1c5c062815904ca))) (q (q (w 0xa401982110ed6 0x54c00e8c0b010e 0x21c06280330422 0x1dac01487171816) (w 0x9540464029803a 0xce0b28d5b0546 0x3a043c01d0ed5 0x198c12586030c1a)) (q (w 0x22c01e82b70462 0x92c30180c51232 0x1cf2046c029010e 0x2343b5878503de) (w 0x1ca207ac01d0052 0x13c059415388e6 0x1c4c39e87850496 0x2343b580f50052))))) (q (q (q (q (w 0x354c64f404f803a 0x13e0278716811b 0x198c01e800f0eb9 0x994045860d0c06) (w 0x21c062824b0462 0x5ec1da400f8052 0x2ce1c8877c807b 0x1cf4399810b0069)) (q (w 0x1c4c02785dd0662 0xd60078001003a 0x183c0d7805b02b1 0x1cc39987050012) (w 0x22c198832700de 0x13c014873d0416 0x400e87130ed6 0x2ca01ac035001e))) (q (q (w 0x74389876b0052 0x1c5c00780350002 0xa62ee8038801f 0x234376403582fe) (w 0xdc32a85dd0eba 0x1cf412586031562 0xa9c1e2813a8073 0xadc01a80bd0576)) (q (w 0xdc0078047003a 0x1dc201ac0870072 0x115457d404f8f72 0x182c007405b8e4e) (w 0xd457480870072 0x3812043c00f008e 0x56c0ac8bdb0382 0xac4195888b0576)))) (q (q (q (w 0x7c43c087850efa 0x8e4371800f008e 0xd4043876b0072 0x204c0074087803a) (w 0x3c023808717ae 0x3a046c03503e2 0x34c63840b3857e 0xdc32a874d0e7a)) (q (w 0x74043876b0166 0x298c092815881eb 0xffc393826f0892 0x1214043808d01ea) (w 0x7c40078047003a 0xaec0074087806a 0x3d606885ec811b 0xcac5b2893d0941))) (q (q (w 0x12fc082410b8bba 0xcac08584a100de 0xce43824105846e 0x1b945d18243017a) (w 0x3c02385dd02b2 0x8dc5ed855c8217 0xa6c25f815b0216 0x1df43cc832b093a)) (q (w 0x177411c86e30efe 0x743b58087006a 0x42e0078047011a 0x3c02380bd0051) (w 0x894313800a8053 0x11c014860b14de 0xcac14d4029801e 0x1df401b802902b6)))))))) (q (q (q (q (q (q (w 0x42c3b5875d0efe 0xa6043801d006a 0x1dc465a82490115 0x1e6411d86d11b1e) (w 0x17743ae874d0e7a 0x42e3b58087006a 0x92c30180910269 0x49601c876a8123)) (q (w 0x1e12014c01d0052 0x1dac00780bf057e 0x1e0411c86e3003a 0xd4014877f0efa) (w 0x740858135810e 0x34c16680908217 0x11c05f8785001e 0x1dac11c86e3001e))) (q (q (w 0x21c3bf810b003a 0xa43c080350efa 0x23ba014c1350e7a 0x21e11880358cc6) (w 0x5e2048c143001d 0x4fc120809118b2 0x3a048c029001e 0x4d6014810b830a)) (q (w 0x1e0209dc13f001d 0x12fc30b88990316 0x1bc013836f026e 0xbec07f81810a22) (w 0x115409087d10016 0x85411f8b0f01fa 0x4d40e58c5905da 0xa404881750276)))) (q (q (q (w 0x24609d810a804f 0x11c01380090051 0x4fc09a4027801e 0x2207fc00f0052) (w 0x3c02381f100b6 0xa401380ff02ea 0xa6158800e804f 0x41a02dccc70bad)) (q (w 0xc446468a09086a 0x1e1a07fc027001e 0x42e3ae8107810e 0x215a09ac5dd0c79) (w 0x25c00580d90386 0x56411a8051012a 0x14601385dd02fe 0x1ca43a681830eb9))) (q (q (w 0x1cf40698126812b 0xa600e876b0052 0x115422482af0b5d 0x14540168b970a12) (w 0x177407d80210382 0x3c0238027003a 0x16a010c17502b2 0x5d4007804708e6)) (q (w 0x1dac0f0873c805b 0x42407a85f480b7 0x268411589a9041a 0x121c3c389ff151e) (w 0x14428a802d0e0a 0x7643b5800f008e 0x1d343ae877f02b2 0x19b412586030f0a))))) (q (q (q (q (w 0x7411d88d7006e 0xe404a80290042 0x1d32010c01d0ed6 0x56401080ff0216) (w 0xe2010c0950052 0x8400e876b011a 0x1df402580248043 0xddc1d480b88053)) (q (w 0x8cc5b2810d020a 0x1cc4d089010f02 0x3c02381f307b2 0x94068823b0f0a) (w 0x5d421e80270efa 0x19b4125867f0c06 0x1b8c11886c9006e 0x5646b781d90472))) (q (q (w 0x4cc39482bb0562 0x1dac007875d0e9a 0xb60108297003a 0x2cc016801d0249) (w 0x1cf465a8024805b 0x10f4013802d0efa 0x840ba801d0ed6 0x2c3df83a48043)) (q (w 0x740d1890f01ba 0x5d40078047004e 0x7600e8021024a 0x2514176845316b5) (w 0x72c0ba802701de 0x2ac2010c00f008e 0x24400e40279a8e 0x72c5c58158805b)))) (q (q (q (w 0x7409a85dd0042 0x24016800f008e 0x3e00e800f008e 0x7624785fb0d4d) (w 0x26ca010c5fb0359 0x3c5cd402d801e 0x11e0078b2e8073 0x3c410404b8e66)) (q (w 0x236007897c80a3 0x177a048c0390e65 0x1ebc3c04095801e 0x2ce0078876812f) (w 0x11c39980811005 0x1cca05cc7290206 0x1e043d780d98166 0xba43b540ef805a))) (q (q (w 0x3fe077875c81eb 0x4dc0eb8cdb15d9 0x4261e88770820b 0x42e3b88c8b0fdd) (w 0xa1c277807f0369 0x42451383c3186e 0x1e643b8804f1916 0x5042a385c30efe)) (q (w 0x3fc0c888d703e2 0x2e6c1a6410d8e9a 0x49600780ff03e2 0x1d34700868d0125) (w 0x59c0824127801e 0x1df4040825d116a 0xee402387330efe 0x198c09384731256)))))) (q (q (q (w 0x18fc12586030462 0x2234092874d006e 0x43600780ff021a 0x3f408181d50e51) (w 0x56c0fb4125801e 0x3c0b68b2506a2 0x269c1958144824f 0x18c209ac0cb0782)) (q (w 0x33cc2c781db029e 0x49c39e8069071e 0x1fc05e81350ed6 0xf0c1a7805d0e66) (w 0x1e143be8ded0f02 0x198c0868771009e 0x19fc30182310dbe 0x17fc12586990d1e))) (q (w 0x13a407f82390dc6 0x5b400541278e9a 0x4bc11941358d4a 0x116c1dc83590292) (w 0x40c39484731452 0x4ee007832b01fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(2,1058472920454586482),(3,549711876442984031727257051178),(4,15705055407),(6,1581242),(7,223),(9,130870426222781319541612573),(14,4206335084793312657414),(15,3691372569),(16,4169342507558486753286),(17,121510666362994),(18,513466988409577494),(19,47832447107086),(20,1035927977504489559),(21,8781708637710000169099),(22,1974503),(23,139102583791803),(24,287),(25,886458763679773548573985464342),(26,226507784462395),(27,432),(28,1925295),(29,117660294545472),(30,1121520566727778418),(31,136355549855860),(35,1974447),(36,139104396075184),(37,1974318),(38,8670956121169920614514),(39,14631256091),(40,1974507),(41,71939166909345409331716210),(42,9187302755272283783182),(44,34155512103393492073570314),(45,14362787854),(46,19193880587),(47,139104395567159),(49,71032472544650382047158386),(50,1135039063197958186),(51,9335052420824926732316),(52,1693489815441162356),(53,213009),(54,1139547609553887346),(56,1071955679106089102),(58,1139540462661181597),(61,463903200903553035),(65,10200997914),(66,8855473083362116239447),(67,8389140539),(68,1035946121862733938),(69,180238),(70,1925351),(71,623994323982949520452337795132),(72,1925166),(73,385050),(74,238),(75,16106659887),(76,62129386946608),(77,563009333223759931),(84,1080995317913796655),(85,954879131560116373),(86,1035946122198278258),(87,8338914727845095194738),(88,113652235457531251960594505),(89,1892527),(90,8338910223695779127410),(91,9150666053128802877545),(92,1085453280492740667),(93,120410953375858),(95,108203325485551235583762519),(96,968390482211733654),(99,9335174024612539990130),(102,11437373171306787553299),(107,25993897478173524536410118),(108,1892398),(109,1035946122064060530),(110,824256600088977543),(112,100617462112370),(115,9335174016363585175666),(116,9187455941986816770182),(117,7084031659498214383642),(118,6457139642003507781767),(119,1892417),(120,563016481593196636),(121,119859251167384),(122,986372990856740950),(123,16711688216),(124,7627032830268672713277070407041111),(125,129208120270962),(127,1892544),(128,9335052420824390131869),(130,6491118875392857350265696187170822),(131,16911966267),(132,128657490935834),(133,12766128746954876444698),(134,76473708761158931033514049),(136,58830448975883),(137,27202970889757340920266758),(138,842271545871089778),(139,707150362641645626),(140,15705333875),(145,67103500542408130997485714),(146,7505387898412198954681877622382619),(147,626472621950170131035644125249),(148,21475369008),(149,819754100241612915),(152,139104933027954),(153,4362559517),(154,569518614692836549243769536627),(156,175929444278313),(157,9335038846246115041307),(158,132506923524311),(164,47834259308566),(165,131945757794346),(166,1693419988130267224),(168,222104838832168),(169,139103053766684),(175,1080966727188471920),(176,206716307144808),(182,7932937721842857205875),(184,15973671026),(185,487304290122605574295806762269036482232358),(187,175938772410427),(195,134704335839346),(196,1657386792527724592),(198,1657386792527921232),(199,1053964373293752467),(200,3408064),(202,1711436585663037500),(204,15053083657681976754216),(205,5838921775),(206,8191327264458147045523),(207,986407080079573106),(208,1139547061005746291),(209,102816619585650),(210,986406525491798130),(212,102816619257970),(214,224307956056145),(219,7342497225312351914061631659786246),(220,986406529451647123),(222,102815948431406),(223,102816350888050),(226,21475369020),(227,8634062633022300176498),(230,8781713157805120544907),(232,109417084915129658790273098),(233,9298194926832661831741),(238,18438258805648117498970122),(239,517972787999858726),(241,2515303550009019421672902249234470),(243,1657386792259289136),(245,1139543211574140983),(246,8338914727844826472562),(248,15436898419),(253,175934746869916),(254,1017928977057505394),(257,562999985562935318),(258,6863013050369096867955),(259,1269807),(260,3691397142),(262,1630361895557357579),(263,1139534964968824946),(270,409875400350056518),(271,4612194984013112729647),(275,623996741539576004203577925746),(279,56628540203050),(280,413),(281,56630687907854),(284,420),(285,416),(286,9187564043225575850098),(290,1121522765482598514),(291,96725355269309309462667282),(293,428),(294,424),(295,58830046847058),(299,124259646742642),(304,1017933926738837618),(306,213014),(310,75264155635162102235725938),(314,986407080079966322),(315,9335174018015335997554),(316,76473745654661923538010226),(317,9335043409226081976434),(319,2398346971951317467150),(321,1017933926738862194),(323,6107512851),(325,1121520564580032626),(333,517972787932479526),(338,63779392733266),(340,1139547610090455154),(341,792729752825872427),(347,1499200),(353,1099002568590942322),(355,9298239943588489093232),(359,9335174026812032729202),(360,76473708756678420748140659),(366,777497074875311477968066723887),(367,108203325485551235583762470),(368,2351296),(369,986406527370879090),(372,986406526230118514),(375,4966629390),(384,160950038792278780000107315206),(392,139104932823154),(408,385046),(411,292766964282376209),(413,842273197957398643),(419,4362461201),(420,1017933924591100018),(421,28723126332),(425,463901001343385614),(426,8634076146574324047986),(432,69823546729544850863652978),(435,8634076146574324023435),(438,29058670640),(442,1139547610090717298),(451,1071985919098724522),(452,1017931725836279922),(458,58830449360938),(463,59380809293866),(464,481941791085092944),(466,102816619380850),(467,9187464955233519591538),(470,63779392602162),(472,76472712537912401219207283),(473,842273197487636595),(475,532540),(477,4243233054552609906714),(481,6107389966),(482,1450049),(491,950359589014364275),(494,121510397894811),(499,921139219441970303187357696050),(501,1693422187489157224),(503,517973337956999210),(505,1445724207648178236),(512,1572924),(513,1139547611097047154),(534,119311441690777),(564,15052962048396000591900),(566,121510733349021),(618,8855473083357954695207),(625,9187577558973267247304),(640,15906463915),(652,114852565094406983399596124),(653,33853944816841031007174696),(732,1085494517279621265),(755,66528037625944),(757,1441214007528095791),(758,213856219643910),(759,13651153631026661179442),(760,216055242899462),(763,34456636623030742931537938),(764,222652312666118),(765,224851335921670),(766,224853617901608),(767,3449143),(769,3514655),(770,3547451),(781,3547423),(784,3186983),(785,213310893555784),(786,3186987),(791,3318099),(799,3547439),(801,3186995),(810,3547447),(815,563016481593065532),(822,3547457),(831,3514703),(833,3187027),(836,186368428949510),(839,3514711),(841,37783101309053563839152154),(842,11437229050620616556559),(844,3514715),(849,1558304301049856059),(881,3449191),(883,28110587807869520008265734),(886,532528),(892,1121528813870252208),(902,1139542662824951925),(972,128658296430691),(977,95667176218673),(978,40686628233238),(979,3383583),(982,136354877808745),(983,7583834159),(1000,16107307089),(1001,3481959),(1011,29058351118),(1013,1058448728514674830),(1014,11142297321521979711530),(1020,157236270161934),(1026,34456525915544702910005271),(1046,13873054991866326212673),(1052,12953419929),(1053,3481903),(1055,75264635318068610969821394),(1057,9150638968851158327395),(1060,307042983687456023622700843014),(1066,75264635367608206870896850),(1068,139103053766856),(1083,15503966383),(1087,6125552635188981368508883293814790),(1093,13208413754460270542886),(1095,14631010331),(1100,3481969),(1105,3449203),(1108,138554573144173),(1110,12550840474),(1111,16040878255),(1112,1918659564040838266886),(1113,32340684347767820887670790),(1117,13208332681418425950255),(1119,1071985919098314891),(1121,1139543212648317098),(1122,16980344949),(1123,9335052420824927125704),(1125,139104932815061),(1129,3481963),(1131,3416427),(1132,75264524642109965081100456),(1139,13577366650333239574576),(1143,175930249584699),(1144,999917328870744214),(1145,999919527894032538),(1147,74961592138866218083991577),(1148,1058470171944280203),(1150,8634112159971199967296),(1151,999917328266371207),(1159,986391134678147211),(1167,68727597850712),(1175,175930249584669),(1207,8486502191785355919560),(1209,157236001693722),(1210,13208413754460270772294),(1222,8670969634721743126733),(1227,8191340772507713495179),(1235,1540287703315832914),(1254,139102986543307),(1261,136902151143596),(1269,1666466560019808338),(1284,139103053611165),(1299,1630361895557636173),(1300,9335052420824926757018),(1306,120409074057373),(1326,139103993299117),(1346,1139544862251368629),(1349,1067475172176052429),(1351,1441220608355999797),(1365,9335169523761758757043),(1367,1842034374364004401),(1368,157236001693710),(1377,17531416866987303042629638),(1397,224854087524358),(1398,1747432393037717551),(1399,222657211752454),(1401,1819489987075645487),(1402,120409073991837),(1407,981904030141407378),(1417,136903762042904),(1426,8486502191235264069766),(1431,16175055023),(1433,71939609680754869359984774),(1437,1135039063399309484),(1438,1040449725651321031),(1440,31131758528153741401669642),(1446,1396179110363324454),(1452,126456051392551),(1455,13355960682153648021546),(1494,8634076146023963771018),(1495,968374537145409671),(1496,8670987648018593210506),(1502,1139544862251368620),(1520,21543215118),(1525,139104932954293),(1530,132505379938449),(1532,13355929156955920621615),(1539,136349643120727),(1556,8486502191231237406803),(1570,1053945129088696492),(1577,842273747646120104),(1579,1080990361923018823),(1584,8670969634171383144587),(1593,136901480054956),(1594,16711606444),(1605,14630608971),(1614,183623408468015),(1621,118207768879242),(1625,222654258888719),(1657,8120705072),(1671,157233853874183),(1679,950361788171845811),(1692,1139547611030438069),(1709,13208332681419566800943),(1715,1425423),(1719,10537345040),(1732,76473450479738993033724076),(1756,9298212957725321977899),(1782,157244792987695),(1787,842273747645841542),(1792,16175054894),(1795,131953073455153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2abc28881ad0319 0x16242c7858d0bb2 0x7ec0348cf308e6 0x49c3c2877d0982) (w 0x1b24331810d0f02 0x49e07f82310dbe 0xa1c2f683bd0c45 0x8343518329144e)) (q (w 0x92c34c81091916 0xb7c00d877f0ee2 0x1e143be878112ea 0x1e64027877f0e9a) (w 0x64446b82390dc6 0x6e07f810d024e 0x79c27a82150555 0x1ebc1cb83990e66))) (q (q (w 0x42603782310d92 0xb7c3d6813702b6 0x1df43c0812512ea 0x1e643bf874d0f0a) (w 0x1b8c45188d70036 0x92c11c81910c06 0x6e07f810d024e 0x8c433181770e99)) (q (w 0x17e200dc01b021b 0x4dc1ca80110082 0x99c16c82d704ca 0x17f40a886db07ce) (w 0x92c30182f305ea 0x712020c2391146 0x6c3ae412787e6 0x50641685d48037)))) (q (q (q (w 0x1df2033c00f00cd 0x2ec3b580ff0276 0x3f408180670036 0x92033c04f0e9a) (w 0x1e1a097c233025e 0x34c07a406780ce 0x24c70040f5817a 0x3840384145801e)) (q (w 0x1c62a0817d175e 0x1e411682290601 0x20404840e18dda 0x35a0a7c031026e) (w 0x1a8c14383b911ee 0xfec3bf877106be 0x3c05e824b0d32 0x124c107801100f2))) (q (q (w 0x9941258603026e 0x53c07f801b052e 0x3e206bc0670e9a 0x1df43b886a307fa) (w 0x53c249877f0f02 0x99436f868f0d32 0x35c3b582310496 0x1e140a2801b01fe)) (q (w 0x1df206bc0670e9a 0x8c436f87810282 0x25cc39e41418046 0x180c0a081518ed6) (w 0x6c07f80d70496 0x35e0338785028a 0x1e1a0a0c6890791 0x1c46b340d781ae))))) (q (q (q (q (w 0x92c301813700de 0x99405e80bb164a 0x2a2c2eb4155801e 0x15c42c815506e2) (w 0xba405d88f1118e 0x15e0078265017a 0x55600783670015 0x5ac0d6822d0131)) (q (w 0x17c444584210c56 0x1e419580f90bf6 0x1e04040877d0f5a 0x53c2498785052e) (w 0x1b8c34782310dbe 0x180c09b80110472 0x15c3b580cb0496 0x3fc3c38265028a))) (q (q (w 0x4606b80670036 0x30202bc41f0bcd 0x48c1b284fd00ea 0x2b42498859118e) (w 0x2bc174819f11e2 0x35c0a8800f0176 0x92c30180bd0036 0x19c07f801104ca)) (q (w 0x124c031842c80eb 0x2ec057819f11e2 0x30c398876b0e3e 0x1d643a3813301a6) (w 0x4413280bd00ea 0x35c033801b01fe 0x6940384011801e 0xd63d380348037)))) (q (q (q (w 0x1d32031c04f029d 0x44a008c011010e 0x11404e80d1125e 0x198c21e812f004a) (w 0x2bcc37640458462 0x8c43318a8f1966 0x46008875c80cf 0x1daa038c07f1a1d)) (q (w 0x22203ac2051852 0x1d4351408981c6 0x1a6405e87330216 0x1d3412582650126) (w 0x3c3bf804f0ee2 0x1ccc01a8dec80eb 0x1d340368787008e 0x1dac0758e0080db))) (q (q (w 0x13c3b8801100da 0x502036c00f0efe 0x1a6403f86a30142 0xd41a587f900ba) (w 0xbe434984630406 0x8c1fd83110f0e 0x1e402c40358ee2 0xcac11983a1043a)) (q (w 0x1b43c080350ed6 0x18c3bf8c8b00ea 0x1d343be8771009e 0x1ca201ac0ef0022) (w 0xf0c09980731ade 0xd43a6877101e6 0xacc2018c72806b 0x16613b80c6809f)))))) (q (q (q (q (q (w 0xc7c190842f06c1 0x36240f2804880c7 0x18409640499186 0xeda030c0ab0236) (w 0x2c941dc857305b2 0x180c0458137017a 0x3c11c88a30496 0x4c413b885480db)) (q (w 0x9d203ac00f0176 0x39407487a5064e 0xba44798359017a 0x1e600780bb08be) (w 0x2ec0988277107d 0x6c40a54099801e 0x21dc399808d0efe 0x2ae016874d001e))) (q (q (w 0x24c3bf87990249 0x1d3459787330092 0x3c11c88a303e2 0x1d34118866302ee) (w 0x232c0a980608093 0x2f417b8147164a 0x49413283b7057e 0x1dfc11c88a30566)) (q (w 0x1e6403680730e0a 0x5b40f8813511f2 0x1243c087af0e66 0x1d3401a819111ae) (w 0x5dc00780110156 0x1863a682310cc6 0xedc24e84c30081 0x170c01c877f0f32)))) (q (q (q (w 0xcac11c86e30b62 0x41c3be87af0e66 0x1843b580490f02 0xd4055819111ae) (w 0xd5201cc74d0022 0x1be42dc8bf508da 0x9fc19b82150e0a 0xbe405c80810362)) (q (w 0x13c02387870e66 0x106007808d0efe 0x1263a68059020d 0x1ccc040822300a9) (w 0x1e04024876b0166 0x24a020c74d0082 0x1d3403a876b0276 0x1d340238733020e))) (q (q (w 0xd401c80410efa 0xac59d40478022 0x14c0e681230902 0x6c2a0800b009a) (w 0x49a00dc00f0176 0x124c45482c30b12 0xbe412280890036 0x6e3a680990f0e)) (q (w 0x20403c8be10bd5 0x1e1c17c801b0e66 0x1043a680890132 0xafc38b401b8f02) (w 0x6c3b58025018a 0xe4020877d008e 0x6e01a843d0022 0x4da012c0870f2d))))) (q (q (q (q (w 0x180c03880e115d6 0xee44f5402b8496 0xe6007896f09c6 0x1cca020c8c50add) (w 0x3c4c640098012 0x106c1e68b3c808f 0x126216800f082e 0x5a404580151115)) (q (w 0x5611c86e3019e 0x13632a81650541 0x672027c1e31175 0x2fe2029c00f07aa) (w 0xcc0a4404f809e 0x1ec066801d01aa 0x13a40b2832b1ab6 0x8e437180370caa))) (q (q (w 0xaa468f8374803b 0x156007841a8067 0x105a02cc00f0839 0x3c4794061801e) (w 0x1ce007899680db 0x2eb203ac00f118d 0x3c6304079801e 0x21e0078a2880f7)) (q (w 0x23fa055c00f06cd 0x3c0c740ad801e 0x2ce0078226815f 0x402003c00f000d) (w 0x3c47840b9801e 0x31662b88ba801f 0x1cca063c5410e65 0x5f439940cb8396)))) (q (q (q (w 0x3460e48732819b 0x1cca06ac1f30f45 0x7cc59940d7915e 0x38e5d8873281c3) (w 0x1cca06ec0dd0e65 0x2ebc39940e58fd6 0x3ae0f988d881d3 0x1cca077c1f31889)) (q (w 0x243c39940f382be 0x2160f9808481f3 0x381a076c0ed0e65 0x34008410183e6) (w 0xc4404c80228023 0x46e006875c8217 0x13545a641238f5e 0x195414b81230ea6))) (q (q (w 0x743af4123806e 0x1e2a00ec00d0e92 0x1dac00e87af018a 0x48c16784870216) (w 0x24411c86e3052e 0x41c08d401d8022 0xc0200ec74d003a 0x7203bc07700fa)) (q (w 0x14a00ec08d00a2 0x1e6402040538866 0x228c08d813302a6 0x743a682630472) (w 0xd741f284688083 0x74404d802b0ae6 0x22a43c387810f32 0x10f411d88d70266))))))) (q (q (q (q (q (q (w 0x7411c88a304c6 0x343a680410eba 0x1d34020875d004a 0x46a012c01d001a) (w 0x960068025006a 0x92015c30703b9 0x1624003402581b2 0x1da439184730baa)) (q (w 0x6c41dd810305ba 0x1d8c3b08263043e 0xdc302800d0e92 0x943d7801d004a) (w 0x34e401940078f02 0x1e003801d052e 0x4400380d70129 0x1c04b811a800f))) (q (q (w 0x12c003c11b021a 0x6ac10b87ec804b 0x12d40cb80ea806b 0x13a020c4cd0a76) (w 0x1d7c47e81b102ca 0x8ec46b86e30ec2 0x7e4082404f8472 0xedc376816305e6)) (q (w 0x18fc1188663169a 0x13c01b86550c36 0x742e1874d004a 0xa44019404f801a) (w 0xa5c249804f0552 0x2822019c011003a 0x1c1410a85d50b72 0x1d741a386ed03f6)))) (q (q (q (w 0xcc02081190262 0x341188663004a 0x44003801d052e 0x1bb418381728023) (w 0x1b8c1188663038a 0x86c40240338472 0x1bb414e82a1060e 0x19541188663038a)) (q (w 0x86c03b4041806e 0x1e3c3f68353006a 0xdc31f87971b72 0x943a6801d0022) (w 0x8c433188ef0236 0x1a008c11b0e9a 0x1e39e8011005a 0x1c006801b0235))) (q (q (w 0xba006c2d5000f 0x1a2008c00702e2 0x6e11886df0e1a 0x11cc04385011555) (w 0x1c08e80b9146a 0x6f4048801a803b 0xecc00d4025800e 0x6e0488025000e)) (q (w 0x1e543cb80b707d5 0xfba012c2310dbe 0x9401ac77d1152 0x2440044025834e) (w 0x1de0e2808e809f 0x1ca43ae83090f0d 0x198c03b82ed023a 0x1e1400380250462))))) (q (q (q (q (w 0x6e048801b009e 0x1dfa012c2ed000d 0x73c0034035806a 0x1de0658006809f) (w 0x1a03ec115000d 0x47c00340878242 0x25608e8006811f 0x1a04dc2e7000d)) (q (w 0xbc400340b785d6 0x31600681ba8173 0x1a065c00d04d1 0x6f400340d78346) (w 0x346068800681d7 0x45a081c1bf000d 0x22b40034105801a 0x42e0fe8006820f))) (q (q (w 0x1a086c27b000d 0xa2c003407380e6 0x38e0718006822b 0x1a072c0e5000d) (w 0x314c003411795ea 0x1ee03d80068233 0x1a089c00d0225 0xcec003411b8352)) (q (w 0x3be0778006823b 0x1a079c0f3000d 0x3e400340af815e 0x4e006801281f3) (w 0x1a08fc3a5000d 0x3456141218712 0x2d605a80068247 0x1a017c02f000d)))) (q (q (q (w 0xec00341259bee 0x1e0dc80068077 0x91a093c00d036d 0x34022412d801a) (w 0x4be00685f6808b 0x102015c00d0055 0x2443bf400d801a 0x175c05e83b08083)) (q (w 0x4ac05b80fd04ca 0x1e2003cbeb000e 0xcac07e84070772 0x1c3b5897301a6) (w 0xfbc1ca851106b2 0x186c39e877d0f32 0x244125868f006e 0x10406881a70036))) (q (q (w 0x1e0d38091006a 0x1dac21980ad0071 0x1e64005808312e6 0x228c01b861b0e7a) (w 0x23c04380fd0472 0x24400d8007004a 0x4c161876a800f 0x1d7403487290b12)) (q (w 0x26c0e340138e7a 0x1b7c009401b84c2 0xbc009c231006e 0x1c068801b003a) (w 0x25ca01ac0910926 0x1df43ae8787008a 0x1cf430d80090073 0x34400d876b006e)))))) (q (q (q (q (q (w 0x24400380350926 0x1060988bbc806b 0x124c075811513b5 0x11401c873c808b) (w 0x6c3b580370c36 0x124c075804101a2 0x6e0038091006a 0x2ec0f680b30015)) (q (w 0x2642c4803e806b 0x9201cc4930586 0x4c1ba831107ba 0x2442498039005e) (w 0x4e00d8117000e 0x30442c89cd00e9 0x1134188400f801e 0x16bc12b80aa8073))) (q (q (w 0xa0c16180bb006a 0x1f41d38082807f 0xfc01280fd010e 0x244249873d04c2) (w 0x4e009801b000e 0x4c3b5843d0051 0x15c02a4007800e 0xc9c084808b017a)) (q (w 0x2fc4ba815b0ed6 0x1eb43ae879905be 0x234c3c2877d0efe 0x3cc000824d0fa6) (w 0x269c06e8c068027 0x1a3c3be800b0ed6 0x3e413083b90496 0x4c06b83490216)))) (q (q (q (w 0x4e04880070926 0x1c00980eb18e9 0xa606680ec8037 0x1ac005870518ea) (w 0x2e407c80fd011e 0x49401487048083 0x9407e808700d6 0x6c15e80410232)) (q (w 0x1e02580070026 0x1e32009c0090801 0xa34458401b9086 0x5402e82870272) (w 0x1df43c2873d0026 0x186c33680090eba 0x1b7c0348013806e 0x322c1cf82310a2e))) (q (q (w 0x1dc3c0877f0ee2 0x560128007034e 0xa606388bf01c5 0x4a403482290025) (w 0x8c43ae866d0dbe 0x1dfc0048c8b006e 0x392009c7710f02 0x4dc24f806f02b6)) (q (w 0xdc126861b0fa6 0x3f40098029090e 0x543c087ad0efa 0x11840864013800e) (w 0xee4222824f01fa 0xeda00ac77106ea 0x543c380650056 0x1c414381270f32))))) (q (q (q (q (w 0x234c09c8c8b00ba 0x1d74336861b0d32 0x2401b824b049a 0x4c04884930efe) (w 0x1c3b887810e7a 0xcb417740098096 0xa1c02e812700fe 0x1dc43bf87991916)) (q (w 0x93430d88d30efa 0x4e0038091006e 0x3a4044811b0015 0x124c00980d7016a) (w 0x1e00480070122 0x92004c03906e9 0x3640034013834e 0x92c33f839c800f))) (q (q (w 0x1df4117873c802b 0x1c5a014c1a7000e 0x47200fc73d003e 0x7a416840298052) (w 0x96414e402b8342 0x1914096856e8073 0xe45980030b1e 0xe540b3837b1091)) (q (w 0x93441d820107de 0x1a0c57783c68083 0xd0c26486af0d62 0x247c0b083ad07c6) (w 0x8c436f815d0532 0x582022c0cf0b16 0x7fc10088b30326 0x1b9a01cc0450072)))) (q (q (q (w 0xa2432f81950702 0xa6a022c0a70246 0x44402281670032 0x92c301808b026e) (w 0x8e4451856f0dd6 0x1b7c12687d30162 0x17ec0cc40458462 0x7fc00c83410326)) (q (w 0xa2025c29b03be 0xa4c5424029820e 0xa202bc15701de 0x1a014c007040e) (w 0x2c4c030405d8102 0x9405b802b07ae 0x4dc3b580fd00ae 0x186c05e80c301a6))) (q (q (w 0xb400380370116 0x23439e802900ba 0xcc4003402b8052 0x176046802880af) (w 0x1c7c3d782cb0ed1 0x24bc08940618f3a 0xc9c64e836306be 0x1e4438e843300aa)) (q (w 0x32405e86ed0446 0x1d7202ac0cf0186 0x19b433f805501ee 0x2ac43b58061026e) (w 0x22c061824b0c06 0x1c015805d006e 0x1e1202ac0070102 0xee410082990bde)))))))) (q (q (q (q (q (q (w 0x124012806d034e 0x8e445180370c7e 0x30c38b80bd000e 0xe7423180208093) (w 0x322c3b885190366 0x1243bf878500ca 0x32411886eb0cfe 0x4dc07e808b019e)) (q (w 0x86003824b0c06 0x1e443cd82c70071 0x1b7c32a87870042 0xdc31f84990462) (w 0x1dac04580cf0192 0x92c30181371562 0xa402a8081000e 0xb4003805d0056))) (q (q (w 0x45a010c73d0052 0x1ebc3ae401d803a 0x1e0401080070002 0xae18281c48053) (w 0xa201cc0450549 0x7d40254045805a 0x27424481110082 0x2d02024c0370c7e)) (q (w 0x122418380330222 0x85c04e877f0092 0x24c19885b1076e 0x151c3be80810dda) (w 0x5bc43f403380a2 0x15610d8aed0c42 0x1c0228033056d 0x15ba019c0290042)))) (q (q (q (w 0x32c64e820109da 0x1543218019002e 0x314100401795da 0x92c33f80168033) (w 0xdc31f82391146 0x14401440178102 0x29405185ee80ab 0x228c132808b00ce)) (q (w 0x2841d6405d8472 0xadc0104061813e 0xdb410b804880cb 0x24c19887950f1a) (w 0xa6a024c0370102 0x1045a088b3065a 0x44401582170436 0x1df43cc872906da))) (q (q (w 0x204336801d0efe 0xcc4049809d006e 0x1dc40098b5e803b 0x235c00e877f0efa) (w 0x151c04980fd0476 0xcb40014013800e 0x44402081f50536 0xdb424482170436)) (q (w 0x124009878f0f2e 0x2041988093013a 0xdc3368547052e 0x15400382391146) (w 0xcc02280290042 0x146c078400380ca 0x17bc1e3831b07ca 0x2bb431786430196))))) (q (q (q (q (w 0xdb410b821b15e6 0x62009c66d151e 0x85c5768b410c4a 0x53200cc63f06da) (w 0x17bc2b783fd0936 0x190c00982010196 0x64576810f0086 0x92c301813706da)) (q (w 0x228c11886df0c7e 0xdc3368a8f0472 0xeda009c05d00c2 0x85c0258b41060e) (w 0x1e3400d836d0222 0xdc31f80810f2a 0x661988093013a 0xdc3c4801706d9))) (q (q (w 0x5e1988093013a 0x162c00984890071 0x642c58a8f002e 0x14401b866d0102) (w 0xcc02280650006 0x151c0108297000e 0x40447340038052 0x382009c7810076)) (q (w 0x1c29f80fb065e 0x3f408f40178006 0x1c0408003026e 0x1a00dc0310033) (w 0xda00ec75d012e 0x14400e4021809a 0x1bb410b800c8053 0x661708018801b)))) (q (q (q (w 0x6e00d801f000d 0x61c10480bd0181 0x1754077852b04aa 0x1c02f820f0bae) (w 0x84003401f8006 0x2ec036826c8043 0x32aa015c00300c6 0x10cc05d819f00f6)) (q (w 0x15a018c0030036 0x67a019c76b01a6 0x2ec03d801b1956 0x11bc02340378006) (w 0xc05d8037085a 0x843be40398036 0x106019873c8077 0x2c192804f070d))) (q (q (w 0x14090820f002e 0x1629f800301f6 0x5e0b2812f0539 0x14c01580870015) (w 0xae001801b074e 0xdd4073843704f1 0xc08a801b03d6 0x1160cd876a8087)) (q (w 0x15a015c0070056 0x124c001800901ea 0x1cc1c284808013 0x14c130807d02aa) (w 0xf400d83a70176 0x74c2f5403d8006 0x8c401086630f16 0x124c01e876b01a6)))))) (q (q (q (q (q (w 0x260158009000e 0x2404a80f50075 0x92004c02b0006 0x41403e802185c6) (w 0x6c1d38261007a 0xcc0018493087a 0xac24980090086 0x2639e80290eba)) (q (w 0x11400183c50479 0x96003801d0eba 0x39c081843315fd 0x6c02f82a906ea) (w 0x32015c003022a 0xac3ae878716b2 0x1c2498003003a 0x1cf400480250052))) (q (q (w 0x3634a808a8013 0x17fc0018017000d 0x86c00680c90efa 0x1e1467981c5042e) (w 0x17fc11886630eba 0x2407f80070472 0x82004c0190e7a 0x240178003010e)) (q (w 0x37c19a8058801b 0x2ec006800b002f 0xc002801b015e 0x16004802f0002) (w 0x93444c80d50311 0x1401185d70a22 0x1c01687d10f02 0xbc001801b0286)))) (q (q (q (w 0x297441c40058012 0xbc00180390046 0x1f200cc01b0012 0x34130800f01be) (w 0xc107801b0176 0x1cf2006c009005e 0x2a40068023003e 0x1c00280190926)) (q (w 0xc008802f0002 0x50c00d40058012 0xd6400a400d8012 0x2ec00b800b00e6) (w 0x20404680af0036 0xb400687d1000e 0x2264009400f8006 0x1dfc003830f049a))) (q (q (w 0x3400780090fa2 0x1daa007c02d011a 0x1440188011810a 0x3400780090002) (w 0x1ab445d4013800e 0x16407e83270fce 0x10b424380df00da 0x1df401b80350016)) (q (w 0x1cf405d80db00f6 0x204002801b0006 0x40078013000e 0x1c00680110012) (w 0x2e00780090002 0x1c0408b59004d 0x4007813d0ed6 0x439e80090016))))) (q (q (w 0xf402d400b8012 0x14000801b027e 0x3c24980070102 0x102006c0090016) (w 0x3c249800d007e 0x4002800b0006 0x223c04940018012 0x400d8009027e)) (w 0xe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h48 h55 h59 h61 h79 h80 h92 h94 h95 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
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
  have good : Claims4 f s2570574 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1155 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3335⟩,⟨(R u39 (R u15 Z320 15) 39),(R Z1283 u81 81),(R Z2381 u112 112),Z3688⟩,⟨(R u15 Z620 15),Z1509,Z2736,Z3902⟩,⟨Z962,(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1190,Z2226,Z3491⟩,⟨(R u1 Z421 1),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z664,(R u98 Z1736 98),Z2782,Z3945⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2998,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u1 Z207 1),Z1217,(R (R Z2299 u47 47) u61 61),Z3547⟩,⟨(R u15 Z517 15),(R u92 Z1432 92),Z2652,Z3810⟩,⟨(R u80 Z817 80),(R u34 Z1802 34),(R u127 Z2847 127),Z4045⟩,⟨Z1053,Z2076,(R (R Z3118 u123 123) u128 128),Z1053⟩⟩,⟨⟨Z275,Z1247,Z2329,Z3613⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),(R Z2695 u114 114),Z3860⟩,⟨Z926,(R u39 Z1867 39),(R Z2909 u128 128),Z4074⟩,⟨(R u18 Z1087 18),(R Z2115 u97 97),(R u63 Z3265 63),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1171,Z2197,Z3366⟩,⟨(R (R Z350 u79 79) u103 103),(R u18 Z1293 18),Z2499,Z3706⟩,⟨(R u15 Z630 15),Z1516,(R Z2748 u125 125),Z3914⟩,⟨(R Z966 u81 81),(R u98 Z1938 98),Z2965,Z4153⟩⟩,⟨⟨(R u65 Z128 65),Z1197,Z2243,Z3498⟩,⟨(R u65 Z440 65),(R u92 Z1375 92),Z2624,Z3787⟩,⟨(R u80 Z701 80),(R u39 Z1752 39),Z2789,(R (R Z3952 u48 48) u112 112)⟩,⟨Z1025,(R u39 Z2018 39),(R Z3013 u114 114),Z1025⟩⟩,⟨⟨(R u65 Z225 65),Z1224,Z2304,Z3564⟩,⟨(R u15 Z524 15),(R u92 Z1438 92),(R Z2670 u50 50),Z3826⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R u98 Z1828 98),Z2872,Z4050⟩,⟨Z1063,(R Z2088 u33 33),(R Z3199 u61 61),Z1063⟩⟩,⟨⟨Z293,(R Z1256 u17 17),(R Z2351 u48 48),Z3617⟩,⟨(R Z560 u79 79),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2700,Z3868⟩,⟨Z937,Z1888,Z2922,Z4078⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),(R u63 Z3271 63),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1180 u95 95),Z2209,Z3460⟩,⟨Z363,(R u92 (R u82 Z1316 82) 92),Z2525,Z3724⟩,⟨(R u15 Z634 15),(R (R Z1628 u28 28) u31 31),Z2753,Z3924⟩,⟨(R u18 Z982 18),(R u98 Z1949 98),Z2978,Z4158⟩⟩,⟨⟨Z175,Z1208,Z2258,Z3521⟩,⟨(R u65 Z447 65),(R u92 Z1423 92),Z2636,Z3799⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1781,Z2799,Z3960⟩,⟨Z1038,(R (R Z2058 u103 103) u112 112),Z3071,Z1038⟩⟩,⟨⟨(R u65 Z232 65),Z1228,Z2313,Z3577⟩,⟨(R u15 Z530 15),(R u92 Z1444 92),Z2680,Z3835⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1839 98),(R Z2883 u55 55),Z4060⟩,⟨(R Z1070 u81 81),Z2096,(R (R Z3224 u125 125) u128 128),(R Z1070 u81 81)⟩⟩,⟨⟨(R u15 Z308 15),Z1265,Z2364,Z3632⟩,⟨(R (R Z588 u16 16) u28 28),(R (R Z1499 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨Z948,(R (R Z1901 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),(R (R Z4124 u48 48) u112 112)⟩,⟨(R Z1126 u94 94),(R u98 Z2151 98),Z3319,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1186,(R Z2220 u123 123),Z3465⟩,⟨Z402,Z1355,Z2594,Z3739⟩,⟨Z652,(R u92 (R u80 Z1649 80) 92),Z2767,Z3934⟩,⟨(R u82 Z1000 82),(R u39 Z1971 39),Z2992,Z4162⟩⟩,⟨⟨(R Z193 u66 66),Z1213,(R Z2271 u112 112),Z3539⟩,⟨Z469,(R u92 Z1427 92),(R Z2644 u123 123),Z3805⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z1794 u97 97) u103 103),(R u127 Z2834 127),Z4039⟩,⟨(R Z1046 u17 17),Z2064,(R (R Z3096 u28 28) u59 59),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),Z1239,(R Z2325 u125 125),Z3591⟩,⟨Z541,Z1453,Z2690,Z3841⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1852,Z2897,Z4064⟩,⟨Z1076,Z2109,(R (R Z3228 u94 94) u125 125),Z1076⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1274,(R Z2376 u112 112),Z3641⟩,⟨(R u92 Z607 92),Z1504,Z2729,Z3884⟩,⟨Z952,(R u34 Z1910 34),Z2948,Z4130⟩,⟨Z1135,(R u98 Z2163 98),Z3325,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1158,(R (R Z2193 u47 47) u59 59),Z3337⟩,⟨Z329,(R Z1285 u81 81),(R u127 Z2420 127),Z3697⟩,⟨(R u15 Z621 15),Z1510,Z2738,Z3908⟩,⟨Z963,(R u98 Z1932 98),(R Z2962 u123 123),(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z125 65),Z1191,Z2231,Z3493⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R Z665 u79 79),(R u98 Z1739 98),Z2783,Z3946⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2011,Z3003,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u1 Z211 1),Z1218,(R (R Z2300 u47 47) u61 61),Z3553⟩,⟨(R u15 Z518 15),(R u92 Z1433 92),Z2654,Z3813⟩,⟨(R u80 Z820 80),(R u34 Z1813 34),(R u127 Z2850 127),Z4046⟩,⟨Z1057,Z2077,Z3177,Z1057⟩⟩,⟨⟨Z281,Z1248,Z2335,Z3614⟩,⟨Z554,(R (R Z1471 u31 31) u61 61),(R Z2696 u114 114),Z3861⟩,⟨Z934,(R u39 Z1868 39),(R Z2910 u128 128),Z4075⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),(R u63 Z3266 63),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1176 u95 95),Z2201,Z3424⟩,⟨(R (R Z351 u79 79) u103 103),(R u18 Z1305 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3719⟩,⟨(R u15 Z631 15),Z1519,(R Z2750 u125 125),Z3916⟩,⟨(R Z967 u81 81),(R u98 Z1942 98),Z2966,Z4154⟩⟩,⟨⟨(R u65 Z129 65),Z1199,Z2252,Z3500⟩,⟨(R u65 Z441 65),Z1381,Z2630,Z3789⟩,⟨(R u80 Z712 80),(R u39 Z1763 39),Z2793,Z3955⟩,⟨Z1027,(R u39 Z2021 39),(R Z3015 u114 114),Z1027⟩⟩,⟨⟨(R u65 Z226 65),Z1225,Z2306,Z3572⟩,⟨(R u15 Z525 15),(R u92 Z1439 92),(R Z2673 u50 50),Z3829⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R u98 Z1829 98),Z2874,Z4055⟩,⟨Z1064,(R Z2089 u33 33),(R Z3200 u61 61),Z1064⟩⟩,⟨⟨(R Z295 u66 66),(R Z1259 u17 17),Z2361,Z3618⟩,⟨(R Z561 u79 79),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2710,Z3873⟩,⟨(R Z938 u17 17),Z1898,Z2932,(R (R Z4115 u48 48) u112 112)⟩,⟨(R u82 Z1114 82),(R u34 Z2131 34),(R u63 Z3273 63),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1181 u95 95),Z2214,Z3462⟩,⟨(R u80 Z381 80),(R u82 Z1323 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3733⟩,⟨Z643,(R (R (R Z1629 u16 16) u28 28) u31 31),Z2755,Z3929⟩,⟨(R u18 Z983 18),(R u98 Z1950 98),Z2981,Z4159⟩⟩,⟨⟨Z177,Z1210,Z2259,Z3524⟩,⟨(R u65 Z449 65),(R u92 Z1424 92),(R Z2641 u123 123),Z3800⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1782,(R Z2802 u114 114),(R (R Z4025 u48 48) u112 112)⟩,⟨Z1039,(R (R Z2059 u103 103) u112 112),(R Z3092 u59 59),Z1039⟩⟩,⟨⟨(R u65 Z233 65),Z1229,Z2315,Z3578⟩,⟨(R u15 Z531 15),(R u92 Z1446 92),Z2681,Z3837⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R Z2884 u55 55),Z4061⟩,⟨(R Z1072 u81 81),Z2102,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z1072 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1267,Z2365,Z3633⟩,⟨(R (R Z590 u16 16) u28 28),Z1501,(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨Z949,(R (R Z1904 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z4127⟩,⟨Z1129,(R u98 Z2154 98),Z3321,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1187,(R Z2221 u123 123),Z3467⟩,⟨(R u1 Z411 1),(R (R Z1362 u28 28) u31 31),Z2598,Z3741⟩,⟨Z653,(R u34 Z1723 34),(R Z2776 u50 50),Z3935⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2994,Z4163⟩⟩,⟨⟨Z194,Z1214,(R Z2275 u112 112),Z3540⟩,⟨(R Z509 u66 66),(R u92 Z1428 92),(R Z2645 u123 123),Z3806⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1795 u97 97) u103 103),(R u127 Z2837 127),Z4040⟩,⟨(R Z1048 u17 17),Z2065,Z3111,(R Z1048 u17 17)⟩⟩,⟨⟨Z244,Z1241,(R Z2326 u125 125),Z3594⟩,⟨Z542,Z1455,Z2691,Z3849⟩,⟨Z917,(R u39 Z1854 39),(R Z2906 u128 128),Z4069⟩,⟨(R u18 Z1077 18),(R Z2111 u97 97),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u18 Z1077 18)⟩⟩,⟨⟨(R u39 Z316 39),Z1277,(R Z2377 u112 112),Z3683⟩,⟨(R u92 (R u80 Z610 80) 92),Z1506,Z2730,Z3885⟩,⟨Z953,(R u34 Z1911 34),Z2958,Z4132⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,Z3327,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1159,(R (R Z2195 u47 47) u59 59),Z3339⟩,⟨Z332,(R Z1286 u81 81),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3703⟩,⟨(R u15 Z622 15),Z1512,Z2739,(R (R Z3909 u48 48) u112 112)⟩,⟨(R Z964 u81 81),(R u98 Z1936 98),(R Z2963 u125 125),(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z126 65),Z1192,Z2233,Z3495⟩,⟨(R u1 Z424 1),(R u92 Z1369 92),Z2621,Z3773⟩,⟨(R Z666 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2787,Z3950⟩,⟨(R u82 Z1012 82),(R u39 Z2014 39),Z3004,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1222,(R (R Z2302 u47 47) u61 61),Z3559⟩,⟨(R u15 Z519 15),(R u92 Z1436 92),Z2655,Z3817⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u98 Z1826 98),(R Z2855 u103 103),Z4048⟩,⟨Z1058,Z2083,Z3194,Z1058⟩⟩,⟨⟨Z287,Z1251,Z2339,Z3615⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),(R Z2697 u114 114),Z3864⟩,⟨Z935,Z1886,(R Z2911 u128 128),Z4076⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),(R u63 Z3268 63),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1177 u95 95),Z2203,Z3437⟩,⟨(R (R Z352 u79 79) u103 103),(R u18 Z1306 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3721⟩,⟨(R u15 Z632 15),Z1520,(R Z2751 u125 125),Z3918⟩,⟨Z970,(R u98 Z1943 98),Z2968,Z4156⟩⟩,⟨⟨(R u65 Z130 65),Z1200,Z2253,Z3505⟩,⟨(R u65 Z443 65),(R (R Z1393 u95 95) u123 123),Z2632,Z3792⟩,⟨(R Z722 u94 94),(R u39 Z1765 39),Z2794,Z3956⟩,⟨Z1032,Z2053,(R Z3016 u114 114),Z1032⟩⟩,⟨⟨(R u65 Z227 65),Z1226,Z2309,Z3574⟩,⟨Z528,(R u92 Z1440 92),Z2678,Z3830⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1836 98),(R Z2880 u55 55),(R (R Z4056 u48 48) u112 112)⟩,⟨Z1065,Z2091,(R Z3201 u61 61),Z1065⟩⟩,⟨⟨(R Z298 u66 66),(R Z1260 u17 17),Z2362,Z3619⟩,⟨(R Z563 u79 79),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2719,Z3874⟩,⟨(R Z940 u17 17),(R (R Z1899 u97 97) u103 103),(R (R Z2933 u59 59) u61 61),Z4118⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3317,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1182,(R Z2217 u123 123),Z3463⟩,⟨(R u80 Z388 80),(R u92 (R u82 Z1329 82) 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3735⟩,⟨Z650,(R (R Z1630 u16 16) u31 31),Z2756,Z3930⟩,⟨(R u82 Z997 82),Z1955,(R Z2990 u50 50),Z4160⟩⟩,⟨⟨Z186,Z1211,Z2265,Z3536⟩,⟨(R u65 Z450 65),(R u92 Z1425 92),(R Z2642 u123 123),Z3801⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1792,(R Z2804 u114 114),Z4034⟩,⟨Z1043,(R (R Z2061 u103 103) u112 112),(R (R Z3093 u28 28) u59 59),Z1043⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2317,Z3579⟩,⟨Z532,Z1447,Z2682,Z3839⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),Z2885,Z4062⟩,⟨(R Z1074 u81 81),Z2103,(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z1074 u81 81)⟩⟩,⟨⟨(R u39 Z310 39),Z1268,Z2374,Z3635⟩,⟨(R u92 (R u80 Z597 80) 92),Z1502,(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨Z950,Z1905,Z2946,Z4128⟩,⟨Z1130,(R u98 Z2157 98),Z3323,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1188,(R Z2222 u123 123),Z3488⟩,⟨(R u1 Z417 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3749⟩,⟨Z654,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2779 u50 50),Z3936⟩,⟨(R u82 Z1008 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2995,Z4164⟩⟩,⟨⟨(R u1 Z205 1),Z1215,Z2276,Z3542⟩,⟨Z512,(R u92 Z1429 92),(R Z2646 u123 123),Z3808⟩,⟨(R u80 Z814 80),(R u34 Z1800 34),(R u127 Z2841 127),(R (R Z4041 u48 48) u112 112)⟩,⟨Z1051,Z2070,(R u92 Z3112 92),Z1051⟩⟩,⟨⟨Z249,Z1242,(R Z2327 u125 125),Z3595⟩,⟨Z546,Z1464,Z2692,Z3854⟩,⟨Z922,(R u39 Z1855 39),(R Z2907 u128 128),(R (R Z4070 u48 48) u112 112)⟩,⟨(R u18 Z1081 18),(R Z2112 u97 97),(R u127 Z3260 127),(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z317 15),Z1280,(R Z2378 u112 112),Z3684⟩,⟨Z618,Z1507,Z2732,Z3886⟩,⟨Z960,(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),(R (R Z4135 u48 48) u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2174,Z3328,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1167,(R (R Z2196 u47 47) u59 59),Z3341⟩,⟨(R (R Z348 u79 79) u103 103),Z1288,Z2488,Z3704⟩,⟨Z628,Z1513,(R Z2747 u125 125),Z3913⟩,⟨(R Z965 u81 81),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1196,Z2239,Z3496⟩,⟨(R u1 Z426 1),(R u92 Z1370 92),Z2623,Z3774⟩,⟨(R Z670 u79 79),Z1746,Z2788,Z3951⟩,⟨Z1023,(R u39 Z2017 39),Z3010,Z1023⟩⟩,⟨⟨Z218,Z1223,Z2303,Z3560⟩,⟨Z522,(R u92 Z1437 92),Z2665,Z3823⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u98 Z1827 98),Z2859,Z4049⟩,⟨Z1059,(R Z2086 u33 33),(R Z3198 u61 61),Z1059⟩⟩,⟨⟨Z288,Z1254,Z2349,Z3616⟩,⟨(R Z559 u79 79),Z1490,(R Z2699 u114 114),Z3866⟩,⟨Z936,Z1887,Z2912,Z4077⟩,⟨(R u82 Z1108 82),(R u34 Z2125 34),(R u63 Z3269 63),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1179 u95 95),Z2207,Z3445⟩,⟨Z353,(R Z1311 u28 28),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3722⟩,⟨(R u15 Z633 15),Z1606,(R Z2752 u125 125),Z3923⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),Z2969,Z4157⟩⟩,⟨⟨Z139,Z1202,Z2257,Z3517⟩,⟨(R u65 Z446 65),(R u92 Z1421 92),Z2633,Z3793⟩,⟨(R u15 Z735 15),Z1780,Z2795,Z3957⟩,⟨Z1037,Z2056,(R Z3017 u114 114),Z1037⟩⟩,⟨⟨(R u65 Z231 65),Z1227,Z2311,Z3575⟩,⟨(R u15 Z529 15),(R u92 Z1441 92),Z2679,Z3832⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),(R Z2881 u55 55),Z4059⟩,⟨Z1069,Z2093,Z3220,Z1069⟩⟩,⟨⟨Z300,Z1262,Z2363,Z3620⟩,⟨Z565,(R (R Z1498 u94 94) u125 125),(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨(R Z941 u17 17),(R (R Z1900 u97 97) u103 103),(R (R Z2934 u59 59) u61 61),Z4120⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),Z3318,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1184,(R Z2219 u123 123),Z3464⟩,⟨(R u80 Z397 80),Z1341,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3738⟩,⟨Z651,(R (R (R Z1631 u16 16) u28 28) u31 31),Z2757,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u92 (R u82 Z998 82) 92),(R u39 Z1965 39),(R Z2991 u50 50),Z4161⟩⟩,⟨⟨(R Z191 u66 66),Z1212,Z2269,Z3538⟩,⟨(R u65 Z452 65),(R u92 Z1426 92),Z2643,Z3803⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1793 u97 97) u103 103),(R Z2805 u114 114),Z4035⟩,⟨(R Z1044 u17 17),(R (R Z2062 u103 103) u112 112),(R (R Z3094 u28 28) u59 59),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),Z1236,(R Z2323 u125 125),Z3589⟩,⟨Z536,Z1452,Z2683,Z3840⟩,⟨(R u82 Z910 82),Z1850,Z2895,Z4063⟩,⟨(R Z1075 u81 81),Z2106,(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z1075 u81 81)⟩⟩,⟨⟨(R u15 Z314 15),Z1273,Z2375,Z3639⟩,⟨(R u92 (R u80 Z603 80) 92),Z1503,Z2727,Z3883⟩,⟨Z951,(R u34 Z1906 34),Z2947,Z4129⟩,⟨Z1132,(R u98 Z2160 98),Z3324,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1189,Z2223,Z3489⟩,⟨(R u1 Z420 1),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨Z663,(R u98 Z1735 98),Z2781,Z3939⟩,⟨(R u82 Z1009 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2997,Z4167⟩⟩,⟨⟨(R u1 Z206 1),Z1216,(R (R Z2297 u47 47) u61 61),Z3543⟩,⟨(R u15 Z513 15),(R u92 Z1430 92),Z2647,Z3809⟩,⟨(R u80 Z815 80),(R u34 Z1801 34),(R u127 Z2843 127),Z4044⟩,⟨Z1052,Z2074,(R u92 Z3113 92),Z1052⟩⟩,⟨⟨Z261,Z1245,(R Z2328 u125 125),Z3596⟩,⟨Z547,(R (R Z1469 u31 31) u61 61),Z2693,Z3858⟩,⟨Z924,(R u39 Z1866 39),Z2908,Z4073⟩,⟨(R u18 Z1083 18),(R Z2114 u97 97),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u18 Z1083 18)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z1282 u81 81),(R Z2379 u112 112),Z3686⟩,⟨(R u15 Z619 15),Z1508,Z2733,Z3901⟩,⟨Z961,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),(R (R Z4136 u48 48) u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2185,Z3333,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
