import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044899) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218155) (lf 16174948497) (lf 16712114409)) (node (node (lf 936845490254913676) (lf 136353267253326) (lf 936845490254913676) (lf 936845490254913676)) (lf 4094074931) (lf 14564270233) (lf 3277107)) (node (lf 50031738707979) (lf 8389107757) (lf 1612345298024710182) (lf 3457387)) (node (lf 1368103) (lf 1663051) (lf 9298226494919463764140) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 126455514972206) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 1089990970954121427) (lf 8658067577)) (node (node (lf 7748434236364146507923) (lf 133055537627226) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170427993702422) (lf 1794205) (lf 3408193)) (node (lf 103914386186389) (lf 175930450772000) (lf 66528037642281) (lf 3252619)) (node (lf 8486285992611741450374) (lf 1053955576194228362) (lf 1085497268139327664) (lf 100066027552796))) (node (node (node (lf 614411) (lf 133053121708086) (lf 614411) (lf 614411)) (lf 132503030849709) (lf 52232775721043) (lf 3482023)) (node (node (lf 30238650327047) (lf 131956831289446) (lf 30238650327047) (lf 30238650327047)) (lf 136901614182553) (lf 6376087583) (lf 3162451)) (node (lf 18144022437905) (lf 56630687948871) (lf 59930565173323) (lf 3408255)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 66528306159669) (lf 11677319198))) (node (node (node (lf 3154370577) (lf 14362001475) (lf 3154370577) (lf 3154370577)) (lf 32439284424723) (lf 1777753) (lf 3195173)) (node (lf 7969822190145161576596) (lf 103366643826858) (lf 1089999767986790562) (lf 3162467)) (node (lf 1368227) (lf 1646665) (lf 68727060930637) (lf 119856431841296)) (node (lf 129204361715851) (lf 62127843434513) (lf 2040039) (lf 11678277678)))) (node (node (node (node (lf 1204363) (lf 16643981347) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 63228026200147) (lf 2072701)) (node (node (lf 1812127763) (lf 15369683030) (lf 1812127763) (lf 1812127763)) (lf 12148170901) (lf 50033349713947) (lf 3424567)) (node (lf 120407060603027) (lf 95509714816837451367415836) (lf 15504007367) (lf 3309933)) (node (lf 30239724199943) (lf 50033081278475) (lf 62129722499121) (lf 10201374744))) (node (node (node (lf 891803995751907463) (lf 136351119769646) (lf 891803995751907463) (lf 891803995751907463)) (lf 1450033) (lf 1744981) (lf 1056889)) (node (node (lf 117108525703317) (lf 15436914790) (lf 117108525703317) (lf 117108525703317)) (lf 12416639143) (lf 14698520733) (lf 3547567)) (node (lf 18144022454295) (lf 680003) (lf 132506789404873) (lf 3449251)) (node (lf 7046766631) (lf 5436448843) (lf 63228563054643) (lf 117658213859356))) (node (node (node (lf 11476770955) (lf 113262180548666) (lf 11476770955) (lf 11476770955)) (lf 132503030833297) (lf 52232775720983) (lf 3244303)) (node (node (lf 100615582834835) (lf 131957099724906) (lf 100615582834835) (lf 100615582834835)) (lf 33539064487979) (lf 1777873) (lf 3473751)) (node (lf 2214830105) (lf 118211393167559) (lf 1630362445917274154) (lf 3539327)) (node (lf 32438747488267) (lf 5302214727) (lf 112434676557187076642734132) (lf 13825064990))) (node (node (node (lf 5301854219) (lf 15704342595) (lf 5301854219) (lf 5301854219)) (lf 92487031301390908245950482) (lf 66526426865689) (lf 3162407)) (node (lf 1269787) (lf 102816283967642) (lf 893029) (lf 3408231)) (node (lf 368681) (lf 7047159881) (lf 110016824881924623227781164) (lf 128652524994576)) (node (lf 8633913990596238000266) (lf 114912858316945) (lf 1990871) (lf 12483584058)))) (node (node (node (node (lf 1105927) (lf 100067235512366) (lf 1105927) (lf 1105927)) (lf 26941189349415) (lf 63227757748243) (lf 1711438235534524476)) (node (node (lf 5570256915) (lf 133055269191766) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 12765570287405265141786) (lf 3359035)) (node (lf 120409073868947) (lf 139100906021037) (lf 1044962122311188646) (lf 3408241)) (node (lf 88859811084653856798556166) (lf 129206509478091) (lf 13577380161131920359472) (lf 131951596797976))) (node (node (node (lf 110511187370119) (lf 113261912113206) (lf 110511187370119) (lf 110511187370119)) (lf 3288719377) (lf 14564368595) (lf 3195139)) (node (node (lf 30238247673875) (lf 16108003440) (lf 30238247673875) (lf 30238247673875)) (lf 12282290327) (lf 2072781) (lf 3293509)) (node (lf 2080595991) (lf 1745097) (lf 136905372803241) (lf 3219847)) (node (lf 12416524455) (lf 1679563) (lf 1666395090623021106) (lf 126454307012636))) (node (node (node (lf 13624500363) (lf 15369453626) (lf 13624500363) (lf 13624500363)) (lf 1080961229026328720) (lf 47834326425623) (lf 3244315)) (node (node (lf 118209782161559) (lf 133057014022256) (lf 118209782161559) (lf 118209782161559)) (lf 1414163272303001626) (lf 1859683) (lf 3342681)) (node (lf 10805813401) (lf 127007083520135) (lf 129758144512202) (lf 9663963152)) (node (lf 90067113590792198824411146) (lf 114363102478534) (lf 134706483601589) (lf 1875998))) (node (node (node (lf 5301985287) (lf 117661569302606) (lf 5301985287) (lf 5301985287)) (lf 133603213615283) (lf 119311441764505) (lf 3244331)) (node (lf 32437539397643) (lf 4094124061) (lf 1941733) (lf 3539303)) (node (lf 1482915) (lf 13490512009) (lf 139104127639757) (lf 138548129792016)) (node (lf 4094009387) (lf 14027448465) (lf 1761463) (lf 14362632278)))) (node (node (node (node (lf 581639) (lf 117659421818926) (lf 581639) (lf 581639)) (lf 1360113478899417126) (lf 133605361361107) (lf 16980484285)) (node (node (lf 12013723795) (lf 15369715802) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759956) (lf 120410617757850) (lf 3522875)) (node (lf 981886983751221386) (lf 175925887369248) (lf 62129454243881) (lf 3359091)) (node (lf 100616656707719) (lf 129206509461643) (lf 132506990739664) (lf 10469228572))) (node (node (node (lf 900812294115631238) (lf 15369420854) (lf 900812294115631238) (lf 900812294115631238)) (lf 7583703081) (lf 1777877) (lf 3326211)) (node (node (lf 47832447000599) (lf 16644874360) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 16980222109) (lf 3342667)) (node (lf 1318945) (lf 1876181) (lf 8855486620552901755048) (lf 3441021)) (node (lf 11879653513) (lf 15906513101) (lf 1099011914909499570) (lf 136349911810076))) (node (node (node (lf 918820095555379338) (lf 133053390143546) (lf 918820095555379338) (lf 918820095555379338)) (lf 32439284441139) (lf 12617996332616565440534) (lf 3440927)) (node (node (lf 10330573015638421454868) (lf 138554706460786) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103916399648923) (lf 106994141370980030466244642) (lf 3490139)) (node (lf 319523) (lf 1035945575865450695) (lf 1941613) (lf 102264245534736)) (node (lf 129204361732267) (lf 13893189830) (lf 9150688575524852891828) (lf 16241279006))) (node (node (node (lf 97317584773257) (lf 126457662455886) (lf 97317584773257) (lf 97317584773257)) (lf 8929061901273753084066) (lf 119311441666201) (lf 3506479)) (node (lf 32437673615371) (lf 68723570860061) (lf 57731273252903) (lf 3342697)) (node (lf 1482925) (lf 15638143177) (lf 132507057627309) (lf 10939990040)) (node (lf 7315365933) (lf 132505178579089) (lf 13872528070710125199448) (lf 15435874339))))) (node (node (node (node (node (lf 1138823) (lf 16107462768) (lf 1138823) (lf 1138823)) (lf 12685025453) (lf 8855378520966094717072) (lf 16712016089)) (node (node (lf 936845490254913672) (lf 138552290541646) (lf 936845490254913672) (lf 936845490254913672)) (lf 4094074901) (lf 16711884953) (lf 3309875)) (node (lf 85232590831888008332066826) (lf 8389107741) (lf 15638257863) (lf 3506539)) (node (lf 30239724216359) (lf 50033081294923) (lf 9298240007367613317292) (lf 113259898847256))) (node (node (node (lf 11208417415) (lf 128654538260526) (lf 11208417415) (lf 11208417415)) (lf 11812593834) (lf 981902380739747986) (lf 8658067569)) (node (node (lf 86321931657363) (lf 136354072559706) (lf 86321931657363) (lf 86321931657363)) (lf 170427993604118) (lf 16980336853) (lf 3440961)) (node (lf 12684861595) (lf 1441222253529661472) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 8486322021408760414342) (lf 1053962173263995018) (lf 1990771) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 136351656640566) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 48934106587207) (lf 3514795)) (node (node (lf 47830836371463) (lf 133056342933606) (lf 47830836371463) (lf 47830836371463)) (lf 1116994424628740264) (lf 6376054863) (lf 3342675)) (node (lf 2214846489) (lf 47834057990151) (lf 58830516477995) (lf 3441023)) (node (lf 1400875) (lf 1695823) (lf 68727597867093) (lf 12214255646))) (node (node (node (lf 5301854225) (lf 14630469699) (lf 5301854225) (lf 5301854225)) (lf 63225878470707) (lf 66526426882133) (lf 3260709)) (node (lf 7969822186296669536392) (lf 103366643826842) (lf 1876069) (lf 3309923)) (node (lf 1400995) (lf 5973286983) (lf 68727060930605) (lf 9664503824)) (node (lf 129205167022219) (lf 12396576851988690042896) (lf 2040023) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 16644333688) (lf 1335435) (lf 1335435)) (lf 15906218125) (lf 63227623530515) (lf 68727329366077)) (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 16443154611) (lf 1558297154224275530) (lf 3473719)) (node (lf 102814874558603) (lf 103916399665309) (lf 15504007335) (lf 3342701)) (node (lf 56628540203047) (lf 58829174300683) (lf 13577380161132188991568) (lf 15369175064))) (node (node (node (lf 84122371432583) (lf 138550143057966) (lf 84122371432583) (lf 84122371432583)) (lf 3288719405) (lf 5973385299) (lf 1056881)) (node (node (lf 954862087519248530) (lf 15704342629) (lf 954862087519248530) (lf 954862087519248530)) (lf 100617327796375) (lf 16980336797) (lf 3178821)) (node (lf 2214846491) (lf 811075) (lf 132506789404841) (lf 3473785)) (node (lf 3288670217) (lf 7315497035) (lf 1666395641519816786) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 117660227125306) (lf 13624254603) (lf 13624254603)) (lf 132503030800529) (lf 48934106488855) (lf 3375385)) (node (node (lf 118207768879251) (lf 133056611369066) (lf 118207768879251) (lf 118207768879251)) (lf 33539064487963) (lf 1777825) (lf 3490135)) (node (lf 2214830097) (lf 127007486189767) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 58827831894059) (lf 12322848423588720623686) (lf 139104933028083) (lf 14362001438))) (node (node (node (lf 5301985291) (lf 16107044931) (lf 5301985291) (lf 5301985291)) (lf 92487031319405306755432466) (lf 66526426767385) (lf 3211559)) (node (lf 32437673631771) (lf 1548349) (lf 958565) (lf 3424615)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 139104396091627) (lf 131951059927056)) (node (lf 8633913991695749628042) (lf 14027448521) (lf 1990839) (lf 13825064995)))) (node (node (node (node (lf 73735) (lf 102266258800686) (lf 73735) (lf 73735)) (lf 3288719403) (lf 63228026183699) (lf 1711438235534458940)) (node (node (lf 10403094675) (lf 136353804124246) (lf 10403094675) (lf 10403094675)) (lf 12685058197) (lf 14698569931) (lf 3391803)) (node (lf 120409073868939) (lf 139100906021021) (lf 1908841) (lf 3441009)) (node (lf 100617059377319) (lf 129207314784459) (lf 132507057856689) (lf 133051108442136))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 7583703087) (lf 1745107) (lf 3227907)) (node (node (lf 17044108140551) (lf 16241279077) (lf 17044108140551) (lf 17044108140551)) (lf 828762948696850582) (lf 1679517) (lf 3342661)) (node (lf 52228882915351) (lf 1876169) (lf 132506789159081) (lf 3375485)) (node (lf 11342766217) (lf 15906480331) (lf 16443662515) (lf 128653330300956))) (node (node (node (lf 86321394720907) (lf 126456320278586) (lf 86321394720907) (lf 86321394720907)) (lf 1080961229026295952) (lf 12617996333166656897094) (lf 3391773)) (node (node (lf 963870385950048390) (lf 136355548954736) (lf 963870385950048390) (lf 963870385950048390)) (lf 1414163272302936090) (lf 63229100089443) (lf 3359067)) (node (lf 10805813393) (lf 127008023109831) (lf 129758144512170) (lf 10939924496)) (node (lf 90068884478223274941366282) (lf 114363102478534) (lf 139104933028053) (lf 15435874334))) (node (node (node (lf 5301985311) (lf 119860592590926) (lf 5301985311) (lf 5301985311)) (lf 102816619585683) (lf 14564384969) (lf 3309867)) (node (lf 50031738724379) (lf 8389107771) (lf 2007269) (lf 3178857)) (node (lf 1417385) (lf 14564335817) (lf 139104127639725) (lf 85772107743256)) (node (lf 7315234859) (lf 132505178595473) (lf 1117025763931635894) (lf 14630469667)))) (node (node (node (node (lf 2617434119) (lf 119858445107246) (lf 2617434119) (lf 2617434119)) (lf 97318524510375) (lf 133605361377491) (lf 139104597409980)) (node (node (lf 12013756563) (lf 126458467762266) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 1794261) (lf 3277117)) (node (lf 1286173) (lf 175930450870320) (lf 66527500755017) (lf 3391859)) (node (lf 100617059360903) (lf 129207314768011) (lf 132506990739632) (lf 10469269532))) (node (node (node (lf 1138699) (lf 126456051843126) (lf 1138699) (lf 1138699)) (lf 7583703057) (lf 2007253) (lf 3350935)) (node (node (lf 30238650327059) (lf 16912449637) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297257) (lf 1135026967093543068) (lf 3457359)) (node (lf 18144022470681) (lf 125358554317000) (lf 9150634525732254580904) (lf 3539325)) (node (lf 15637815465) (lf 14027432077) (lf 2007157) (lf 138548935098396))) (node (node (node (lf 918828892453707914) (lf 136351925076026) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610018867) (lf 14430134471) (lf 3490079)) (node (node (lf 10330573015638421454856) (lf 138555109113976) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103916399583387) (lf 133606435250403) (lf 3539291)) (node (lf 352291) (lf 1035941177416278150) (lf 68727060930667) (lf 9664225296)) (node (lf 129205167038635) (lf 1712209) (lf 9298262528114529304756) (lf 16643981342))) (node (node (node (lf 792721505079361672) (lf 128656685744206) (lf 792721505079361672) (lf 792721505079361672)) (lf 8929043885775664726162) (lf 16711885013) (lf 3522863)) (node (lf 50029859659787) (lf 4094074909) (lf 1612345848116297798) (lf 3359083)) (node (lf 1876141) (lf 14564270217) (lf 9298240007368016167116) (lf 95667712540696)) (node (lf 7315234829) (lf 16174948553) (lf 1693423836756607080) (lf 15436374118))))) (node (node (node (node (node (lf 1204359) (lf 16241279011) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 1728595) (lf 16712016057)) (node (node (lf 1204243) (lf 119861129461846) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 9150562459341049888920) (lf 3359031)) (node (lf 85232590957988797898440714) (lf 68723570810909) (lf 15638257831) (lf 3178861)) (node (lf 56628003282983) (lf 58829979623499) (lf 1974385) (lf 117657945423896))) (node (node (node (lf 13355901063) (lf 131953073193006) (lf 13355901063) (lf 13355901063)) (lf 11812593830) (lf 1089988771796639890) (lf 1056893)) (node (node (lf 99516071190675) (lf 138553095848026) (lf 99516071190675) (lf 99516071190675)) (lf 1396146124410372118) (lf 14698586269) (lf 3473729)) (node (lf 12684894365) (lf 581699) (lf 108807751488355205353373736) (lf 3408249)) (node (lf 1384489) (lf 1053962173398212746) (lf 64329148555347) (lf 10469531676))) (node (node (node (lf 5033385995) (lf 138550679928886) (lf 5033385995) (lf 5033385995)) (lf 132503030849705) (lf 48934106587159) (lf 3547567)) (node (node (lf 47832447049751) (lf 136354877866086) (lf 47832447049751) (lf 47832447049751)) (lf 1116994424494424216) (lf 6376054815) (lf 3408215)) (node (lf 2214846481) (lf 56630687883271) (lf 1630362445917470794) (lf 3473791)) (node (lf 32438747504683) (lf 44535523139655) (lf 68727597867061) (lf 12482723870))) (node (node (node (lf 5301985297) (lf 1876035) (lf 5301985297) (lf 5301985297)) (lf 63225610002451) (lf 66526426882121) (lf 3309861)) (node (lf 7969822190145161576584) (lf 103366643761306) (lf 827491) (lf 3342691)) (node (lf 1466531) (lf 7047028807) (lf 110016382146554406048989228) (lf 15369109520)) (node (lf 6862972516324592599178) (lf 14027448525) (lf 2039991) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 8707709976289488486540) (lf 63228026216531) (lf 1711438235534524524)) (node (node (lf 5570224147) (lf 128657222615126) (lf 5570224147) (lf 5570224147)) (lf 12685090997) (lf 1558297154224275482) (lf 3506487)) (node (lf 120407060603019) (lf 139100906021045) (lf 127008828350631) (lf 3285391)) (node (lf 56628003266567) (lf 99739700883462732043010058) (lf 13577380161132188991536) (lf 126454038577176))) (node (node (node (lf 110510650499207) (lf 102266795671606) (lf 110510650499207) (lf 110510650499207)) (lf 3288719401) (lf 7852433491) (lf 3162371)) (node (node (lf 1237015) (lf 15705350250) (lf 1237015) (lf 1237015)) (lf 12282388647) (lf 2072789) (lf 3195205)) (node (lf 2214846487) (lf 11953940565911115726914) (lf 128108608430249) (lf 3539321)) (node (lf 7046832169) (lf 7315529805) (lf 1666395641519816754) (lf 10469810204))) (node (node (node (lf 11476885643) (lf 119859250413626) (lf 11476885643) (lf 11476885643)) (lf 797232803100295312) (lf 52232641470535) (lf 3490073)) (node (node (lf 100615582834823) (lf 136355146301546) (lf 100615582834823) (lf 100615582834823)) (lf 33539064422427) (lf 1712289) (lf 3539287)) (node (lf 2214797329) (lf 113812943986823) (lf 130307900334283) (lf 85771570872336)) (node (lf 58827026554891) (lf 114912858300615) (lf 139104664576213) (lf 14630469662))) (node (node (node (lf 3154370567) (lf 16241279043) (lf 3154370567) (lf 3154370567)) (lf 102816619602099) (lf 12691760790363645214744) (lf 3309863)) (node (lf 50029859676187) (lf 4094124085) (lf 1876195) (lf 3457383)) (node (lf 1384611) (lf 14564270279) (lf 132507057873101) (lf 133050571571216)) (node (lf 1417261) (lf 132505178595529) (lf 1892567) (lf 13825761358)))) (node (node (node (node (lf 188423) (lf 11677491246) (lf 188423) (lf 188423)) (lf 3288719399) (lf 102158438020455122562727954) (lf 16980549869)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 16443220149) (lf 14698569883) (lf 3440955)) (node (lf 837755303000948874) (lf 1135011022027194524) (lf 66528037642343) (lf 3457393)) (node (lf 96218610196615) (lf 129207314800843) (lf 132507057660081) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 119858981978166) (lf 110511187435657) (lf 110511187435657)) (lf 7583703085) (lf 16443416787) (lf 3285391)) (node (node (lf 30238650343447) (lf 16242221170) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974297) (lf 2072733) (lf 3211591)) (node (lf 6375596055) (lf 1745101) (lf 136904835670185) (lf 3391869)) (node (lf 15637749927) (lf 13758980237) (lf 16309313715) (lf 131951865233436))) (node (node (node (lf 95118293082253) (lf 128655343566906) (lf 95118293082253) (lf 95118293082253)) (lf 1080961228892078224) (lf 12617996333166656897046) (lf 3359007)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 10805780625) (lf 118211393151111) (lf 129758144315562) (lf 95667175669776)) (node (lf 90068884532266470469812234) (lf 13960339658) (lf 139104933028021) (lf 15704342558))) (node (node (node (lf 9961593105863934033926) (lf 13825253454) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 133603213631667) (lf 16711885015) (lf 3359023)) (node (lf 32437673615379) (lf 68723570860085) (lf 1892455) (lf 3211625)) (node (lf 1482921) (lf 15638077641) (lf 139104396091597) (lf 10200793112)) (node (lf 4094042157) (lf 16174948557) (lf 2039929) (lf 14631067738)))) (node (node (node (node (lf 4764917767) (lf 11677769774) (lf 4764917767) (lf 4764917767)) (lf 96768768688294) (lf 120410953375891) (lf 1056863)) (node (node (lf 14161240211) (lf 128657491050586) (lf 14161240211) (lf 14161240211)) (lf 30239992635415) (lf 1794253) (lf 3350935)) (node (lf 10478020867438799962124) (lf 175930450870304) (lf 66527500754985) (lf 3424627)) (node (lf 127005875364007) (lf 1053962173398221003) (lf 132506990543024) (lf 10940022812))) (node (node (node (lf 221195) (lf 128655075131446) (lf 221195) (lf 221195)) (lf 91882494582086001678942224) (lf 1745045) (lf 3416479)) (node (node (lf 47830836371475) (lf 16913309820) (lf 47830836371475) (lf 47830836371475)) (lf 136901614297241) (lf 6376087639) (lf 3490127)) (node (lf 18144022470673) (lf 1630279) (lf 9150666052578913616040) (lf 3359103)) (node (lf 12416524425) (lf 1941709) (lf 68727597867123) (lf 286750))) (node (node (node (lf 2080514059) (lf 138550948364346) (lf 2080514059) (lf 2080514059)) (lf 63225878454323) (lf 14430134423) (lf 3522847)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 1053968771944571042) (lf 3318163)) (node (lf 417827) (lf 1035945575462789254) (lf 62129722712141) (lf 113259361976336)) (node (lf 102816082649227) (lf 62127843434573) (lf 9298276040562678857908) (lf 16912449566))) (node (node (node (lf 936836693155217544) (lf 131955220676686) (lf 936836693155217544) (lf 936836693155217544)) (lf 8929061900174174208146) (lf 14564368537) (lf 3211569)) (node (lf 50031738740763) (lf 8389107765) (lf 1612345848116297766) (lf 3391851)) (node (lf 1876149) (lf 15638012041) (lf 9298240007368016167084) (lf 100065759117336)) (node (lf 11879686315) (lf 14027399313) (lf 1693423836756607064) (lf 15704342563))))) (node (node (node (node (node (lf 1335431) (lf 16241680498) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 50033618231379) (lf 1121530463204868280)) (node (node (lf 1812111379) (lf 14362124374) (lf 1812111379) (lf 1812111379)) (lf 12685058227) (lf 1794139) (lf 3408183)) (node (lf 102814874558611) (lf 68723570745373) (lf 128108608413863) (lf 3244397)) (node (lf 56628540153895) (lf 58829979639883) (lf 62129722695729) (lf 119856968712216))) (node (node (node (lf 13356032135) (lf 133052584837166) (lf 13356032135) (lf 13356032135)) (lf 11745444006) (lf 1089990970819895442) (lf 8658034801)) (node (node (lf 99516339658901) (lf 15435874405) (lf 99516339658901) (lf 99516339658901)) (lf 12416639155) (lf 16980336845) (lf 3522881)) (node (lf 6936696433977169445004) (lf 614467) (lf 136905372803303) (lf 3424633)) (node (lf 3288670247) (lf 1679437) (lf 64329148424243) (lf 113260167282716))) (node (node (node (lf 5033517067) (lf 12482797626) (lf 5033517067) (lf 5033517067)) (lf 132503030849681) (lf 52232775721031) (lf 3383707)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 1531963) (lf 6375989279) (lf 3424599)) (node (lf 18143888220177) (lf 98530627489893313900199942) (lf 1630362445917470762) (lf 3506559)) (node (lf 58827026571307) (lf 5436465227) (lf 112434676543674628493180980) (lf 548894))) (node (node (node (lf 3154370571) (lf 15435874371) (lf 3154370571) (lf 3154370571)) (lf 63225878437907) (lf 66526426882073) (lf 3326245)) (node (lf 7969822190145161560200) (lf 846779546229620890) (lf 860261) (lf 3359079)) (node (lf 1859747) (lf 5973352521) (lf 110016824868412175078228012) (lf 126453501706256)) (node (lf 8633859947400709554314) (lf 132505178595533) (lf 1990887) (lf 12482723875)))) (node (node (node (node (lf 89070240874630) (lf 16912769148) (lf 89070240874630) (lf 89070240874630)) (lf 1433647) (lf 50033618214931) (lf 14020102025498824900668)) (node (node (lf 3422773267) (lf 131955757547606) (lf 3422773267) (lf 3422773267)) (lf 12416622741) (lf 1558297154224209946) (lf 3522871)) (node (lf 120409073885339) (lf 103916399599773) (lf 15503777959) (lf 3375473)) (node (lf 56628540137479) (lf 120410416455883) (lf 13577380161132188794928) (lf 128653061865496))) (node (node (node (lf 92919001325703) (lf 12214362166) (lf 92919001325703) (lf 92919001325703)) (lf 62125695688745) (lf 7852466261) (lf 3187075)) (node (node (lf 17044108140563) (lf 16107044965) (lf 17044108140563) (lf 17044108140563)) (lf 12282388631) (lf 1745053) (lf 3227973)) (node (lf 52229017165847) (lf 1679561) (lf 136905372803273) (lf 3187075)) (node (lf 11879653543) (lf 14027432139) (lf 1666395641519685682) (lf 15369207836))) (node (node (node (lf 13624369291) (lf 12483076154) (lf 13624369291) (lf 13624369291)) (lf 1080961229026328744) (lf 52232641470487) (lf 3522841)) (node (node (lf 118207768879239) (lf 138554169589866) (lf 118207768879239) (lf 118207768879239)) (lf 1414163272303001642) (lf 14497218720) (lf 3211609)) (node (lf 88521223381137) (lf 118210990497927) (lf 130307900137643) (lf 9663922192)) (node (lf 58827831861259) (lf 114363102478534) (lf 139104664576181) (lf 827422))) (node (node (node (lf 5301854215) (lf 16643981379) (lf 5301854215) (lf 5301854215)) (lf 102816485367955) (lf 14564384981) (lf 3162411)) (node (lf 32437539397651) (lf 4094124077) (lf 1908965) (lf 3506535)) (node (lf 1417379) (lf 15638012103) (lf 132507057873069) (lf 136349106503696)) (node (lf 3288703019) (lf 16174948559) (lf 1892535) (lf 14362001443)))) (node (node (node (node (lf 319495) (lf 113261375242286) (lf 319495) (lf 319495)) (lf 3154468903) (lf 120410953392339) (lf 16980549821)) (node (node (lf 10403111059) (lf 14630559834) (lf 10403111059) (lf 10403111059)) (lf 16443154581) (lf 14698504347) (lf 3506491)) (node (lf 981870491076804746) (lf 4094042145) (lf 62129454243913) (lf 3482023)) (node (lf 127005338443943) (lf 120410416439435) (lf 132506789224625) (lf 138548666662936))) (node (node (node (lf 756688309946753158) (lf 12214640694) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288670225) (lf 14295916693) (lf 3293443)) (node (node (lf 47830836387863) (lf 16643981413) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 16980287645) (lf 3342663)) (node (lf 10551960966121102983190) (lf 1876173) (lf 9150666052579048063176) (lf 3416479)) (node (lf 12416589993) (lf 1712333) (lf 16309182643) (lf 133051376877596))) (node (node (node (lf 112710479126669) (lf 131953878499386) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 12617996333166656798742) (lf 3408159)) (node (node (lf 48930482233367) (lf 136355683172466) (lf 48930482233367) (lf 48930482233367)) (lf 103916399648939) (lf 106994141352965631956762658) (lf 3473755)) (node (lf 88521156264080) (lf 127007486173319) (lf 129207784521898) (lf 100065222246416)) (node (lf 102816082665643) (lf 13960339654) (lf 139104664330421) (lf 16107044894))) (node (node (node (lf 1187857) (lf 15369617486) (lf 1187857) (lf 1187857)) (lf 133603213598867) (lf 14564384921) (lf 3457327)) (node (lf 50029859659795) (lf 68723570860077) (lf 57731273482279) (lf 3309929)) (node (lf 1876137) (lf 14027399305) (lf 139104396091565) (lf 10200834072)) (node (lf 7315267629) (lf 14027432081) (lf 66528306077785) (lf 1876003)))) (node (node (node (node (lf 11208302727) (lf 15369355310) (lf 11208302727) (lf 11208302727)) (lf 96768768688294) (lf 133605361344659) (lf 25636634718)) (node (node (lf 14161436819) (lf 131956025983066) (lf 14161436819) (lf 14161436819)) (lf 170427993702438) (lf 2072795) (lf 3375425)) (node (lf 10805813403) (lf 1441222253529661472) (lf 66528037642313) (lf 3342709)) (node (lf 127005338427527) (lf 981897982156300426) (lf 132506722107568) (lf 95667980976156))) (node (node (node (lf 352267) (lf 131953610063926) (lf 352267) (lf 352267)) (lf 97318524526737) (lf 1761367) (lf 3449251)) (node (node (lf 47832446984211) (lf 128658296356966) (lf 47832446984211) (lf 47832446984211)) (lf 136901614280857) (lf 6376087631) (lf 3244369)) (node (lf 2214846493) (lf 56630687899719) (lf 1925227) (lf 3383707)) (node (lf 15637881001) (lf 1679501) (lf 66528306159701) (lf 1335326))) (node (node (node (lf 2080514055) (lf 13825065027) (lf 2080514055) (lf 2080514055)) (lf 63225475784723) (lf 972895731106496662) (lf 3178789)) (node (lf 7969714099905612644488) (lf 846779546229620890) (lf 1089997568963535010) (lf 3514795)) (node (lf 811043) (lf 1035945575865442438) (lf 68726792478765) (lf 117657408552976)) (node (lf 129205167055019) (lf 62127843434569) (lf 2040051) (lf 11677319203))) (node (node (node (lf 936845489248239752) (lf 133054732320846) (lf 936845489248239752) (lf 936845489248239752)) (lf 1482805) (lf 16711885001) (lf 3162419)) (node (lf 50031738707987) (lf 4094009373) (lf 1612345848116068390) (lf 3441003)) (node (lf 1026919682631073954) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 102264782405656)) (node (lf 12684992683) (lf 132505178546321) (lf 1693423836756508760) (lf 15704809578))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d522b3c4e90acd 0x13ea46ec23b0466 0x13f246fc3250656 0xcea470c15902be) (w 0xf6c1ea48e386e6 0xf641b583d491cb 0x23a646e859091cf 0x1952475c73f0dcd)) (q (w 0x23b634f86558e7e 0x1cfc34f48ef826e 0x23ce07e813691e3 0x1a9a1f4c3e907a9) (w 0x23d619086a78c8a 0x1c9a47bc0e905c5 0x23ee35188f98e52 0x1c4a47ec3210bf6))) (q (q (w 0xc82389c7270e52 0xdd41eb47278476 0x11e623c833a91ff 0x187a480c5150bf1) (w 0x1c8a481c6470e7a 0x1cfc39e49058e7e 0x24264758722920f 0x242e28a890109f6)) (q (w 0x1992486c73f0d21 0xcb40b586b10dba 0x244632086ec921f 0x241c39149138a02) (w 0x245639185fa920f 0x1a1233ac8f10ce9 0x77c1704905920a 0x24661aa83d8922f)))) (q (q (q (w 0x246e1eb83af11c5 0x1cf448ec73f0e1d 0x248630f8591123f 0x89a491c6450cb9) (w 0x62c10c492583be 0x24a61198320924f 0x1d22495c7470c3d 0x1974496c61f0c8a)) (q (w 0x24be17887b48cbb 0x1eaa498c33d07ad 0x1f12499c31d05e2 0xf6249ac7c103be) (w 0x1454474491b9236 0x59413b800e91d3 0x24e61f883d6926f 0x9a432f872f0cfd))) (q (q (w 0x141c29d426982d6 0xbcc18d467f86de 0x171417a860e9277 0x14842c6493d8c42) (w 0x2474373493f845e 0x90411149418b16 0x23de17588f69287 0x16624a2c90d0d3d)) (q (w 0x1c8435749478ad6 0x252e2b585509293 0xb8a4a6c3ef099d 0x1fc4007494f8626) (w 0x254e15c80dc92a3 0x133a4aac7170d75 0x1b7c35e495787f6 0x18fe31f868892b3))))) (q (q (q (q (w 0x1a2639a87370d41 0x12f43e6495b863e 0x424086800e92bb 0x1b4e39f86d292bf) (w 0x1a4a34bc6430d2d 0x258632b86938e6e 0x213234bc6970db1 0x3a3f4c7e912be)) (q (w 0x41c08587f58fea 0x1cca3f4c7e9021e 0x203c007495f8da6 0x25961f5833a92c7) (w 0x133c4b3c4b1095a 0x259624e896492d3 0xcea4b5c7430c3d 0x25b6240847d0962))) (q (q (w 0x24b4347496f92d2 0x12c4256833a925b 0x11c6238847892e3 0x11e644c896f10e5) (w 0xcea33bc6410ced 0x131444a497387ca 0x131443849758fba 0x130c3e549778f92)) (q (w 0x1a124bbc977098e 0x25e634f86858e7e 0x1cc4356497b8546 0x1ab6236832d0d9e) (w 0x196c15186430d19 0x25f639486c68d9f 0x18fc32c497f8cb2 0x1f963f2800e9303)))) (q (q (q (w 0x19ea4c1c7170e89 0x129c19d467b8c8a 0x261639b8734894f 0x1a02321c6430cb5) (w 0x18d6331826b0c6a 0x196e44487f102fd 0x1a0627884f30c35 0x1fc645e880f02fd)) (q (w 0x18ee0b5863b0ccd 0x1552333c1df043d 0x1a4c343480f83be 0x26261fd8970930f) (w 0x1b144c5c7370da9 0x263e31087dc931b 0x1f443ee89890fad 0x264e31487da9323))) (q (q (w 0xf5a4cac35307ad 0x26664b889978692 0x222a4cdc6291125 0x1f324cec88f0a4e) (w 0x2444364499f881a 0x268e29489709343 0x26963e084c51031 0x269e3e884c51111)) (q (w 0xf941e783b10675 0x205c26387c09353 0x25764ae87ca9357 0x257426284c11109) (w 0x26b60ce822692bb 0x230c4d7c40d1135 0xbcc17887ba9363 0xc7c478873c9367)))))) (q (q (q (q (q (w 0x26d618188f18c3e 0x26de42982f10f61 0x26e63db82f110b1 0x26ee3cf83031055) (w 0x26f63ed84c11145 0x22024dfc51509fd 0x224a4e0c7db098e 0x3a4e1c7db098a)) (q (w 0x1fb400747e18fc2 0x271626987d48fdb 0x77411149c78fb2 0x6860b081a09393) (w 0x16742cd83750a75 0x1d1e36f87469397 0x167a4e6c26d05c1 0x1c524e7c37306f2))) (q (q (w 0x1cfc37d46418c82 0x27461ab83d68e2b 0x1a46323869105a5 0x274e17c81cb05a5) (w 0x16624eac2310641 0x8a411249d7879a 0x1c76394871c93b3 0x247437d49db8d2a)) (q (w 0x24762a386fb8b1a 0xf5a4eec73f0e31 0x6dc12649df86aa 0x1844344831c93c3) (w 0x20d40c5889a93c7 0x279e39b868693cb 0x1c8c2ff49e98e36 0x223c2f488d093d7)))) (q (q (q (w 0x27be278858093db 0x27c62f685e91185 0x27c444585e71121 0xa1414682e293e3) (w 0x27d64c2872493e7 0xb424fbc69f0639 0x27ee18e89f9928a 0xb8c17481ff03cd)) (q (w 0x27fe397862c93fb 0x28060b580010cbe 0x1f6a501c1c7039a 0x1cdc38d4a058b7a) (w 0x17f422482a0940f 0x191c31e87230d0e 0x112630e87190e36 0x110415089050bf9))) (q (q (w 0x187422485af089e 0x1c6c39b86e88893 0x23142f68892889f 0x17842f1888a8c7b) (w 0x28143ee463d8c7a 0x177c2f188908c8f 0x235c2f488928dd3 0x17ac44846e98dd2)) (q (w 0x210238dc8330e33 0x1c6e38d85f10bd2 0x18b6317862d0001 0xd72317c26313e1) (w 0x2614388490586d6 0x282601283d6940b 0x112613185bd0891 0xf52505c5bd0b5d))))) (q (q (q (q (w 0x7a2482c3d9120a 0x275c2884a0d83fa 0x89c506822493af 0x5840b18226941b) (w 0xb4a506ca0d141f 0xbcc18e8a11928a 0x8a41904a138c3a 0x285e1f6833a942b)) (q (w 0x1a6250cc26305a9 0x16f430846458c8a 0x286e2f188808d33 0xe5448c4a1d90e2) (w 0x287e0c585009233 0x28860b384ed09bd 0x288e026804f0aad 0x154a512c39507b1))) (q (q (w 0x70c1134a278ad6 0x77c1114a298302 0x28b634f83209457 0x16c2517c987053d) (w 0x177c26f4a3184c6 0x17bc26f4a338bc2 0x128c2534a358bd6 0x11c4065845e8947)) (q (w 0xf641a484a288e3 0x261c16744a7872e 0x28de38b8700930f 0x28e610082070445) (w 0x7fc51dc2030445 0x28fe0d78222947b 0xb42520c04d044d 0x283c3f04a4384c6)))) (q (q (q (w 0x1cdc37e47e1801e 0x186a507c6870dfb 0xf5a522c5590b76 0x19141674a4787da) (w 0x292e29485989493 0x220a360c72f0d81 0x126c4b24a4d8b7a 0x1262527c4cf12cb)) (q (w 0x58c4fe4a51872a 0x187439349fd85d2 0x2094118876a8e4f 0x2956107823314a7) (w 0x184a529c8dd14a5 0xd2c1eb4a578ab6 0x106e20d849894b3 0x1baa52dc55b0b1d))) (q (q (w 0xd4c1ec4a5d8e52 0x297e24e833a86a7 0x952530c4390675 0x8a45154a6382f2) (w 0x16740dd853a94cb 0x11cc19d4a678b32 0x11fc19d4a6988de 0x29b61b6833a94d7)) (q (w 0x297a4f3c9e70da9 0x119c2fe4a6f8936 0x94c0b9825094e3 0x94e02783d484a3) (w 0xf5a539ca370a91 0xfac4b94a7586da 0x1de63bc800e92e7 0x1aaa53bc70f0b1d))))))) (q (q (q (q (q (q (w 0x1aae196800113fe 0x27fe12c82611401 0x177630b82950bb9 0xcea0b6c16d001d) (w 0xedc2674a7987f6 0xcbc19a848514f7 0x29fe13a82e894fb 0x2a0640b84c31031)) (q (w 0x2a0e40c84bd1035 0xf3a26ec4ed09b9 0x205c4b98a85872a 0x207c26d88210682) (w 0x1843ab4a87867a 0x5aa545c8111513 0xec424c46358c6a 0x131405b8136951b))) (q (q (w 0x14362868a20951f 0x17f2548c7370cad 0x16f4483c61f120e 0x2a564c587409527) (w 0x137a54bc61f0916 0xa8226fc5e90bda 0x1034131848d13ce 0xe0c1c486aa93cf)) (q (w 0x4fc18189f69533 0xc0c18e49f78c52 0xef42c04a9b8c4a 0x2a762ad85448b03) (w 0x1b5254fc5270b3d 0x123c4798a919522 0xf1c2474aa181fa 0x13043a087370daa)))) (q (q (q (w 0xcb44a486be878f 0x101c35543e387c6 0x11f419d46bf881e 0x144c2cf447d8902) (w 0x252619085ff0452 0x29e2535c47b14d5 0x3b42474a7987ea 0x81c2c04aa3870e)) (q (w 0x1b5a552c59f0b32 0xb8236bc7010e2e 0x4da380c28b052a 0x4f43b94aa781d6) (w 0x28fc1134aa98e96 0x2aae1c083d4947f 0xe442b8c5710aa1 0x24b649682a0955b))) (q (q (w 0xb92557c65d026d 0x26041504ab185d6 0x20942b5882a9567 0x1b2a55ac6270c42) (w 0x115c3a3c61f0e8e 0x197632e88f2956f 0x1cdc55cc7410c3d 0x2af63068abb8e6a)) (q (w 0x1cd639a87370e81 0x2ada359c6b30659 0x2b063e08abf818a 0x13ec30f89830dd9) (w 0x17fa376c8250a2a 0x209428a84fb1212 0x1a2430949099042 0x2b0e1f783d49307))))) (q (q (q (q (w 0x1b2a4a0c94109f5 0x1cd43094ac58dbe 0x55426747358c3e 0xf6c1f08755158f) (w 0x1b9c39f870f0b16 0x1b9e230851509f6 0x155c10089710b05 0x2b2426889089593)) (q (w 0x2b02484c335103e 0x1f02560c4bf0682 0x1b9a565c75500c6 0x207c4128ac909a2) (w 0x1d22373c3350ab2 0x187c16a8acd8c8a 0x1bc2078a98959f 0x1af436583cb08b2))) (q (q (w 0x187c49583c70dbe 0x1f7c40a80c501da 0xf1e1a084bf103a 0x24b2347c6a90d1d) (w 0xfbc1eb46bd8172 0x2b4607687c08d97 0x2b4e19e83db079d 0xf6c1ec833d1281)) (q (w 0xb424a0c51507aa 0xf6440b4ad585f2 0x2084484833d0682 0x17a42ef88291032) (w 0x2b0c56088169213 0x17ac40888211212 0x24262f4881b1032 0x250440b83410dcd)))) (q (q (q (w 0x207c4128ac909a2 0x1dec41083350ab2 0x17a440c890908ce 0x1f02373c5df1052) (w 0x205c257879f078e 0x242423286e71586 0x17ac40888210852 0x206c2ef88291032)) (q (w 0x31449643c78bd2 0x27aa373c8110f82 0x95c37349098e7e 0x17a454188190bd6) (w 0x10ec1e3854d0b72 0xa921e3c5e70936 0x177c414454d8d1e 0xcea1e3c3c7156a))) (q (q (w 0x207c1e386e7877a 0x25060628136878f 0x1dea48fc91f0c3d 0x145427d49eb82aa) (w 0x1abe357832c956b 0x28162c58a050c19 0x207c1de84330675 0x26ec18e43c7878e)) (q (w 0x70c1c085549583 0x2b5e1c883d49593 0x25c44154ad992e6 0x2b7640f862315b7) (w 0x1afc54c80bf08b1 0x2b6656c833a95bf 0xf4a570c139099d 0x3f424743d3867a)))))) (q (q (q (q (q (w 0xcb6358832c95c7 0xc72358c4c10c3d 0x1d1430f4ae58292 0xe441f383d495cf) (w 0x14040d4852495d3 0x2ba419d4aeb89f6 0x1b6636f86d895db 0xa82566cacd0c3d)) (q (w 0x1bb44104aef818a 0x2bc61f78a668ddb 0x154c2a88051073d 0x2bd656682d095e7) (w 0x20aa57bc49b1505 0x1bb257cc621095a 0x121c5798afb89a2 0x208440b8341066a))) (q (q (w 0x2bfe24d881a95fb 0xf1c2ef882915fa 0x2b7a57ec5e91032 0x146c0c783890706) (w 0x1aec27d85010796 0x1ca438b86c70dd6 0x134430f87430e8a 0x1f7c40a848715e6)) (q (w 0x20a42f58811103a 0xd0421483350bbe 0x2bfc2f48819102e 0x207c57e8a6707b6) (w 0x146e1e385df1042 0x123c31b80fb0001 0x154437183810dba 0x134426c840f031e)))) (q (q (q (w 0x2054376845909fe 0x145429f881d0fbe 0x1b540628821104a 0x1bac36387410e6e) (w 0x1aee35887430e52 0x123407684af0f3d 0x1aec2ff88190886 0x1cfc39b87230daa)) (q (w 0x2044358873d0e82 0x208441285151032 0x187c484873c8d63 0x187c54a848c8d77) (w 0x1b5621c84ce8d8f 0x17ac2d186b10f81 0x177c41483c70bd2 0x146c24d881b15e2))) (q (q (w 0x146e2ef83c7103e 0x1542358c5130b35 0x205c1a083b115f6 0x29e453346eb9042) (w 0xf1c56c86eb0e2f 0x177c41485e91032 0x146e40f851b0676 0x2b62375c3410dd9)) (q (w 0x1ca640f8a8115ee 0xf2a39ec3f111d1 0x1ca428d473f8682 0x1c5c412451b8bd2) (w 0x20a428d862715f2 0xf1e1e3881f0bbe 0x7fe16b81ff03c9 0xf1a28dc5270b31))))) (q (q (q (q (w 0xf6c39e43c78bce 0x13760b384dc8e2f 0x176213ec16504f9 0x13cc2ed45d989e6) (w 0x13860b384e08bb7 0x79213dc16504f5 0x58c0f441e582c6 0x79e0b181e683d3)) (q (w 0x19fa0d1c1610345 0x59413c467f89de 0x7ae0b181ea84f3 0x14da2bfc4f10afd) (w 0x13bc29c453789de 0x14f6277853c8a73 0x15ea2c1c4f10b05 0x13c42be457b89e2))) (q (q (w 0x14ee277853a8afb 0x28d2394c1671465 0x10ec2ee473d82ce 0x137e0b384de8bbb) (w 0x74a0ffc16503fd 0x189c48041d382b6 0x148e27385228e83 0xe322e3c4eb0b8d)) (q (w 0x56c0ea438d864e 0x1496273852483ab 0x9aa2e4c4eb0b91 0x13a42b4426b82ba) (w 0x159627485648ad3 0x74220ac3290829 0x5640c841d182b6 0xd1e19283468323)))) (q (q (q (w 0x135226bc15f09ad 0x57c26c44d582be 0x1d0e26088f289b3 0x242a3a2c627127d) (w 0x57413448f38c4e 0x24060ad8a0284d3 0x1afa484c3271531 0xcbc4d446bf8652)) (q (w 0x24fe31289b49217 0x231bc6370001 0x18c400046398c72 0x631980008c63) (w 0x5aa319c65f02d5 0x198c0b5465f8cc2 0x5ae332816a8cc3 0x194a30fc7490c3d))) (q (q (w 0x1b7c32646538e6e 0x193e354864e8c9b 0x19a2331c72f0dc1 0x1cbc33746658e5e) (w 0x18c639886308cd3 0x232fc7310cbd 0x1c8435740018e42 0x198638686608cdf)) (q (w 0xcb231bc6dd0c6d 0x1a7431c432d8dba 0x5860b0800e8c73 0x3a0b8c171001d) (w 0x58c007416782ce 0x5960b2800e82c7 0x3a0b7c16f001d 0x1fec007469d8f7e)))))))) (q (q (q (q (q (q (q (w 0x1abe403800e8d53 0x3a36ec803001d 0x202c00746df8f3a 0x1c363ff800e8dc3) (w 0x5fa007c753001d 0x2c0bf4007800e 0x36006817e8017 0x13520bfc32b09ad)) (q (w 0xcac26c44d58656 0x5fe272817e89af 0x135a26ac4e509a9 0x13b427044d789ca) (w 0x13860da867e89b3 0x24ea2eec4f30bb9 0x13144a0467f8c4a 0x1cbe2608aa08e43))) (q (q (w 0x2afa398c62711d1 0xcdc4854737898a 0x1d4e25e89e68e93 0xcb23cec9a109f5) (w 0x15423dfc46508c6 0xe1c39f47fb8762 0x2b6a3ffc8170e7f 0x207c28a858b0ab6)) (q (w 0x1ffa401c3c71046 0x167a3ffc3db07de 0x27bc10381730a76 0x2b52405ca67100f) (w 0x240c48a48e981e6 0x2c00381649217 0x1f0407e8a8e9277 0x250609c81510ef6)))) (q (q (q (w 0xc72401c8031049 0x262c55c49a185e2 0x26d61c38a969353 0x1f043aa8063102d) (w 0x280e02681e693cf 0x1232519c9030d3d 0x1ccc4c5861111ee 0x163a47bc9031572)) (q (w 0xb342a44a35923e 0x1a0e31b8682859b 0x2092540c38f07a9 0x200a54ac3f515ba) (w 0xf1c41183db0ffe 0x206c2ef88291032 0x2a6a3ffc5e91506 0x1ffc36a88038272))) (q (q (w 0x2b9c34f870f12aa 0x12bc415879f1206 0x207c19d8821095a 0x20a431485e91506) (w 0x126c19d47ff8bbe 0x1afa3ffc7ff103e 0x122c0c783df007a 0x1b6427f858b091e)) (q (w 0x240c4958a5d0e1e 0x14541c3834112d6 0x20ac41288170ab6 0x25c41db8a6707aa) (w 0x207440f83bd0762 0x17ac40888210fbe 0xe9c2ef88291032 0x206c2f48a830ffe))))) (q (q (q (q (w 0x1c821e3c3c71046 0x2a663e08a9781da 0x2094550c57514cd 0x2a5431086271056) (w 0x1ffc2ef8829103e 0x2a5424e83c6952b 0x263424843c78ffe 0x1b6455187c08fff)) (q (w 0x81c4f74a959256 0x2b9a55fc5990b3e 0x208c4128a9d146e 0x2b6e180863a95ab) (w 0x2b7646e89bb063d 0xf5248fc91f0b15 0x18e43724adf8762 0x2bde519832095e3))) (q (q (w 0x17fa57cc69f063d 0x2bf61908afb91f6 0x2a3a57fca5315ed 0x156c39a4b0181da) (w 0x28d239ac823104a 0x179c1e34a358ab6 0x2c0e568848e878f 0x2c162a883811036)) (q (w 0x26ec38889850c21 0x208c2ac8af30e2e 0x209428a8a050ab6 0x209c2de849b095e) (w 0x207c19d84ad1056 0xf6c1e38a211042 0x1c5e20989088e23 0x26ec583cabb0c21)))) (q (q (q (w 0xfbc40b84bf1613 0x126c40d84af0e22 0xf1c41388290b7a 0x207c19d84ad1056) (w 0x2c2e47c85fa8e23 0x26ec3088b0d8e72 0x2b063538ac0961f 0x145441585bd161d)) (q (w 0xf1c41384af104a 0x208440f833b095a 0x12344c68454961f 0x2c462068467016e) (w 0x1cea568cad10919 0x299c2ac860d1582 0x12bc21c84cf0272 0x20ac1e388270b7a))) (q (q (w 0x2c3c40f833b095a 0x2a6a388c8290e22 0x12bc58446898d12 0xf1c41388290b7a) (w 0x207c19d84ad1056 0x2b042f68a829583 0x207c19d849b0e22 0x15644c58b048e23)) (q (w 0x26ec30987351572 0x288455d879f1056 0xcec24d84af095a 0x1c442f083c7103e) (w 0x2a0e2f18a829583 0x207c19d849b1582 0x1b643774ac18e22 0xe1c1a084fb0916)))))) (q (q (q (q (q (w 0x2c16519831c8ddf 0x10043aa89bb0296 0x15642ce4b0f8f3e 0x261411486131627) (w 0x26ec55c893f162b 0x2c3c36a8139162f 0x12bc3cf84ad1056 0x2a0c40f833b1582)) (q (w 0x207c19d849b0e22 0x2a0e17c8b068e23 0x122c2d585410c19 0xd741eb4541930a) (w 0x2c1e1d18ac18006 0x169c2464b0f87aa 0x16ba474c61111d2 0x2ae447b8a0704ae))) (q (q (w 0x1dec0768b1091ef 0x154258cc1550f82 0x256c3084b1b8ab2 0x160a4adc5bd0606) (w 0x15442ab8b1d8402 0xc0c3448610963f 0x162a590c1390b7a 0xcb437b4b238ab2)) (q (w 0x2c962b58af28def 0x1bd632f86f50a45 0x38a578caf109a9 0x13043e04b278072) (w 0x96c14f4b299036 0x2b2e0a98aca9657 0x243a596c2f30639 0x2c7a487c5630ac2)))) (q (q (q (w 0xbcc4784b2f872a 0x23a607988e89663 0xc82599c0ed0919 0x2cd609c88dd91ba) (w 0x2cd259bc0ed0d8d 0x1e7c3538b3582a6 0x256a590cb210c3e 0x12cc2ce879f0452)) (q (w 0x2c8441283f5077a 0x1c444148a7b0272 0x20aa4adc3c7104e 0x1c444ad8b218962) (w 0x2ce612b82e292b7 0x11844834b3b81d2 0x20a41e388270b7a 0x256e4ad87111642))) (q (q (w 0x12e625b84b90675 0x17ea590c63b0e15 0x156c3064b3d8a42 0x2d062f68a66967f) (w 0x2d0e1b7836b0b31 0x2d162ce83750b35 0x13525a3c5e71041 0xe4c2a84b498dc6)) (q (w 0xed403e4b4b8ada 0x2d3e31d86f8969b 0x9ea59fc5bd167d 0x2d4617482e5050e) (w 0x2d4e1b98379128d 0x2d5634782570541 0x78c5abc10b05c9 0x1284541879e96b3))))) (q (q (q (q (w 0x20ac41388290b7a 0x123416586109507 0x1c744c589850b5e 0x206c206896b1572) (w 0x209c2de88191506 0x2a0e40988291056 0xc7a5adc2390cfd 0xde411484cf0272)) (q (w 0x184c2ac8599168a 0x187c55c86a7130a 0xcc440f8a7905f2 0x2a0c250879f078e) (w 0x20825aec8131056 0x135c2f386eb8dd6 0x15842e1832d0dc6 0x2ae44c286130c22))) (q (q (w 0x2d7441287350a7e 0x2074250879f05f2 0x20644158829102a 0xf1c1b085a31026) (w 0x17ac4084b5d9506 0x120422b877b0172 0x25f44a084cf08c2 0xd0430f896b1246)) (q (w 0x206425d85e71042 0x2d7440d832f1026 0xf1c198881f14f2 0x69c31d49419506) (w 0x160c49e858d03da 0x13fc3728af30ab2 0xd0428a84d109ae 0x14fc2f388210dd6)))) (q (q (q (w 0x20a41e187df103a 0x168c40988191056 0x2d7454183c7065e 0x2ae44c2896b14ba) (w 0x25044128ae70c82 0x156c166848e83db 0x7b44118735070e 0x2d7440d88131056)) (q (w 0x209455c86fd1316 0x15642d041ed9282 0x16f42508b08859b 0x20ac4148827127b) (w 0x206c20688f69283 0x209c2de88191282 0x7b641581ed1052 0x2ada47bc0c31211))) (q (q (w 0x2044541c3410172 0x2ade2f385eb1042 0x1dea584c34108a5 0xf1c2308481156e) (w 0x2adc40184ce956f 0xfec40c861f0d4e 0x20ac250879f078e 0x2a0c410480383da)) (q (w 0x118424085e70ef6 0xf1c1fd8819099e 0x2a0e0f685eb1022 0xcbc5418acb0975) (w 0x200c0f683c70662 0x24f649e882a9007 0x2a0e3cf89bb15c9 0x2e4410834108ad))))))) (q (q (q (q (q (q (w 0x1dec2f588110bce 0x206426784610902 0x7b41e3896b12fa 0x1e7c0a58adc956f) (w 0x2adc1fe8acb8eaa 0x200c412861f0d4e 0x2ade25081ed078e 0x2adc5658a8313d5)) (q (w 0x209430f86a70942 0x14545a349eb9006 0x20a42308a838bfe 0x2ade412896b11f2) (w 0xf6c1fe8731168d 0x19044148ab7099e 0x200c1e3882515ce 0x27ac25d8b3503da))) (q (q (w 0x200c412861f0d4e 0x7b41e38331065e 0x243c11c831a83db 0x184c30885c50b86) (w 0xf742b0858a9007 0x256c239895693d7 0x8a428982cc92b7 0x261419085fb0c1a)) (q (w 0x25ac55c86a711f2 0x256c09c84cd0c3e 0x20ac41385bd03da 0x288457942cd9052) (w 0x26ec2ac84b30bda 0x2cfc308860d1046 0xb344128ab9130a 0xf0c41385bd1282)))) (q (q (q (w 0x17a40f6882b1052 0x14a455f41ed83da 0x2d4c4ab42cd865e 0x2ae44c58ad09283) (w 0x2c8c57949bb881a 0x2b9c54a86411046 0x208451083db0a2a 0x256c2f684cf104a)) (q (w 0x206c4dd881908e6 0x12c425a849f0f3e 0x7b41e1881f12e2 0x28824adc829104e) (w 0x15ac4a38af30a52 0x70c558831c956f 0x208440984d30a96 0x123c2f680e901e6))) (q (q (w 0x1b6437e86a71032 0x24ac55c861f081a 0x256c09c8387136a 0x127c40d84b50f3e) (w 0x2372558c82703da 0x187c35381391632 0x2422565c82911bb 0x4dc20484130166)) (q (w 0x1dec076848d091e 0x1f7c40e81550f82 0x8ec2c844138272 0x104c3aa8ad187c2) (w 0x20642f688210a2a 0x190c36c86411596 0x2adc412892b15ce 0x1e7c40d8ab11046))))) (q (q (q (q (w 0x12d424f84cd06c2 0x207c4ad89710962 0x20a441381ed0786 0x250454a88228827) (w 0x127c40d84b50f3e 0x1d560f68413078e 0x198c1c187050acd 0x1bac1a084d70796)) (q (w 0x168c0f686091052 0x20622b3c8210826 0x7dc2b386eb8bd2 0x208428a858b0b22) (w 0x133c1ed8a950bce 0x206c25a879f1052 0x25540f68413093e 0x1d544128ae70c82))) (q (q (w 0x104c54188288acf 0x1184412896b11f2 0x123a2b3c7550ace 0x101c2078aaf11ee) (w 0x262c3e08b3701da 0xd843ef881d1572 0x206c25a879f0272 0x104c1e38567093e)) (q (w 0x7b620986eb03da 0x101e25484a50675 0x15442ab83bd1639 0x12962f188188827) (w 0x20aa2b3c229063d 0x1162375c79f162e 0x15423aac411017a 0x14bc19d48f78ada)))) (q (q (q (w 0x10e41db88e29283 0x256e2b6859891c7 0x9ea2b8c3930ae1 0x2a0e17082e50136) (w 0x167c09c822915ed 0x14bc53c8957152b 0x16243094ab1903e 0x240c3998303127e)) (q (w 0x4e437545898272 0x1bae40f8a7912ae 0xf2c1ed8589099d 0x1bac41284130702) (w 0x20ac2f188190682 0x256451084a10f3e 0x1c442f088211256 0x7b440d849b093a))) (q (q (w 0x18cc33481d08b13 0xc1c1c585470dd7 0x2b542ad830505f2 0x6a455888250e6a) (w 0x20741a084fb0a02 0x12843cf882b0fbe 0x2ae437e896b14ba 0x2084413882309a6)) (q (w 0x126c24e87110bc2 0x7b425281ed1036 0x1c742d541a98b12 0x127c0d4430592d6) (w 0x127453541a99036 0x6a440d881f060f 0x144c27f41a983da 0xa5614a85da8717)))))) (q (q (q (q (q (w 0x1c422c4c03301c9 0x1f023efc331066a 0x24ac5628459018a 0x179441088110682) (w 0x209c0d4840d0bc2 0x6a60f684a503da 0x129240eca79128d 0x102438b44a58682)) (q (w 0x1c5e2068b088813 0x1c5a4adca7912b5 0x2d409b47478e8e 0x2b2e1db833a9563) (w 0x186a56ec05500f5 0x177c0d44ae58aee 0xbe447441a983da 0x23a61ca83d483db))) (q (q (w 0x19f2584c20103c9 0x104a11ec23d0cbe 0x84071467d872a 0xf3a58bc35d004a) (w 0xe4447b4b198696 0x8d411c863a91ef 0x14740c384fc963b 0x2cd650a859e9647)) (q (w 0xf5a59bc50307ad 0xcf427d4b4786de 0x2d7e1d88a6096bb 0x2d8620f81110931) (w 0x16621f4c39107d1 0xf9c50b4b638766 0xfb42978abe942f 0x2d4c5304b658676)))) (q (q (q (w 0x246e1b6891a96cf 0x201a5b4c0c50e85 0x2d8c55f48078766 0x201e4038a6696c7) (w 0x2dae1eb836f157d 0x2b525b6c3f307ad 0x16ba56ac3d50702 0xee419d4b6f8b76)) (q (w 0x2dce19a857e96e3 0x11525bac34d07ad 0x10342294b77881a 0x12cc53a871096f3) (w 0x205c3ef8973099e 0x54c5bdc81f0352 0x2dfe49b82e296fb 0x2e06245898d08b1))) (q (q (w 0xe642a7893705cd 0x209c57f8abf0b32 0x1cbc4098b81081a 0xdbc1a68819016e) (w 0xf5c1c0833d0692 0x205c3ef897307aa 0x1dec388881f0352 0x47c09281510f82)) (q (w 0x128440d8b7b0272 0x246a397cb7d0966 0x207c0d488170fbe 0x2b7c25d4813878e) (w 0x1a5e34b82d295ff 0x207c3ef897315fd 0x2bfe39781a9102e 0x265a49ec93d1051))))) (q (q (q (q (w 0x6a440b87df12e6 0x2dee24e8711103e 0x19f441184d315a9 0x25cc2d188211442) (w 0x6a440b881f0fbe 0x24f256ac82b15fe 0x24f657f8ad50bc2 0x207c56ac8e916c9)) (q (w 0x1f7c4b988e896cb 0x110c2fc4b7d903e 0x1c7447c84fb0b56 0x144c269896b14ba) (w 0x208c1668aa51042 0x2d9441485bd16fa 0x1c4449e8b7b1032 0x1f7c4b98aff093a))) (q (q (w 0x20ac40f81a9102e 0x24f65bd8afe8e23 0x2d9638885df104d 0x2cbc2688a870dd9) (w 0x2bfc1e3832f0bce 0x205c3ef8711104e 0x20a449e88190352 0xc0c39a46ed96ca)) (q (w 0x1cbc3cf882b0dda 0x1f7c4b983d48ddb 0x2d1c552472f903e 0xf1c376872f072a) (w 0x25cc388882715fe 0x6a440b881f0fbe 0x29d440f89710ddb 0x6a440b87df12e6)))) (q (q (q (w 0x11fc4b84711903e 0x206239ac81f0e5f 0x209c40d85e31376 0x24f637684b50f3e) (w 0xe0449586d91605 0x25c440d8349079e 0x1f7c4b984b50f3e 0x1bb40d48817103e)) (q (w 0x26ec46e88189377 0x133c40d893d1052 0x1c4425a879f104e 0x205c40f87df12e6) (w 0x237641286ed0352 0x23741eb836f1529 0x25cc38884cf12e2 0x207c0d488170fbe))) (q (q (w 0x204e40987118dda 0x248c2f58a991021 0xf5c1a488190c3e 0x4e438883c71036) (w 0x204c25a879f099e 0x205c40f87df12e6 0x1bb424f86ed0352 0xf1e07987528353)) (q (w 0x1bb60d486251055 0x2092388c72f099d 0x1d4e0d4872f8c56 0x1f043bd80b71701) (w 0x209c40c8155081a 0x177c2f189e1094a 0xe1c2f086071042 0x167c41185770c2a))))))))) (q (q (q (q (q (q (q (q (w 0x25c429789470b32 0x206c40f87110996 0x173c30d44a5902e 0x204e31488288fbf) (w 0x1d4c37681a9094a 0x129440f8988894b 0xb4a252c6ed0ea6 0xe045c047538c8a)) (q (w 0x208634782a2902f 0x208e19d83bd0b31 0x6a440987350dd9 0xf5405b88168e6b) (w 0x55420687c10ef6 0x20642ef89e1104e 0x185419e83490c0e 0x16642cf83d70aee))) (q (q (w 0x206c31588250a5e 0x207c4b884a512d2 0x204c37681a90e6a 0xfbc39746ed8352) (w 0x129625281a90dda 0x6a4312849f1055 0x81c30d41a9894a 0x17142e1890e894b)) (q (w 0x1cbe079848c8ddb 0xb9239ac5df04f5 0x77c174477b83ba 0x204e519867e8f83) (w 0x184a40bc55b1239 0x70c111481b85f2 0x1484487481f85a6 0x1cc41848298a3e)))) (q (q (q (w 0x3d407c86389057 0x247617e831c91bb 0x24f6115822d0c65 0x26ee25984af0675) (w 0x2a1e115822d02d5 0x2a56172828705d1 0x2a6648182f115f1 0x20e4006800b0fc9)) (q (w 0x23d647a873a95f3 0x20c257cc00715f1 0x91c1114aff80c6 0x2d960ef82e49607) (w 0x77c40785950445 0x14142cb822496f7 0x28fc0d1822696fb 0x2e1601382269707))) (q (q (w 0x297a286c5a30a19 0xe8c1ea4a5f8872 0x11ec4ad8a6a970f 0x2e2e12382249713) (w 0x2e3626e85b90be5 0xf5c1ec83af0745 0x10343ff8716971f 0x154c1d9839e8fff)) (q (w 0x20e457c4b918aae 0x2e4e13b82e295f3 0xf541eb83b114d9 0x2e56259847c94db) (w 0x2bf6119851515f9 0x68a5cbc50f0345 0x65c10f4b99836a 0xb9404d82e09737))))) (q (q (q (q (w 0x2e76101859c8137 0x8825cfc181044d 0x1e62110c1810452 0x98c2d64ba18606) (w 0x2e961f683ce9747 0x9ea227c44f0b55 0x8041114ba78516 0x5cc12089ca9753)) (q (w 0x13f410885469757 0x19044888a370b1a 0x25ec1904bad8c3a 0x2ec604c8164975f) (w 0x2b2e24c84331595 0x2e0c0d1817303d1 0x2ece5c1804d141a 0xbc44bdc97b0639))) (q (q (w 0x7c45004bb58c3a 0x2ee60ee8b50976f 0x89a4bdc61d12f5 0x2ed25ddc16302c2) (w 0x28bc1684bb58292 0x155c5848550945f 0xf541b58aca9613 0xe542ab4acb87b2)) (q (w 0x6340c28a00977b 0x63626985aa830b 0x15525dfc2630b5d 0x19a43194bc18ab2) (w 0x2f0e50385ae8cd3 0xa7a5e2c67b0431 0x19d410c4bc784c6 0xcac2728a008ceb)))) (q (q (q (w 0x13c42cc88b09793 0x1a1414f4bcb89de 0x185c14a4bcd8d3e 0x185e1048582852b) (w 0x2f025e7c4250931 0x10cc2124bc18386 0x2f46472858e884b 0x291a5e9c9f50c1d)) (q (w 0xfb45b54a47869a 0x96417a82ce96d7 0x133c257897285eb 0x2f5e2de88a497ab) (w 0x29b25ecca7512e1 0xe644824a6d8872 0xdbc1ae4bdb8006 0x1c9e353872697bb))) (q (q (w 0x16b25efc36d06b9 0x14bc2cc4be189a6 0x154c1d9855697c7 0x2f9e03187d697cb) (w 0x2fa603280730e9d 0x2fa43e480610eb9 0x26ae4d581a897d7 0x11521f0c3e10b21)) (q (w 0x3ac3d34bed818a 0x1ed25f7c8490f92 0x2fc642b87d701d6 0x23525f9c56f0aa5) (w 0x47c25d4bf58c56 0x185c1724bf7899e 0x187a30bcbe50aa6 0x2fe61798a499492)))))) (q (q (q (q (q (w 0x7460e886370ce5 0x22d400580070d5d 0x1c0b1821e97f7 0x2c00381610016) (w 0x58c0b0821e97fb 0x300616d822297ff 0x109a5fec00d17f9 0x1a72601c4950866)) (q (w 0x343e880070016 0x10ec2ec4c058fa2 0x17ea604c61b180f 0x14545854bd397a6) (w 0xee44f74c0b8e72 0xb92606c59b0b3e 0xa341704c0f947a 0x6dc0d8821e9823))) (q (q (w 0xc442b98c089827 0x305e1888a82982b 0x2832211c4330845 0x2eaa60cc22703b2) (w 0x75c6074bab8aee 0x30461428c10981f 0x166a60dca790b3d 0x13841eb4c1d8ad6)) (q (w 0x5fe372817e89c3 0xe8624c8a8d0741 0x232a60fca4d10fd 0x29ec25d4c218b7a) (w 0x30962e5861a9847 0x16a613c4d31075 0x1ee03d80830776 0x8921ddc3bd0afd)))) (q (q (q (w 0x67c1134c29832a 0x30b66148c049857 0x155a5c8c1df1721 0x8c4924c2f83be) (w 0x2e362f38b8c9863 0x30ce19783310975 0x137261ac4670f95 0x16e40ef8c378bce)) (q (w 0x30e65c9809d0136 0x186a61dc55b0fa9 0x30f614883bb8776 0x108a61fc3d50f91) (w 0x67c1124495892a 0x77461681629883 0x872616c22303ae 0xc6a0cac243032a))) (q (q (w 0xff419d4bcd979a 0x8c11243f787ee 0x31160ec8bf29887 0x1632623c1b70b35) (w 0x312e1198c498a2a 0x3136124824b1809 0xb32627c03501bd 0x186a166c33114f2)) (q (w 0x27ca628c5d5061a 0x25c2629cc111406 0x1f442cf8c558a5e 0x31662c2899098af) (w 0x55c026824703cd 0xafc4f989571822 0x25c423f84b50c0e 0x15ac62c8c570b26))))) (q (q (q (q (w 0x18243e885d518a2 0x18540db860698af 0x11fc29885990b3e 0x18243e889711322) (w 0x15d45354c598b0a 0x317662c8c0498b7 0x127c4cf4c5798ae 0x271c3438a070b62)) (q (w 0x2e4131856b0542 0x1f2c3ec861b0eea 0x177c14682bf0f86 0x1f1430385e50bc6) (w 0x267e2ea85e10fa6 0x267a62fc56b0c35 0x1f4462c8c0518aa 0x3156301899f98ae))) (q (q (w 0x186a62bc6190b31 0x238c62b85d518b6 0x31544cf8c5d0fa2 0x31561c3848e933f) (w 0x13ea62bc3ff0675 0x156c48f444f889e 0x72c2a3491f8c46 0x316e1f883d498b3)) (q (w 0x244e269891315cd 0x1dfa62ec40d1701 0x1e12630c85b08ce 0x1df2631c77d0be2) (w 0x14f2632c84308ce 0x8244e54c6786ea 0xe1c4674c6982f6 0x31b60e1821c98d7)))) (q (q (q (w 0x255a637c3770071 0x2faa638c32f08fa 0x1f62639c3ef0802 0x6d41124c758bce) (w 0x2daa63bc1bb036b 0xe8c4734b6b865e 0x14c46064c79865e 0x2ac609d8ab098f7)) (q (w 0xb8c17281dd1761 0x31fe025805a98fb 0x39a640ca69099d 0x2bfc3ab4c83814e) (w 0x1ca6276872895ff 0x137a39ec4ed0e79 0x10ec14a44df89da 0x300e04e8c02852b))) (q (q (w 0x2e5a2c0c4f10b01 0x13045714b97804e 0x296e3118a5a95c7 0x2f8a49dc00d1275) (w 0x188434c4c8587da 0x295e3118a568d33 0x2dda5f6c4c517d9 0x5ec5d54b77897a)) (q (w 0x2a8e25f8aa29757 0x2cca39fc4bf0e7d 0x12fc38b4b338982 0x1d5626287548e2f) (w 0x29d2580c13b1601 0x188448e4c8786e6 0x2f260af8bc8923b 0x312a60ac1791829))))))) (q (q (q (q (q (q (w 0xcd43a44c4b8c4e 0x2c4625e8b108e93 0x1d1a5a0c5e31681 0x56c0e84747897e) (w 0x31ee0b98c7a83a3 0x2812549c6211525 0x189c59e4a058c46 0x278e31289e2967b)) (q (w 0x1ffa487c4e9121d 0x12f45c047ff897e 0x20a627388289703 0x612376c4e90dd9) (w 0x130c377418582b2 0x242e310890a8ddf 0x27aa4a4c6291291 0x12f45bc49eb8c46))) (q (q (w 0x9de13b8c3896f3 0x2ee259fc627167d 0x18ac4944bb98012 0x26d625f89b49873) (w 0x2cc255bc32f156d 0x18945fc4b318c4a 0x317625e8c5c97f3 0x15fa57ec62b15f9)) (q (w 0x192403a4c898402 0x125c1d140758002 0x1408a4649809e 0x91c60d41158006) (w 0x323626984fc9917 0x2e62647c3951595 0x7a25ccc0270a0e 0x32462a780510402)))) (q (q (q (w 0x27ba649c5e50a75 0x64c5fe4c95865e 0x7a41114bfd844a 0x32660c08224992f) (w 0x166a372c6e509ad 0x231a64dc4ef09e2 0x272a64ec8830682 0x14ea64fc19d0326)) (q (w 0x31e41ae4c95992a 0x1444824ca1971e 0x231c28a88da9947 0x329e53084ce994b) (w 0x792654c5f1111d 0x7962a9855100a2 0xf42655c8eb1569 0xe544734cad8702))) (q (q (w 0x154c5f28582995f 0x230c28a88d69963 0x22fc28a88cc9967 0x2c0068bba996b) (w 0x2c00686e0996f 0x225265cc8b9000e 0x32f64488cbb8b7a 0xd6a65fc3870a95)) (q (w 0x75c4a14cc18662 0x330e04b81169287 0x1842662c1d9043d 0x16a4afcb3312be) (w 0x138411243c18782 0x25c17144e18b3e 0x279e5f589e6998f 0x2b922d5c40d0b55))))) (q (q (q (q (w 0x3b45884c07980e 0x22d42de88bc9623 0x16f45fd4cc99172 0x2c00686e112c6) (w 0x832665ccc9000e 0x77c2a9405980b2 0x2c0068166999b 0x24ea667c4ed000e)) (q (w 0x340b04cd184da 0x23542de88d099a7 0x1986330869a99ab 0xb8a34dc6470fb1) (w 0x30dc2dc4cd7813e 0xb940278116986f 0x2dc5bb4cd98136 0x3196632883299b7))) (q (q (w 0x1cd6170809b0e69 0x20f266ec5150bf5 0x203e2ac855b101e 0xf5a66fc19f1441) (w 0x179434d4ce1804e 0x9d4170469b8bd6 0x1bfe58586fe99c7 0x892585cc430d39)) (q (w 0x5e461e4ce58336 0x33a62338b7699cf 0xeec6048b730bb1 0x33ae24b8cd896e7) (w 0x3022676c5590b19 0x154a677cb73040e 0x3032678ccb1040e 0xe0424c4c95992a)))) (q (q (q (w 0x33d602883d499e7 0x2aee3108abb0d31 0x1f2267bc3ef0b3d 0x11942fc4cf98682) (w 0x17e6310890f1052 0x132e14a84cb0c0d 0x333a487c2630541 0xb8a67dcc111826)) (q (w 0x124c1e84cfd861a 0x340630e8bae99ff 0x1e2c005800d0ef1 0x1c323bcc78b000e) (w 0x22b4006800b000e 0x34160eb809a9a07 0x341e006800702c5 0x3400580070fd9))) (q (q (w 0x62c4184d0990ee 0x3ac3d54d0b90f2 0x343e00189049a1b 0x3432688c4d31135) (w 0x283c14f4d0d81fa 0x98c269818b18b2 0xeac21686f6941f 0x16b41b281ad0a4a)) (q (w 0x13f4280854b0b62 0x134c0e58a0f0432 0x1a2c51b89110cee 0x98c14f8687140e) (w 0x68c11246878316 0x1bde0c08c6c8d17 0x1e1202cc1eb00b1 0x20f20f5c0c5016a)))))) (q (q (q (q (q (w 0x325a636c82d0396 0x3f43cc4c978006 0x13043e44d1381e6 0x3b43d14d15897e) (w 0x1f1405b884a9a2f 0x2dc4194d198efe 0x1e3268dc1eb0efa 0x3a68ec18b016a)) (q (w 0x1c3544d1f8016 0x3486454800b001a 0x1f525fdc00d17f5 0x187a691c76900c2) (w 0x62c4624bc5978a 0x1843ec4d259086 0x1843ed4d278eda 0xfcc2cf4d298ede))) (q (q (w 0x212c062882c9a57 0x2b9a696c5e90bd6 0x3141514d2f8c46 0x86401f8bb69a63) (w 0x34ce0ef8a3e976f 0x33b233ac6750635 0x66c4924ced8452 0x34de119831e9a6b)) (q (w 0x88a69cc1430639 0x10c0e94d3b99e2 0x58a69ec2cf05a2 0x2efa69fc0cb019e) (w 0x19fc4674bbf881a 0x19fc31289829a83 0x204e31288129307 0x350e315862911a5)))) (q (q (q (w 0x93a6a2c55b18b1 0x351e040807d0372 0x35263c681430fa5 0x257e181862512bd) (w 0x352e15f82c11a11 0x20234bc697091d 0xf52040c20b040e 0x1f2a6a6c88914f2)) (q (w 0x15926a7c75f00c2 0xbf456d45658e12 0x17fc47d831a8e13 0x257433e897691f7) (w 0x354601f81d495b7 0x17fc1d483670659 0x28dc47c85c30a92 0x156c573896b1216))) (q (q (w 0x13fe49884fe9aa7 0x8626aacb1d0e3d 0x5a40c84d519aa2 0x98c5e3801b1a7a) (w 0x355e4868685121e 0x16326acc01b0321 0x196a6adc5fb0c16 0x200a6aec311061a)) (q (w 0x23e455a85ff06c6 0x25ac48886a7130a 0xbcc697861f1572 0x30a44a84d2f8a2a) (w 0x358651b85469abf 0x2b0a07cc0f90c59 0x1b946974d63872a 0x34be3128813163a))))) (q (q (q (q (w 0x359644886991125 0x359e697825917f1 0xf526b4c06310e1 0x3ac3484d6b8a9e) (w 0x54418e87a90d3e 0x222423e84cf0272 0x1ea420388848d23 0x4e409f80fd18e2)) (q (w 0x34e418e82d30f0a 0x240c30f869f0c8a 0x21846b3888f1adb 0x20cc3f78889110e) (w 0x359e0e182f30c4a 0x284c07584a10f51 0xe5462d875f028a 0x1f2c6b3897712ba))) (q (q (w 0x1ba44f8888d0386 0x126c6a64d678b46 0x25dc4ae8adb072a 0x18943048a210c3e) (w 0x35bc2f08d649adf 0x2434322873305e6 0x359c4488263059e 0x70c1798833111a)) (q (w 0x35be200859c9acf 0x196a3a9c7530c3d 0x35b26b8c2450482 0x124c6a64d6d9112) (w 0x35b44bb895d0832 0x353631282f30f96 0x8e411a8d5302d5 0x2f4c2e28813123e)))) (q (q (q (w 0x354e312855b05e6 0x15242c583a90d65 0x63c38a864111ba 0x25ec509869f0d4a) (w 0x1e1468d81431a72 0x2a0419d869106c2 0x25dc4ae841912e6 0x14545e985c31aa6)) (q (w 0x21846a6888f0ab6 0x20cc3f78889110e 0x1a4631282f30f96 0xfbc5408b6b1015) (w 0x22246b6897712ba 0xbcc3e581c30c12 0x2f4a46ec84b0c4a 0x2374447855b0a2a))) (q (q (w 0x137434885b90b76 0x179c2ef89f10dd2 0x70c17986250b46 0x1a464258d670a7e) (w 0x243c18e812f0c3d 0x20cc44882f30c4a 0x2434322863f0d3e 0x224413182cf0d2a)) (q (w 0xbcc41981c30d22 0xf5a097c7cb1096 0xe442aa46919686 0x8a411148dd8ada) (w 0x2574409c81312f7 0x167a509cac3072a 0x25dc4094d4d8802 0x17142fd48139426)))))))) (q (q (q (q (q (q (q (w 0x18944818d2f0e46 0x8ec4c14a138a2a 0x155462d85590ebe 0x284c4bb895d072a) (w 0x27c43748813111e 0xbcc3f7888710c2 0x355a509c5a3111a 0x10c31b866d0ce6)) (q (w 0xb3c168801b0176 0x1a14486829f121e 0xe4c2aa4d2f84c6 0x4cc1684d538ada) (w 0x1a144868903121e 0x224413182f30c4a 0x35961798d649aaf 0x24b26b3c3f1099d))) (q (q (w 0x25dc6b6caf50252 0x1d7c6b284831ace 0xc743c28139028a 0x34bc34f87331a72) (w 0xbcc31287ef10c2 0x20cc44882630f96 0x2b6c6b6831c9a5f 0x18246ab88130d3e)) (q (w 0x98c3e582f30c4a 0x223451088331122 0x204c27a8d2e9027 0x16e2409c20f1426) (w 0x4e424989e30b76 0x2b0c55f837912ae 0x22241f78a811016 0x284e26e82f30c12)))) (q (q (q (w 0x260c62d823b0ebd 0x2f4c2dd8c370926 0x284c447855b0a2a 0x14fc17986251126) (w 0x25dc4ae85df1116 0x284e25783f69307 0x12cc23e8adb899e 0x4fc3af87a917a7)) (q (w 0x1e1461bc139028a 0x34be34f8d39063a 0x189444489831206 0x204c2f387cb05e6) (w 0x22246ab8d2e9027 0x20cc3e582f30c4a 0x212c09788131307 0x1e144448c36825f))) (q (q (w 0x1a7c33f48138286 0x34be0138b8e986f 0x355e1138b830006 0x207a6b2c1970449) (w 0xf94540481f959a 0x35b60c0821e959b 0x35ce179862513f5 0x35cc07e84a11109)) (q (w 0x35d6060862c9ae7 0x27ee3d480eb13f5 0x95c4fd8d730f95 0x1f2c1798625025e) (w 0x4be3e588131096 0x22524fdc52b1839 0x35ce0978c1d896a 0x1ba46bbc62915ed))))) (q (q (q (q (w 0x8a42d1849f12ba 0x16726bcc12f112a 0x4bc44a8619099a 0xeb41b386ac9af7) (w 0x23ec2c68591085e 0x222c37485150bf6 0x1a9447c86410bce 0x1d7c11d831f0d46)) (q (w 0x35ec447862b02aa 0x3542d1888710c2 0x35cc3d482f11af2 0x2d1425140d59096) (w 0xfbc2ef84e086cf 0x13860aa875f1ad2 0x14542fd8a450b19 0x19042f3888b0dd2))) (q (q (w 0xc7435186a511f2 0x1384447862b0476 0x168c06a81550ebe 0x1ea4178812f112a) (w 0x35e442587cb1ae6 0x2c1431486e881ab 0x3544b789770b46 0x22246b987a905e2)) (q (w 0x35609788951096 0x2ac46808a2905a5 0xc6434f8655121a 0x30743d482f101d6) (w 0x138641987cb0452 0x18fc16986f70545 0x1a9632b86590d26 0x1a945588c991769)))) (q (q (q (w 0x35cc3d482f101d6 0x3543c28d1b09c2 0x1f2c09788331096 0x10b621685c881ab) (w 0xa7a270c6650c65 0x35444845c98302 0x356419884b04c6 0xc62332c0eb13f1)) (q (w 0x127c4ae46a58452 0x1bde2978c1a8d5b 0x223c47dc971095a 0xc74314862b1126) (w 0x12d43d486650d4a 0x1ea2332c7cb1112 0x27e617886a5896a 0x225442580d50cca))) (q (q (w 0x3563e58813025e 0x2bd2097c6a70639 0x189c66e466584c6 0x1a9c409831c9453) (w 0x291617986250c3e 0x1a140c581350545 0xc742f3869f1116 0x20cc4c18a451026)) (q (w 0x22543e582f30c4a 0x4d606a884b1032 0xe2a4c1c18b0c79 0xd94292438b867a) (w 0x1b9a522c4fd0a02 0xa7a373c59d139e 0x60c14f4987930e 0x307609882a4976b)))))) (q (q (q (q (q (w 0x3e2680c1cb1119 0x60c31980f581ea 0xbd460e82f70312 0x19143478acf059e) (w 0x2ec6ba40f98c3e 0x30762598a6a85eb 0x2c8a524c1cb1491 0x9844ff86390dca)) (q (w 0x35a653589568dcb 0x25cc6b9ca6b099d 0x133a6bac4af0966 0x10b42d84d79983a) (w 0x1c7c26a842d8b5a 0x35ee319863b0cc6 0x5ac26a85c10b59 0x19c31b4d7d8dc6))) (q (q (w 0x15ac2ce4d7f80da 0x223c3af84011b03 0x360e11482330462 0x23ac37280150545) (w 0x1a7c0e481c50d0a 0x22346c1831b0cea 0x18a43f7888710c2 0x35fc3e546e58316)) (q (w 0x19d454387ef10c2 0x96413086e50396 0x62c31487ef110e 0x261c6c18d0084b3) (w 0x98c12c4675979a 0x27e40c586290cea 0x4d4449862f04b3 0x212c41980d51032)))) (q (q (q (w 0x18dc6be89f08c5f 0xb3c04481c9038a 0x24344ee82a105a2 0x360c18d869f0d0a) (w 0x1fbc4438861111a 0x19d40c1818904b2 0x268c2cf40898c52 0x8c4447875f0802)) (q (w 0x1a7c18d82290466 0x2240e582cf121a 0x222c31488890c5e 0x206409a889304b2) (w 0x226425883301aa 0x2220e4cd1b0f95 0x22609a884b13f2 0x1a9212cc4390dcd))) (q (q (w 0x260c517462f81d6 0x27e413185f50c5e 0x177c44888330f96 0x4d406a88191096) (w 0x13456540898112 0x14c432d40d58aae 0x167c2bc8940826b 0xfe462b45798b3a)) (q (w 0x18be26985b087f3 0x292a33acb4512e1 0x10bc2e346a587fe 0x15a22e3c5fb0bfe) (w 0xeac2b446e59642 0x14a41ff859e8dcf 0xeac385856887ff 0x250662c854b0c76))))) (q (q (q (q (w 0x152a490c5151241 0x260e2698ab90dfa 0x261e31d86f91489 0xc7435089850d31) (w 0xbcc31285eb1122 0x224449884b112a 0xc824d1c0890bca 0x27e440f4a2f8c52)) (q (w 0x240c34f8a2f0452 0x3f444986291346 0x207e3e5884b110a 0x207e40f849f1345) (w 0x268c6c18a33145d 0x207c40c88930c52 0x28ce314890293f3 0x99c5178d7f150d))) (q (q (w 0x221c4308acf04ba 0x3f40e586290fde 0x28be299833a84bb 0x212c044825d0e31) (w 0x27e44468a330d3e 0x1f2c449881f1032 0x97424f888484bb 0x1794044425d9346)) (q (w 0x268c24f895d04ba 0x1c66555854884bb 0x35e2409c8130f95 0x97240fc4af14f2) (w 0xad4641425d9026 0x27e62068a0a9347 0x2be2135c68304d5 0x3032341c30b061e)))) (q (q (q (w 0x7745ab4a3383ae 0x432881049497 0x2c860398882820b 0x11625abc0730f4d) (w 0x6a25e6c3250652 0x8a40c08215044a 0x574047826a98af 0x320e11b832084d7)) (q (w 0x2ace0628ab30e41 0x88a184c6610611 0xd0450f4661847e 0x1a403781049a03) (w 0x3616030876a9b07 0x22026c3c40d1665 0x1a7c4ea4d8980e6 0x92c2cf4d8b9206))) (q (q (w 0x1f0a6c6c3f30a62 0x2e43ba482b9056 0x1f626c7c43f1a36 0x8cc4784d9180e6) (w 0x341e0058d069b27 0x45a6cac0c51515 0x2dda6cbc00d0016 0xd044894d9992fe)) (q (w 0x22d45fd4d9b8316 0x367603987d697f7 0x367e3da830311a9 0x36863da80ed113d) (w 0x368e49d8d0705d1 0x21226d2c0610ec1 0x31441a4da780e6 0x1408b4da9910a))))))) (q (q (q (q (q (q (w 0x24a46cf4dab8006 0x3468f4929863a 0x23c6bf4d1f800e 0x162615c85889b3f) (w 0x2bde314823315ed 0x364a6d6c8290b21 0x10f406f4d938c56 0xd042804daf8872)) (q (w 0xc3c1858c049b63 0x21ec2ad887c9b67 0x36de185865a9b6b 0x2c003800d0dbd) (w 0x1c00686dc9b73 0x10342d84dbb8016 0x8246064dbd84c6 0x40431b4dbf8b36))) (q (q (w 0x156c50240ff81fe 0x2ddc094848c8203 0x7f46834dc1881a 0x62c6464dc38376) (w 0x371e03987d29b8b 0x214c42b8cdd10b5 0x372e6ce887c9b93 0x373642b81cb1191)) (q (w 0x373e3b880630fb9 0x1fd26c2cd850fad 0x1fd6006800b000e 0x1fd26ddc8b11b75) (w 0x1d9468f47f59132 0x1e0c5f78a8e9a3f 0x36d66da88829ba3 0x7926e9c07310f1)))) (q (q (q (w 0x3f445241e58ad6 0x3f43ac4dd590ba 0x375e09b80610ec2 0x23422edc43b0bb5) (w 0x376646988d51526 0x334a6edc1e30aad 0xeea669c00b000e 0x145435d44a5894a)) (q (w 0x377e145827c9bbb 0x303258dc3811635 0x36b42c74de18a56 0x68601381a09b5b) (w 0x2f826f1c3951611 0x379646888c919aa 0x1dba610c55b1841 0x1eaa6f3c88100c6))) (q (q (w 0x2af26f4caa70e86 0x1ebc6dc4deb8ab6 0xe4e1c984129b73 0x2026f6c5e51811) (w 0x2062be857b0772 0x19221dcc04f1209 0x82c1e0457d8762 0xf0614d8d8e8417)) (q (w 0x339a166c3330599 0x18ac5684649851a 0x256e19b895a95a3 0x312204cc099198d) (w 0x326c4e54c498c4e 0x301e0bc8c069397 0x1bda375c15b0dd5 0x53c5e946f78662))))) (q (q (q (q (w 0x1b9627486e497a7 0x15e24ffc15d13fd 0x130c6cd457982f6 0x331e67582e48987) (w 0x36b225ec4bd1b81 0x18ac4014ce78c42 0x31c61998c709007 0x275225fc4bf18a9)) (q (w 0x188c51a4c558c52 0x96664d8258946b 0x23021c9cb4b0725 0xe82675c8d31bca) (w 0x33545384d8f884a 0x29c63c888d3111e 0x341a6cdcc49113d 0x5f42514dad8402))) (q (q (w 0x262c50385409b83 0x33e667c87d28a83 0x37963b784670e95 0x12126f7c0b7154d) (w 0x212a6f8c4cf0daa 0x3cc3dd4df398c2 0x1aec5498ca49beb 0x37e60a0874c9bef)) (q (w 0x1ed2554caa90ee9 0x133a6fdc7d70276 0x126c24e83f708fa 0x2aa409d8df89bfb) (w 0x29d653a8df09bf3 0x115c5bb83411135 0x25c448d89689bff 0x29d4267491b895a)))) (q (q (q (w 0x38061ed8df094eb 0x32c25e6cbcd10c1 0x1c4c3a04e038412 0x9cc0b247139892) (w 0x1aec6fb8cb29c0b 0x325664a89ca9bef 0x1f4a6fbcdf71bb1 0x214c3c687b11bde)) (q (w 0x31a464a4def9116 0x30340da8c9498d3 0x37ee6fd8790836b 0x21f2703c0630ecd) (w 0x14546904e0980c6 0x382e6dd8ccb0bf6 0x1baa706c6b7068d 0x18c3b546eb808e))) (q (q (w 0x384603187d89c1f 0xbe4709c0eb05a1 0x272c5d481b49c2b 0x226c6cd88a2836b) (w 0x1e640a3874e9753 0x1f220a3cdf91552 0x18c3ac4aa99ba2 0x34343e64d9b9092)) (q (w 0x75c6834dd19a26 0x385e0b18cb09bf3 0x32ca70cc2330431 0x77c69d4e1b96ee) (w 0x38762f8825c9a77 0x58a70fc2ab044d 0x388617282e304e6 0x171a711c3951209)))))) (q (q (q (q (q (w 0x9cc17445c79aaa 0x57c2d84d5583be 0x10343174e2582ba 0x77c0b282e88c5f) (w 0x2a8419d4d559aaa 0xf9e19a83e71543 0x389e1228193043d 0xd9a3bdc77b1c41)) (q (w 0xf5a1b3cc9b0c32 0xdc40714e29942e 0x12fc3e44e2b86da 0x134c65f4e2d8faa) (w 0x38c61f989309c5f 0xf5c03e83711581 0x106c4824e3387e6 0x1314446441b872e))) (q (q (w 0xe3c5354e358faa 0x35142ad86fa9c6f 0x131c43946fb8c3a 0x95268acd150f9a) (w 0x1ab43ee4d45836e 0x1f5c11985150df6 0x1f6426987c51386 0x201a37dce35098a)) (q (w 0x2b0c1f78a470d5a 0x97426287d30df6 0x17944d380031bc6 0x25dc2f585ef0e7a) (w 0x127c33e46fb934a 0x66c50683951586 0x25dc001873d0df6 0x1104223844e8df7)))) (q (q (q (w 0x156c223c7130883 0x271c356869b12ea 0x1f4c3ec82330a2a 0x17944e184c50fae) (w 0x26942f785eb1c6a 0x2eb439585fa889f 0x1ab44ba8cbd0ab6 0x222c44784d30a2a)) (q (w 0xa6c30e844f0e36 0x17ac71a85e51386 0x202a227c9a50bde 0x113c1f786ad148e) (w 0x17bc56685e5134e 0x271c223444f92ee 0x1f6434d855b0a2a 0x17ac26287d70fa6))) (q (q (w 0x145440b44478bde 0x1c6c445888f09a6 0x18743568975088e 0x38d42f289c30536) (w 0x8a411381c30bde 0x111e227819b044a 0x9144058dc1000d 0x75c22383ef148e)) (q (w 0x113c0cd8227044a 0x269c2f285ef159a 0x2cba223c6fb12ee 0xd5c512444f893e) (w 0xe544b283d48df7 0x111e4d38977088e 0x1c4e3e884c710ed 0x1c6e3e984c710f1))))) (q (q (q (q (w 0x21f2395c1430f05 0x37e240bc7d7098e 0x26961128227036e 0x111e4ae85f1088d) (w 0x2eb644d84c10fa5 0x378e45284c10fb9 0x37e63e884c11131 0x106a223c5f1088d)) (q (w 0x131c441441b8772 0x13043eb4e398fba 0x356c18d4e3b913e 0x23ac353870f0e46) (w 0x131434e46f18de2 0x13143e94e3d92a2 0x13143eb4e3f9116 0x27740c64e41911e))) (q (q (w 0x1d044798723089a 0x1f644e3869b0882 0x2a720c6c515098a 0xcf465544418dfe) (w 0x259459f83cf0e66 0xe04220444d89a6 0x224465e84d3089a 0x14543568975031a)) (q (w 0x187471a85e51386 0x25742f58977134e 0x19f20c6ce411c7e 0x17ac510818d0d5a) (w 0x12620c6c97712ba 0x13043ea4425884a 0xdc1bf4441913a 0x1136263887e806f)))) (q (q (q (w 0x1a6e3ea84c710f5 0x1f62226c44d0fb1 0x63237fc8a10982 0x88c529418d8be2) (w 0x2f7c1eb48f38452 0x126c5b5833a93bb 0x269c4ae83ef1502 0x63435684471c46)) (q (w 0x11cc550418d92ba 0x13bc5b1444788de 0x13bc40546ad900e 0xd2453383bd157e) (w 0x1ab41ea480787ae 0x6362f8818c9017 0x16625efc1df0499 0x25da655c4ef09e2))) (q (q (w 0xdbc1ad418d831a 0x6362f8818c9c7f 0x390e42484c70f89 0x39163ae84c70e9d) (w 0x212e42584c50f89 0x20c20c6c5ef0319 0x131e0c687c3098e 0x38624edc9db1485)) (q (w 0x11243e14e478316 0x20ca224c18d098a 0x39260c687c3098a 0x1f62725c4c50fb1) (w 0x22442584c50892 0x16f47254449831a 0x20d2725c975197a 0x39360c687c30982)))))))))) (q (q (q (q (q (w 0x130642684c10f89 0x27020e4c3c10391 0x28542ce4e4f8bc6 0x1a9c4c2860d0ab2) (w 0x144c2fd872d0e4a 0x38e4389861d154a 0x205c6058b3e9ca3 0x16f42f6871b1ca2)) (q (w 0x1a6c24f8e390c3a 0x1c4c53484cf0272 0x302e2268e4f093a 0x8a42ac88f50c19) (w 0x23d630e859f0b32 0x2b44104e518272 0xdbc2fd845f0e5a 0x18740c58e510a26))) (q (q (w 0x245a728c4cf098e 0x184412b8e4305d6 0x1a3c4c282a1121e 0x117c3968725015a) (w 0x23d4289836f0bf6 0x131c30e8e511356 0x245e2de84cf0272 0x23e42fd851311e9)) (q (w 0x15442ac860d0e72 0xcec30e89170926 0x29a426781390936 0x38e42de849d0e26) (w 0x391c26348f5893e 0xbe40998798922f 0x77c721890f1432 0x154c0e189171356)))) (q (q (q (w 0x2614308860d0ab2 0x1c9433d868f0c8a 0x205c28a85fb0e5a 0x137c2f6871b11ea) (w 0x1134250861d0b7a 0x302c24f8e39098e 0x265c19d41339c9e 0x126c24e8cab098f)) (q (w 0x27d459f48f58266 0x22d445c88ad1c16 0x5dc0bd88b1117a 0x23d459784c702fa) (w 0x4cc26f85e30bda 0x126c24e849f0c3a 0x1c9c39641338bd2 0x117c69f81470bf6))) (q (q (w 0x104c2a984930736 0x28142ac855b0d36 0x270438d85bd0a2a 0x391426f85e30bda) (w 0xcec1fb881706d6 0x1c4c2268e3914f2 0x126c24e849f0c3a 0x4cc26483db0942)) (q (w 0x22b428a8100828f 0x22f445c8cc91152 0x17b459789651162 0x51c1f784df0bc6) (w 0x4cc1ed849d093e 0x13143cc41338bd2 0x51e09984a10f52 0xba428882570b91))))) (q (q (q (q (w 0x70c2fd84490a26 0x1a3c38a88f90a92 0x183439d87330e72 0xe0424b8e410ab6) (w 0xf3c26c8e35059a 0x17cc725834b150a 0x39240c6861d1386 0x25dc4b2849f12ea)) (q (w 0x126c24e89a70676 0x127c56a418d8266 0x12740c6849b12ca 0xe6e09989a712ee) (w 0x51c52781390d11 0x29ac4bb849f12ea 0x63409989a7093a 0x11361818a568893))) (q (q (w 0x1ca433e8e350892 0x51c0c6839b1c82 0x4cc4bb849f12ea 0xd3420d8e3c831b) (w 0x12744d3833b12ee 0xe6e099818d0936 0xe6c40d8b611095 0x127c09989750c3a)) (q (w 0x25d220dc18d028e 0x4cc0a3849f0d12 0x25dc24f8b6a8893 0x126c24e89a70676) (w 0x2e4c42544c58266 0x106c40d82eb092e 0x293c09c844914ae 0x25dc30e836d0736)))) (q (w 0x126c24e89a70676 0x156c0c685e7028e 0x25d471a84c51c82 0x25941eb849f0266) (w 0x23a40998977134e 0x4cc4d3897712ca 0x267 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(27,4706053881015717925517962442309766),(44,321265438430319699119964784956359499186314),(58,193138595101796551330933850118),(61,53199082463666751790989448),(64,9298240007368015610001),(68,117660227911766),(76,103366643605651),(77,103366643761299),(106,71032804635591001771688075),(122,117570471193471488694116358),(124,1427417850506677007530128195947216313386287135),(127,122407096840672632358789126),(128,4612208498113751351376),(130,1825580289944514897476308764278790),(138,102265051635847),(151,238052857839648),(153,1794143),(154,75264524651110567131840598),(176,91819019944070),(177,94018043199622),(178,98416089710726),(179,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,95117554827398),(184,99515601338502),(191,224308023312483),(194,2089335797133173826439968242941962),(200,10847144907794660253702),(202,788223404620783751),(208,1035937327380496551),(209,1035927981128999046),(212,11677712430),(218,623996742093032377854448754856),(228,963870386016411671),(232,163425616307353245215308726278),(233,10994736874783114616842),(234,10994736881380184383498),(242,76473450479738993033724076),(243,1053937981860438154),(244,1053944578930204810),(245,963853886832238615),(246,63145348290971402350547985950191345693),(255,851278747542053002),(261,130302598029450),(272,96218676338727),(286,2271877479334687806636249575604240),(296,131953275027600),(297,114363102093451),(300,132505715474608),(302,14362820694),(308,282280554095039643588122443794),(309,282270278373146871828672757766),(315,9003105586046356021395),(316,1089973376620331187),(317,1089971177462849682),(318,1089973376486105234),(330,16443654333),(358,1135039612953878729),(378,117570471175457090184601610),(386,4722888963654916227154),(387,136904500273369),(388,2515266397298923014271456770277404),(406,14942313105852063088706),(419,12027664488512367419398),(425,127008023109834),(435,1139543211574272176),(453,1612416773058781222),(454,12175256455500821782538),(457,1135036313882026189),(464,8634062630277010899082),(476,8486466158036507517062),(477,9335151511563211866284),(480,83568722632727),(483,34759975013187610776674326),(489,114363102478407),(496,111225898279992691517685777),(497,247613398288011824690650169360),(499,626472622171585122908306514120),(500,129206509478033),(507,125358554357905),(508,1085492868750647441),(511,1085494517279621265),(515,125359024046237),(516,2332724719933924086383570313297926),(521,1135039063265132746),(522,12470512453668838203410),(529,119861130453138),(530,8929210537655118545042),(534,921139219441970303187357696050),(544,128657491050591),(547,626472622171585122908977684688),(550,1711436585461702685),(551,8855495625552529318092),(568,68916704763853643288092819),(572,9335034373986998501454),(574,125358889861273),(586,117661905412242),(593,139103523528904),(594,9335151511563211866289),(595,9335079442423026933899),(604,139103523373213),(606,856757874586221213928269291551),(607,1558304301049831450),(608,119859250454586),(609,316947410622438421332469669935),(613,9187568547373214269601),(618,194620672491619),(619,194621209395299),(620,16242262243),(622,15705358563),(623,1859799),(624,10884029392041627942946),(639,13208805619304965660710),(646,124807925784691),(653,1121528814205984976),(657,13282160193960348811304),(658,13282196226605859799080),(667,1117024664621465800),(668,1080992019110232232),(669,1117020816129196200),(670,1117024664621220008),(672,8458081755156015649691427616284754),(678,1950088878576943126),(690,14905473674646081077292),(691,1441249196128043040),(692,13429788193594314162220),(696,1139539913509396685),(700,9187564032779745624237),(701,1135039063399416012),(702,15705137307),(703,1080994218401956012),(704,138554371817644),(705,1135039063399170220),(708,65288746528717261354746001),(725,13651113095330339184727),(739,511805950012342414503751356693258778845218),(748,1117027414004367540),(749,138554908754100),(750,16645005501),(764,4192710258614144095408718211193115768867061794),(779,76171182131347188388020378),(783,28992077918),(790,14351864145614343323654),(791,111829881547431942942285874),(792,14499438098204019736582),(793,14315123789751604543522),(794,2312442300355490579888528234397714),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,8053899350),(799,3449143),(800,3481969),(801,3514655),(802,3547451),(803,1135043453391888414),(804,1139542662825058485),(806,3514649),(807,3547417),(809,3416349),(810,3383583),(813,963869287847886934),(814,38689094625413994817773590),(815,14499591230488700059682),(816,96218878656657),(817,3187043),(818,38689869402176441069002778),(819,1058448728581857446),(820,11031603344631304355874),(823,14647165200672710262850),(826,1139543212715442352),(827,3481903),(829,3547439),(830,9298240006267967594703),(831,175930249535536),(832,16980418748),(833,6973711533059362496566),(834,3383607),(835,19940752691209069401735408180678549551),(837,8486322025807343845510),(839,3547447),(840,1085497266528706761),(841,3416379),(843,28413114401664562478006298),(844,1711436585998639164),(846,80273610948638),(850,1085497268072161425),(851,3547457),(852,1035908187906162790),(853,2028448957264014187361744988487686),(854,623996742093032377856596467912),(855,1089951383434608754),(856,132506990280809),(857,15052993570294320398402),(861,576527279736995928),(862,4722789869067065245721),(863,2028466291749516060052333485178886),(864,3187027),(867,576512435457507354),(869,16174932166),(871,157783609884694),(873,3383643),(874,14295892128),(875,2974043),(876,3514715),(878,1080944184179867760),(879,702641815480746012),(880,1116972981198831736),(882,307042983687456028022492430370),(883,13429788193594314154028),(884,8053997654),(885,247610677356250354299502420008),(886,2535600817311215543840439949131810),(887,264950604278852041168223092815),(888,108505815239912319534039088),(890,2271889873848535090615370251567138),(891,1121528813668868272),(893,1058472920723611783),(894,3416427),(895,133055537627231),(896,134702725243050),(900,15089999657227509891106),(902,1053922586415644778),(904,1139547610224918688),(907,103367400792108542938767439),(908,13356379571894910541866),(910,3449203),(912,10551929453568162258970),(916,2040035),(917,927825091356794911),(919,12765570287405265018909),(920,111227595520068409375907920),(922,9187325328253854843050),(923,4722762847470307696671),(926,1859767),(927,100949254004974105169363023),(928,13872496542763753201752),(929,10551947470165694996502),(930,13577348635934796931113),(931,38689869442725882091987023),(932,13893214406),(937,4722789854223926640666),(938,12618090908207934595091),(956,810742502202212376),(957,6936818045462168944774),(974,1544791853705740358),(991,122408203798455938494070850),(992,1058448728716075162),(1007,1139544312226742453),(1008,80273610948654),(1010,819735405792378934),(1012,707150362641645626),(1014,927821796849270862),(1016,1135006073687965820),(1018,981883686357368922),(1021,129758144512205),(1023,284757342233196325944452268058),(1025,63144820480378256494269469948987801634),(1027,5111781311226121239412234186784975),(1029,623996742093032377856596500680),(1031,500184299868763656465291255862),(1033,14362001441),(1037,14020102025498287628317),(1038,9335137998015416795348),(1039,1121528813668532381),(1040,238047958712342),(1041,8892375604000108183752),(1044,2535600816102142132265419658395682),(1045,113261911916591),(1134,1085496716705767594),(1135,196819561537603),(1136,196819561537571),(1137,15302598865),(1138,13893189713),(1139,13893189833),(1140,129207314809039),(1141,3383655),(1142,2629919),(1143,11843233051280771596310),(1144,576512433376854048),(1145,131952805019697),(1147,1085496717980852429),(1148,3449209),(1149,1139547611097497776),(1150,4722911482203211169824),(1151,128106997817542),(1152,2170465435547780508135207559380998),(1153,27717009502),(1154,1035945575932575878),(1155,576527280542302296),(1156,2028466290842674116885172300431366),(1157,563016481660272734),(1158,3383611),(1159,1396179110363324438),(1160,3481959),(1161,38689869460746878073749542),(1162,1855553423341944936),(1164,1058466323385409671),(1165,139103523430560),(1166,1441220608355901472),(1167,4612194984016132948048),(1168,38690090848697360352673840),(1169,3547423),(1170,129205167055014),(1171,11142297321521979711530),(1172,96723363809133164656713760),(1173,28723642462),(1174,576512433041326102),(1175,1080949679992578107),(1176,13960339527),(1177,96722109052218387995254816),(1178,1058439924568932382),(1179,1094477525801844870),(1180,13893157009),(1181,1026919683100868776),(1182,14315123789751940145186),(1183,563001633689305117),(1184,33067857343278268256500813882572209388418291269666),(1185,132503701938349),(1186,2629947),(1187,1139543212648366288),(1188,113650834045464184061886496),(1189,1139543212648317130),(1190,132505648357536),(1191,1139513522008596634),(1192,963850593868234838),(1193,55314591967526261657600136),(1194,3481935),(1195,132505648308384),(1196,3514703),(1197,1085496718383546573),(1198,14631485535),(1199,4612208486017445126173),(1200,2580767),(1201,1134987379708313724),(1202,125359024120015),(1203,139103523446991),(1204,1139536064547512480),(1205,28186771550),(1206,139103523512473),(1207,1139536063943147673),(1208,16980410568),(1209,125358554357967),(1212,2629943),(1213,11745443889),(1214,3449175),(1215,2810143),(1216,2547999),(1217,38689869460746878073782314),(1218,3416445),(1219,487304290122605574901487157182466651111458),(1220,139104396017873),(1221,3416411),(1222,2842967),(1223,138547123134494),(1224,114907287519262),(1225,16644055070),(1226,127008023118031),(1227,118211460325577),(1228,1139536064480411855),(1229,136353804197974),(1230,9187528005075795230806),(1231,1139547611097038878),(1232,1441222253462421533),(1233,65288746582760457151651976),(1234,8412557572458780418214),(1236,23287824478),(1238,127005875364010),(1239,8486484121853924925523),(1240,8929260079443331440723),(1241,138548934582331),(1242,576519582283087951),(1243,1035930179346415677),(1244,1089973374874959933),(1245,15302459549),(1246,136354072559711),(1247,13208413754460270542886),(1250,1053905541636317214),(1251,1089999759597133854),(1252,102816149790859),(1253,9150670557827942449320),(1254,846779546565255338),(1255,132505715417264),(1256,127007553347719),(1257,94905289007684416478355482),(1258,1441222252657115153),(1259,596758434119240261596547211430),(1260,11745411121),(1261,13688002049638943612954),(1262,8486479672687237652614),(1263,118211460325511),(1264,833263249520951440),(1265,68727261855776),(1266,8486484158686758821927),(1267,13825851536),(1268,3039543),(1269,13577366650333038239821),(1270,131949046661206),(1271,1135037413930401964),(1272,7651246166),(1273,102816753819802),(1275,1855551774073806877),(1276,111830250545370408986271794),(1277,9335137998015349260457),(1278,8633918497494601515146),(1279,2028404386284037923462673126735878),(1280,2028404384168011861222355525255174),(1281,1053937981860438171),(1282,4612208498113818460240),(1283,3416435),(1284,114363102060679),(1285,13651153631026661179442),(1286,1053944579131490442),(1287,34760602292582298973298735),(1288,1445688469694529562),(1289,125358352605329),(1290,175933739761696),(1291,1085492868750647503),(1293,118211325395022),(1294,113257751429198),(1295,13208332681418425950255),(1296,16242229475),(1297,129207784136843),(1298,129207314800838),(1299,1139543212648317098),(1300,1693419988130340967),(1301,129205167063215),(1302,226507985649696),(1303,8892380107599735521449),(1304,13651108582383788974135),(1305,623994626214584604382704558251),(1306,4612194984015461744688),(1307,3481963),(1308,15906234541),(1309,103915594293418),(1310,12685009069),(1311,11745444009),(1312,96218408771723),(1313,11585073225236054728730),(1314,891425031574052344718489354278),(1315,132505044328583),(1316,38689574254271261716135983),(1317,846779546028187787),(1318,9298086821201158496334),(1319,1026941126060925088),(1320,1058466323049865370),(1321,131953073455153),(1322,131951059410991),(1323,1711436585461702716),(1324,127007553347785),(1325,13577366650333239574576),(1326,3449191),(1327,125359024185544),(1328,125358889861320),(1329,1080963428250878096),(1330,129205167054897),(1331,74962293209726508034818248),(1332,125358889951436),(1333,136904500256972),(1334,125358889894095),(1335,15302615240),(1336,7626810007715158032282968411603056),(1337,1914089222441615402),(1338,9150548945243297022104),(1339,15200693639618629337136),(1340,132506453704913),(1341,14497194144),(1342,1117010369090683032),(1343,1094477526070542490),(1344,120410483581133),(1345,8929070911221921120426),(1346,1058466322915647686),(1347,14905419600110645796898),(1348,819734300642893855),(1349,819750799357165599),(1350,120410617782426),(1351,10551929440923711389721),(1352,2842911),(1353,563016481593081944),(1354,102816485294234),(1355,86441553801710807428620317),(1356,4722789853673432547357),(1357,175930249314333),(1358,13356005721448725102666),(1359,1121528813870252208),(1360,626472622171585122908642083016),(1361,12765628834200219279389),(1362,9298244509318241878224),(1363,86441664356061815668711446),(1364,708163969013839111175342243872),(1365,13960339531),(1366,1139539913509298381),(1367,4722789838828884672534),(1368,86441664338046867269173273),(1369,3209981194294905790490),(1370,13208413754460270772294),(1371,626470808782878213465190285513),(1372,27918336094),(1373,563016481593081916),(1374,576529479565672542),(1375,9298244509318241714380),(1376,8486466158589753491595),(1377,16174932170),(1378,3514711),(1379,118761215697041),(1380,129758143275051),(1381,1026941125456904346),(1382,14698537165),(1383,4722789853673566847002),(1384,1657386792259280913),(1385,113813010128967),(1387,129206576603341),(1388,1058471270986408136),(1389,1026939473034977425),(1390,6494033124652764766344),(1391,13960339661),(1392,14497218593),(1393,1558295503815794719),(1394,1139544862318100653),(1395,28455207006),(1396,132506923425997),(1397,7302553858654636807934968194465862),(1398,8892389114798990287048),(1399,1396163716932059167),(1400,262474119589653374185372729350),(1401,8707921672962785788108),(1402,4722789854223926706202),(1403,544997683627417632),(1404,819754099772031030),(1405,1445725857251131480),(1406,4464621029226359152672),(1407,927841588460568607),(1408,10551947485558790660121),(1409,132502896590993),(1410,70375052902432),(1411,4746653365566915466453483746058440),(1412,8670987639222433071242),(1413,6494042126903478927390),(1414,1715941834893459560),(1415,579425459663930110651060027592),(1416,36574249204354882658869273),(1417,132505111232621),(1418,126039408962287719093338161),(1419,569517707961641409315949715604),(1420,1040445877025063113),(1421,129207783759947),(1422,15089945614031377539106),(1423,9298240006267967471818),(1424,1135020364116910111),(1425,13208413748962376736809),(1426,76473450479738995181469900),(1427,4381495706021261461097490666356870),(1428,119858445148206),(1429,1396179110094872614),(1430,1441222257891827744),(1432,563001634427633696),(1433,1558295504352436253),(1434,11807001702241617838112),(1435,128108608487631),(1436,103366643630131),(1437,103366642786331),(1438,1693419988130340905),(1439,14020088512500852465771),(1440,8892393618398818992328),(1441,132506990485703),(1442,132506990485680),(1443,128107064975561),(1444,222108463186019),(1445,1085496717980950733),(1446,7674768884197953249416),(1447,13318999609771288756258),(1448,8929066404872709161106),(1449,1139543212648243401),(1450,238056280350742),(1451,927827288299659292),(1452,1058449279075721355),(1453,1441220607819079721),(1454,1612398074985767010),(1455,125358889853128),(1457,9298244509318241714379),(1458,1058449279075868826),(1459,9335137998015148269772),(1460,86441553801713007995387935),(1461,1135039612953682121),(1462,132505044304017),(1463,1666466560019677234),(1464,1067478470241165512),(1465,626472622208523650349258932396),(1466,114363102470279),(1467,12618090910408166268950),(1468,12618090910408166268998),(1469,8892389104352958570671),(1470,1085495618804785327),(1471,8965964399367460831366),(1472,3357699279667662995478),(1473,1035927981598785670),(1474,109413152407687),(1475,8634058125577939419274),(1476,9187564045425740382425),(1477,132502896558225),(1478,614092012926716688527107997874),(1479,1053962173465280650),(1480,71032730812578761746538634),(1481,1094478076094660755),(1482,125358889476249),(1483,109413622153383),(1484,128106460790951),(1485,1040428282691272873),(1486,1085497266528559277),(1487,11745443879),(1488,85770296074270),(1489,13651113095330338922551),(1490,1085481323207401670),(1491,1103514961828012178),(1492,911198831170329092483483123760),(1493,9335169526511208620205),(1494,126458467762271),(1495,4722614207239980056598),(1496,98416425255046),(1497,70730646787499311108415622),(1498,1396146124410445865),(1499,3367548648892260790728930442054176270729756678),(1500,8929066404873044705419),(1501,96217066455174),(1502,1058470171944542378),(1503,111829918476942290041921591),(1504,129206173147179),(1505,1878064824006098994),(1506,4722789847626051567654),(1507,1396179110363324454),(1508,29922832695026112912244742),(1509,15369633904),(1510,1540348726613663766),(1511,73148092724476231900414098),(1512,111228813266389900884541488),(1513,125354862911633),(1514,1026939476189118621),(1515,9298140864396686942298),(1516,1139536064614629583),(1517,1058472370632253579),(1518,1049465171377447046),(1519,71031291781874734907850896),(1520,13651113095330943262770),(1521,1121528814205796553),(1522,129207784546474),(1523,131948912173073),(1524,9664323631),(1525,13825605679),(1526,12617969311018801094687),(1527,927843788289327131),(1528,1080966175620202523),(1529,1085496717980573866),(1530,138554572284028),(1531,76170370389031857075880091),(1532,563001634427650090),(1533,1089970077414260850),(1534,8412539555311223431340),(1535,792729751483662470),(1536,851283145722814619),(1537,16242073755),(1538,98967590600734),(1539,9335169527061702738093),(1540,9335169527061367193780),(1542,9298244509318241452204),(1543,102816082665626),(1544,102816753819818),(1545,101716571013289),(1546,9335169527061300076717),(1547,76473487157030168680571050),(1548,837765749569536138),(1549,1085495068847669424),(1550,136904500256925),(1551,9298248997517256466510),(1552,73148645725928042867335277),(1553,9298140916629864972444),(1554,1139547611231781052),(1555,8486321992267675230262),(1556,96768768680071),(1557,127005338452103),(1558,6899893028269067485214),(1559,1058470170803527855),(1560,1058448728514551943),(1561,138553096478876),(1562,963836846683701273),(1563,226507784413232),(1564,175929444130848),(1565,1053911039865626654),(1566,76473413581726355199271084),(1567,114362765918238),(1568,127005405601927),(1569,96768768532615),(1570,1085496717980590253),(1571,1085497268139139241),(1572,13577348635934797389872),(1573,13577348635934797389871),(1574,1085466478122246174),(1575,65289410570967669760229521),(1576,1139547610761617589),(1577,8633918501343362138284),(1578,1441218404366417937),(1579,6308634663),(1580,13355929156955920621615),(1581,13893189777),(1582,4243161012353010024470),(1583,1139544862318485692),(1584,9150422813659485626426),(1585,83568655515672),(1586,9150548930945954291766),(1587,1117024664621293736),(1588,623996742093032377855321178280),(1589,9298212923638247186507),(1590,8633913996085943459883),(1591,941344690761965702),(1592,132504641339545),(1593,16174948399),(1594,15503081502),(1595,15637799081),(1596,1053962173465305226),(1597,9298280541963685331113),(1598,6936818041062713122950),(1599,918845935957803149),(1600,1026938926500774048),(1601,1441222252254461969),(1602,1121528814205788361),(1603,14564319433),(1604,1080994218401956011),(1605,8892375604000107913361),(1606,13208386729564038815782),(1607,1058471271456170138),(1608,130305752514731),(1609,1049465170437791912),(1610,623996742093032377854448730280),(1611,8633913992795529773191),(1612,11812593703),(1613,16175112368),(1614,9298194954321929101383),(1615,614091105974070521880817033383),(1616,70730646931632093517660294),(1617,8486466158037581258886),(1618,9298276032309361516649),(1619,1026935077941608608),(1620,131953677172822),(1621,16175112400),(1622,114363102445643),(1623,129207314800841),(1624,9298240006267967209642),(1625,9150675058121249792105),(1626,9150639029324163661929),(1627,8412526041763293757574),(1628,1116991675178483832),(1629,9298122849998177460310),(1630,9298249001915302977622),(1631,13355924648408021327914),(1632,1035945026109628550),(1633,981870491076845706),(1634,1058442681200779430),(1635,914334090999971996),(1637,76171477310752275358351477),(1638,1062978719843836079),(1639,124806650757288),(1640,8412557571359201657000),(1641,1026919682631073959),(1642,9298249016208954138736),(1643,950362888018804883),(1644,8043694750228364476572),(1645,103367400738063698075312153),(1646,13872528070710125273191),(1647,1089995916138832007),(1648,114363102191751),(1649,1094478076094898346),(1650,100617126535303),(1651,61147023406922231373257586619848196130),(1652,103367622207080622914215958),(1653,7505115550093248009750285254524978),(1654,13577871088677286715496),(1655,626472622208523650349258932401),(1656,9298240006267967250602),(1657,120410617364555),(1658,114363102224523),(1659,132506722099376),(1660,1035941169831927838),(1661,8375664084311025746090),(1662,1139513522210095258),(1663,986404330831208646),(1664,108202661326189092844003375),(1665,1053941280395296874),(1666,846779546028318867),(1667,1026919682631098536),(1668,927840490828922958),(1669,8486430115490425069607),(1670,981870484633411611),(1671,1035945575932575883),(1672,8486484121854260568154),(1673,85768014356507),(1674,14631419999),(1675,6862891406993494630427),(1676,963872585039691799),(1677,963870386016215063),(1678,69518842685763405895426071),(1679,810742502202146832),(1680,1035926881885814886),(1681,128652524994607),(1682,9150620988537844391975),(1683,133050571571247),(1684,136349106503727),(1685,1085495067438088337),(1686,1094476967924981783),(1687,8634058125025498710151),(1688,1396163716931960863),(1689,129205167055017),(1690,1058448729051619463),(1691,11806492730052850343968),(1692,1441222253529522201),(1693,9298240006267967332527),(1694,777516413555760094553181634604),(1695,968367938397724810),(1696,11807051242930184871984),(1697,16644964481),(1698,1080965627274166416),(1699,72543223806133317556904076),(1700,126454038577185),(1701,9187406391946964574286),(1702,132506721845393),(1703,117657408553007),(1704,747805852612901954708832616486),(1705,1085496717511073962),(1706,71031291808897980798419078),(1707,70730646931628243549544618),(1708,10847144907794660253719),(1709,7627097173532180577970737516093488),(1710,9335016375533689962582),(1711,64684025391519459930357846),(1712,1914089222441812010),(1713,132506923524303),(1714,127005405601961),(1715,118761148645521),(1716,9187564041575570415776),(1717,1067482318263410859),(1718,96768768688167),(1719,132506990280849),(1720,8892294512816187367510),(1721,1121521665501135008),(1722,1121521665433665693),(1723,66526762106912),(1724,1121521665500774557),(1725,4125806661722910743014263376384913609589063714),(1726,549957784193497929607120731413282958934050),(1727,14942159963120948469778),(1728,1139543212648169648),(1729,1825612478804273427332050008104978),(1730,131951059927087),(1731,12765664862997775114269),(1732,1117005965338992671),(1733,576512432504307729),(1734,1121528812259319953),(1735,599233709255209296722970951818),(1736,133048558018607),(1737,508958438966288416),(1738,6715398548336115179543),(1739,68916815309192502525001883),(1740,10588949062300115591190),(1741,927843787483856927),(1742,131948912173103),(1743,122406174435908355400917019),(1744,8855419025868774957083),(1745,8412557569709464420506),(1746,981863889644150815),(1747,927843781712404511),(1748,8043744286519219970071),(1749,119857237680263),(1750,1067478468093370536),(1751,959354691829022856),(1752,13208332681419566997542),(1753,851283145185796126),(1754,9298240005716868702286),(1755,64684505060910222651138134),(1756,810742502202245148),(1757,1080962878159519856),(1758,111829881506892948957519927),(1759,9298244509318241558704),(1760,139102919393461),(1761,1049464069583937707),(1762,108203104088588605979025455),(1763,126450682945583),(1764,931005871798895159291025457210),(1765,131955220676655),(1766,8855491099955487432747),(1767,138548129792079),(1768,119857236893723),(1769,1035941170838364191),(1770,9298140900131283918875),(1771,5801308944721869864786460504481814),(1772,76171477310785256680046680),(1773,1058470170803527819),(1774,4722911480553876996184),(1775,1103514962096447634),(1776,76171219020334484220641449),(1777,138553095848031),(1778,9150269686874108518416),(1779,1117005966950203423),(1780,708167594684214036332414230550),(1781,4722929496602325114974),(1782,9335142502161846821044),(1783,5801338663746843256998559864307744),(1784,9150548945242827260056),(1785,9150548933144977547322),(1786,9297861642867312123931),(1787,5111781311528574055189794104524888),(1788,15369715807),(1789,1080949682677350433),(1790,1026941122302386321),(1791,6937153602757642903437406078885910),(1792,9150548940842096328785),(1793,76171182140359338062487722),(1794,842273747645841542),(1795,1035907085978165279),(1796,1080977167783026705),(1798,15052930516600733884422),(1799,1080943082922958879),(1800,133048558018577),(1801,11584825526706189361181),(1802,11585118260681968443421),(1803,623994324019996159026714984582),(1804,1360149213027319846),(1805,56829527456619355599091873626943315990),(1806,12483747926),(1807,824257149844930711),(1808,6936818045460759527558),(1809,8671005662968670707846),(1810,203417369329699),(1811,1085468127255675049),(1812,1085492868750631110),(1813,7416487435122425118868),(1814,12766200854575619227674),(1815,109412029908202684592807978),(1816,132505043869767),(1817,596756620066319930320139419787),(1819,9187505489833484738763),(1821,131956025983071),(1823,1049465170840576134),(1830,14630510646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25741f78995100d 0x26640998df91a2a 0x25746fc8d1507de 0x2c3459f41478266) (w 0x63628a861d0b7a 0x25740c689991bc5 0x4cc2208df91a2a 0x378c2de8100831b)) (q (w 0x6341ed84cd1236 0x11040a38e3b0a2a 0x1bfc4de8df91a2a 0x4cc4ae85ed175a) (w 0x51e66c85568203 0x23e42fd85131669 0x183439d87390d4e 0x2d046f185590b7a))) (q (q (w 0x4e41f7861d12e2 0x137c47b8a69129a 0x4cc68a895d1bf2 0x1bfc68a83ef132e) (w 0x1eaa0c6c13312ba 0x98c16a82f91a26 0x62c49889be8737 0xe6c26081df1652)) (q (w 0x18342ac85530386 0x191447589850d32 0x17ec39687230e4a 0x25c46f185bd1376) (w 0x39346fc8d150c3a 0x265c0998e3b0a2a 0x63426f86ff1a2a 0x25742f68bad0202)))) (q (q (q (w 0x2ca21cdc133137a 0xa8c260818b03be 0x17ec396868f121e 0x156422f8553015a) (w 0x104c2de8a05079a 0x25cc4b484331bc6 0xe6c1ed84cd0992 0x4040c68e3b0a2a)) (q (w 0x1bfc26f85ed175a 0x37e468a895d0c3a 0x17a409989bd1c9a 0x25742f1813312ba) (w 0x62c14f41018266 0x63623387828267 0x4ce41f81331181 0x278a0b7c16f1c2d))) (q (q (w 0x117a1cdc3030b7a 0x59c0b743cd869e 0x20c102805a82df 0x4cc412405b80fa) (w 0x1e844e9882c8267 0x2b4441f441b907a 0x11262ad85488883 0x16640dd81fd17bd)) (q (w 0x2252260c59d0aa6 0x1ea4446888f089a 0x131e0ee8b82898b 0x2bc22e4c8b10675) (w 0x404481461d8656 0x189c31088d48d13 0x1bfe6fa88a48d37 0x234a389c1011609))))) (q (q (q (q (w 0x1d3238ac6210c46 0x1f5238dc145027e 0x1c963e687c9136a 0x1c9e08080fd0919) (w 0x2cc2396c7431522 0x4044d447398202 0x1f3409f87aa8e77 0x205e0a18772900f)) (q (w 0x40469c80b511dd 0x14c42b78c04904b 0x299a425c59f0b3a 0xa8a475c3b7077a) (w 0x30ec3eb48ef830e 0x240e25f876891eb 0x205a48bc69b11b5 0xe1c54e4817827e))) (q (q (w 0x24c628a8ad09237 0x1d721fec3fd158d 0x22024aec7c9028a 0x18a445149758c52) (w 0x26561148c9a92ef 0x1b3e08086cf026d 0x37a1ffc24707fd 0x2d124d3c0a30196)) (q (w 0x8cc18d49a98ad6 0x26f655a87d29357 0x25c24e0cd1305a1 0x404478447388e6) (w 0x189431488da91e3 0x1dd40a487989387 0x27d65d087dc93a7 0x1eea4e9c81713a5)))) (q (q (q (w 0x1c5448b4a05827e 0x245e31288a48e2b 0x28663b3818b0ead 0x2a4613881d71275) (w 0x2dfa563c1731bc1 0x2a441714ad19496 0x41c5ff4a9185ca 0x9146144ad58216)) (q (w 0x2c160038cb695e3 0x59a586c477099d 0x58c1704b29820e 0x292c5688937020e) (w 0x2ca60858b2895a3 0x2cbe08581070fd9 0x58a598c62517e9 0x48c1704b3583ba))) (q (q (w 0x62c68e87d28247 0x23040c5883e9683 0xe161c286aa96c3 0x35da355c10112d5) (w 0x52c3a7496b8202 0x25ec1904b7f8f32 0x2e861258bea92f7 0x25c2363c1010d8d)) (q (w 0x1c6c5bf46818d02 0x4e4267840116ff 0x2f7e60f8880975b 0x52c26784010ed9) (w 0x8841514bf58272 0x886353868f0642 0x114a09bc101026d 0x40424744538202)))))) (q (q (q (q (q (w 0x1236080848c891f 0x115a245c1010915 0x40422c44578202 0x1156080845488b3) (w 0xf2a248c1010921 0x40449f43cb8202 0x2a4e0808a92927f 0x24b2553c101154d)) (q (w 0x40435e492d8202 0x241e08089068d7b 0x187a485c1011215 0x40455c461f8202) (w 0x24ae080892a9573 0x2b3a573c10115cd 0x4045574acf8202 0x7b608081ec955f))) (q (q (w 0x2fe20d4c1010351 0x4043974bf98202 0x247e080891e8e5f 0xc12489c1011225) (w 0x40454c43058202 0x2ac60808ab09533 0x2aea55ec1011579 0x40457a4abb8202)) (q (w 0x1a5e080869695eb 0x28d2524c1011491 0x40407c4a358202 0x260e080898281f3) (w 0x315a5e2c1011789 0x4043a94bff8202 0x2bde0808af68ea7 0x1992605c1011b25)))) (q (q (q (w 0x4046fb46658202 0x30ee0808ddc983f 0x37aa62bc1011bb1 0x4046ff4cb78202) (w 0x34560808de89993 0x37ba68ec1011bad 0x40435d4d398202 0x2f360808bcc8d77)) (q (w 0x362a2a0c1010a81 0x4044904d778202 0x406080865c9243 0x1976312873b1545) (w 0x181c15f815712ad 0x1854645824517f6 0x2f8c29786f70aee 0x12b425a847f07f6))) (q (q (w 0x2c1a39dc8b512e2 0xfbc2ce83d50766 0x364e07686ce9b17 0x27841fe87d90392) (w 0x1edc41386070316 0x12d439d86151142 0x179442085e3093e 0x14bc23f85e11186)) (q (w 0x189446c473b840e 0x253409c873b1baf 0x22d423f86f717c6 0x25c46eb4dd987de) (w 0x1cea6ecc8b51bb2 0x11fc25a87b717ea 0x25c445a86f717c6 0x21fa39dcdd7116a))))) (q (q (q (q (w 0x1db46ec8bf59c22 0x88c0d44dd78802 0x1cea6eec0651bb3 0x2b1422b473b9bae) (w 0x346c0e487c29baf 0x378631288948393 0x3274463879d08a5 0x378e31288448f3b)) (q (w 0x231a6f4c6250f2d 0x13b453c4deb8c4a 0x22f631288bc9bdf 0x220a6facb6307a9) (w 0x18943ee4df78c4a 0x378c15e8de89bf3 0x6a26ffc0c5016e 0x177c39d4e0b844a))) (q (q (w 0x385e0398df89c23 0x6a271ac625119d 0x3cc34b4e3980e6 0x25fe4bf84589c77) (w 0xda71ec34108b1 0x18943b8403786be 0x195c4c5848c86bf 0x2e265c486069c83)) (q (w 0x1d0e09b87431a2d 0x368a68bc0610351 0x77c0a34d979b2e 0x368e12c84ce828f) (w 0x390e46c83030f6d 0x4da5cec5771739 0x21e05780d9010e 0x187a722c8e301cd)))) (q (q (q (w 0x1a243994e479246 0x200a725c6131c93 0x187c34486a70e66 0x1f62726c62505e6) (w 0x1eda727c76d028a 0x1f6409f8e5197a6 0x1a7a727ce4f116a 0x395618d8e538d12)) (q (w 0x1f6253bc68914ed 0x393e72787930286 0x34da72bc1cb159d 0x29644b84e598606) (w 0xdcc1b68a849cb7 0x2a160ef8b8286e7 0x1b1a72eccd105d1 0x14ac5504e5f881a))) (q (q (w 0xcbc19a83f512b6 0x2076517881c92b7 0x1242550c3db0795 0x276c5df4e61881a) (w 0x2efe4cf87da93b7 0x1bba731c4d31199 0xaf407246ef89a6 0x20fc3b58155006a)) (q (w 0x2a5c03180ad0f22 0x22c44b881371602 0x2dc6cc8a8e9603 0x118424187970286) (w 0x22f460e89c29b33 0x245c0768d989ccb 0x378470883d51c6e 0x22f453583f508ea))))))) (q (q (q (q (q (q (w 0x270c73287bb1662 0x15444674d999bf2 0x2884289879d09a6 0x146c2cc840d118e) (w 0x168c52f83bd122e 0x378423f84611c22 0x270c53583f508ea 0x1e766cc8b31117a)) (q (w 0x245c3ff80ed1bf1 0xecc28d88c7093a 0x36646fb879d0702 0x11847088e650f76) (w 0x29ac1fa84751bc2 0x189459888bd1386 0x6dc2ed8b8887eb 0x3146fc45db82ea))) (q (q (w 0xf5c19e8c5d0f3b 0x23a448b83d50702 0xfbc55285e51bc6 0x270c5988e11117a) (w 0xcf405b8c5c8fff 0x5546fc83d71bd2 0x245c1f7894d1c22 0x270c3ff852f14de)) (q (w 0x297e1fa8b31117a 0x37e40ab8dff162d 0xcec21e89bb129a 0x245c19e8c5d0762) (w 0x14bc1ea838114de 0x17841f78de10ffe 0x270c1fa8e11117a 0x17946f147ff9662)))) (q (q (q (w 0x297c3ff83d69b33 0x37841f783d50702 0xec41cf47ff9662 0x297e312885c873f) (w 0x1b6c3228a431b31 0x26cc3dd86ff0e5e 0x384448b840d0c4a 0x37e237fc9c31662)) (q (w 0x6a43ff86251642 0x288437f8a5f1722 0x37843ff85a30bc2 0x37a64e18b311c22) (w 0xe046ed86ff14bd 0x384448b879d18ba 0x37a46cc89c31662 0x17846f583411442))) (q (q (w 0x270c5988e110b46 0x1bfe6f087ff1bee 0x2f3e0048a23179d 0xafc5038b6f1711) (w 0x101422c81570d8a 0x37dc2f08deb0682 0x378c3ce852f0ffe 0x384445e8a6f0bca)) (q (w 0xfd426789c31662 0x18fc4874b6f9bc2 0x126407482d50d2a 0x2f3c5848c8b16de) (w 0x28842ab81c31b5a 0x176c5f1849b0bc2 0x37843ce852f0dee 0x17946f18a5f04c6))))) (q (q (q (q (w 0x168c45e86ff14de 0xb564e18b311c22 0x68c00f8b9706fd 0x1e7670b81a88d2b) (w 0x89c492854f05a9 0x17942ed86950f3a 0x29bc2978be30dee 0x17843ff8df70dfe)) (q (w 0xfd470885a3117a 0x297a16ac9c31662 0x93434a872d124a 0x15bc2ed8d1b081a) (w 0x1bdc6fc89170bca 0x54c0a8852f17c6 0x378416a89bb0942 0x22f42f084cf0272))) (q (q (w 0x2cc41fa8e110b46 0x1bbc71a42d59386 0x14bc5378917081a 0x37dc6f08aa50a26) (w 0x22f42f08deb0ffe 0xb544e18b311c22 0x1b34347890e85ab 0x37dc0318df887eb)) (q (w 0xb54200835f0ffe 0x12c10542d59662 0xb521afc3d500fe 0x266216ac9c30bc6) (w 0x350c2b7c3ef1956 0x216a2edc2d50bc6 0x1a444b846ef8c52 0xb546a183ef1956)))) (q (q (q (w 0x1cb631488d68dff 0x1e76202840d0b72 0x1b6c3ffc6a70631 0x18a43dc82f10e5e) (w 0x25dc4a68139096a 0xf5c1b78cf70452 0x32ac16a8971093e 0xc62397cd4307de)) (q (w 0x3cc168890d0d3e 0x95c31487b905e2 0xb1c12e872f0f3a 0x25dc4a68139096a) (w 0x33dc114834b09ba 0x25c424f83d706de 0x350c1f78cab05aa 0x26c12981168633))) (q (q (w 0x1bbc6a183ef05ca 0x185425a85db0632 0x127c37f856b0c32 0x31e2397cd4305aa) (w 0x1bfc2b5872f19ea 0xfbc655849f12e2 0x2e1a37fc2d51a86 0x18ac2e4472f99ea)) (q (w 0x1cbc1f783eb117b 0x245e16a84ad0962 0xfac1f284ad1179 0xc651499985aa) (w 0xfbc4cc41e783ce 0x297e31588d09387 0x18ac447840d113d 0x215c17886969613)))))) (q (q (q (q (q (w 0x1a5e315889f0f6a 0x227c3da80f310ad 0xf541c0862b0d2e 0x70c0ef82d5096a) (w 0x190c54b87d68d2f 0x20fc0c582190cf2 0x223c44f87b51182 0x1a5c0d48a550c56)) (q (w 0x12d409c85e10bca 0x1bfc2ed82d5099e 0x19e64cc89170386 0x25c234bcc8515d9) (w 0x19e42b586ff190a 0x32aa576c91705aa 0x19e45768b3187de 0x14c40db859e8cf3))) (q (q (w 0x15d42978b0e95db 0x36042ce8a9f0b3e 0x2c3e2f28b82953f 0xf5c5b7c5e1069a) (w 0x25c46428577049a 0x2a7c598867915da 0xb542ed86ff07de 0x164c30a8606970f)) (q (w 0xec41d14b8985aa 0xf545108ac1144e 0x177c5c48c850a36 0xb541f78a9f170e) (w 0x2e1e33c86ff0bb6 0x83402c804b07a9 0xdbc30384cb0c2a 0x12c426783d712e2)))) (q (q (q (w 0x1660bd85df096a 0x94402c85e5182d 0x1bfc2ef8b870cf2 0x2dbc4b8405985aa) (w 0x5ec33c805907ae 0x154a02cc2d50dfe 0x19e402c85730e52 0x36ea02cc2d50dfe)) (q (w 0xbc44ed45738c56 0x2a0c41f885701e6 0x181c2f284cb0b76 0x227c2e487b50a6a) (w 0x1642b9862b111e 0x12c425684cf0cf2 0x1bfc2ef8a5f096a 0x1662ed8b8705aa))) (q (q (w 0x181c2f08b470a71 0x1bfc02c81750baa 0x215a02ccb8705aa 0x177c1708a5f078e) (w 0xadc3c8883f0172 0x1bfc142828d057e 0x176c44780590cf2 0x12d431587b5113e)) (q (w 0x31721e3cb8705aa 0x2e419e8a5f1556 0x20fc3c8837f0bbe 0xaec16081bd037e) (w 0x227c2e483c71b76 0x1bfc2ed862b111e 0xb545c384b1095a 0x177c52f405980b2))))) (q (q (q (q (w 0x98c55987d68577 0x20fc52f885701e6 0xb542f285df182e 0x227c3da81790272) (w 0x12d402c862b111e 0x1bfc2ed82d5099e 0x215a02ccb870cf2 0x266402c42c184c6)) (q (w 0x127c16a4059970e 0x181a02cc05906ff 0x11fc6a142bf857e 0x14d631488cc878f) (w 0x1622b9c6291971 0x89c0d445c9990e 0xf961f288bc8cf3 0x1642e4847b07aa))) (q (q (w 0x350a37fcac31a86 0xe445b388bd08f6 0x1bfc2e4805905aa 0xe441f38b068723) (w 0xb546a188b907de 0x1bfc1bf85c90bb6 0x17245af437f8c52 0x18ac5e580590dfe)) (q (w 0xe441f783e48723 0xdfc2e4805908f6 0x350c5988b5e86ff 0x16637f85c900b2) (w 0x227a1c8c62b0f69 0x18ac3eb43e58c56 0xdfc2f080588b93 0xdfe315879080b3)))) (q (q (q (w 0x1bba37fc62b111d 0xf5c1a486150632 0x25c464386910ad6 0xc6616a89c31662) (w 0x20d444e86871099 0x317443188971136 0x38444cf85e51a36 0x161412e83190bea)) (q (w 0xd2c1a4833d07fa 0xe042568c8b0352 0x15ac1eb836f07aa 0x127c64386910aee) (w 0x1644e18b3112e2 0x245c1ea8cc705aa 0x25c4348856b0c32 0x270c25a849f1662))) (q (q (w 0x2c2415d431985aa 0xaee32b898b091a 0xf946a186ff151e 0x172407685db06fe) (w 0xf1c38883fd0272 0x22f41c883e50666 0x12c425a83191a86 0x16416a849f095a)) (q (w 0x29ac29a40599386 0xdfe39d872c8633 0x176e3148a6b1189 0x195e2dc873d1719) (w 0x18a43ca80b91085 0x7e40f982d28d0f 0x1b144c5848a83f3 0x25dc1c38717081a)))))))) (q (q (q (q (q (q (q (w 0x29a42ed899b093e 0x1644ba846105aa 0x5ec2b945358a6a 0x210a2b9c17d02ee) (w 0x1a3c15185db8c52 0x6043438b770d9a 0x127c28889770bde 0x13641bc836d1336)) (q (w 0x14d419d8a6908fa 0xb542b984b116ce 0x14d61bf843908c2 0x263438b46ef94d6) (w 0xe1c20688a90916 0x222445688990a36 0x127c37784f110ee 0x1324230805905aa))) (q (q (w 0x12c429a847506fe 0x13bc4b8437f85aa 0x132416a837f128e 0x23121bfc53508fe) (w 0x179c1bf451b8c52 0x1b345aa879c8a6b 0x176c34384571702 0x176e4cd89770bd6)) (q (w 0x176c343c6150b31 0x14d426e851b0682 0x25dc18c899b070e 0x11cc2408b5306f2) (w 0x15cc4b8849f0962 0xdfc2d18e1112ea 0x118402c82d50992 0x11ec25888bc8633)))) (q (q (q (w 0xb5418c83c71a86 0x164315887c8633 0xf1e49281a886ff 0x368409f82bb1601) (w 0x350c18c86ff0b92 0xe4424f83e50c56 0x350c2f182d5096a 0xe464ab89708577)) (q (w 0x174c3008a790d0d 0x1c0c36c848a87cb 0x146e1c384d30a8a 0xf9229acbff0545) (w 0x133455b45c989e6 0x1dba2e9c49f12e2 0x12411145db8c52 0x25c41be807f0416))) (q (q (w 0x12d4123859f0b3a 0x18c0d485db0802 0xb542b9899300e6 0x2a5c41d40498576) (w 0x17943a6851b0bc2 0x14bc5f18c8b0ab2 0xb5425a84ad12e2 0x122c36d89231956)) (q (w 0xaec0248e11081a 0x82e2668139070e 0x1d844b8852f1915 0x18c0d48cab0416) (w 0x12b402482bb00e6 0x2f8a105c4cd05aa 0x1f445df89710aee 0xaec16a84cd0416))))) (q (q (q (q (w 0x1da2105c0490bea 0x91c47d451b8ba6 0x18c0d48cab0a36 0x1f5228dc4cd00e6) (w 0x82c28d87d10ba6 0x38442d1805905aa 0xe42105c2bb0092 0x10044c880630eca)) (q (w 0xb54304820b099e 0x82e15d85850632 0x146e03185e30ebd 0x161430484011322) (w 0x15dc28d899e8ae7 0x322c0d4451b97c6 0x25c4039852f0a36 0x12b42f18cab0f96))) (q (q (w 0xaec16a820b0ae6 0x14bc2cf40498092 0xb5424f80488417 0x151c36b848c8093) (w 0x89c4f981c301d2 0x103401b8003141a 0x28742f186951a96 0x34242ac86150c0e)) (q (w 0x91c122824117c6 0x167c24f88730c52 0x134c4b8852f099a 0x168c2e9887b10f2) (w 0xb5443b83190722 0xdfc02c89751c22 0x314c42440378092 0x15dc0db8a0f1a12)))) (q (q (q (w 0xf945f186070ab2 0x6a443d852f10ee 0x13342cf8831006e 0x168c2e989710a5e) (w 0xc641c889751c22 0x21e416a837f10ee 0x25d42f280590092 0x25d42f0804900b2)) (q (w 0x28b201bc0590092 0x103424640498d12 0x216462e884c80b3 0x34544b082d28577) (w 0x7244e982bb1a1a 0xf5c19e8b17133e 0x70c6838c5104ba 0xe8c19d8a27087a))) (q (q (w 0xec425c82eb173a 0xf5430d83811582 0x14c430086050b26 0x17942ef8cab0a5e) (w 0xaee2f18a9f0e52 0x93471981390091 0xdc1d1804b044e 0x4e44b4404b8452)) (q (w 0x15dc02583d485a7 0x17941eb8175172e 0x251c2cc85750e5e 0x12e15d85e3153e) (w 0xba40d48e471a39 0x94c5c1827b1b1a 0xe8c00180090016 0xb562ef85e507aa)))))) (q (q (q (q (q (w 0xb5218cc40d08b1 0xdc4cf81c905a6 0x1cbc2bb85e51956 0x251c2cc85750bc6) (w 0xb4e2f0804b0576 0x97409c8d9505a9 0x2bb40dc82e901ca 0x2e0c069827b1b1a)) (q (w 0xc004800b04a6 0xdc4cf83d50746 0x15dc2ef85e51956 0x178c54f85750e5e) (w 0x251c2cc804b05a6 0x2e24f85e10576 0xbac025c0370e25 0x34543a1884c8577))) (q (q (w 0x2e1f7800a85a7 0xb562988c470c0d 0xdfe2a883af15e5 0xf96206849f10e5) (w 0x17d413185b1143a 0x179441886ab0e3a 0x21fa246c0370016 0x2c2fa8a1d07ca)) (q (w 0xc4416a8d088a37 0x3a41718cfd0c32 0x95c24f88731cbe 0x1c742dd851b0b62) (w 0x123442480370d56 0x2c2fa8a1d10fe 0xb541f2830485ab 0x21fc01b85f5143a)))) (q (q (q (w 0x177c43f84d30016 0xb562f0800b10f2 0x1544028849f073d 0xb5443d8a270ad6) (w 0x2eba16ac7290016 0x2bba1f2c0b50286 0x50c412448d84ae 0x1644344870e8a37)) (q (w 0x176e5ff84fc8ae7 0x180623380b708a9 0x1982302c0c5155d 0x50c54741d983b2) (w 0xd1411d80748c53 0x30e419080fb01ee 0x2dc0a1862908b2 0x1a1e56284588cc3))) (q (q (w 0x183a34ac68f0c3d 0xdc49546d79c92 0x1bbe09f87a68db7 0x1c9237fc2330091) (w 0xdc3e587d9081a 0x1c5e5e18ab88e07 0x1162394c40d1369 0x337a396c4910792)) (q (w 0x167239dc92504e2 0x19743e5479d87e6 0x22a611888f0904b 0x77c47882291bb9) (w 0x209444688a90352 0x2214438814b0606 0x1ea44b88895006e 0x1d7c4448a6f1376))))) (q (q (q (q (w 0x28ac0d448258802 0x223c11482331153 0xc0c44786231caa 0x392426248bd912a) (w 0x188c4dd87a9117a 0x22244b88895111e 0x22f67248a56898b 0x2092262c3310989)) (q (w 0x131619884c507de 0x2b9a412c02b0105 0x31c44dd48fb94e6 0xbc0668952922f) (w 0x4dc32186da805f 0x25d661c888e92a7 0x36da4bbc88917a5 0x14ac2cf498d861e))) (q (q (w 0x2ae21e80aa9323 0x1b5a4c9ca3715cd 0x1c4a36bc55b0c46 0x8cc1f2499985d6) (w 0x120c57e889287cb 0xfc40aa84cf08c2 0x1cc1f288710f0a 0x204c01b8d4f0f96)) (q (w 0xf9640c88330316 0x20644098af70c79 0x270e40980489337 0x266a4edc09f04f5) (w 0x12041fe43e587ca 0x1bfa4cdc97107fb 0x1a5414f4a0f8c56 0x287604586348d2b)))) (q (q (q (w 0xc7414f82a30502 0x8e411a86a70d1e 0x18d252fc0490c3e 0x77c4bd4a738502) (w 0x2aae01b8688953f 0x18fc151899b0391 0xc8411d875f0d56 0xdc44488130d3e)) (q (w 0x2bb601b86891066 0x1d7c15189770391 0x2a6c11d868f0f52 0x1a2434f80490c3e) (w 0x204c01b8aed112a 0x7244964aed9066 0x5e42ea83ba9603 0x60411283e49613))) (q (q (w 0x204c024822915da 0x77417043e5806e 0x67c14f895104ae 0x204c4b549518302) (w 0xc34380861a95db 0x2c5e0ef8a268e03 0x25c425685291835 0x1bd60d686f496ab)) (q (w 0x223c5b7c88916a9 0x2e1e57683e50452 0x70c2a385590ce9 0x2b9c34f8a3712f6) (w 0x2e1c44584d30d12 0x204c01b8aed0452 0x2c5c44688911112 0x2bb604483e5111e))))))) (q (q (q (q (q (q (w 0x156462881350b35 0x88c0e181d70a8e 0xdc5738a370112 0x1a7c50a83e5111e) (w 0x204c44584d30d12 0x224c2f08037111a 0x2244488b1715da 0x18f209ac3e5111e)) (q (w 0x164c111459b89ea 0x2bb61f2888f142b 0x77c2a985951455 0x26c4a88226962f) (w 0x1a144c2860f05d6 0x8a4190869f0d42 0x156431088331026 0x254604481df0aa6))) (q (q (w 0x25445768b170b3d 0x223c04481df0aa6 0x8a44b5495187ca 0x88c5c3c81315db) (w 0x245e0a889169713 0x144c48ac6891229 0x75c5c38c0d171b 0x188465e89511712)) (q (w 0xf9444780890b36 0x89a2cdc135112a 0x8a44e1495199c2 0x2e5e4ac892a9713) (w 0x2b9c28989110bb5 0x223460689c309a6 0x2e2411181df03ae 0x223c0448891006e)))) (q (q (q (w 0x166c445813507ca 0x166e1f78870826b 0x224a2edc2290091 0x28842f08223170e) (w 0x22409a84d903be 0x251c2628dee826b 0x1c0460b865b0a56 0x13642b580891442)) (q (w 0x26a2262c3e5111e 0x2e1e4b883f9049a 0x1664114851311f9 0x224c5c388fd8b3a) (w 0x2224409865b0baa 0x186c21d85bb006e 0x17561f2888f0ad6 0x251c3af80650b35))) (q (q (w 0x288426c852b0496 0x196c18685d48b37 0x166c4fd45d58112 0x223c09a88190baa) (w 0x13140ed8a2107ca 0x2662262c4d90112 0x1d7a2cdc0371026 0x223c40984011aee)) (q (w 0xdc09a881907ca 0x2e1e01b8b8c93f7 0x2e1c5c6cb890b3d 0x223c4498cbd13f6) (w 0x178401b84c507ca 0x6ec2ea44c59442 0x289c6c0894703b6 0x13141f2888f0112))))) (q (q (q (q (w 0x32f448a4b87826a 0x2f24132829e975f 0x1ac038822d0456 0x62c13f821909fa) (w 0x224c298899d0cb6 0x223c4198513175e 0x1a3c33d889107ca 0x21c457389110c3e)) (q (w 0x8665c681351032 0x223c04481c303b6 0x2f0e4fd8b8707ca 0x2fcc4fd8b870431) (w 0x13145e183e5111e 0x206410989c28433 0x151210cc219026a 0x22141c389b50b4a))) (q (q (w 0x224c32d89151b82 0x222c4ce89910a52 0x144c2ac85771b8a 0x20cc5c4859f0b3a) (w 0x27ec44883e5111e 0x2b9c51b8911111a 0x4d440c88710432 0x37144ce8892898b)) (q (w 0xf944198513175e 0x2b9c48888191122 0x22342628b8d026a 0x27ec1f2888f0432) (w 0xf945c6888e8433 0x357430d44c593f6 0x204c47e85bb197a 0x164c5b78bae8b4b)))) (q (q (q (w 0x144c4fd80890b4a 0x131429388930a56 0x1c8a293c3e5111e 0x244427f45938d12) (w 0x1314289821915ce 0x149c44588330316 0xdc09a881913f6 0x2a4424a8656826b)) (q (w 0x86613b817504e2 0x357a24ac38711f5 0x196c6b8822303ba 0x186c13b856b0432) (w 0x185433a42199112 0x222410c85cf1ae2 0xf944478089026a 0x8662cd81350bbe))) (q (q (w 0x22244098a7911f9 0x8a41fc859e898b 0x13fe62a83210ebe 0x15d419d85331ca6) (w 0x172c2e68893098a 0x223c44488130b76 0x206401b813507ca 0x204c27f45278432)) (q (w 0xcec2998e531112 0x206430d83bd1112 0x26642d186e9095a 0xf944478135006e) (w 0x86432d85271026 0x149e50182e089ff 0x9c418685d519fa 0x22409a84ff02ea)))))) (q (q (q (q (q (w 0x149c17142198432 0x1734262889289ff 0x15dc5728c250b76 0xf9444782190622) (w 0x86601b8089026a 0xdc4098e531535 0x179c64a44c5912a 0x864262452783be)) (q (w 0x1d7c7298c54898b 0x204c26287a912ee 0x367c49644c5806e 0x24741908a87155e) (w 0x5c2e2826a8b37 0xa8415185fb007a 0x195434288f9026e 0x346c2cd869f0d46))) (q (q (w 0x204c43087ef110e 0x4d42d182c71066 0x22410c8895006e 0x166e3e588930a26) (w 0x1a7c4bb8a9b0f51 0x204c6bb86890ebe 0x169610c8895006e 0x131644984c50b35)) (q (w 0x6a44a185270445 0x223c10c8135098a 0x31dc262c08907ca 0x16940e482a28a4f) (w 0x187c34788330316 0x222c2938819006e 0x13141f2888f0a56 0x13142ef8134898b)))) (q (q (q (w 0x131601b88130bb6 0x204c2ef896b1125 0x270a09ac229026a 0x35343af4527806e) (w 0xf9444785270462 0x187a293c135098a 0x28cc111452b806e 0x8642628a2b0b37)) (q (w 0x206409a83e5111e 0x1f6a044c0890a4e 0xe1c2484135931e 0x20c441e8219881a) (w 0x8643ec43e5906a 0x13163e487cd0faa 0x149e34f87231291 0x16961ea83b1160d))) (q (q (w 0x1cfa2e5c0371265 0xf7435945cf972e 0x136428843df87be 0xbc43a945d58bce) (w 0x70c5c140f381e6 0xdc11d88f08ceb 0xc8e01b83228d47 0x24aa39fc03711e1)) (q (w 0x1aaa3d4c3411bae 0x20ce4be8819806e 0x2802445c0350971 0x6ac00981f50506) (w 0x36c190808701b2 0x6ae1798e4a810f 0x29ba446c5bd1579 0x4fc4d043fb87f6))))) (q (q (q (q (w 0x16ec252822291f7 0x1aac269871d0b5a 0x13c2ab80371192 0x1b7412b88d11442) (w 0x230404d82e119c6 0x12960cd877b033a 0x227c20684d30609 0xdc088888f11a2)) (q (w 0x1b742f885eb0b76 0x75c0ee88c90776 0x67446084a503be 0x36ea252c19b0ef6) (w 0x64c252830d0622 0x2842028304894b 0x77446486dd09a6 0x23f646082e90f82))) (q (q (w 0x244c55784510609 0xb6c65888c909a6 0x1f5c09f88fd01d2 0x223c46988d119aa) (w 0xdc2f285eb0e7a 0xc2c14985f10f6a 0x6044588cd11b76 0x2304252819b0326)) (q (w 0x1f5a0ceca3d033a 0xba247ec7b5027e 0x66c3bd4915855a 0x42c36e4933833a) (w 0xab41704949820e 0xb824bbc19d03ae 0x397c468498f809a 0x17942f5888f0e2a)))) (q (q (q (w 0x1b74088889f0be2 0x22c44bb8cd1131e 0x3a40ce84a50326 0x89c0cec19b1266) (w 0x24ce16b8226894b 0x2dcc4bbc71d19d5 0x199c10f82d70d56 0x25dc355466784ae)) (q (w 0x24cc492897799de 0x199e12b81730cce 0x80c103855312ed 0x199c6dd81d7043e) (w 0x17ac2f78a210bca 0xdc1368257033a 0x29c418988fc843f 0x1a7c39182b9063a))) (q (q (w 0xdc14686891b76 0x179415985eb05d6 0x12940eb819d0be2 0xae46dd4667843e) (w 0x19245b942b9856a 0x1e442338c570c93 0x77c0eb86670572 0x17c4469888f094a)) (q (w 0x17ac10f82b30bca 0x21c18e419d833a 0x1934321869f010f 0x24ac3448aaf007a) (w 0x200443587d70286 0x2aba10fc037115e 0x1ed43eb8037027e 0x3a4113819b1292))))))))) (q (q (q (q (q (q (q (q (w 0x387c0ce80ad05d2 0x2f4c3da42b9833a 0x51409f87910ed6 0x89411488f10286) (w 0xbac3eb88b10562 0x87a158c19d006e 0x1b74066879108ce 0xabc171888f012e)) (q (w 0x77446980ad0be2 0x67615c82b1033a 0x67210fc0371571 0x4fc49f419d8bca) (w 0x19644be8600855f 0x264c2a542b1881a 0x129609f87b28573 0x2d7a326c0370091))) (q (q (w 0x2b8c3d146598902 0x172a333c7990f56 0x359a2e5c84d100e 0x3b424746598cb2) (w 0x1a9c4c585cb0cce 0x1ee2333c61f1572 0x196462d4933827e 0x227c07e88568cb3)) (q (w 0x16cc2ee82e29293 0x18642c045b38bbe 0x153430f45dd8412 0x25de01b82b88a9b) (w 0x29224c7ca07043d 0x112c4df4991806e 0x5cc2bb89ca8897 0x26661318ace9327)))) (q (q (q (w 0x38521a8c3510a21 0x188c495496192c2 0x26d61228b9a933b 0x119c05c83f508ad) (w 0x27ee5b382d487eb 0x25e648789791659 0x115c22c842b0829 0x1a5e2b68696882b)) (q (w 0xbd416882ed0c65 0x19144ff892d0262 0x155a500c0370c3e 0x25320f0c39903c2) (w 0xfb42514a0394da 0x3561ca80d49467 0x4021d7c3af1699 0xc40714a49816a))) (q (q (w 0x2b960a78c4e8063 0x2c1e6c081bb128d 0x374070837b14c1 0x2d36471825894c3) (w 0x1d3a5b3c2411275 0x21c21f0c7d707c2 0x21fc43d88790c5e 0x8cc52d4b6f90e6)) (q (w 0x1f7447a858c94b7 0xd0418c4b878fae 0xed61da8c7e8633 0x22725c4c2330fad) (w 0x1b6a5c6c8a117c2 0x10345c64b979bae 0x332443945af8b5e 0x10d621a8426971b))))) (q (q (q (q (w 0x115a5cdc23310f9 0x2dd456c4baf8172 0x17c46504bc392e6 0x2b0c2f286ac9797) (w 0x2f3e00183b88d5b 0xee602689ad0771 0x280a4b0c961154d 0xf5a4d6c3ef1956)) (q (w 0x37946a741a18342 0x2f644b44a0380c2 0x1f6a4b4c3ef1956 0x1cac3e447318e62) (w 0x2f6637f88d08e57 0x305a5f0c2451ac9 0x28bc60d4c1782f2 0x322460b857e945f))) (q (q (w 0x3096123859e8aff 0x36b2298c5310b3d 0x30e40d44c4789e2 0x29661f58a58989f) (w 0x1bda5f9c1db17e5 0x189459646f78666 0x31463158d36965b 0x39625a3c375168d)) (q (w 0x55432c4c538c56 0x1cd62f2873498ab 0x2a925a6cc9b1699 0x32ac5334aa59956) (w 0xe4e2b8839294cf 0x20722b8c32f11d5 0xcdc4ad481d82ee 0x1bd627386f491d7)))) (q (q (q (w 0x15ea4adc62512f1 0x1c54538457b8afe 0x1c563118cb68aff 0x1a42490c6271241) (w 0x189c6ad469187e6 0x1a6e34d8c1e92f3 0x30ea333c0370ccd 0xcdc2b84a718c4e)) (q (w 0x2236310888c8ae3 0xee20d5c6250355 0x17d434d43b98006 0x41601e81048c4b) (w 0x16e234dc20913dd 0xdb401445b38b66 0xc441868cce86db 0x307e0628e3c93df))) (q (q (w 0x30ee01e801704d5 0x2dc64738b7107a9 0x1f5c3e98cf9137d 0x1f6a62bc7cb0fb6) (w 0x26c262ec7cd13f2 0x16be38b8a070b5e 0x16622c1c58315e5 0x15b41bf859d1b86)) (q (w 0x2d441a456d97ca 0x2ffc4b549b18f0e 0x2b461898ad098ff 0x1f2443980fd1091) (w 0x31ae63588a4990b 0x321e3e98cdd0fb5 0x1d3a645cd130ea5 0x2172651c7d70476)))))) (q (q (q (q (q (w 0x26ce4d987a30606 0x2b7a5b3c24516cd 0x311c2ab43b7876e 0xfbc67a4adf8aa2) (w 0x32f601b8998996f 0x1f4a664ccab122d 0x208a66fc83b018a 0x1152411c43911c6)) (q (w 0x9142984ce1880a 0x338e52988f08a63 0x33d63cc82f11381 0x345611f82431809) (w 0x274a68dc31313a5 0x238c0414d1d896a 0x1f44051809901be 0x6c472240998626))) (q (q (w 0x1f4461682250146 0x1ec68a80330106 0x30b4004803302e6 0x2c0203dc1391a2a) (w 0x12cc25783f71902 0xb8c71082570f86 0x41c01b80090fa2 0x5ce002813913a6)) (q (w 0x151a0d8cd150445 0x20c4e3840111ea 0x1f740d881c30bd2 0x1bf40d98d150faa) (w 0x36cc0cb87d31572 0xa8c0e480370616 0x64c3e186ab0c7e 0xc2c68a8a2b0302)))) (q (q (q (w 0x345411280371b66 0x4e468d89d30616 0x6ce5098d788363 0x35c5384b018fa2) (w 0x1f0c20082a30fae 0x60400f819b0106 0x1aac31f82250272 0x1a7458087db026a)) (q (w 0x1f4c3ba813902e6 0x1f6a580c1b11496 0x12d45804c2d94e2 0x27240b9869c9603) (w 0x2c060d88b011882 0x49a0b9c1b102e5 0x77402982df0512 0x30b43e940538216))) (q (q (w 0x72406b85ed0366 0x95c13687c3125a 0x91c3eb87750fa2 0x4e45808d15006e) (w 0x23d425a87dc81af 0xd442f08e00985b 0x144c3e9858f0bda 0x19042a3858d138e)) (q (w 0x136455c8ae70dfa 0x30d453849c78faa 0x179c3ed85e90fa6 0x30b44e387d10366) (w 0x35c17081c30436 0xdc0b980530d3a 0x8a41238d150fae 0x6c43ba81391602))))) (q (q (q (q (w 0x1f0c0c0869480a7 0xdc12b826d124a 0x24d45158d1505c2 0x6c4163820f00a6) (w 0x1564725405393a6 0xc0c45e87d71ade 0x1f7206bca2b0faa 0xdc3e880d71336)) (q (w 0x1ea06bc0530f32 0x29ba03dc05302ea 0x22f43ea417387fa 0x1f7418187d7006e) (w 0x16b42f086468363 0x1f645108ab9140e 0xb84268825704e2 0x83c0d889351962))) (q (q (w 0x91c4cd8037058e 0x6c63e88d15047e 0xbac34ac0371ca9 0x1e6406b82290362) (w 0x1cec67840d780a6 0x91c68a82e10d3a 0x24d45158b590136 0xa820d8c2c7041e)) (q (w 0xac31f80dd015a 0xa143e1869d0d56 0x4e412b826d04de 0x316a39dc0a7006e) (w 0x1bf43e485490702 0x1f5401b8ab9092a 0x36cc0d887dd11ea 0x43c3e680d700f6)))) (q (q (q (w 0x1cec17082e30386 0x35c03d8db31496 0x1004412473b80a6 0x298245ec24715aa) (w 0x27cc02b826f1616 0x91c45e812705c6 0x1f4409c80a70e76 0x35c6d98a4b00a6)) (q (w 0x250c040405780f6 0x30140eb8055041a 0x6c409c80571a2a 0x15606b807b1b66) (w 0x39c2dd8461120d 0x15e3ed80370532 0x2065848179187a 0x1f0c06e80ad1259))) (q (q (w 0x20412b826d050a 0x2066d980a7006e 0x304434e8c3101b9 0xb1c10789350136) (w 0x1f44123888b0102 0x2060538db31496 0x33f456a802b00ad 0x2c24053828b0522)) (q (w 0x28ac0bc83bb1456 0x26469f80d280af 0xd457289a3104a 0x12dc25c8b4d07f2) (w 0x15c11180a70fa2 0x15e6d98a4b0102 0x341434e802b15b9 0x292c02b8d15180a))))))) (q (q (q (q (q (q (w 0x1ec06b8db300aa 0x3202029c13900a6 0x23c202ac4b31426 0x384409a40579946) (w 0x2064c2821e80f7 0x25c43ee87d7089a 0x2663e889bb0f32 0x222053cb9907ad)) (q (w 0x2aec3ec40d38bda 0x1f742f385e10fb6 0x1f7418187d112e2 0x1f444dd879912e2) (w 0x39e1818aba81af 0x1f6c4dd87990fba 0x49e3ec87d112e2 0x2d7c3e58747187d))) (q (q (w 0x1f34230847511c6 0x35c3e987d114de 0x49a09ac1270fb2 0x2b2424541b18bca) (w 0x6a42068233124e 0x15642f18ccd0f96 0xc0c22686130faa 0x7b43e2867b1442)) (q (w 0x1ccc3ec899d0db2 0x188c30f86450d12 0x6c43e187d30fae 0x1f7453787cd024e) (w 0x26ec3cc80d712e2 0x2c6c24541b18fa2 0x1c94399898b0c26 0x1f2c20686891572)))) (q (q (q (w 0x29bc3e685e3129a 0x49c06b8a210fb2 0xc0c0d88037026a 0x25c43ee89bb0f32) (w 0x2c5449f41278fa2 0x4e426683031572 0x1f740d88037024e 0x1f444dd879912e2)) (q (w 0x206a09ac5df024f 0x1f1417c8c8b1782 0x1941c081a916f6 0x173c1e5874f0faa) (w 0x1963cc83db0802 0x1940d8c571194d 0x1ccc573895519f2 0x1f242f487cb0d12))) (q (q (w 0x49c2d1807b026a 0x25c43ee80d70fa6 0x1f444dd8a6f0f9a 0x1941f781b080cb) (w 0x19609a80d70fa2 0x1e643ee83030c25 0x49c2d1807b1376 0x35c09a8a670ab2)) (q (w 0x392426687d112e2 0x1f444b885a300f6 0x49a032c065024e 0x254449b407b8bd2) (w 0x1f140d489350f82 0x26fc2ef87da826b 0x6c422882a28363 0x17ac3e181350316))))) (q (q (q (q (w 0x122c24780e91a26 0x1f341ea8ac10702 0x267436c89bb14de 0x187c34780d70fa6) (w 0x1f5c3118ae71222 0x1943e889710fba 0x4d603d87cb024e 0x1f0a0f6c18b0361)) (q (w 0x35c3e981ed0bd6 0x1f5c3118ae71222 0x1943e889710fba 0x11c4ff41ed824e) (w 0x270440d81f9091e 0x1f1417c8d131916 0x6040c3818f124a 0x6a42f587c30362))) (q (q (w 0x1f2c09a8cf903da 0x1f343e787c700f6 0x1b644dd879914de 0x1ccc06b87d3133a) (w 0x244430f86450d12 0x1f743eb862315ce 0x49c03287d112e2 0x1ec04c87d480f7)) (q (w 0x328c2c8407b80ca 0x1f5c31186890e1e 0x359c5ff8c568133 0x164457389110132) (w 0x1c3c3e987db0a2a 0x17a43eb86230d12 0xf6c26688e30bbe 0x35c093806500f6)))) (q (q (q (w 0x1ee3e889710fba 0x13ec1c084d10825 0x2664aa89110796 0x35e3e8813f0f5d) (w 0x397a09ac4b516fd 0xdc57341b1806e 0x8364c5821e83db 0xc12148c0371531)) (q (w 0x134c55a43f9806e 0xa3c06f44518682 0x32ac12a40e581ca 0x1e8a147c17702f6) (w 0x25c225bc0ed1a26 0x2132392c4b50f5e 0x4da25bcd0d096e 0x2a7c627473b9c82))) (q (q (w 0x1e9a40dc0370f22 0x31457f482585e2 0x119c293488b955e 0x24d60e58752917b) (w 0x1d5a40ec4ad1039 0x5143b04951828a 0x268e28a8766933b 0xc7202bc03700ad)) (q (w 0x33e44de431d806e 0x23024dec7d70fb6 0x234444f88c90c5e 0x8cc2c749c1911e) (w 0x1c0e0398702938f 0x270462d88f317a1 0x1aac573871d0c82 0x95c2be80370be2)))))) (q (q (q (q (q (w 0x156410082e105ca 0x37b42f7849f0622 0x3052479c31102f2 0x23ce4798a138bca) (w 0x2a6618881791bd9 0x367411987031751 0x28e457381a90c82 0x156401b85f10bca)) (q (w 0x127c50988f31532 0x2214228889a8e07 0x21c2442c8a3113a 0x21cc43f8e5f0be2) (w 0x80417280e90e06 0x127c18880371532 0x2cec38b470391e6 0x1c0a509c40d1cbe))) (q (q (w 0x179460347038bde 0xc462f583110e06 0x1f6102807d04a1 0x8163ed84670ee9) (w 0x52c3ca899b0edd 0x24b2381c8b90292 0x2b6251ccaaf1676 0x151223dc47b08fe)) (q (w 0x1a5a1d4c3a9075a 0x284447d447f866a 0x2d2c2b6469785e2 0x28463448c368adb) (w 0x2a6642a84d310a5 0xcea560cc271079 0x155a1b9c43906e6 0x2c1c1264ac989be)))) (q (q (q (w 0x1fec5924ad99b02 0x8a415747fb8ad6 0x1dac0a287d695bb 0x25464a887c295cb) (w 0x179c18b89a312f1 0x1c3c39187331006 0x1dbc3b886890d3e 0x5143b1875b0ea2)) (q (w 0x1d2c3b289169347 0x268a580c143028a 0x1d944dd84b506c2 0x2c045728037028a) (w 0x5546b349a396fe 0x323c20381149617 0x54c36a41158662 0x144c5ae4b1587e2))) (q (q (w 0x2c9607e84909637 0x27cc0878b7f0091 0x8941148037134a 0x2cee1f78a08934b) (w 0x5d413682550566 0x66c112822703ae 0xb7401282b2969b 0x89c2f5842507b2)) (q (w 0x156c4634b598336 0x2d7e2a4898316bb 0x514610891d0bf1 0x1da43ea88cf1892) (w 0x21a43fe88cd117e 0x33bc19d842916be 0xacc01482d7069a 0x179411481c3006e))))) (q (q (q (q (w 0x352402445f98bde 0xf6c2c88cb51306 0x28dc2fc80cd1412 0x2b9c353870f0e46) (w 0x6e40ce861f0d12 0x2d3458281a5048a 0x89c0eb81c3006e 0x34d42f782250452)) (q (w 0x6e60cd85e50bd6 0xe3c0dc8e4f0091 0xdc4d28b590702 0x17ac0cd82250452) (w 0x1f440a280488373 0x89411480370eca 0x6e44e145f98336 0x66c11282290bf2))) (q (q (w 0x12845bf41b9806e 0x1ac427e45f98c9a 0x260c2a282110ab2 0x1d9c2698ac30702) (w 0x8a452a82310eda 0x2b9c51b89110bf2 0xdc0dc81a90bde 0x6e40d48d230bd6)) (q (w 0xbec0c28d508bf3 0x295417f86730ece 0x1d3431b835719c6 0x1d8c3ad87511586) (w 0x2f40308067144a 0x187c557867b1a9e 0x6a400882c7006e 0x43c5bf80e90a7e)))) (q (q (q (w 0x113a0c2c395084a 0x8c449f87dd1466 0x13c40c2874f0f32 0x1bec51083930aa2) (w 0x10941ea810f16fe 0x6e40d485f9072a 0x13c425141858bd6 0x28841f985510cfa)) (q (w 0xe5437d88e9195e 0x10c406f41b98bd6 0x1274015805a8727 0xfc409c84a113a6) (w 0x1a9c4944431830a 0x113e0d480370c3e 0x113c0cd85db0449 0x291c356444f806e))) (q (q (w 0x1544250844e8aa3 0x6141f881b90bde 0xc0c3d841858862 0x140c241b9918e) (w 0x2f5a0c2c49f0006 0x10c62d885ad081a 0x14e4227c34d11fd 0x1c2a78c108a73)) (q (w 0x2e941d18bf30982 0xc197834d07da 0x17ac51081851926 0x14e42f781bf09de) (w 0x14da0dfc5ef037e 0x221a1f6c5e5089e 0x139444b88b30b56 0x6ec6c5444f89d6)))))))) (q (q (q (q (q (q (w 0xfb42f28c790a76 0x6ee0c280030bde 0x1d843b789f90ee1 0x1f72277c76d0983) (w 0x184693853798ba 0x14e655c8a0709de 0x14ee2f786cb07d9 0xc51381ff0d01)) (q (w 0x14e629c8d4e8aa3 0x9415982570aa2 0x6a429d834d004e 0xfb42f281bb1a6a) (w 0x17bc5108185006e 0x1f320ddc1bf0bd6 0x191c64341bf933a 0x1dc428a897887db))) (q (q (w 0xfb40a2876f0ece 0x1f44330878a8a77 0x35246ba87f710ca 0x4e401b83c3057a) (w 0xaf409a853a857b 0x2b945bf81bf081a 0x1c8c4098e4f0636 0x190c56286a70e1e)) (q (w 0x24ac30f86890092 0x6142f5803714aa 0x75c6a242bd8bde 0x6a40cd8227044a) (w 0x14ec72742bd857a 0x187c35380490636 0x14ee34487230e1e 0x14ea2a8c5af1571)))) (q (q (q (w 0x5d415982d719de 0x2e3c1148255004a 0x67411285e503ae 0xdc0cd82271a6a) (w 0x17bc0c285eb0006 0x204c6bb4255857a 0xdc12a81a90ebe 0x1d9c31787688a77)) (q (w 0x1f3431787d48b57 0x1842d545af8fa6 0x6a429d85af1b4a 0xdc12a8ab9140e) (w 0x30e229dc1850bde 0x6a44e0853b1c9e 0x2ae4503861f0d4e 0x17ac01b85ef04aa))) (q (q (w 0x70c5e2453b830a 0xdc159818105c2 0xc0128b8e8b57 0x16bc69782b28b5f) (w 0x614001853b04ae 0x271c572453b857a 0x23c40e185530ab2 0x6841758bc507b6)) (q (w 0xacc2d581810332 0x294c0d485eb1442 0x66601b86890e1e 0x4e4278896f1a35) (w 0xb6447885530c2e 0xc01b82eb03fe 0x3a473041a194a6 0x7fe2ab82e50702))))) (q (q (q (q (w 0x2b7c1ec80210381 0x13bc03085368383 0x349c0e0854f1812 0x70655c8a071a9e) (w 0x353c5d481ff1a4d 0x6ec0e085530ab2 0x94452981a9057a 0x1a24387892b0db2)) (q (w 0x9b412b85e5006e 0x95429d81a1055a 0x6142f585ef1442 0x70639887d28343) (w 0x1845018e1b0ec1 0x353c6c285730382 0x33401283d707b6 0x17940d08199015a))) (q (q (w 0x1a24562870f0a76 0x9540d48a531256 0x17bc0c28037057a 0x66659d80258bd6) (w 0x14e20d0c3ef0049 0xacc12b85eb006e 0xe8c2f281af160e 0x81c1d989e1049a)) (q (w 0x6841ea859f0b32 0x61400181a90332 0x202a0ccc0250376 0x34d452385ef07de) (w 0x1cba0d0c0250332 0x6841f7828f07ce 0x8941138a470bde 0x66469a81850336)))) (q (q (q (w 0xfc4012c5e5004a 0x68661c88c08333 0x16ec1dd84ad1785 0x17f445882eb11e6) (w 0x1c8c57e87130afe 0x187c35381a10d12 0x336c3ed41af806e 0x224c46b88a30f2a)) (q (w 0xeb42df83e28377 0x24846258741067e 0x6ea0e0cb790466 0x61436d8ac5035e) (w 0x312c1d683e2835f 0x119423182331242 0x7fe3c287810f22 0x9360ff846712e9))) (q (q (w 0x6bc1268c3911a5 0x187c35380770342 0x281c22786890e1e 0x61401b83c31572) (w 0x50c3ed41af804a 0x29c43eb424d8f2a 0x702128c14308ce 0x1e1c3c0879103fe)) (q (w 0x393c6a4824d04a2 0x281c22781af1026 0x2ae4562870f0e46 0x1dc01b86db0d12) (w 0x17ac1e181a9004a 0x92c72e4077830a 0x36ac1af8bf30a9e 0x841d981530746)))))) (q (q (q (q (q (w 0xf5c6558a671be2 0x6140018ac3148e 0x28840cc8077004a 0xebc02d40778bd6) (w 0xfcc0aa8ac31992 0x9403b802b0006 0x1f40bb824e80b7 0xfc40aa808318aa)) (q (w 0x9403b802b00b6 0xfc42d2405b8bde 0x24942f7800318f2 0x614012805b0336) (w 0x1e4202dc5e5004b 0x1de3eb89490c52 0x2a3a03ecac508a9 0x20e3cb87dd1baa))) (q (q (w 0xe4a0c2c5eb04f9 0x6141594199886e 0x119c57d8c38830b 0x70600184c6835f) (w 0x274c0ffcc5516fd 0x4fc36f424b81ae 0x133c1df847c849f 0x956095848e84a3)) (q (w 0x1ec428a83410131 0x9541c387b30bce 0x24cc10f8ae71316 0x274c06b899b006e) (w 0x177c3da879916fe 0x359c26787a707b6 0x2eb44038b7f0272 0x205c3d781fe8133)))) (q (q (q (w 0x298a0ffc7a70f32 0x170c306425582ea 0x1a7c18d87090d66 0x163428f86890e66) (w 0x183a13ec6890e1e 0x35f2147c31b0b0e 0x337429088290502 0x158c2de86270bf6)) (q (w 0x223438e8561065a 0x1e6c3d686ab1576 0x16f438a86270f4a 0x16f431385fc857b) (w 0xcb63dc86270b26 0xd7e313851f0bf5 0x18cc331893109a9 0x25cc3a68b3d0f4e))) (q (q (w 0x1ebc2678c2302e6 0x1e7a1c9c79b0f5a 0x1d3403089b3199a 0x13441c981550f32) (w 0x1dcc38b83050502 0xaf421484690856 0x1c8c2ac856306be 0x1a2455d888d0e1e)) (q (w 0x1c543d9832d08c2 0x1ee42de86090c4e 0xcb62308a92857b 0x1aea1afce030aa5) (w 0x145447781870896 0x61e313861f0d1e 0x1a0a1c9c23b0ed1 0xeb60ef8b65147e))))) (q (q (q (q (w 0x9721d7c5e30111 0x17c07a43b38bda 0x54c02a405f826e 0xf6c11d8a3480ab) (w 0x22d40d98d790eda 0xefe2f2884081eb 0x174a1f1ca6d099d 0x35a453743e787ae)) (q (w 0x28dc38c4429893a 0x179446b442b95ce 0x112e1168048886f 0x53401b8d77104d) (w 0x1a7a234c76d0f26 0x393c32644c79556 0x14de2638a9a89df 0x236472781530f6e))) (q (q (w 0x100427782291b02 0x9644a6453988d2 0x8a423484010a72 0x364443f425989de) (w 0x209c5ec882704b2 0x209a12cce4f006e 0x84c21544699b22 0x2344114879d0ab2)) (q (w 0x21fc1f886ff0092 0x1f64030876d08d2 0x209c72782591196 0xc0c7284259806e) (w 0x1c4c3b6899b11b2 0x96441388b513aa 0x393c01b86890d3e 0x2abc046849084b3)))) (q (q (q (w 0x10ae49586d901ee 0x11a656c8b9d180d 0x9aa29cc5db1885 0xf414180130596) (w 0x1c8406c80db0542 0x21b4491864f0d1e 0x1f6442080c51c9e 0x2a7c25a89b88027)) (q (w 0x1a2434f8e4f04b2 0x119c00940d98c4e 0x178406c88d68027 0x12ac45040d991a2) (w 0x20142e340db96d2 0x9ae17683211166 0x21645158ced1999 0x9ae12c851504d6))) (q (w 0x2d9442c80db1371 0x1ba4420872101d2 0x248c13588d70bca 0x187c34f870f0e46) (w 0x393c12c80370d12 0x1f64468860905d6 0x36606c8a211186 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1139547611097399503),(6,1026919682631073939),(7,657604719695413264),(9,1072129220748385844190901674009),(18,9150548944692199219335),(23,6752269527285920596103),(24,65289410679054060817121415),(27,129),(36,8590327840),(37,491552),(41,842269347316768798),(42,125358755258513),(43,1080943079432912926),(44,1558308699096408090),(45,963884132261617799),(47,7890565457472423925014783756255249),(50,16174874654),(58,193138595101796551330933850118),(59,86447051521488350125883479),(61,1638430),(62,1932092624492707862),(64,381),(65,708177872841491408119566884896),(67,29233222134318968871025431755596486039092079017994),(68,14362787926),(76,73450287294868146985639964),(77,103366643761299),(83,1049453076279640231),(85,98966516703378),(105,15503638614),(106,8670996659618042208395),(107,15369207841),(108,9335142504364023627837),(114,7969808679346279465096),(115,68727597850653),(121,576510784042254365),(122,616567285479871299420515344491),(124,174245343079359018887799839951105105870879),(127,122407096840672632358789126),(128,4722776342873476685846),(130,222849156487367541195838472198),(138,71032804604062505845080199),(145,842270998262947995),(147,16241983518),(151,238052857839648),(153,93700606493217123155705906),(154,16979722273),(155,1288047087694594070),(163,71032730812568866141888668),(176,91819019944070),(177,94018043199622),(178,98416089710726),(179,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,9298240006262598221958),(184,99515601338502),(185,125359023661201),(191,224308023312483),(194,56221839838157080735432850),(195,108203325476538537428312105),(198,7600743172038122463310),(200,10847144907794660253702),(202,788223404620783751),(204,7859263322892843270280),(206,1080966727188471920),(208,11806997197535364636704),(209,1035927981128999046),(212,1425454),(213,8389492795),(215,316949224232533275758226047001),(216,63228026216474),(217,1121521662279524497),(218,623996742093032377854448754856),(220,1135033560404377661),(221,846825949201222249091968204888),(223,119856431841313),(224,1035930730847658123),(228,117659959230487),(232,163425616307353245215308726278),(233,10994736874783114616842),(234,10994736881380184383498),(236,129204361732241),(240,1058470171138973835),(242,76473450479738993033724076),(243,70730646913613844503167147),(244,1053944578930204810),(245,963853886832238615),(246,424),(252,1414190210337841178),(255,85767141728284),(258,1116976276444995614),(261,1121528812326690992),(262,347),(268,104576326629737570555781146),(271,416),(272,130872677099391715593420822),(286,2271877479334687806636249575604240),(293,13892812833),(294,136349643374625),(295,5756041752418271371295),(296,1026935074988433549),(297,114363102093451),(298,131953543487632),(300,16241770610),(302,14362820694),(308,282280554095039643588122443794),(315,9003105586046356021395),(316,1089973376620331187),(317,1089971177462849682),(318,174245343505406001739179358949715225149474),(327,940931148645387675859636002876),(328,32438814507037),(330,16443654333),(343,68722698215453),(344,86744892187379471762055193),(348,576519582752784426),(349,1548320),(350,9150287690829002579996),(351,9187577554574280925337),(352,8855274888140710928435),(358,1135039612953878729),(361,86446239720617418101612566),(362,1139547611097399374),(378,117570471175457090184601610),(386,576524531696156754),(387,136904500273369),(388,2515266397298923014271456770277404),(392,139100771770541),(396,103367400792108542871592982),(398,21475328032),(401,175925887369248),(406,119305401213043),(419,12027664488512367419398),(424,8560329705973458714759),(425,127008023109834),(431,9298240006267967348906),(435,1139543211574272176),(438,8006792242784579420295),(441,8670996655769617293516),(447,8707921672962785812686),(450,145657470238016244339653328211612732047366),(453,1612416773058781222),(454,12175256455500821782538),(456,1139543212178473120),(457,1053921485226065969),(461,563016481592573981),(463,119860593516682),(464,8634062630277010899082),(468,1630361895557537869),(470,71031291804394381372506166),(471,16711598166),(473,15503671382),(474,111611974221965),(475,1695949),(476,7896138809287613046923),(477,9335151511563211866284),(479,136905438937142),(480,83568722632727),(483,129205166981166),(485,1504246261309063238),(486,7969961829224621981831),(489,114363102478407),(495,123314603015258981840576578),(496,911196409776455571236798726174),(497,125358285906080),(498,7018293144695921571928420030791706),(499,626470808782878218962748358817),(500,129206509478033),(502,931007081019862647212843343902),(506,36574249186331140179812377),(507,125358554357905),(508,63779392733266),(509,132506453762257),(510,13490135185),(511,1085494517279613073),(515,125359024046237),(516,2332724719933924086383570313297926),(521,1135039063265132746),(522,846853145309220564801958363154),(525,6369256027706776000641441565368346),(529,119861130453138),(530,8929210537655118545042),(532,1121528813669015712),(533,4722776351119813894163),(534,921139219441970303187357696050),(536,916151799441142539984130727986),(538,1103514964244193426),(539,133053188866162),(544,111230030661413576745861137),(547,626472622171585122908977684688),(548,13356005721448724906026),(549,70371898630176),(550,1711436585461702685),(551,1666464917665529957),(552,886401642377635721902182555727),(553,1540279456911474758),(554,1540279456911474710),(555,1540279456911376406),(556,1540278906820018198),(564,626472622208528154499984244880),(568,68916704763853643288092819),(569,139103523512535),(572,9335034373986998501454),(573,1121525515134116047),(574,125358889861273),(575,9187564045425471774925),(581,190221619183690),(582,1396214296614461471),(583,190221619118106),(584,1558295504352788506),(586,4722852930459380867114),(593,139103523528904),(594,1053928081825472543),(595,9335079442423026933899),(603,981886983817388059),(604,139103523373213),(606,856757874586221213928269291551),(607,1558304301049831450),(608,7505115550092362133623752429551632),(609,316947410622438421332469669935),(610,856727655831627959765636988954),(611,321),(613,9187568547373214269601),(618,194620672491619),(619,194621209395299),(620,16242262243),(622,15705358563),(623,1859799),(624,10884029392041627942946),(631,16241279024),(639,8633923006042299809964),(646,124807925784691),(653,4722636729085937795097),(657,13282160193960348811304),(658,13282196226605859799080),(659,15201202598604197003296),(661,432),(664,1121528812326477993),(666,170427993694230),(667,8388870173),(668,788212956978479136),(670,1117024664621220008),(672,1032480683002443316612723073106),(678,576490992228941846),(680,4908922549543367785345734207529010),(690,14905473674646081077292),(691,1441249196128043040),(692,13429788193594314162220),(694,72846451628441024945823924),(695,139104395911375),(696,136355616964813),(700,9187564032779745624237),(701,73148867591322213893497014),(702,15705137307),(703,931007081019916751987667042416),(704,138554371817644),(705,623994324019996184319509495980),(708,65288746528717261354746001),(717,76171219020335034714685615),(729,8966135548799899549850),(740,139104933028081),(741,1441271740009513050),(743,38689574294820702671994959),(746,1053969871657287846),(748,1117027414004367540),(749,11879317536),(750,15906717885),(768,12618117929806504124441),(770,4722758326275943948314),(779,76171182131347188388020378),(782,32040297801453765893636102),(783,3539072),(786,9298249016216269037656),(788,1288077324264357913),(790,14351864145614343323654),(792,14499438098204019736582),(793,14315123789751604543522),(794,2312442300355490579888528234397714),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,8053899350),(799,3449143),(800,3481969),(801,3514655),(802,3547451),(803,1135043453391888414),(804,626472622208523650349258973356),(806,393248),(809,3416349),(810,3383583),(811,74962403921718345767469234),(812,1026934525232619665),(813,963869287847886934),(814,4612167953620597465117),(815,14499591230488700059682),(818,4722884429816101527578),(819,981886983817740319),(820,11031603344631304355874),(823,14647165200672710262850),(826,1035927981598490667),(827,3481903),(828,11409866798),(829,3547439),(830,9298240006267967594703),(831,175930249535536),(832,16980181180),(834,3383607),(835,1932092074401251350),(836,3383424),(837,8486322025807343845510),(839,3547447),(840,1085497266461548689),(841,3416379),(842,491568),(843,4722632218339484868634),(844,1711436585998639164),(845,1135037413930401981),(846,80273610948638),(849,62126433763345),(850,1085497268072161425),(851,3547457),(852,1035908187906162790),(853,3440768),(855,1089951383434608754),(861,70376865202264),(862,576508584750628889),(863,2028466291749516060052333485178886),(864,3187027),(867,70374851756058),(869,16174932166),(871,2029313002488157388822),(873,3383643),(874,14295892128),(875,563013732679901244),(876,3514715),(877,428),(878,1080944184179867760),(880,1116972981198831736),(882,307042983687456028022492430370),(883,13429788193594314154028),(885,247610677356250354299502420008),(886,2535600817311215543840439949131810),(887,927827290380050463),(888,108505815239912319534039088),(890,277330306866150144393750085666),(891,136905372541104),(894,3416427),(896,1139540460647653546),(897,1139547053219913757),(900,15089999657227509891106),(902,1053922586415644778),(904,1139547610224918688),(905,8590426144),(907,576524531696025650),(909,85771570913311),(910,3449203),(912,10551929453568162258970),(914,16980181020),(915,1558295504352665631),(916,4722884455656772526159),(917,113259898847265),(918,856757873700759480692629520406),(919,8634058125577939419307),(922,1121499673859096746),(923,4722762847470307696671),(924,68723436552224),(925,3357676734178849406998),(926,1859767),(927,4026925088),(929,86445058993852977741291542),(930,13577348635934796931113),(931,38689869442725882091987023),(932,13893214406),(937,576493741612023834),(938,12618090908207934595091),(956,810742502202212376),(957,6936818045462168944774),(974,1085497266461343889),(980,4722830402015615115286),(991,122408203798455938494070850),(992,1058448728716075162),(1007,1139544312226742453),(1008,80273610948654),(1010,819735405792378934),(1012,707150362641645626),(1014,927821796849270862),(1016,1135006073687965820),(1018,981883686357368922),(1021,9335137998015014060238),(1023,238048294338592),(1025,63144820480378256494269469948987801634),(1027,119857237147681),(1029,623996742093032377856596500680),(1031,500184299868763656465291255862),(1033,14362001441),(1036,420),(1037,96722921064774441531342872),(1038,1139543212648136873),(1039,1121528813668532381),(1040,238047958712342),(1041,1085495068847710408),(1042,927827290380279867),(1044,2535600816102142132265419658395682),(1045,113261911916591),(1049,343),(1061,75264524660114467851730974),(1090,59487983428382150590640564383324520527),(1093,510086307623607940697446146074),(1094,68727597850732),(1108,129205167063086),(1118,124528251687765581783891993),(1134,1085496716705767594),(1135,196819561537603),(1136,196819561537571),(1137,15302598865),(1138,13893189713),(1139,13893189833),(1140,129207314809039),(1141,9335169526511544410281),(1142,2629919),(1143,1396172513025007638),(1144,70372771102752),(1146,1080992561818869790),(1147,1085496717980852429),(1148,3449209),(1149,1441222253462413341),(1150,131951865233441),(1152,2170465435547780508135207559380998),(1153,104580717121460299104469008),(1154,1035945575932575878),(1155,70376865300568),(1156,2028466290842674116885172300431366),(1157,68727597858920),(1158,3383611),(1159,1396179110363324438),(1160,3481959),(1161,4722884455657577693222),(1162,842273747042099354),(1163,132506453254297),(1164,1058466323385409671),(1165,109412398870107956041179215),(1166,1441220608355901472),(1167,563012083009781840),(1168,544997684231667760),(1169,3547423),(1170,129205167055014),(1171,11142297321521979711530),(1173,3506304),(1174,70372435574806),(1175,1080949679992578107),(1177,1116978477548183583),(1178,4722848401019082498074),(1179,1094477525801844870),(1180,13893157009),(1181,1026919683100868776),(1182,14315123789751940145186),(1183,68722698223645),(1184,33067857343278268256500813882572209388418291269666),(1185,132503701938349),(1186,2629947),(1187,1139543212648366288),(1188,8855419042361449373723),(1189,1139543212648317130),(1190,132505648357536),(1191,1139513522008596634),(1192,100065222246433),(1193,17594266632214),(1194,3481935),(1195,132505648308384),(1196,3514703),(1197,4612203964823819780118),(1198,113259361976353),(1199,4612208486017445126173),(1200,37781108803955435071840278),(1201,1134987379708313724),(1202,125359024120015),(1203,139103523446991),(1204,139104395845792),(1205,8120565792),(1206,139103523512473),(1207,1139536063943147673),(1208,16980410568),(1209,125358554357967),(1211,58830449360938),(1212,931042135330241528719900909616),(1213,1441248099435544608),(1214,3449175),(1215,1292580927314640918),(1216,2547999),(1217,4722884455657577725994),(1218,3416445),(1219,487304290122605574901487157182466651111458),(1220,139104396017873),(1221,3416411),(1222,7896057746692873887830),(1223,371),(1224,481918149437308975),(1225,9335169526511208628397),(1226,16175112241),(1227,118211460325577),(1228,4722884429266077171738),(1229,139103522988177),(1230,981863889644036127),(1231,1139547611097038878),(1232,1441222253462421533),(1233,1117026307914604575),(1235,65289927079803932852248712),(1236,1139543212648112304),(1237,1441222257086529583),(1238,16174932128),(1239,8486484121853924925523),(1240,8043600154838469697559),(1241,138550948626493),(1242,1085494515534741673),(1243,1035930179346415677),(1244,1089973374874959933),(1245,15302459549),(1246,886440030384621480387759759390),(1247,13208413754460270542886),(1250,1053905541636317214),(1251,13577380161132188794927),(1252,102816149790859),(1253,9150670557827942449320),(1254,846779546565255338),(1255,132505715417264),(1256,127007553347719),(1257,10470228001),(1259,596758434119240261596547211430),(1260,11745411121),(1261,1089987120515678387),(1262,8486479672687237652614),(1263,118211460325511),(1265,68727261855776),(1266,8486484158686758821927),(1267,13825851536),(1268,3039543),(1269,13577366650333038239821),(1270,131949046661206),(1271,1139535512979595432),(1272,7651246166),(1273,102816753819802),(1274,138548934582302),(1275,1855551774073806877),(1277,76473745654670720771915854),(1278,8633918497494601515146),(1279,2028404386284037923462673126735878),(1280,16616688732438838410733783526651543558),(1282,1134992876326101023),(1283,3416435),(1285,13651153631026661179442),(1286,1053944579131490442),(1287,7583686688),(1288,70377133269040),(1289,56826413180695670279594071),(1290,1085497817961980074),(1291,1085492868750647503),(1292,8486322008206566809616),(1293,118211325395022),(1294,2312442300355490579888528234397719),(1295,13208332681418425950255),(1296,16242229475),(1297,129207784136843),(1298,129207314800838),(1299,1139543212648317098),(1300,1693419988130340967),(1302,226507985649696),(1303,8892357580804968546473),(1304,13651108582383788974135),(1306,563012083009585200),(1307,3481963),(1308,56826413180662129604419606),(1309,103915594293418),(1310,12685009069),(1311,11745444009),(1312,96218408771723),(1313,11585073225236054728730),(1314,891425031574052344718489354278),(1315,132505044328583),(1316,38688983800832165461352473),(1317,846779546028187787),(1318,9298086821201158496334),(1319,1026941126060925088),(1320,1058466323049865370),(1322,131951059410991),(1323,1711436585461702716),(1324,15503843529),(1325,13577366650333239574575),(1326,3449191),(1327,2596430713752214895134958768373792),(1328,68916298818366239090589844),(1330,129205167054897),(1331,9150670557827942711496),(1332,125358889951436),(1333,136904500256972),(1335,15302615240),(1336,66528037625944),(1337,2312442301262406305528384630046738),(1338,9150548945243297022104),(1339,576522881958805552),(1340,132506453704913),(1341,14497194144),(1342,1117010369090683032),(1343,1094477526070542490),(1344,120410483581133),(1345,8929070911221921120426),(1346,8671005645374336917638),(1347,14905419600110645796898),(1348,819734300642893855),(1349,819750799357165599),(1350,120410617782426),(1351,10551929440923711389721),(1352,73450656103665879947215002),(1353,68727597850712),(1354,102816485294234),(1355,86441553801710807428620317),(1356,8634112156672665083962),(1357,175930249314333),(1358,13356005721448725102666),(1359,11806974655902627397664),(1360,1504317179809054790),(1361,12765628834200219279389),(1362,1135039612953886928),(1363,10551803340134145040406),(1364,708163969013839111175342243872),(1365,413),(1366,1139539913509298381),(1367,576478346570055702),(1368,10551785325185745502233),(1369,3209981194294905790490),(1370,13208413754460270772294),(1371,626470808782878213465190285513),(1372,3408000),(1373,68727597850684),(1374,70377133736044),(1375,9298244509318241714380),(1376,8634112154473641828406),(1377,16174932170),(1378,3514711),(1379,9298244509318174343337),(1380,129207046324394),(1381,1026941125456904346),(1382,14698537165),(1383,576493191252230170),(1384,9335146978822566682758),(1385,113813010128967),(1386,6899875013319594303622),(1387,129206576603341),(1389,1026939473034977425),(1390,97315167920157),(1391,1058470170803470504),(1392,14497218593),(1393,1558295503815794719),(1394,131951059927073),(1395,3473536),(1396,132506923425997),(1397,7302553858654636807934968194465862),(1398,11879260192),(1399,1396163716932059167),(1400,132502896582791),(1401,8707921672962785788108),(1402,576493741612089370),(1403,66528037167136),(1404,819754099772031030),(1406,4464621029226359152672),(1407,927841588460568607),(1408,1085453831523016735),(1409,132502896590993),(1410,1026919682832433320),(1412,9335174029561348718773),(1413,118761148588177),(1414,118211459940505),(1415,1121522762797891718),(1416,36574249204354882658869273),(1417,132505111232621),(1418,117111881179281),(1419,8892389113699277168815),(1420,1040445877025063113),(1421,1612416773058781282),(1422,15089945614031377539106),(1423,9298240006267967471818),(1424,1135020364116910111),(1425,13208413748962376736809),(1426,12765556771658043711519),(1427,4381495706021261461097490666356870),(1428,1022419930287661190),(1429,1396179110094872614),(1430,175930249535520),(1431,7600900817820719300686),(1432,16175112399),(1433,1558295504352436253),(1434,842269349062525062),(1435,128108608487631),(1436,103366643630131),(1439,14020088512500852465771),(1440,8486186851289478258711),(1441,132506990485703),(1442,132506990485680),(1443,15638061257),(1444,222108463186019),(1445,1085496717980950733),(1447,13318999609771288756258),(1448,8929066404872709161106),(1449,1139543212648243401),(1450,1139543212379898032),(1451,927827288299659292),(1453,1441220607819079721),(1454,9298194903193631940710),(1456,8855473083357954695207),(1457,9298244509318241714379),(1458,1058449279075868826),(1459,8892357563211104788655),(1460,86441553801713007995387935),(1461,1135039612953682121),(1462,132505044304017),(1463,7505090787060779112545627602010162),(1464,1067478470241149130),(1465,626472622208523650349258932396),(1466,114363102470279),(1467,12618090910408166268950),(1468,12618090910408166268998),(1470,1085495618804785327),(1471,10470162465),(1472,3357699279667662995478),(1473,1035927981598785670),(1474,109413152407687),(1475,911200040096166672032875282462),(1476,131944684052510),(1477,132502896558225),(1478,6937153602761000305435512970862614),(1479,1053962173465280650),(1480,71032730812578761746538634),(1481,1094478076094660755),(1482,125358889476249),(1483,48384350666774),(1485,1080977165501472815),(1487,11745443879),(1488,1085480771773603887),(1489,13651113095330338922551),(1490,1085481323207401670),(1491,1103514961828012178),(1492,911198831170329092483483123760),(1493,9335169526511208620205),(1494,132505647939617),(1495,12617969311017995788313),(1496,98416425255046),(1497,70730646787499311108415622),(1498,1396146124410445865),(1499,3367548648892260790728930442054176270729756678),(1500,8929066404873044705419),(1501,96217066455174),(1502,1058470171944542378),(1503,1139543208419590174),(1505,1058471270986408071),(1506,576487143736950822),(1507,1396179110363324454),(1508,29922832695026112912244742),(1509,70730646931628243616350342),(1510,188030850195478),(1511,1035945575932190859),(1513,125354862911633),(1514,1026939476189118621),(1517,1058472370632253579),(1518,1049465171377447046),(1519,9298276038911934242894),(1520,132506654728361),(1521,1121528814205796553),(1522,129207784546474),(1523,131948912173073),(1524,9664323631),(1525,13825605679),(1526,12617969311018801094687),(1527,927843788289327131),(1528,1080966175620202523),(1529,1085496717980688557),(1530,133054732320785),(1531,76170370389031857075880091),(1532,68723436568618),(1533,1089970077414260850),(1534,8412539555311223431340),(1535,401447),(1536,851283145722814619),(1537,16242073755),(1538,98967590600734),(1539,9335169527061702738093),(1540,9335169527061367193780),(1541,62126433886240),(1542,9298244509318241452204),(1543,102816082665626),(1544,102816753819818),(1545,101716571013289),(1547,9335142475223409205418),(1548,837765749569536138),(1549,1085495068847669424),(1550,136904500256925),(1551,103366957998188231465033759),(1554,1085495067505189009),(1556,96768768680071),(1557,127005338452103),(1559,1058470170803527855),(1560,1058448728514551943),(1561,138553096478876),(1564,175929444130848),(1565,34456821090472030252621851),(1568,127005405601927),(1570,1085496717980590253),(1571,130304208887976),(1572,13577348635934797389872),(1574,1085466478122246174),(1576,1441214007192444960),(1577,11806479219253095694365),(1578,125358218354833),(1579,886440030384621484793053626398),(1580,13355929156955920621615),(1581,13893189777),(1583,1139544862318485692),(1584,9150422813659485626426),(1585,83568655515672),(1586,9150548930945954291766),(1587,1117024664621293736),(1588,623996742093032377855321178280),(1589,9298212975317508284491),(1590,8633913996085943459883),(1591,941344690761965702),(1592,132504641339545),(1593,16174948399),(1594,15503081502),(1595,15637799081),(1596,1053962173465305226),(1597,9298280541963685331113),(1598,6936818041062713122950),(1599,8120492064),(1601,1441222252254461969),(1602,981897980947316763),(1603,113648177664733993184927774),(1604,1080994218401956011),(1606,13208386729564038815782),(1607,1058471271456170138),(1608,130305752514731),(1610,623996742093032377854448730280),(1611,8633913992795529773191),(1612,11812593703),(1613,16175112368),(1614,9298194954321929101383),(1615,614091105974070521880817033383),(1616,70730646931632093517660294),(1617,131951059410974),(1618,9298276032309361516649),(1620,131953677172822),(1622,114363102445643),(1623,129207314800841),(1625,9150675058121249792105),(1626,9150639029324163661929),(1627,132505044082827),(1628,1116991675178483832),(1629,9298122849998177460310),(1630,517946396431958042),(1631,13355924648408021327914),(1632,1035945026109628550),(1633,981870491076845706),(1634,1058442681200779430),(1635,914334090999971996),(1637,76171477310752275358351477),(1638,1062978719843836079),(1639,124806650757288),(1640,8412557571359201657000),(1641,1026919682631073959),(1642,9298249016208954138736),(1643,950362888018804883),(1644,8043694750228364476572),(1646,13872528070710125273191),(1647,1035927976699158551),(1648,1540347076943732758),(1650,100617126535303),(1651,61147023406922231373257586619848196130),(1652,103367622207080622914215958),(1653,7505115550093248009750285254524978),(1657,120410617364555),(1658,11585257889863207108638),(1659,132506722099376),(1660,1035941169831927838),(1661,8375664084311025746090),(1662,1139513522210095258),(1663,986404330831208646),(1664,108202661326189092844003375),(1665,1053941280395296874),(1667,1026919682631098536),(1668,927840490828922958),(1669,8486430115490425069607),(1671,1035945575932575883),(1672,8486484121854260568154),(1673,85768014356507),(1675,11677196305),(1676,963872585039691799),(1677,1139514622124163105),(1678,16979787809),(1679,810742502202146832),(1680,1035926881885814886),(1682,9150620988537844391975),(1684,136349106503727),(1685,1085495067438088337),(1686,1094476967924981783),(1687,8634058125025498710151),(1688,1396163716931960863),(1689,129205167055017),(1692,708171223601909577270332014624),(1693,9298240006267967332527),(1694,777516413555760094553181634604),(1696,11807051242930184871984),(1699,72543223806133317556904076),(1700,126454038577185),(1704,747805852612901954708832616486),(1705,1085496717511073962),(1706,71031291808897980798419078),(1707,70730646931628243549544618),(1708,10847144907794660253719),(1712,1914089222441812010),(1713,132506923524303),(1715,118761148645521),(1717,1067482318263410859),(1718,96768768688167),(1721,1121521665501135008),(1722,1121521665433665693),(1723,70371898556433),(1724,1121521665500774557),(1725,4125806661722910743014263376384913609589063714),(1726,549957784193497929607120731413282958934050),(1727,14942159963120948469778),(1729,1825612478804273427332050008104978),(1730,131951059927087),(1731,12765664862997775114269),(1732,1117005965338992671),(1734,1121528812259319953),(1735,599233709255209296722970951818),(1737,27505091709235301881978902),(1739,68916815340722098231640220),(1741,927843787483856927),(1744,8855419025868774957083),(1745,132505111232672),(1747,927843781712404511),(1748,8043744286519219970071),(1749,119857237680263),(1751,959354691829022856),(1752,13208332681419566997542),(1753,851283145185796126),(1754,9298240005716868702286),(1756,810742502202245148),(1757,1080962878159519856),(1758,111829881506892948957519927),(1759,9298244509318241558704),(1760,139102919393461),(1762,108203104088588605979025455),(1763,126450682945583),(1764,931005871798895159291025457210),(1765,131955220676655),(1766,8855491099955487432747),(1767,138548129792079),(1768,119857236893723),(1769,1035941170838364191),(1770,9298140900131283918875),(1772,11812552750),(1773,1058470170803527819),(1775,1103514962096447634),(1779,1117005966950203423),(1784,9150548945242827260056),(1785,9150548933144977547322),(1786,9298244509318241714383),(1789,1080949682677350433),(1790,1026941122302386321),(1794,842273747645841542),(1795,1035907085978165279),(1796,1080977167783026705),(1797,11812519982),(1798,15052930516600733884422),(1799,1080943082922958879),(1801,11584825526706189361181),(1802,11585118260681968443421),(1804,1360149213027319846),(1806,12483747926),(1809,8671005662968670707846),(1810,203417369329699),(1811,1085468127255675049),(1812,1085492868750631110),(1813,7416487435122425118868),(1814,12766200854575619227674),(1815,109412029908202684592807978),(1816,132505043869767),(1820,11677589535),(1821,3357640720776872411165),(1823,1049465170840576134),(1825,1135040157474242621),(1830,309521583996802971465259900962),(1831,16241279009),(1835,4722848400468722704410),(1837,1139537714620268751),(1840,12765664862997775466522),(1841,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d455782cb0541 0x254a06dc61f0d1e 0x1f6407480ad1c9e 0xa0e4e4825884d7) (w 0x95c15582a51081 0x23c2155c181015a 0x89c15582df05d6 0x187c34782830452)) (q (w 0x9ac01b825903ba 0x393c389426b9c9e 0xdc12c8c7d05d6 0x25e13586af012e) (w 0x9ae4368c3b026d 0x25c01b853904b1 0x142c62240979c9e 0xaae2338bae8507))) (q (q (w 0x25c216fca6511e1 0x2d1434045399352 0x158e65985908a77 0x2b3a2b9c0370ea5) (w 0xc4460b4593806e 0x337446b45a583ae 0x23e42f788c30bca 0x16141dd85bb0d56)) (q (w 0x2d413582a08b57 0x16942d5884114be 0x26e417882fb0fb2 0x266c25a87930f6e) (w 0x8ec31f86430eda 0x36402486ab1256 0x96445a88b3100a 0x9ae175862b0b0a)))) (q (q (q (w 0x16ae20780bd0e59 0x16be1ec8051171d 0xd74482805118f1 0x170e596885880a3) (w 0x171e7278259153e 0x29e2cf80a70449 0x27c22e9c34b1749 0xb2c49645f989ea)) (q (w 0x183e01b8aaf0e26 0x2104062853512d5 0x187c34785f91c9e 0x178446b85ef006e) (w 0x26ec72145358fb2 0x393c38988b512e2 0xfbc5fa45f9806e 0x184c2b38b128c57))) (q (q (w 0x224400988d68c5f 0x1edc02a815301ea 0x1c4c13588d91536 0x393c45a83fd0f26) (w 0x187c2fc88cb0536 0x122009c6890d3e 0x393c009876d0476 0x300c66b84268027)) (q (w 0xdbc2f9845f093e 0x167c4e786f7012e 0x1c4c11482eb1372 0xa6c29a8e4f0092) (w 0xcc400988d114f2 0x25e25a88b50bf2 0x235c4b582290369 0x25c55f852f0a66))))) (q (q (q (q (w 0x22d400988d114f2 0xcbc29a8e4f04b2 0x4e01b85f90662 0x25e4a3836f07cd) (w 0x8a446c853901b1 0x1a7c38980490b8e 0x393c45a80370d12 0x179453340138026)) (q (w 0x299a024c56b012e 0xfbc2cc85e5168e 0x25e00988410a6a 0x36672784610a4d) (w 0x1cbc5fd89cd1371 0xdbc60d82450ace 0x12b430c84b507ae 0x15d42bb849f12e2))) (q (q (w 0x124344869f012e 0x393c45a83ef12d2 0x210412c80370a6a 0x153c64440978026) (w 0x8ec3b68c5b0446 0x179446b8c490452 0x1a2438782590962 0x14d4461809711a2)) (q (w 0x15640098841006e 0x393c4dc812e81eb 0x89a097c0370c3e 0x15f448a41b580a2) (w 0xf541eb8051036a 0x17c40978ccd004a 0x3d425a849f0bca 0x210429a82591442)))) (q (q (q (w 0x17942b140258026 0xf6c1f8876d0476 0x2344344870f004a 0x210401b8535012e) (w 0x9ac38940258026 0xefa028c0371c9e 0x15d453340978026 0x2a8c3ec40f5865e)) (q (w 0x21fc51087fb1196 0x1edc36c8535004a 0x9624f88a1096a 0x24ac012805111a1) (w 0x189446b4025806e 0x25c29a8461004a 0x1a2404b88d701b2 0x14645a88e3006e))) (q (q (w 0x366200862b0ed9 0x4be00985f11081 0x9446c8e4f0c5d 0xdc34487330d3e) (w 0x22f421b41b581b2 0xc0c3db89170f26 0x3640978891036a 0xdc72788b50d12)) (q (w 0x9446c80131082 0x54c22687b68027 0x32cc48f83db099e 0x96469d88cb012e) (w 0x14401288d91442 0xdc29a86890e66 0x2344277823b0eda 0x236472785c30026)))))) (q (q (q (q (q (w 0xdc344869f004a 0x962338b968027 0x19bc12f840b0b61 0x1b9438287070c5a) (w 0x7dc0d685870ad2 0x2f141b280410032 0x281c5738911191a 0x134c15c83ab1572)) (q (w 0x25e082813680a3 0x1b5a06cc2f91575 0x118435d41058b7a 0x1e543c885150c4e) (w 0x4be2f6878d08ea 0x29e423a85ed088d 0x4be3c5846f025e 0x1e543cb8621120d))) (q (q (w 0x6d623a812f08c2 0x16f40fbc5e90025 0x4bc3cb81b504b3 0x1e52097c4750f2a) (w 0x4e457641b584b2 0x1dcc4dd8957168a 0x183430885590606 0x1e5c310812f0f16)) (q (w 0x18840da86890e66 0x4be2f187970f2a 0x1e3c1068aa30ee9 0x25c453c8783156e) (w 0x1dcc2f4849f0f0e 0x265c097878b096a 0x1e2c0978a7912e2 0x4a097c12f095a)))) (q (q (q (w 0x10fc2f48c6304c6 0x1dcc25a8796836b 0xdc33282f105e6 0x346c58e831e84b3) (w 0x11b41dd86d105d6 0x13ec0d483630b4a 0x1ddc3c784d31b8a 0x244453885150f12)) (q (w 0x16ec30f86a715ce 0x16f43cb85bf0b82 0x318c35588f919ba 0x17b43c68037087e) (w 0x178c3ca812f0f22 0x4d212fc5e90026 0x97c40d89d300aa 0x1a9c66e85bd0f2e))) (q (q (w 0x1e2c355861f11f2 0x1e542f48013006e 0x1e442f6878d0bc6 0x127c3cb412f825e) (w 0x3f40948b2d0f0e 0x1a2412c892d0d3e 0x4c097877f036a 0xdc21f85e918c6)) (q (w 0x51439c41298eea 0x134c48d412f8476 0x188c17c8af4826b 0x2d4c21c8484836b) (w 0x97e10684be84b3 0x4a135c5e70025 0x844167431f8bbe 0x3e21b7c263178e))))) (q (q (q (q (w 0x2e441f40f98396 0x119c45143bf8f22 0x115c22c840d0f0e 0x4a605a812887cf) (w 0x8401c440b8392 0x8622f80e31c56 0x17ca01cc4d30025 0x4a40f544378b46)) (q (w 0x17a401c82b88253 0x23140e181df119a 0xdc1aa83d90702 0x1f6c4998a2c8073) (w 0xc5c7810f0d12 0x234a0f5c03706aa 0x33342ac859514ee 0x88c11484df03d6))) (q (q (w 0xd541eb83db0072 0x15f41ec4039806e 0x289408c41eb86aa 0xd54002800303d6) (w 0xbac16f40398072 0x2e0a08cc0370136 0x2400281191796 0x1dba08cc4f50222)) (q (w 0x4ec09e87950cb2 0x4ee3dc88b90272 0x46608387db0232 0x224c0f5c6051085) (w 0x46446285ed0bde 0x3a408387db0276 0x3143674119806e 0x4ec11388430302)))) (q (q (q (w 0x1f6c08583b91126 0x3a461586e10bda 0x1b8402d81ea8573 0xae4074843f179e) (w 0x30bc46641eb806e 0xcf40098a211226 0x89c1ec85eb0302 0xdc462804f0382)) (q (w 0xe40f58892809f 0xe615c804f0dc2 0x32e2027c68f0a55 0x28ec65c41eb947a) (w 0x28fc08c809b152a 0x2a540f582e48233 0x4ec01c41eb947e 0x28fc1018cb90616))) (q (q (w 0xe215cc1190446 0x37412642df8232 0x292c3708023003e 0xa2416f81390276) (w 0x89c51f8cb9050a 0x4640f582b905c2 0x1dbc0a280388277 0x7ac111813b047e)) (q (w 0x193201cc7db0232 0x4e46fe41199946 0x4ee4e98b7f01ae 0x17a4409813f0131) (w 0x2dfc06b89d302e6 0x147c23286ba8133 0x1a2434f87331006 0x1f6c4cd87dd0606))))))) (q (q (q (q (q (q (w 0x1f3c3e387bd0fae 0x17a440980990f32 0x177c4e98b7f01ae 0x120403d4099806e) (w 0x1aea0f5c9d30132 0x9f2111c0370a3e 0x25e448385210c16 0x1c3c35588f9062e)) (q (w 0xc6a15cc0370d12 0xae440142df806e 0x1a2434f87330446 0x23f43cd87a50f5a) (w 0x28141d38037027e 0x7ac499899b08fa 0x2dfc06b809908c2 0x1ea04cc5df13a6))) (q (q (w 0xae609c81eb98e2 0x6a218dc09913a6 0x167462a824716ae 0x4fc5d6847d077a) (w 0x10044e980d70636 0x1d9a04ccb7f0132 0x19fc3e2431b828a 0xdc4d543a78fba)) (q (w 0x1d3c0a1874a877b 0x5340a28774888f 0x4bc426414d888e 0x111e65a88c8825f) (w 0xc12236c5eb0111 0xc1601b840d0b7a 0x11be07e82f305a1 0x121601b85611579)))) (q (q (q (w 0x124607d83890921 0x3312277c0f70b55 0x85c2a6451f8482 0x149e01b899904c6) (w 0x4a299c0c5075d 0x9c400945358bd6 0x15362e8801284e3 0x4a2b0c5b90025)) (q (w 0x168c2ec44db89b6 0x159e49b80128ac7 0x4a26cc5a309b1 0xdc19045698b6a) (w 0x9ee2d1827a8643 0x4a213c5a3084d 0xdc2fe45758b9a 0x16ae01b85fe8afb))) (q (q (w 0x4a2dac0370bf5 0x168c21044198832 0x107e20f80128843 0x163a2dbc5b70025) (w 0xdc2c5458f806e 0x16e601b86128b17 0x18422c6c0370b19 0x9d400945c3806e)) (q (w 0x9e62d1827884eb 0x28822c8c0370b21 0xdc49645c78b46 0x174601b86bc8b9b) (w 0x241a2ecc0370e6d 0xdc3a345df806e 0x17a62d18bb88bcf 0x300a14ac5a30529))))) (q (q (q (q (w 0xdc48945eb8b46 0x17e65c980128be7 0x301a13bc2770025 0x168c66a45fb8b46) (w 0x17fe2d18cca8bfb 0x132a302c5a31811 0x168c5b944cb8b46 0x184669680128c1b)) (q (w 0x260a309c03715e9 0xdc5e2461f806e 0x188e01b8c828c43 0x3722261c0370985) (w 0xdc3324627806e 0x15fe2d1857e8c57 0x33aa312c5a30c49 0xdc35d462f8b46))) (q (q (w 0x150601b85408c9f 0x40232cc0371aed 0xdc28d4101806e 0x198601b897a8a37) (w 0x4a110c0370441 0xdc36346639522 0x19be2d18bde8ccb 0x363a341ca7f0025)) (q (w 0x168c54146898b46 0x195e32b80128d57 0x23ea356c5a3174d 0xdc52446af806e) (w 0x1ace01b89a08d63 0x1ea2043c037010d 0xdc39446bb806e 0x125601b84948d7b)))) (q (q (q (w 0x1312363c037153d 0xdc2e744c58b46 0x15ee2d1857a8b9f 0xf82367c5a316dd) (w 0xdc5c343e1806e 0x1b5e2d18b508da3 0x4a36fc0370e2d 0x168c21a45b38b66)) (q (w 0x1b862d18c16886b 0x222a212c5a30849 0x2b4400946e5806e 0x3ce01b80f28dd3) (w 0x395a37dc0371471 0xdc64346ff806e 0x49e2d181268e0b 0x176a383c0371425))) (q (q (w 0xdc22545db806e 0x6be01b81ae8897 0x2842389c0371269 0x168c2344715806e) (w 0x168c01b855088d3 0x113e2d1844e8aa3 0xfb20ddc5a30375 0xdc14743ed806e)) (q (w 0x1c5e01b89c6851f 0x377a13ec03704f9 0x168c4ed47198b46 0x1cb64d180128e53) (w 0x36a34bc0370d2d 0xdc21540db806e 0x1bc601b86f08857 0x1222d2c5a30b49)))))) (q (q (q (q (q (w 0xdc02840498b46 0xde01b80f880a3 0x4a07cc5a30c91 0x26400945a38fbe) (w 0x4e23680128133 0xb92236c92f10ad 0x16d2324c5f9166a 0x1a14487472f8b7a)) (q (w 0x98c2e647318d3e 0x1d0624a88308e6f 0x1d1e0f684d31ac1 0x151a3a5c87910f6) (w 0x7b451b84951a22 0x1d063a0883c8ea7 0x1db642a85f310a5 0x20b23bbc5151919))) (q (q (w 0x1e0642a88531b8a 0x1bfa3c2c737107d 0x16ec2ef46ff84c6 0xac454746578cae) (w 0x117c2f581f68563 0x11ce41c84728bd7 0x210c23980e71089 0x25da239c7a108ea)) (q (w 0x20e44b644758386 0x1b6c5628b770392 0x11cc41a808908c2 0x52454d4473893e) (w 0x1df4555869f0f42 0x1e2623988450906 0x21143c48a931085 0x210a239c46108e6)))) (q (q (q (w 0x11cc41c832d183a 0xcb425a8844865b 0x20cc5bb432d88e6 0x1df40a187c288e7) (w 0x1e3e11486948f13 0x1e4e3d0813f0f85 0xcd619a843d14c1 0x25443c9883917a5)) (q (w 0x3ec043443d8f12 0x20dc05b8467151e 0x210c21e882f0fc6 0x3ee123820a810f) (w 0x1f0a105c15315b5 0x192c34f877d010e 0x22436d86431556 0x1f0c0e48100810f))) (q (q (w 0x21c41a464b887a 0x2f4c02a81b30942 0x2e3a043c1531072 0x115c135833d0382) (w 0x1b6c2398ac51516 0x3a41d64789890e 0x1e2421e89531516 0x1f0c0e4864b105a)) (q (w 0xeb66328089010e 0x2aac34f843d1659 0x128441a464b908a 0x192c41643ad875a) (w 0x26ec1f589968c97 0x2bfa1d6c839075a 0x35d457f43eb810e 0x1e263e18839010e))))) (q (q (q (q (w 0x20e42208bd51061 0x20fc55585150e1e 0x110404387568883 0x20ec19687891086) (w 0x1d5c11d83208883 0x2aac34f844102a6 0x20c2220c83f087a 0x1e263e180631586)) (q (w 0x2d9404489970739 0x2b8c245882d081a 0x20443c488350702 0x1f0c36d80610db2) (w 0x133408f81250eae 0x20e44dd84b30942 0x2bfa08fc441010e 0x1104043811f129a))) (q (q (w 0x1f0a043c32d0f86 0x29644dd411f87d6 0x21e08f80871072 0x2e545ea4125863e) (w 0x49441c83ad02a2 0x24440f6411f823e 0x80c1358992824b 0xeb638187b8873b)) (q (w 0xfae09c817b0721 0xde42d082030bf5 0x238c21c84b10676 0xde61f5857702f6) (w 0x29e426784610bbd 0x16ec2ba84b5075a 0x4e42bb817b0c36 0xde61bc839d06f2)))) (q (q (q (w 0x5ec09c89890e21 0x2f1c3e2437986f2 0x3144a9439d9a62 0x12c175853a87d7) (w 0xde61bc85770bb6 0xa7a220c22d130d 0xdba259c2a11ab2 0x52c6dc4575862e)) (q (w 0x4fc03d414b9a3e 0x2dfc68e83fd0e4a 0x168614382788aef 0x1b6a210c4330841) (w 0xe1c45144338d0e 0x2060408a568bf7 0x21dc57985cf1159 0x2264278833709da))) (q (q (w 0x54454d87ae8b9f 0x35c54d46878272 0x5f40bb87f10f5e 0xd8c1c240d782f6) (w 0x122c2a08045085e 0x10340d8847308b2 0x22b406b84a11132 0x63c42881a9199a)) (q (w 0xa8c48782650316 0x13c427184ed0b9a 0x1a9c3f888650fee 0x20644be852b0d1e) (w 0x5dc0be821f1316 0x3143e8404582f6 0x178c0448d21008a 0xc7c2f085e51072)))))))) (q (q (q (q (q (q (q (w 0x1160bd817702fa 0x22640d880ed0fa1 0xccc0228725093e 0x17942f18089063e) (w 0x128418187ae808b 0x11445c8abb01af 0x282c165885081db 0x226420681b10e0e)) (q (w 0x2064175871d01da 0x11445c85ff1576 0x5f40bd81770fe2 0x2cc451488b081db) (w 0x54426783db0b9e 0x22e423084670f16 0xcdc25d85df008a 0x348402288b90672))) (q (q (w 0x206447c80ed04d6 0x35c0be817b02ee 0x5f40bb817b0fe2 0x162c59888b081af) (w 0x133c25083db0b9e 0x1e2c18186870f5e 0x22e423084670bee 0x190429586a7008a)) (q (w 0x1bea165c60b03da 0x299c2008b01018a 0x29c43d788b1180a 0xccc0d5830310a2) (w 0x348402288b909e2 0x20e40be817702f6 0x35c30582cb05d6 0x5ec1358d210fe2)))) (q (q (q (w 0x3b429a817d02ee 0xb7c4ca88b081af 0x9ac69088b914e2 0x6ae0be817702f6) (w 0xb2e022852b0d4e 0x21943fb81870dd9 0x22c43c78c9a830f 0x170c1658465030e)) (q (w 0x29744c280d70b72 0x11445c8819043e 0x5ec1358d210fe2 0x14d441c817d02ee) (w 0x28a445c40d781da 0x2c043e840ed808a 0x8a4181896b0f5e 0x22c45338c9b0802))) (q (q (w 0x2aec40c88f901da 0x17b40fb8d210bfe 0x13c419980d71112 0x5dc3f880451172) (w 0x28a206bc17d02f6 0x1f42076c81911f2 0x1c9410f898b1546 0x35c24f88990666)) (q (w 0x27642c84187915a 0xcf40d483d707b6 0x1ddc55a8dc50302 0x20e469084d30a2a) (w 0x5dc0be85f10bda 0x297402288b902f6 0x22c40f686411032 0x22b40c388771662))))) (q (q (q (q (w 0x2dfc11d83228597 0x122c1c08c5b0eca 0x262c165865b081a 0x22c4295821f0d4e) (w 0x5f40c388771662 0xbac25a817b02ee 0x226427884f30c36 0x1a520c3c0d7093e)) (q (w 0x214466681a90466 0x70c5988e3b1162 0x2b7c2a98af30702 0x5dc276817d030e) (w 0xbac1998725066e 0x226427884f30c36 0x173a0c3c0d7093e 0x52c2678d6707b6))) (q (q (w 0x6ac18e84610272 0x186c17584b5008a 0x196c69084f109e6 0x5dc0be817b03ee) (w 0x35c24f852b0d4e 0x1d1a022c18704d6 0x1144cd40d78ab6 0x5de41984548297)) (q (w 0x254a0bdca0f10ad 0x16bc113417d97e2 0x105c4b98cfe830f 0x283c3eb41ab808a) (w 0xcce21381f68597 0x15b202ac04500a9 0xcea19bc8f7008a 0x1144b74339808a)))) (q (q (q (w 0xd8e02289708677 0x128a1c2c045149d 0x114253442f808a 0x11c602284708947) (w 0x29a2253c04512e5 0x11453c44e3808a 0x13c60228a6a89db 0x3223ec04508f9)) (q (w 0x114003400d808a 0x101e0228406800f 0x2b2a183c045060d 0x11449d44f3808a) (w 0xfde02283f68a83 0x285a2a9c04512c9 0x11460d456d808a 0x170e0228cd08b23))) (q (q (w 0x35d22e7c045193d 0x1146bc45ff808a 0x19060228bd28c17 0x198a32dc0451a0d) (w 0x1145374663808a 0x1bb602289ba8d0f 0x365a37dc0451609 0x1141c84703808a)) (q (w 0x1c1e02289168723 0x2d52388c04518a9 0x1145304725808a 0xfee02283fa8ecb) (w 0x27ea06ac04501a9 0x1145174789808a 0x1e3e0228bfc8f17 0x2f0a3c9c04519a5)))))) (q (q (q (q (q (w 0x1145b8479f808a 0x12e602284b88f4b 0x11ea3d4c0451045 0x1140d9447b808a) (w 0x1ebe0228b668367 0x323a23fc04508fd 0x1141f147b7808a 0x1f460228e2887c7)) (q (w 0x4523ecc04512cd 0x1142144115808a 0xdce02283728853 0x122128c04504a1) (w 0x1140b94049808a 0x1f7e0228d7282e7 0x207a29cc0450a71 0x11472d47f7808a))) (q (q (w 0xcd602283349007 0x2f52105c0450415 0x2e41514045808a 0xbac24682e2900b) (w 0x1abc4768aa6891b 0x1f4a408c13f018a 0x33a432784f904d6 0x1dd40e488050556)) (q (w 0x2b14295868f0536 0x17d43e582050db6 0x206e2f68860902f 0x14e240fc0c50865) (w 0x28c2411c3210452 0x2c92413c3290656 0x207a419c329064e 0x206e40d8329064a)))) (q (q (q (w 0x1f1a40fc98f104d 0x4542b6481b9036 0x218c1ca88e9120a 0x1f1c49288471066) (w 0x1a3c4c58d310302 0x3145e686cd0d8a 0x456430881b0f8e 0xf6c2898c250eb5)) (q (w 0x24441e584fb00c6 0x3145e686c912aa 0x21841958327064a 0x217c3e3881b10ce) (w 0x207c08ac1f7022a 0x19340a287c68797 0x167c11482470eb6 0x211c0ef8ccd142a))) (q (q (w 0x206c08a85c70796 0x207c58b88468797 0xf2c40d81150b8e 0x62c0928500822b) (w 0xc9408a83cb902a 0x45640d88670656 0x299a2cfc5e31799 0x2e7c28046c59686)) (q (w 0x20644bb8a5d0386 0x21a41958327064a 0xf2c40d8867022a 0xcac192881b10ce) (w 0x219c55a886e822b 0xcac192826b063e 0xc9e08a886b024a 0x16c4437829d0b3d))))) (q (q (q (q (w 0x297438e8ab50a02 0xcac192881912fa 0xc9c08a886b0652 0x20ba08ac81b10ce) (w 0x20ba14ec1150a6a 0x20ba193c1150be2 0x384a1e5c1150bde 0x2764190459f85e2)) (q (w 0x17dc46f46c98d4e 0x20645628a5d08a6 0x179443786db07f2 0xf2c433832710c2) (w 0x20bc194832b064a 0xc7208ac29d022a 0x21c214ec13711da 0x1932192c7830c52))) (q (q (w 0x38e2193c23b028a 0xca63f6869d1776 0x1bea195cdc71a15 0x77c6998c0f152a) (w 0xfe66e581a88797 0x114e4e980550299 0x34c22fbc3f313bd 0x328c1f046298d1e)) (q (w 0x1a1c2a98b7487c3 0x5260a486b28eb7 0x18b23c1ca0f10f9 0x24f408a807100d6) (w 0xa7c4b5808b0502 0x20fc5b088d30546 0x1e0c50788af1002 0x1e0e02588190c7e)))) (q (q (q (w 0xa045438d7f0595 0x18fc09982a30116 0x2d8440c804b12d6 0x20fc40088af041e) (w 0x18ca099c11511a6 0xa8c14f82f50502 0x8ac116821500ce 0x2064025896b0c7e)) (q (w 0x234c41f8801115e 0xf6c65647c7822a 0x223c06284728fdb 0x78e0f18a26902b) (w 0x122a120c2410af1 0x103423284631212 0x57c6d887f88917 0x134c23a457982b2))) (q (q (w 0xf2a23ac5f90136 0x4da40dc72101d2 0x38240fc2a11302 0x11dc0a889a7037a) (w 0x76c35541bd8146 0x18dc2b24827861e 0x541d5804103f6 0x123c08e85b9011a)) (q (w 0x194c4c281371666 0x1a7c35086550da6 0x11b4025411d822a 0x424088813791fa) (w 0x4f40b9876a83f7 0xeae3da87d71bf6 0x5f22b2c19d13f9 0x1f5c06284a10756))))))) (q (q (q (q (q (q (w 0x194e25588d482fb 0x5f60fb817d111d 0x20fa369c26b1181 0xfe20bec53502fa) (w 0x142b387c114a2 0x240fd841f02fa 0x16cc13584dc905f 0x5f40028567105e)) (q (w 0x5f600481fb083e 0x184a291c6f90a45 0x20be42b846d17e2 0x53c25482a70ec9) (w 0x140048bb1012a 0x21f412b882f1c1e 0x2f9c43e42a78fae 0x25843da44a98ed6))) (q (q (w 0x25820a7c139029e 0x101c3b2c7b50756 0x95c0a780dd006a 0x140048bb1012a) (w 0x52c46a414f8fae 0x12a43eb80c5029e 0x9e4142883f10ae 0x53e44782a702fa)) (q (w 0x5f442b83bf0f09 0x234a0a7c14f111e 0x1ed446a85e501b2 0x5f442b84a1093e) (w 0x2d43eb40d9829e 0x117c1ad8e2b0f22 0x17b454682a109c6 0x18fc41f81fb000a)))) (q (q (q (w 0x17c413c82851032 0x2ec404a825701b2 0x5f404f80050012 0x168430d862e812b) (w 0x15142f885e30ab2 0x28dc50384990702 0x23040f6821f09a6 0x23240be82570bda)) (q (w 0x27c0fd809514a2 0x2c3c24f862e81b3 0x87c50381c304ae 0x230430f8dcd0352) (w 0x294446484990702 0x7ec04f817d000a 0x12843b287d6829f 0x20fc3eb80c510ae))) (q (q (w 0x2352142c88f0bde 0x53c14282a7893e 0x25606c809504ae 0x36ea06cc4751181) (w 0x12843da414f947e 0xeaa142c17d0736 0xa1446a439b8942 0x234c2f080d8850b)) (q (w 0x53c16b861b050a 0x232413784990702 0x2a341398a510af6 0x2540fd839b02fa) (w 0x7ec04a8c0f013e 0x206431f8aee81b3 0x178c099414f8fae 0xe6c0a7888f0bda))))) (q (q (q (q (w 0x20fc12b80d90352 0x1aaa06cc09504e6 0x9cc137817d0576 0xfe2099c0950736) (w 0x3641d0813303be 0x2540fd809f0012 0x53e1c084f28267 0x1592142c49309e5)) (q (w 0x4da1dfc00904e6 0x29441df84078942 0x7ec14243bf83f6 0x194a23ac3bf050b) (w 0x20043eb8bf1006e 0x1bfc08a8857115e 0x6a423a883f04c6 0xa1452888c902fa))) (q (q (w 0x215a01bc85703f6 0x11d60be80ad0e6e 0x124e05a814312b5 0x5f404a828b04f1) (w 0x28c2498790812b 0x215c0be84750142 0x235414d80950fae 0x2560fd82850956)) (q (w 0xa9a13cc6750b25 0x17b444780c512c2 0x215c131829b04f2 0x2541d58bf10f6a) (w 0xdc0be80050fae 0xdc1df883e806f 0xe6c0254037850a 0x2560fd82e305d6)))) (q (q (q (w 0x187c4604279806e 0x158c17281c30bc2 0x36413782950876 0x5f452888c904f2) (w 0xa1401b84990702 0x3661fc803783f6 0x27c06c8b650741 0xb8c0fd8009006e)) (q (w 0xa54099403783f6 0xde0be8037012a 0x101a04ac4d31191 0x1cc435940d9806e) (w 0x5f624086ec8267 0x20fa0fdc5e511a5 0x62c40242798a6a 0xa2e0a182ba850b))) (q (q (w 0xa563eb81070bf2 0x16ac15584f90da5 0x223c4698461100a 0x1dac02a81b30416) (w 0x504391868f158a 0x1ac4555852b0db6 0x36444f829510ae 0x11470441418fae)) (q (w 0x1e440be876b0fae 0x5043c886410282 0xa563888ae48283 0x1120a0c14104f1) (w 0xbcc28d417d82fa 0x192213cc8571292 0x4e400281070576 0x54c3b580610352)))))) (q (q (q (q (q (w 0x146a153c7d70282 0xa9c42b894901b6 0x5443c88535107e 0x1f5c06c81410272) (w 0x5060a8817c81b7 0x1e44320876b1c12 0x36c2f288d30562 0x1f5c4a485f1111e)) (q (w 0x234a0bec0d9113e 0x1dac23381530366 0x1e4444f806108e6 0x6740d480ad0192) (w 0x1f5c06d80d902fa 0x28c21080a08193 0x6cc46986010f22 0x184562876b02a6))) (q (q (w 0x10fc20680c90db6 0x9cc0ce81a9113e 0x36c06c817d020e 0x2b92050cca90fae) (w 0x28e0a187910c82 0x2052050c7d70142 0x36444f846108ee 0x36c050883f0fae)) (q (w 0x324022887c8193 0x19043b5806302a2 0xa2c59c40c98fae 0x36413c81070b9a) (w 0x12d446a87d7107e 0x20fc06481290f22 0x254a050c7d70142 0x3643eb80a11b42)))) (q (q (q (w 0x104a064c0a111fa 0x52c004839f09be 0x368444f825f1192 0x223c09480d90142) (w 0x21f43eb80c9018a 0x36e3eb887d1c1e 0xa6c68b8a85026d 0x324062888f0bda)) (q (w 0x54605087d7000a 0xcf44698c7f0be5 0x5444648b8f0bc6 0x2843da876b027a) (w 0x36c2f688c101b2 0x324062888f0012 0x11dc06d8b0b0fae 0x3240628129111e))) (q (q (w 0x17c441f40098fae 0x17f40fd40c98012 0x324447840d12be 0x1f5c3da889f11aa) (w 0x284004883f01b2 0x36e05081368193 0x1dac06d819d1a2d 0x1f5c05b87910296)) (q (w 0x254c0648009107e 0x23f406c87d71b42 0x2441f8ca90142 0x18d2064c535016f) (w 0xa0417f869f0c46 0x204440f829d0caa 0x200441f80c5152e 0x1dac064813d115e))))) (q (q (q (q (w 0x1ed444f80850296 0x27b406c87d71b42 0x27da06dc0a1016e 0x234c06d88d51556) (w 0xc7c05087b50fae 0xcf43a440db816e 0x20fc0948952826f 0x368406d8dfb0192)) (q (w 0x28605080d90fae 0x1efa064c1151201 0x45400040db822a 0x4f608a86368003) (w 0x18b20a8c1150c71 0x454318417d822a 0x97e08a882883f7 0x2eda0e8c11503a1))) (q (q (w 0x4546bf4273822a 0xa2e08a82f484f3 0x360a153c11513fd 0x45407f42f5822a) (w 0xe6e08a8ce681ff 0x28021dfc1151c99 0x4541ef43f9822a 0x1d608a807487bf)) (q (w 0x17a13ec11504f9 0x454028405f822a 0x25e08a809680a3 0x6a45b088210a55) (w 0x8345994115907e 0x104e175831c880f 0x108a210c98d04b9 0x5e441343338666)))) (q (q (q (w 0xa0e141851e82f3 0xe5c001843f1209 0x11d65808b7e8847 0x108e2f784231c39) (w 0xe5c211811309e5 0x124e07585728847 0x343a24cc39709e5 0x8a439f44a9872e)) (q (w 0x13e64d9873e8957 0x137c27980d51765 0xe5c00183530382 0x290427944df8846) (w 0x137c48283d90a1e 0x1c8226fc3970006 0x2152287c0c512fe 0x2f6a28dc8cf165a))) (q (q (w 0x126402683971592 0x158e1cb8ac28a3f 0x159624c81f7179d 0x25dc35c855d0719) (w 0x31b4416815118b2 0x1f8c560883d107e 0x87c37e80c5017a 0x106c2518844871b)) (q (w 0x14ac322810d01d2 0x147c21184990226 0x17ca20dc4df0352 0x62c0a885171c1a) (w 0x215c42987e70f02 0x128c46745178dfe 0x21543d982631c2a 0x22420d80bb0a2e))))))))) (q (q (q (q (q (q (q (q (w 0x191452e8015071a 0x1594295881912a6 0x3a401d84870786 0x158c26f81a9021a) (w 0x108c24c81130a3e 0xd1400a8414871b 0x22431982a70d82 0x9840fa8ac5045e)) (q (w 0x1b6c31081f70502 0x62c37f85930e26 0x1f4c3e287d70396 0x1f0c3e787bd0faa) (w 0x994152422f890e 0x1b40c5851704c3 0x1a3c293885310aa 0x4b440c8a5d0a56))) (q (q (w 0x10f42b284a9087e 0x147c2b1822f071a 0x6a4211803b0786 0x126408980e909be) (w 0x1841f887588077 0xf5408980e90a4e 0x10f406284df0352 0xe5c01d83530112)) (q (w 0xea117c4230932 0x10bc3ee42a784d6 0x1e643e28263036a 0x158c1d582a7045e) (w 0x44c08680e9087a 0x108c24c839711ce 0x155424d87a4836b 0x137c0d486ff0faa)))) (q (q (q (w 0x108c3e1804d01d2 0x126408987c5072e 0x10ba026c03b04d6 0x15ca117c39711ce) (w 0x1e84416884505f2 0x8bc1f581a918da 0x44c08680e909be 0xd4c044804d036a)) (q (w 0x108c24c83970076 0x13428480d4809b 0xee1cb803b07b2 0x32fc2a281f303a1) (w 0x28340d4404d870e 0x4360928c8c81ab 0x173436d85a700f9 0xa8203ec0b90bbe))) (q (q (w 0x1e5a05cc57d0b4e 0x35240a1851512f2 0xc8434a83a7049a 0x2aac391870f0d3e) (w 0x8cc67281a8824b 0xe9a092c1250452 0x346418c41b59946 0x2cb4426884910a6)) (q (w 0x1a7c4918ac50106 0x974555852b0db6 0x6140db86fa8107 0x4942bf4185844a) (w 0x127c092caab0e46 0x17942f8853502e6 0x30640c282550bde 0x89400289250006))))) (q (q (q (q (w 0xac53e41b78336 0xcbc1ac802900f2 0x274c27c40798b06 0x1e43cf8711162a) (w 0x30640c282550452 0x17bc11280050006 0x24942f8873d0bca 0x81203cc1b70336)) (q (w 0x10342f38d190e4e 0x2ea469c8aa907ce 0x248c56286d9067a 0x14ac36d80290e1e) (w 0x3244473802d1556 0xd8c68e84b50ab2 0x97403c814b0c36 0x17c429a8719050e))) (q (q (w 0x8a411382b30bca 0xc60c818504aa 0x6dc2f78225000a 0x1932016c19b124a) (w 0x14d409280799a3a 0xb415a82b70be2 0x61411282290bde 0x66c49280031832)) (q (w 0x16541bf402d800a 0xdec1b6412587de 0x20a0dbc4cf1be2 0x171c09281b70272) (w 0x17942f882250bde 0x66c01689250a6a 0x291c2a78a668107 0x2dfc27c41d19586)))) (q (q (q (w 0x2e2c11480830e0e 0x8942e3812503a2 0x249429a85ef0bca 0x1fec0cd8227005a) (w 0x894113812503a2 0x14d42f285ef0b8e 0xc2041c19b005a 0xad423e82b30512)) (q (w 0x4e439f40318336 0x12844d98031036e 0x127424f83fb0d0e 0xb42f285f10106) (w 0x249460c8005030a 0x66c11282290006 0x66c2ed8224805b 0x3f425087868063))) (q (q (w 0x1dfc3cb82f30ae6 0x1a7c4e983a70286 0x89c0e180311556 0xb406682250452) (w 0x33403c819b124a 0x66c01682250452 0xb3c02182d0805b 0x1f5c05188fc8063)) (q (w 0x1e655983b28087 0x20e4a4885704c6 0x28e17b81f90b71 0x1252066c17d0c65) (w 0x1443a341258ab6 0x5f60c085f280a3 0x28426f875b0db9 0x6de160883e830b)))))) (q (q (q (q (q (w 0xc720e8c4f70b59 0x1d20f9ca43128a 0x7640d440758082 0x7e639b81f683b3) (w 0x42620e810914a1 0x1ed2113c1fb0d69 0x109a117c7bb057a 0x11dc57041998332)) (q (w 0x1bb45bf428788a6 0x274a143c28706ee 0xa1c015828980aa 0x1bb419983cc8057) (w 0x37c00280a90942 0x4e42298477019e 0x39406f80ab0056 0x4e422980cf08ee))) (q (q (w 0x10f2015c02b000a 0x128409d40a98be2 0x33e58181a88157 0x18aa06fca050fb9) (w 0x4fc3e242879ba2 0x10f414382a18f46 0x15404c89b30be2 0xa2605582890296)) (q (w 0x31ba004c0090db9 0x4e406589a7037a 0x3a0dec4770056 0x100a153c69d028a) (w 0xad623b813914f6 0xddc0fb819908bd 0x11dc09c82b506d6 0x66405681f88333)))) (q (q (q (w 0x1c1c05581450eb2 0xa240a68b7f037a 0x1f741df87da8333 0x100c25a85e306c2) (w 0x1f3c3de87c514f6 0x2b9423b81390332 0xa240a68b7f0e0e 0x2e2c0d440a98152)) (q (w 0x7e610e81a88333 0x5045bf421d8452 0x2a41f882b5829a 0x4e4586814c8153) (w 0x6a2054c0a90512 0x3442c44247848e 0xa261ad85ea81a3 0x4e42f689f31ace))) (q (q (w 0x38401a80a90056 0x5c406580a501ca 0xd623b802b0272 0x9ec36b8123049d) (w 0xcd41fb40a582c6 0xb0c09380a50196 0x7dc2f183fd099e 0x2a401581390be2)) (q (w 0xfda070c03508ee 0x49c05280cb1b5e 0xac0fb83fd099e 0x34401980350152) (w 0xce09c847701c2 0x2dfc15381bd099d 0xac09c84770066 0xce14785b48057))))) (q (q (q (q (w 0x2dfa015c02b08a5 0x114c0a084771ace 0x52c5bf40358272 0x8ba052c453096a) (w 0xff4093813f0bc6 0x11dc0fb8b7f175a 0x279a052c0a508a6 0x42c02a85f10bd2)) (q (w 0xac05481f7014a 0x3dc4a9402b806a 0x5c00c85f2806b 0x2a669981a8814b) (w 0x6a2065c1d70351 0xbcc02540d1981e 0x3965bb88a281c3 0x206a07bc6610351))) (q (q (w 0x48e0d486c711da 0x3522093c3cb0351 0x11520b1c72b0d76 0x23e431f897d0172) (w 0x6f636381a88173 0x1f4c3e485e70f99 0x11cc5c641d78f96 0xa3e29881a8849f)) (q (w 0x392153cc2f0351 0x1b72072c97d0172 0x95c2a840d981b2 0x4bc3b042b78b76) (w 0x1f52097c7cd114a 0xb063e587cd0d7a 0x47c41a8d870f41 0xb4639083e48587)))) (q (q (q (w 0xbde41a88110f55 0x12ca17cc2f10095 0x3843ee433389c2 0xd4e4d9804a866b) (w 0x9721acc2d10765 0x8a4392436b80aa 0x1bd21b6c85b12d6 0x2a4c2da830108d6)) (q (w 0x1f9c3bf804b0c9a 0x216c2de8aab0e46 0x1c1c4d9869886ef 0xdb442e891d06ee) (w 0x14ac10f86a7130a 0xdb62c284f510b6 0x3f41e1882306b1 0x1a7c4c586430bde))) (q (q (w 0xdb4555821f0db6 0x47c383812886b3 0xd642f7810106a6 0x118425e435386da) (w 0x133c4c58ac506b3 0x11d4200821f0db6 0xd4c09c802b1026 0xdb635787a086a7)) (q (w 0x26c21a9c35304d5 0x368a1bbc5cb0e0e 0x1e1a1bdc40102a6 0xdfe40381430e0e) (w 0x17bc41a83770c1d 0x21341bf852b0d4e 0xbcc0f9435386a6 0x14ac353882286ef))))))) (q (q (q (q (q (q (w 0x69c0e783f8870f 0x32f45e380c105de 0x20c408081f312d6 0x2124642888110f6) (w 0x14ac34788750fd6 0xe361f78802839f 0xd4c2f78387039e 0x1d64388877e839f)) (q (w 0x21245968882874f 0x1e8c0a08c608757 0xb0c5998bed16d2 0xeac2f6825d081a) (w 0x262c3218ac50d4e 0x17bc10f86db0a56 0x73e1358353039e 0x1e1a1d5c279150d))) (q (q (w 0x1a141f78707117a 0x17b412e82f715de 0x98c451835310e6 0x73c42685ef106a) (w 0x1c1c37741cf84d6 0x1c1c53a43b38e56 0x11d41f9802b0272 0x73c1a983b30496)) (q (w 0xd4e1458632839f 0xbbc176803f0472 0x184c2c9864d0202 0x202442188d304c6) (w 0xfe21e5c0fd116e 0xdac3a143cd8472 0x52c3bf812919d2 0x16d42c3888c87cb)))) (q (q (q (w 0x1d641f2885d0b7a 0xc9c3218ac50e46 0x215c36d896b1556 0x1e21f2c85b105a) (w 0xf9407e883f036e 0xf3203cc1cf0bde 0x1d443b1896b05de 0xdb20dbcaff0096)) (q (w 0xf9e0a58129010e 0x203445d83cd12d5 0xf3617782f3108a 0xf343158abb1089) (w 0x1a403781b707ce 0x18c29581010d4e 0xf9407e83cb00f2 0x220a03cc1cf0bde))) (q (q (w 0x7cc1bb8825096a 0xf9407e80791062 0x1d8203cc1cf0bde 0xc9c45289b10296) (w 0x17bc41a8b2d121e 0x227c29586a70d1e 0x1e60e78079109a 0x17bc0e78083107d)) (q (w 0x10340628b808107 0x17b41c0833d04ba 0x1d641f88c5b07ae 0x17bc041882d064e) (w 0x21c3d0408380f2 0xbc42f6825d16d2 0x20c295804b1246 0xc9c44f40838bde))))) (q (q (q (q (w 0x229423c87868203 0xbdc4ad83f502a6 0x24e412e8da9067a 0x20d408087610bda) (w 0x17bc041884d1146 0x1e60e780790786 0x20e03c81cf0085 0x2de2080c0c50e6d)) (q (w 0x1b8c06d813d0686 0x1214277849109aa 0x1b642de86bd060a 0x52c36d885d158a) (w 0x212442d87590efe 0x1cdc206884f0fce 0x204c0628143028a 0x1cdc42641b78056))) (q (q (w 0x17bc21e80c5036e 0xac40984f50106 0x5040a6408380f2 0x243c4f484c0836f) (w 0x204c09c814d0676 0x73e21e82630056 0xfc41eb834b0dd9 0x3140ff83a7039e)) (q (w 0x51440985ef087a 0x1e40158143027e 0x1e613580830786 0x20e27384e90b19) (w 0x1dba0e7c2f90f41 0x19ca0ffc24d0c82 0x74e0e982f7827a 0x281c6bd82ed0095)))) (q (q (q (w 0x193410f82350472 0x202442188d304c6 0x38446d4343916e 0xf2e07487b686ef) (w 0x10ba05cc0c50171 0x2aec42e43cd995e 0xf96250849f1366 0xf9e34383ff1bcd)) (q (w 0x21143dd80eb03e5 0x1a844c2869910ba 0x26cc2c882290646 0x126c250849f0a52) (w 0xf9c0d443f58d0e 0x17bc03c83f51b12 0xd0c304837687cf 0x21c0e7434390b6))) (q (q (w 0x73e062860e810f 0x17b412e83e5010e 0x17bc1f384f50686 0xd0e13580790a7e) (w 0x2c621bbc5d30d0d 0xd0c1ca86870aa6 0x1cdc3ac434380f2 0x2ac03c43e5887a)) (q (w 0x17bc21e43438686 0x2aac34f86ae87cf 0x56470c880087eb 0xfee0b98bea87f3) (w 0xf761ee874504f9 0xc72201c49f00f1 0x1a7c20184a11366 0x1dfa201c0791556)))))) (q (q (q (q (q (w 0x10f41f2873702e6 0x204c06281450286 0x100c2f7843d0056 0x1d2a03cc26b00f2) (w 0xbc424943e58ea6 0x106e6b681a88807 0xa7a0c3c1870351 0x12d43dc442397fe)) (q (w 0x151c3738976887f 0x1c2c38f842d0592 0x1c7417682ef0c76 0x69c08642c99032) (w 0x193416481ad085b 0x10fa0d6c4d30096 0x2aac34f885b0d66 0x10fe020813c8593))) (q (q (w 0x1e32164c2c911b5 0x4f2229c7b10e0e 0x17c05980af00ba 0x17e0b58633047a) (w 0x1dc422ac4610415 0x147411b864f08d7 0x1841bd8770846f 0x1934114823700be)) (q (w 0xbb417787070f2e 0x22ec42e85851366 0x12c36d8643101a 0xdee094890e846f) (w 0x231a071c47d01c5 0x1e41c38237846e 0xd2412e44738592 0xf5c42684b700b2)))) (q (q (q (w 0x21241f7849f06c6 0x1c1c0a5875900c6 0x151223cc6db0db2 0x156428e87470dd6) (w 0x8940c085cf191a 0x8961078855109e 0x8845f78cb703d1 0x4a4558823d00c6)) (q (w 0xbec112882d1646 0x190c29585850f46 0x213c40c8a5d0db6 0x7d4114877f0fce) (w 0x8920f4c20f0c9a 0x1732110c78f04fe 0x2c8c09483090502 0x7a408d8221105a))) (q (q (w 0x213c40c8a5d1756 0x8a454c88530fce 0x7a623c864d03ea 0x156408682110e8d) (w 0x8a467b879d0a26 0x6a403087591b4e 0x214c42a864d03d2 0x1bf423982c90096)) (q (w 0x9720f4c079043e 0x1eac25b83490362 0xfbc24f836307ae 0x52c3a680630f4e) (w 0x52c3a642118e0e 0x17c28e842c8443 0x1ec43cd87ad0ee6 0x190c2c284b50f66))))) (q (q (q (q (w 0x844107864d0db6 0x134c0e5894080bf 0x1ecc3d8879b0f5a 0x17c0d4822d096a) (w 0xbc417682ef0c9a 0x1bf423985850592 0x12c0f48079043e 0x17e1648079046e)) (q (w 0x2bc33383df00e9 0xb4c3bf858b0166 0x127c0a584b50ab2 0x16fc3ac863b0c36) (w 0x8d411c85bb0b82 0x5ec3268627064e 0x2aac391870f05d6 0x1f9c42786db0c86))) (q (q (w 0xb2402f88570a2a 0x1d6025807910a6 0x3872057c4b50f61 0x1dcc3d08a7108ce) (w 0xdec05784b508da 0x2be17888190c7e 0x12d423683270441 0x74a057c2f1015e)) (q (w 0x7bc01f801504ce 0x2a9c2cf815b0426 0x191436d86430806 0x2bc02540b38a56) (w 0x1d403c805f0592 0x1894193846a80eb 0xb2402588d51366 0x17e02f807500f2)))) (q (q (q (w 0x2aac34f8b2d10b5 0x82c67b8d9a80eb 0x26cc11484610a26 0x12c3268a930b6a) (w 0x2aac2de87230c12 0x2cb402f807500be 0x2be02f8aab0d3e 0x16f442980ed10ad)) (q (w 0x1e4057807501c2 0x23ac40e405f80be 0x375425a84b680eb 0x3b624f885c815f) (w 0x2ba0f4c05f0a69 0x12843dd41ef893e 0x2bc07680eb03de 0x17c3088952815f))) (q (q (w 0x52c3b340ed815e 0x1c443ab41ef8f1a 0x1c8408f836c8423 0x2aac34f81f704ba) (w 0x17c0f486db0c86 0x7da057c0af01da 0x1c443cb40ed80be 0xfbc5b5880a8443)) (q (w 0x9e4543864c844b 0x8d6555869f123a 0x29ca11bca870645 0x18fc180808f11de) (w 0x8f640c804b0b9a 0x2bc076825d018a 0x214c3f3884f00be 0x17e0f4882d00f2)))))))) (q (q (q (q (q (q (q (w 0x17c07683eb04b9 0x2bc07081e9105a 0x2be1e5872080bf 0x13bc18c80c30915) (w 0x1b6c36c8ac50bce 0x220409683188187 0x2b1440988c51146 0x3522076c02b0db6)) (q (w 0xc6c3d881e98c82 0x1e402f8267827e 0x22942de8a288503 0x6fc3c3889f0296) (w 0xa0406182c986fe 0x1c8c0a188130af2 0x1c742278a5d1556 0x17c076802b1032))) (q (q (w 0x145448540c380f2 0x52c43e8a4d1106 0x1cac4ae88790766 0x1e402f80ed0186) (w 0x3b6095805e8187 0xa0649981410499 0xb2401581b11025 0x30c076828104ce)) (q (w 0x50c03c8aab0e46 0x1c4423a40c380be 0xe0c06d85aa84cf 0x1b645558723091e) (w 0xac40986e30db6 0x1afc00b89be81b7 0x88a00bc4650886 0x88e015881308ca)))) (q (q (q (w 0xc6a019c5c50065 0x30c04c807903d2 0x5140ff41e980be 0x7fe02f80c30132) (w 0xac409812d0d75 0xa041ea83b28503 0x133c230848f0702 0x1b6409c84750802)) (q (w 0x36c26b42c98db6 0x22ec36d86d9097e 0x12d44418c9d156a 0xac40980430a2a) (w 0x36e40c8a5d0132 0x7a407682c90085 0x5c14042d380be 0xac40989eb0712))) (q (q (w 0x14544708aab0e1e 0x123c332881914ba 0xc9200bc6db0db2 0x26400b895d0c82) (w 0xb2406d86db0c86 0x30c0f481ff01da 0xb4c03c805f0056 0x36e2758a28802f)) (q (w 0x2aac39182d3002e 0x1dc200bc1e903fe 0x50c0a284b50442 0x5c02f80c30132) (w 0x204c14a80768503 0x176413440778056 0x28c019833f08ca 0xbcc5ad846f077e))))) (q (q (q (q (w 0x1a7c332840f074e 0x191455587330e46 0x297428a88e10a56 0x50c0a288131032) (w 0xa0403b80db0056 0x7fc07682c9002e 0x2aac39181e90186 0x5e02f86db0c86)) (q (w 0x52c4528223077d 0xdfc0df8787113e 0x213445187f3112e 0x5e02f8143002e) (w 0x5e00b80ab00bd 0x347a019c2390641 0x5a02fc5310482 0x7f429c4077863e))) (q (q (w 0x231a051ca2703ca 0x2cb446a40c397f2 0x3b60c6888081b7 0x2e0a03ec07d0efd) (w 0x187a0c6c3d9170a 0x7c40e941e58702 0x32f405d815b007e 0xa920e9c0150c56)) (q (w 0xa920f4c0731a16 0xfcc05341fd9932 0x206431f81fc814f 0x2ec113834683fb) (w 0x322060c0c50182 0xa94036826504b6 0xa8a0ffc8190c7e 0x2122111c68f0316)))) (q (q (q (w 0x89e429884d0632 0x8e6063861d1b79 0x2d220a7c14f0a91 0xf3a07fcdbd01fe) (w 0x287c289833d16c6 0x90654c878110a6 0x16c42028cf312ed 0x16d2134c8190e3a)) (q (w 0x98c2de8bc703a2 0x27143238ba283a3 0xe12140c7c50fa6 0x30cc03d4295860e) (w 0x1f7a164c7f70852 0x2a92169c3ef08fe 0xc1e1f786870a5e 0x1f66f9807d10b5))) (q (q (w 0x6a20c9c1930351 0x66c0d441df83be 0x67e0cf81a88337 0x6a2122c2450351) (w 0x65c0d441dd83ba 0x90e12181a8832f 0x6a211fc23f0351 0x27240d4421b8436)) (q (w 0xcfe51f81a8864b 0x6a21a4cb7d0351 0x17a40d4436d9706 0x6560ca81a886f7) (w 0x6a21bfcc130351 0x9dc0d443839722 0xe1640781a884ef 0x6a21c4cc770351)))))) (q (q (q (q (q (w 0x325c0d443a79852 0xf3e1078d468797 0x6a2201ccfb0351 0x1dec0d4440f9c4e) (w 0x28e10780a2885b 0x6a2221cd550351 0x198c0d4446795aa 0x11b610789fc88d7)) (q (w 0x6a2239cc410351 0x83c0f343ff87fe 0x11e634581a883cf 0x6a2245c6fb0351) (w 0x1f040d44147828e 0x124e10784fe8923 0x6a20cec19d0351 0x2f840d44499999a))) (q (q (w 0x7860f081a88947 0x6a2254c59b0351 0x26d40d444bd95e2 0x135661581a8897f) (w 0x6a21dcc3b90351 0x14c0d444d79802 0x137e3d781a880a7 0x11a2141c2830351)) (q (w 0x355c0d44469841e 0x7060e081a889c3 0x6a2277cd3b0351 0x16940d444f79862) (w 0x13fe50a81a889f3 0x6a201cc0390351 0x2cd40d445098dd2 0x14764a181a88a2f)))) (q (q (q (w 0x6a207dc0fb0351 0x1b240d4451f8c92 0x14c654281a88a4f 0x6a208ac20f0229) (w 0xb40d44185830a 0x29e05381a8805b 0x6a20fec1fd0351 0x17c0d4418d831a)) (q (w 0x6a6015881280bf 0x83e2688dbd09b5 0x60426dc2291c15 0x1a3c5e3864d0a8f) (w 0xbac39f45518a56 0x157625a87988aab 0xcd42b1c04b05e2 0x15da2b2c0170f8a))) (q (q (w 0x11941df4573896a 0x1f4c3e787bd14e2 0x1004383814c877f 0x8a40e88da30132) (w 0x1a5450387230d1e 0x4e410f8aab0a56 0x1f741df87d705e6 0x15940d487d30ae6)) (q (w 0x12ea0e8c0170f8a 0x253436a857106e6 0xfc41f1437387de 0x74400b87da877f) (w 0xf8e0c08e0a83a3 0x1a3c3268229073a 0x13942d644658a56 0x22c17b44bb89d6))))) (q (q (q (q (w 0x540ad81f103aa 0x2f1c14f82a3007e 0x8cc1de818b124e 0x7565b08bc6807f) (w 0x2220f8c31f03a1 0xa6c0e885e308ca 0x4640a583c085ef 0x14ac34781cf121e)) (q (w 0xc7c2b982f6839f 0x283c0ea446583a2 0x14ac347829b02f6 0x74418f857308ca) (w 0x11960a981b283ab 0x1f746ea81d312a5 0x6cc3ac41d381c2 0x4e43e282a1028a))) (q (q (w 0x6a408087dc8543 0x13ae09c85fe8203 0x128424d83f716fd 0xfde09c849d0fbe) (w 0x6cc09780fd0369 0x18ac1438aab0d3e 0xa841fb810105e6 0x4e40e881d50086)) (q (w 0x36a080c2f701fb 0x5ec555869f141e 0x36e07e810103aa 0x258a057c0af0111) (w 0x2bc01d81091232 0xa6c3ee83f50f76 0x1e1a057c52b1246 0x36c0f840fd8282)))) (q (q (q (w 0xf0c55687888203 0x2d2c3c480ae8213 0x14fc0e980e10786 0x74408085c70212) (w 0x3860c58bc6815f 0x4be295868f118e 0x1bda053c247014d 0x1cec25b86ed0bb6)) (q (w 0x1f1442680c5081a 0x2bc14d85e30112 0x2ba41f787df0272 0xc7c0e881011ac6) (w 0x4a415140af83a2 0x14ac3ac868f0e22 0x214c3e2818b00c2 0x1914179836e82f7))) (q (q (w 0x4bc29587390d1e 0x404084817b025f 0x2be05785c703a2 0x404057813905a5) (w 0x2be0e8831f03a2 0x10bc1c08aa117c5 0x2122084c56b1296 0x1fea0bdc8531a02)) (q (w 0x14dc04b41098212 0x248c062806f0eaa 0x1f9c36d8ac50a56 0x1be42e87c5090e) (w 0x1bc11380c50f89 0x178c04483410212 0x40414d88531092 0x2b144ac85c7015e))))))) (q (q (q (q (w 0x4ba037c1d10db6 0x1bc2e381010146 0x1be0e8831f05ee 0x25e03782a103a1) (w 0x1fec04b89b3050d 0x4e405785c70852 0x1fdc0e8810100de 0x4040e8806f0272)) (q (w 0x17b4037c1d1063e 0x1f140e78334812f 0x25c044806f0686 0x56419940978536) (w 0x2f1c17782ed034e 0x14ac347804b0c9a 0x98c40c871d0976 0x197c1778030815f))) (q (q (w 0xe740c8866b03f6 0x31c05f85210b82 0x193c2ef86930d1e 0x98c10f852b0b9a) (w 0x4262b987dc8203 0x40450384451416 0x1ef40d4821f0b9a 0x4063e282630f9e)) (q (w 0xd0c27a87db0fae 0x278a04bc09700de 0x1f74323812f85e6 0x5a469e4191896a) (w 0x4f433686730966 0x1a14486829f0036 0x7cc34f80f101de 0x1e6417886b30266)))) (w 0x1ef427a853f0322 0x1b84c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(3,98967590600839),(4,8855058725804159402039),(5,1139547611097399503),(6,98967590600851),(7,657604719695413264),(9,14362230870),(11,16644522015),(13,5030619483343787493492526615363614),(16,4381532852081048213366829793575056),(18,544983388365463574),(21,1761313),(22,129204898291758),(23,6752269527285920596103),(24,1414163272303001611),(25,175929444081696),(26,409845160357314579),(27,1080984319642722416),(28,9150517408498549981230),(29,14698537099),(31,6491138687271034112440052677533743),(33,16107044897),(34,118761148645533),(36,626470506330039857426008907891),(37,491552),(38,60149737269758787654810196241998233606),(39,311),(40,20605366676720917908702815054700265506),(41,842252847998574622),(42,14429692049),(43,1080943079432912926),(44,1558308699096408090),(45,963884132261617799),(47,616566985167107493248593412112),(50,16174874654),(55,129208052826167),(58,1139547061341741225),(59,12483182623),(60,136354945515551),(61,1638430),(62,614082943879771404801883455543),(64,68727060914236),(65,202317723639856),(67,819718358059892768),(68,14362787926),(74,8855491060922825105507),(75,74962256311710564147978286),(76,10469916705),(77,103366643761299),(80,16107331696),(81,9335137998015013797935),(82,63229100089351),(83,1085481321864765486),(84,129205167005742),(85,1794081),(87,4243210536554473046048),(89,34760528289403533395222557),(91,131951261278320),(92,127243907144467899847467039),(96,193140409412957761349448032266),(97,9298194897142962077738),(100,264949393471234821048244518918),(101,102815948431406),(102,247603725516224686323537100806),(103,132502560841774),(104,102815948292142),(105,15503638614),(106,1053944578527281198),(107,4612203994514123972650),(108,1080984316354281584),(109,1080990366889304119),(111,138548935098401),(112,11437499296285878313007),(113,7527100328527640297608),(114,1042420474522404676952757035030),(115,68727597850653),(118,9150512885652033036366),(121,50031738830877),(122,9335169526511208890573),(123,175933269327904),(124,626472622134709627167687671923),(125,9187564030580252352558),(126,981898528757071896),(127,503637012845616319352831089184252593659910),(128,3772827802529504498359363107561502),(130,4612231017211802509372),(132,8321769502),(134,517972787999858726),(138,8855473083357954695190),(140,131951059271710),(142,436943330585811472800078864689718490275866),(143,12215099446),(145,71031291376486438624559135),(146,4612194984015260409898),(147,129205166882862),(148,83566574952471),(151,68727261847584),(154,896306371617738378730550288463),(155,13893214279),(157,14698119201),(158,1823976541990764550),(160,13892821145),(163,71032730812568866141732910),(164,175925820104729),(165,16979796113),(166,10201727009),(167,109415867281358017604182058),(168,1841990940500246534),(176,91819019944070),(177,69520835370995073591549974),(178,98416089710726),(179,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,9298240006262598221958),(184,99515601338502),(185,14698094737),(187,48384350765078),(188,8670811987840976789619),(189,7261672152791911627048988138987567),(190,752164366870962246),(191,224308023312483),(194,1080984320984612910),(195,8634058125027579314222),(198,8486434630092149047342),(201,100616656707630),(202,765704855117422638),(203,127004935774254),(204,132502292406318),(205,100616522227758),(206,1080966727187955758),(207,127004801294382),(208,11806997197535364636704),(209,1035927981128999046),(212,704545),(213,986406530055790790),(214,492749472769627473792103545274663564492832),(215,36574175475925384050245657),(216,63228026216474),(217,136899936362641),(219,113809990746145),(220,1135033560404377661),(221,846825948315760485068392259672),(222,1441281085924556832),(223,119856431841313),(224,1035930730847363118),(228,117659959230487),(232,136354878406711),(235,69521278372140892583297054),(236,129204227285038),(238,102815813951534),(239,129205167022126),(240,1058470171138678830),(241,9335137998015013806219),(242,914293953456300074),(243,70730646913613844368941103),(244,6288116491816483679071804720406550),(245,132501889818654),(246,424),(247,1139537156407230480),(251,1761394),(252,96768433111086),(254,792663774342791190),(255,19109822904840388723010964683852341270),(258,1116976276444995614),(261,14496800913),(262,347),(263,916146661986501892092209881143),(264,932345188691918864),(268,104576326629737570555781146),(269,97318256042030),(270,93469628833838),(271,416),(272,1135020915282640920),(273,1950115267191627798),(274,9298276038364058403023),(279,9298276037809067155484),(282,309521583516948913875558064146),(283,1000352269497775491762478137376),(284,4125794409231288888138392282597397246993645578),(286,20771499883880000182899046885772976150),(287,97318390079534),(288,32703909357245053949453923665505833452152568602671),(289,97318121644078),(290,132503030800430),(291,132503030603822),(293,13892812833),(294,136349643374625),(295,846820508149536170096974290966),(296,114359947960461),(297,114363102093451),(298,131953543487632),(300,76473708761182572614697112),(302,14362820694),(303,309521583996843522005055995938),(304,11437499269896189689875),(307,1085481319917690911),(308,66194370739048437453832234),(309,1892466),(312,102816485367922),(313,411077715827796721407849408258558233034758),(314,102816619585650),(315,9002857887514409975854),(316,1823983689890258962),(317,819754100241612915),(318,2535600816102105216254874847871010),(320,7505115550092952816782713630941214),(321,1085496718316118062),(322,11437445244293988343833),(324,569517707998561919608942674054),(325,14351814606019314769930),(327,1121528812326428718),(328,32438814507037),(330,136903896195232),(334,270233571908861974),(336,136901680381985),(339,1058470170803527726),(341,12618117929805699014681),(343,68722698215453),(344,299616249482075199291347124249),(346,13892714529),(347,74055340563570306096980055),(348,132501419073566),(349,1548320),(350,9150287690829002579996),(351,9187577554574280925337),(352,8634058128870299263006),(353,104580126996799920915529759),(356,1135044011469570078),(357,131944549711902),(358,1135039612953878729),(360,470998320466051795553780915749505871372314),(362,1139547611097399374),(367,21475328048),(378,222853085496281290389990891538),(379,8486340006662694617120),(380,3959685149),(386,4612231017210795745367),(387,9298280541963685683407),(388,2515266397298923014271456770277404),(392,139100771770541),(396,103367400792108542871592982),(397,1035907085977788447),(398,21475328032),(399,2039922),(400,21475229728),(401,175925887369248),(402,102816149495854),(403,7583555601),(404,113259496685702),(405,8486430115492035682343),(406,119309226369078),(410,138542424784926),(411,1085496717980836020),(412,14228750536),(413,139102113759385),(415,11409891374),(417,1117021915707818015),(419,12027664488512367419398),(420,1085495618804785198),(424,8560329705973458714759),(425,2028377149487147582856308617043978),(428,856757878349465093005342154783),(431,9298240006267967348906),(433,2072776),(435,1139543211574272176),(437,102265118662742),(438,1035927981262946350),(439,777520040665260331767813251119),(441,623996742093036881456156377244),(443,1085494518487834826),(444,16980517037),(445,6899902023371278147630),(447,101716235460654),(449,71032730812578761746235438),(450,500184299868538469886584078382),(451,139104396075040),(452,15637749806),(453,1612416773058781222),(454,139104396042447),(456,139104395919520),(457,1053921485226065969),(461,7464236255727811446930856802123810),(463,119860593516682),(464,8634062630277010899082),(467,96768365748270),(468,1630361895557537869),(469,30225064172451617707384850),(470,1139547055636545569),(471,16711598166),(473,1085480765128712223),(474,111611974221965),(475,1695949),(476,7896138809286270738478),(477,9335151511563211866284),(478,175929444237359),(479,13892845713),(480,83568722632727),(483,129205166981166),(485,8633913992795328143406),(486,139103993290959),(487,72543223797119520225722415),(489,114363102478407),(494,500916415749506926664019004609357670637602),(495,15053052125886106181711),(496,13577884581332616077342),(497,11811536935),(498,579425459663894030720105799722),(499,15502589985),(500,129206509478033),(501,391843406298734618),(502,113648325319807451179917342),(507,16711901217),(508,1360219032015683619),(509,120410348920879),(510,13490135185),(511,1085494517279367214),(513,8375664084310824402990),(515,50033282244637),(516,2332724719933924086383570313297926),(517,819738698756382743),(519,1085468126920122414),(521,21476384800),(522,846853145309220564801958363154),(524,120410819158130),(525,96768432128039),(527,120410684416114),(528,963874235381686358),(529,170427993702449),(530,8080637785666051260531),(531,981901281160478835),(532,136905372688544),(533,409868250168680467),(534,6936818045460759494702),(536,916151799441142539984130727986),(537,47834259308566),(538,1103501769634365555),(539,1117019165787865203),(542,12214255649),(543,1823999083052941318),(544,3991996744684384869592982791661288652735299618),(545,71031291808886434852552750),(547,9150666053128802877545),(548,13356005721448724906026),(549,3154452512),(550,1711436585461702685),(551,1666451723256750181),(552,886401642377635721902182555727),(553,1085493960878817304),(554,10537279577),(555,1540279456911376406),(556,1540278906820018198),(562,16711393425),(563,6899875003423855263790),(564,626472622171607629907098492975),(565,6936818037214422122542),(566,8633918497493259206703),(567,11585118278274758623263),(568,7933045819780329840787),(569,127005405274158),(570,132500815093791),(572,8486322025806873804846),(573,136904970019023),(574,14564294809),(575,1121528814138679501),(578,68727262289997),(581,98967590600750),(582,93698650796019503876988959),(583,190221619118106),(584,1058448728715903022),(585,8633923006042299793455),(586,486447589735653418),(588,1062978719843835950),(593,132506654679086),(594,1053928081825472543),(595,14228791503),(596,76171219020335034714685486),(597,11878760480),(604,16980181149),(605,203417369485362),(606,132502493650990),(607,1085494515199189038),(608,7505115550092362133623752429551632),(609,34760565381070958293868591),(610,856725237389638826925274415130),(611,321),(613,9187523487737104834675),(618,127005002620974),(619,851283145722650670),(620,15705333875),(621,11140472878),(622,15705358563),(623,1085466478256726062),(624,70730646931628243549503534),(625,14564384972),(629,136903090479137),(630,16174973137),(631,9298240006267967332398),(632,16711885004),(633,120410416431258),(635,1058448726903808046),(636,1139513521672708142),(639,1085497817961938990),(644,9334894760748007702574),(646,124807925784691),(647,26297162157928485549760538),(651,842267148361449518),(653,11807051242935553966112),(654,132503701921838),(655,6936818029516498550830),(657,15053047625036465766440),(658,13282196226605859799080),(659,238055407861792),(661,432),(664,8671005645374336581678),(665,1121496366464622615),(666,1499250),(667,8388870173),(668,139104396075184),(669,1139543212715114672),(670,1117024664621220008),(672,98968060395688),(675,3288711207),(678,134704470073458),(680,517946396431990816),(681,14698553551),(682,12683968544),(686,16978788380),(688,1099002567986659442),(689,139092180598814),(690,16644522016),(691,842271545871089778),(692,15235178610),(694,132505379938511),(695,139104395911375),(697,2072609),(698,777520040665255825968759955489),(699,16979820577),(702,206716307144792),(704,138554371817644),(710,1657386792527921200),(711,1657386792527724592),(712,132506722140336),(721,1139540460714762354),(725,206716307046488),(727,1053962173465280683),(729,8338874180054748971122),(730,206716307144808),(731,14161436786),(737,842273747646120104),(739,15436898419),(740,139104933028081),(742,3691397142),(744,47832447205401),(746,1053969871657287846),(749,1450016),(750,15906717885),(761,517972787932479526),(763,1085485721588998279),(765,9150566911256583331915),(770,9335169523759611019379),(773,136903157612701),(774,626472622134709627167352127603),(777,32989308665882),(779,76171182131347188388020378),(783,517972787932512298),(784,26391433527334),(785,175924612169745),(788,1950106471098531871),(793,14315123789751604543522),(797,15089887040847405711394),(798,8053899350),(799,3449143),(800,10537345169),(801,3514655),(802,3547451),(803,1135043453391888414),(805,138550948839478),(806,393248),(810,3383583),(811,614088989542148389490777800792),(812,3154378769),(813,98967590625448),(814,4612167953620597465117),(818,6107578394),(820,11031603344631304355874),(823,9298276019114752237646),(827,3481903),(828,11409866798),(829,3547439),(830,9298240006267967594703),(831,175930249535536),(832,16980181180),(833,842273747041992818),(834,3383607),(835,1794248),(836,579422134970316159343226077299),(839,3547447),(840,1085497266461548689),(842,491568),(843,265735469839654938),(845,1135037413930401981),(846,80273610948638),(849,62126433763345),(850,1085497268072161425),(851,3547457),(852,1035908187906162790),(853,6936818044912748806259),(854,1103481976277581939),(862,517972787127312463),(866,9150670557827942711495),(869,16174932166),(871,7505070978810781986970028349177906),(872,111230473644551594096066590),(875,6899902032168378056819),(876,3514715),(877,428),(878,1080944184179867760),(879,63779392602162),(880,9334894774494520754291),(882,62266394973562410019053594),(886,1638557),(887,927827290380050463),(888,13245325261404917006384),(894,3416427),(895,4243233054552609906714),(896,1139540460647653546),(897,8043622688235273388188),(898,13873068562588793446430),(899,16174522521),(900,15089999657227509891106),(902,1053922586415644778),(904,13892788369),(906,8389091376),(907,1657386792527724591),(909,85771570913311),(910,3449203),(912,10551929453568162258970),(916,950359589014364275),(917,113259898847265),(918,1116971880075763743),(919,1693422187489157224),(922,1121499673859096746),(923,63225878470678),(927,4026925088),(928,70729761325728686972256298),(930,13577348635934796931113),(931,517973337956999210),(933,70730646877534465519370282),(950,70730646787462470421659686),(955,108203325485551235583762470),(956,810742502202212376),(961,74962256289203565623631904),(964,9335174030111171772494),(965,1085484072120484009),(969,98967590600871),(974,1085497266461343889),(975,129206845038727),(980,132506722181320),(987,129207314800794),(995,74962256072979097403523103),(1000,132505379922118),(1004,16980254927),(1008,80273610948654),(1010,819735405792378934),(1012,707150362641645626),(1014,113812741693515),(1016,1135006073687965820),(1018,981883686357368922),(1019,136905372205213),(1021,9335137998015014060238),(1023,238048294338592),(1025,139103724765391),(1027,119857237147681),(1035,7895891077217609244702),(1036,420),(1041,1441290985154633760),(1045,113261911916591),(1061,75264524660114467851730974),(1090,59487983428382150590640564383324520527),(1094,68727597850732),(1108,129205167063086),(1118,124528251687765581783891993),(1134,1085496716705767594),(1138,13893189713),(1140,129207314809039),(1146,1080992561818869790),(1153,104580717121460299104469008),(1154,1035945575932575878),(1157,68727597858920),(1160,3481959),(1168,544997684231667760),(1169,3547423),(1171,11142297321521979711530),(1180,13893157009),(1182,14315123789751940145186),(1183,68722698223645),(1189,1139543212648317130),(1190,132505648357536),(1191,1139513522008596634),(1193,17594266632214),(1198,113259361976353),(1204,139104395845792),(1205,8120565792),(1211,58830449360938),(1212,931042135330241528719900909616),(1218,3416445),(1221,3416411),(1224,481918149437308975),(1227,118211460325577),(1230,981863889644036127),(1231,1139547611097038878),(1238,16174932128),(1239,8486484121853924925523),(1241,138550948626493),(1243,1035930179346415677),(1246,886440030384621480387759759390),(1250,1053905541636317214),(1253,9150670557827942449320),(1256,127007553347719),(1257,10470228001),(1259,596758434119240261596547211430),(1262,8486479672687237652614),(1263,118211460325511),(1266,8486484158686758821927),(1271,1139535512979595432),(1273,102816753819802),(1274,138548934582302),(1283,3416435),(1285,13651153631026661179442),(1287,7583686688),(1292,8486322008206566809616),(1293,118211325395022),(1294,2312442300355490579888528234397719),(1295,13208332681418425950255),(1297,129207784136843),(1299,1139543212648317098),(1300,1693419988130340967),(1306,563012083009585200),(1307,3481963),(1314,891425031574052344718489354278),(1315,132505044328583),(1322,131951059410991),(1323,1711436585461702716),(1325,13577366650333239574575),(1326,3449191),(1331,9150670557827942711496),(1336,66528037625944),(1337,2312442301262406305528384630046738),(1338,9150548945243297022104),(1344,120410483581133),(1347,14905419600110645796898),(1348,819734300642893855),(1353,68727597850712),(1354,102816485294234),(1355,86441553801710807428620317),(1356,8634112156672665083962),(1357,175930249314333),(1358,13356005721448725102666),(1361,12765628834200219279389),(1362,1135039612953886928),(1365,413),(1369,3209981194294905790490),(1370,13208413754460270772294),(1375,9298244509318241714380),(1376,8634112154473641828406),(1377,16174932170),(1378,3514711),(1379,9298244509318174343337),(1382,14698537165),(1385,113813010128967),(1387,129206576603341),(1390,97315167920157),(1394,131951059927073),(1397,7302553858654636807934968194465862),(1398,11879260192),(1399,1396163716932059167),(1403,66528037167136),(1404,819754099772031030),(1406,4464621029226359152672),(1407,927841588460568607),(1412,9335174029561348718773),(1416,36574249204354882658869273),(1421,1612416773058781282),(1423,9298240006267967471818),(1424,1135020364116910111),(1425,13208413748962376736809),(1427,4381495706021261461097490666356870),(1428,1022419930287661190),(1429,1396179110094872614),(1430,175930249535520),(1431,7600900817820719300686),(1433,1558295504352436253),(1435,128108608487631),(1439,14020088512500852465771),(1440,8486186851289478258711),(1441,132506990485703),(1442,132506990485680),(1447,13318999609771288756258),(1454,9298194903193631940710),(1456,8855473083357954695207),(1462,132505044304017),(1466,114363102470279),(1471,10470162465),(1476,131944684052510),(1479,1053962173465280650),(1483,48384350666774),(1485,1080977165501472815),(1488,1085480771773603887),(1496,98416425255046),(1498,1396146124410445865),(1502,1058470171944542378),(1503,1139543208419590174),(1507,1396179110363324454),(1508,29922832695026112912244742),(1509,70730646931628243616350342),(1511,1035945575932190859),(1518,1049465171377447046),(1522,129207784546474),(1524,9664323631),(1525,13825605679),(1529,1085496717980688557),(1531,76170370389031857075880091),(1535,401447),(1538,98967590600734),(1541,62126433886240),(1542,9298244509318241452204),(1544,102816753819818),(1551,103366957998188231465033759),(1561,138553096478876),(1564,175929444130848),(1571,130304208887976),(1572,13577348635934797389872),(1574,1085466478122246174),(1576,1441214007192444960),(1577,11806479219253095694365),(1579,886440030384621484793053626398),(1581,13893189777),(1583,1139544862318485692),(1586,9150548930945954291766),(1587,1117024664621293736),(1588,623996742093032377855321178280),(1589,9298212975317508284491),(1590,8633913996085943459883),(1593,16174948399),(1594,15503081502),(1596,1053962173465305226),(1597,9298280541963685331113),(1606,13208386729564038815782),(1610,623996742093032377854448730280),(1614,9298194954321929101383),(1616,70730646931632093517660294),(1617,131951059410974),(1618,9298276032309361516649),(1622,114363102445643),(1629,9298122849998177460310),(1630,517946396431958042),(1632,1035945026109628550),(1633,981870491076845706),(1635,914334090999971996),(1639,124806650757288),(1644,8043694750228364476572),(1647,1035927976699158551),(1648,1540347076943732758),(1658,11585257889863207108638),(1659,132506722099376),(1660,1035941169831927838),(1662,1139513522210095258),(1665,1053941280395296874),(1668,927840490828922958),(1669,8486430115490425069607),(1673,85768014356507),(1677,1139514622124163105),(1680,1035926881885814886),(1682,9150620988537844391975),(1684,136349106503727),(1685,1085495067438088337),(1687,8634058125025498710151),(1688,1396163716931960863),(1696,11807051242930184871984),(1700,126454038577185),(1704,747805852612901954708832616486),(1705,1085496717511073962),(1715,118761148645521),(1717,1067482318263410859),(1726,549957784193497929607120731413282958934050),(1730,131951059927087),(1734,1121528812259319953),(1737,27505091709235301881978902),(1744,8855419025868774957083),(1745,132505111232672),(1749,119857237680263),(1753,851283145185796126),(1754,9298240005716868702286),(1757,1080962878159519856),(1758,111829881506892948957519927),(1759,9298244509318241558704),(1760,139102919393461),(1762,108203104088588605979025455),(1765,131955220676655),(1767,138548129792079),(1769,1035941170838364191),(1772,11812552750),(1773,1058470170803527819),(1784,9150548945242827260056),(1786,9298244509318241714383),(1794,842273747645841542),(1795,1035907085978165279),(1797,11812519982),(1804,1360149213027319846),(1809,8671005662968670707846),(1810,203417369329699),(1814,12766200854575619227674),(1815,109412029908202684592807978),(1816,132505043869767),(1823,1049465170840576134),(1840,12765664862997775466522),(1841,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53420083ff1be1 0x7ac077c02b0272 0xd0c3e2801b0272 0x32f200dc09700de) (w 0x5ac10b813d007a 0xbbc1768bc7176a 0x1a5434780c7017e 0x98c29585cd0352)) (q (w 0x1ef43e78a0f0466 0xd0c00d87d70f8a 0xdbc33f409780de 0xbcc353868f0c8a) (w 0x4ce1ca837681e3 0x5a603783430f89 0xd0c4118b2d0fb9 0x5a4555869f00de))) (q (q (w 0x6241524191812e 0x2ed46be40c7818e 0x1944081811b075a 0x7140638001027a) (w 0x184c167803102b6 0x10442dd8c5f05d6 0x12ec2d8820f0b5a 0x206434786450e3a)) (q (w 0x6a427a853f0a56 0xd0c05184d104c6 0x64404b801b00de 0x3c43ee403182d2) (w 0xd0c01880978a56 0x9ac0b4801b00de 0x8cc2c6401b80de 0x28e275824a8063)))) (q (q (q (w 0x6e03785e10035 0x191a037c0951181 0xcec03e4095802e 0x6a401581390542) (w 0x40e00b828080fb 0x12940a281b30ed1 0x295a08dc1390faa 0x6263ee816985e6)) (q (w 0x30a0c8ca0f1181 0x30e13181cb01c2 0x38606d80790f89 0x38607085e101b5) (w 0x384057c4f5015d 0x4043ed41a781b6 0x69a080c04300f2 0x150c11c41b58ae6))) (q (q (w 0x1cdc7308047017e 0x36f436d86d9197a 0x1c740d4840d1c4a 0xa8400b40479032) (w 0x13d408041c58f8a 0x1dc2080c1a701b6 0x1f7406f81450366 0x10c0b480df8272)) (q (w 0x71408081698236 0x2aac39981a7036a 0x1e416541018036 0x1e608080db0bc2) (w 0x21220d3c15b07f1 0x127c03e884d0d7a 0x6c03c81a910aa 0x2fc0c180cc80fb))))) (q (q (q (q (w 0x1cdc70c82ed05de 0x72c37f8991007a 0x227407f8046817f 0x2fc0d488190e3a) (w 0x1c7425d867b093e 0x1a3c13180c71032 0x11e0d4801b0a56 0x232437f812b0fad)) (q (w 0x13d40d3807d008e 0x404295867b01b6 0x3502023c0790036 0x11c00d8aab0d3e) (w 0x4ac3ee407d81c2 0x1e403e86ff0e2a 0x15d408080e1008e 0x1a3c322807901c2))) (q (q (w 0x11e18f81010a56 0x11c03cc0170f89 0x1f400b856280fb 0x5c19a40bf808e) (w 0x11c03e80bf018f 0x2fe25a8098808f 0x1f5206dc573008d 0x1f400b87d70312)) (q (w 0x5a400d821f130a 0x11c03e821f130a 0x25aa023c01b01b6 0x36e14f807d8a8e) (w 0x233440481ad1189 0x1a3c304858501b6 0x12ec10f86fd0a56 0x1e413188190e3a)))) (q (q (q (w 0x1e405780470036 0x19143838cf4815f 0x127c3e6852b102e 0x5c3ed80af0056) (w 0x1e603c8263008e 0x2be00b85630f89 0x2643e68707102d 0x2bc24f802b0fb6)) (q (w 0x1e6023801700f2 0x127c3e680f30ab9 0x6c3e287d50396 0xc2203cc079002e) (w 0xa7c0d280af84b6 0x382c1e581810346 0x12c326822903ea 0xde4304801b0536))) (q (q (w 0x1a3c023884f0fce 0x2d3c29240db8a56 0x1db464681a506ca 0x382c1e581810346) (w 0x193417f82fb0452 0x17d41bc85850096 0x214c42a884f0fce 0x6c18f881914ba)) (q (w 0x38614d804700f2 0xa7c0fa822d015d 0x14ac347804b0c9a 0x71c1158926815f) (w 0x2bc17d844081e7 0x161454c804b0c9a 0x1f9c2fa8609008e 0x206452e818b109e)))))) (q (q (q (q (q (w 0x1e4295867b01e6 0x2be00d885510a6 0x2be05780e101b5 0x12d44db40db8aa2) (w 0x2f1c06d818b0096 0xc7c057852b0d1e 0x15cc03c85e100f2 0x2be19787a880f3)) (q (w 0x4f414582650b99 0x18cc37c8a45031e 0xbf4180870902d6 0x2974555869f063a) (w 0xbf422040db9032 0x2aac34f831d0c9a 0x386079881914ba 0x1d64311805d01b5))) (q (q (w 0xc744d987f702a6 0x2aac34f80470b0a 0x1e442e884f0fce 0x2a643e280170bea) (w 0x40a02ec8530036 0xbda06dc01b00f2 0x10a440340ff838a 0xb2423a846f0366)) (q (w 0x191402380db01be 0x1e440c871d0a56 0x3fc13182f70272 0x174061851a81b7) (w 0x14ac3478aab0d3e 0x17606d801b00f2 0x2a640bd83ef0481 0x206452e80470536)))) (q (q (q (w 0x6a406d801b00f2 0x3c4467405d80ba 0x1a3c06d805d0186 0x6e00d80790a56) (w 0x287202ec7c500ee 0xa7c15182fd045a 0x2aac34f831d0c9a 0x31a061c52b0d1e)) (q (w 0x6c18f80c780f2 0x1fdc0e8405d80ba 0x17409c801b0132 0x91c6d1401b808e) (w 0x31c3e2405d8802 0x1c1c5bf40c7802e 0x6c02e80ef01b7 0x11e0638139008e))) (q (q (w 0x31a077c7090a45 0x25c13540c7838a 0x6c0238017018e 0x6e00d85e100f2) (w 0x3541ec8397030d 0x11e27d8181067a 0x5c00d85ef0f85 0x25e00d83e680f3)) (q (w 0x20b417880b30e7d 0xbe441640b38036 0x31e00d811f0f42 0x344c0a082050b55) (w 0xe041ca87cd1cc2 0xb42f8825d120a 0x1f5c3ed85150f8a 0x1c8c36d86d90fa6))))) (q (q (q (q (w 0x179406380171556 0x3560638535018e 0x398468984b507d9 0x6a41c083950f9a) (w 0x1b6400b8aab0e46 0x316c15a40f18db6 0x28c00b87d701e2 0x10f429a80d5038a)) (q (w 0x13ea06ac01b01aa 0xe0419e85450b0e 0x8ec3ab8c5b1272 0x87c1488a5d0dfa) (w 0x1e8441d84d31032 0x20fc41e8077023e 0x1f0c00d80d5105a 0x5043cc40778036))) (q (q (w 0x29740238c8c81ff 0x1f5c40c851509a6 0x5c3ed87d50fa6 0x14d403b85e501aa) (w 0x12d4368404780ee 0x1f5c28a8b7f1946 0x2aac38783bf00ef 0x28c00b87db0fa6)) (q (w 0x11e06a80470272 0x11c06ac5ef018d 0x11e023801b07ce 0x6c19682d50c95) (w 0xf0c00b831f002e 0x40600d87c3008e 0x1261f7804912d1 0x1243ee8095025d)))) (q (q (q (w 0x40402380170f8a 0x1b12024c1010bca 0xf5c1c085450ab2 0x1bf404ac3ef1586) (w 0x1f543e984d3043e 0x179400b80470092 0x17bc08085350202 0x120403240498202)) (q (w 0x11c02e894d029a 0x179400b80490272 0x11e00d8049087a 0x6c21e8a0f107d) (w 0x5c1654049808e 0x3c41ea4065808e 0xf6c29a80170f8a 0x1f6c3e982331242))) (q (q (w 0x11c03280170fae 0xcec4e940498092 0x145436880f1896a 0x1f5c3ed87d30466) (w 0x194555870f0272 0x12600b80470092 0x196445e836b0e9d 0x5c3ed87070eea)) (q (w 0x1c443a740659556 0x52419187750462 0xfbc032879905e2 0x2aac34f87c5008e) (w 0x122032c049002e 0x1260328139135a 0x122032c13901e1 0x12400d83e701aa))))))) (q (q (q (q (q (q (w 0x14fc059831e8093 0x47c3d08049087a 0x31b434b40b38036 0x47c3d080eb0166) (w 0x11c00d882d0f86 0x362023c0490bca 0x11fc3c440498076 0x179421e40b38786)) (q (w 0x6c043882c81b3 0x315c5ff864c810f 0x7b448880170be2 0x220a043c047010e) (w 0x1454228866f1216 0x382a075c1ed1222 0x1543b340f18bb6 0x40e2f280c68203))) (q (q (w 0x8145384087810e 0xff403d412f8fb6 0x14d2097c12f00f7 0x2faa043c0c7010e) (w 0x35404340c788ca 0x1f4c09781a8810f 0xf8206ac087002e 0x1f2455580d50e1e)) (q (w 0x1f6c3e98515008e 0x25c04340d5802e 0x5c3eb409781aa 0x21c21e85e5012e) (w 0x5540f540878036 0x5c15c8086812f 0x75c29a40878aca 0x21c4e982050942)))) (q (q (q (w 0xac0d4801b0f86 0x1e402380170aca 0xeca023c103002f 0x364023407980e6) (w 0x93a00bc01b002e 0x5a00dc6db158a 0x14c400b4047858e 0x77c1ca818c810f)) (q (w 0x48c44740d5802e 0x5c41f81f70fae 0x171c29a80d481b3 0x35600b8395054e) (w 0x40e00b84970dad 0x5c08186190135 0x48e09380168207 0x236a093c6ad0775))) (q (q (w 0x1cba097c8c501ae 0x1c8c46688cf088e 0xac21b41499556 0x5a609788d282a7) (w 0x211439080e909e5 0x22430f80d70702 0xdec39483a082f7 0x61e00b8a9505d2)) (q (w 0x5ec463855b029d 0x7b451b852b1246 0x23040f28424829f 0x1f7201bc017006e) (w 0x53c3e9817b81ae 0x70c08785e3006e 0x134c4634189802e 0x63e1368016831b))))) (q (q (q (q (w 0x5a0d1c26f002d 0xc3400b41ad84e2 0x7161858016836b 0x5a0e5c1db002d) (w 0x159c00b41cf83be 0x44e089801683a3 0x5a088c111002d 0xb7400b410f821e)) (q (w 0x75616c801683a7 0x5a085c10b002d 0xb8400b4107820e 0x76e172801683af) (w 0x5a0efc2e7002d 0xc4c00b41e585c6 0x7c6174801683d7 0x5a0f9c275002d))) (q (q (w 0x77400b40cb8196 0x7d616b801683bb 0x5a0fdc30f002d 0x11c3f4420f85b6) (w 0x8e61928016844f 0x5a11dc9f3002d 0x185c00b409b8136 0x93e1bd80168483)) (q (w 0x5a12ec383002d 0xf1c00b426384ee 0x346068801684db 0x5a137cc11002d) (w 0xe1400b42718b86 0x9de66c801684eb 0x5a140c0471aa1 0x100c00b428799fa)))) (q (q (q (w 0xa6e02382f48523 0x5a150cdb3002d 0x10b400b42b5998e 0xb1e22180168573) (w 0x5a167cb2f002d 0x119c00b42d39652 0xb66235801685af 0x5a16dc46d002d)) (q (w 0x1a0c00b42dd9bb6 0xb8e381801685c3 0x5a172c6ab002d 0x124400b4147828e) (w 0xba6380801685cf 0x5a176c493002d 0x126400b419d833a 0xbc6454801685df))) (q (q (w 0x5a179c4a9002d 0x6f400b40a98152 0xbd639a8016837b 0x5a17bc9ef002d) (w 0x1b5c00b42f989ae 0xa9e153801685f7 0x5a17fcbf3002d 0x1b8400b43098b66)) (q (w 0x14e02980168617 0x5a186c311002d 0x70400b430f9a36 0xc4627780168383) (w 0x5a02dc05b002d 0x13e400b431389ee 0xcce54a8016864b 0x5a01cc039002d)))))) (q (q (q (q (q (w 0x145c00b43358a12 0xd0e28e80168677 0x5a1b5c51f002d 0x381400b436f891a) (w 0x78e0f1801686ef 0x1320bcc179002d 0x253c00b404d808e 0x8f6023823c802f)) (q (w 0x30a1bdc04714e5 0xcfc2454047808e 0x20fc35187568187 0x23456085b0867f) (w 0x30a1c1c0bb0116 0x3a41c2c33301a2 0x107c18443978e42 0x236a184c33b03a2))) (q (q (w 0x8f21cec8cd0892 0x230446a8721018a 0x248c41f8801115e 0x90c1d3423d8a56) (w 0x31420d82a4875b 0x17c402d43bf8d1e 0xf1e07c82b28787 0xc821e5c4db0e7d)) (q (w 0x2a0419c43e18452 0x15821f3c56d148e 0xf9c00384190a9a 0x398c4624007897a) (w 0xbac25582f887db 0x376217cc1d703e2 0xfe60d683f589be 0xffe1a183330185)))) (q (q (q (w 0x27721fcc3f905f1 0x2c21c83e70ada 0x9141b343e78bc6 0x360f28287001a) (w 0x340028c7b08f1 0x93c34483a1013e 0x361a1831f0bc6 0x20c41a0817d0331)) (q (w 0x254c3908cdf107a 0x5f629589230dca 0x7d41b3c1a30c19 0x10466978e0a8807) (w 0x106641d80d71089 0x76a20dc33d171d 0x7dc650441f85d6 0x22042fd88cc884b))) (q (q (w 0x1c84009442d873a 0x4e3eb883f03ee 0x20ec41a8e2f1061 0x227c717887c885f) (w 0x288c12e44399182 0x26c09381d68883 0x21cc442889e8887 0xc4c13780dc888b)) (q (w 0x93c12e4447839e 0x1bcc575425d8882 0x132224c28b0182 0x36d43a5404d8856) (w 0x15ac17480c288a3 0x171c12e4467839e 0x14ac35381bc84bb 0x108e3478422837b))))) (q (q (q (q (w 0x12e2235c1b50185 0x325219ac335148e 0x8a4236cc0d0712 0x11e612b81e488df) (w 0x233c63584d30099 0x1a40f68a37118e 0x1a61e18ca0809b 0x11fe085810702e1)) (q (w 0x12066fa8b1b07ad 0x265c343448b89a6 0xe82246c4370aa6 0x10760e7833b083a) (w 0x93c20e8123030d 0x63220ec48d086e 0x79412b82691416 0x5240b4831d05d6))) (q (q (w 0x127c555869f0386 0xe8440c871d080a 0x123412782fb039e 0xa20c6c41d000a) (w 0x2a945a2837d0436 0x63427686870b02 0x127c065845d08b6 0x73c34483a1082e)) (q (w 0x107400282fb049e 0x2dd419c4029891a 0xc24566818d894e 0xec06a838509ba) (w 0x77418442698936 0xa409184dd070a 0xc260e485cc85f7 0x16dc1bec2bb03c9)))) (q (q (q (w 0x48c17d80030742 0xd8a001c02904d2 0x48c0ee802998f2 0x7d430642698006) (w 0x105e20981e485f7 0x1e2a201c40306f9 0x196c26f845f1982 0xdf40d1809f1762)) (q (w 0x100c258843709c6 0x77406581230676 0x117c01185268807 0xd8c256834f084e) (w 0x14258843709c6 0xc134852b0806 0x1f4c0bd87d48047 0x229406b889c82f7))) (q (q (w 0xc9c08042699136 0x7b448887770372 0x1a7c0b4831d00fa 0x1f60e181491556) (w 0x5a420c842312d5 0x2841be82570292 0x14ac01181c30676 0x25ac0b441018246)) (q (w 0x40420882290292 0x7740e180030246 0x8c09182250046 0xc9e7178b5c8203) (w 0x10e2134c269113d 0x9a40a483e5064e 0x7b451b81c308a2 0x38bc3e643278246)))))))) (q (q (q (q (q (q (q (w 0xd3e3e987d50f92 0xc9c1f2c46f0c99 0x48c06580230202 0x1d02011c3850006) (w 0xaec1b5410184ea 0xc9e0d6828684eb 0xc9c32d83a704e9 0x9d62ed80cb0046)) (q (w 0x73c0ee80230849 0x25ac1ce43278006 0x54436184150912 0x10cc01e81590122) (w 0x14ac06287210c52 0x28dc36d8ac50c86 0xc0c191403d83da 0x56608f87a1108a))) (q (q (w 0x1f6a01ec03d0479 0x56401e836b92d6 0x8a419e83550112 0xc9c00884110b5e) (w 0x1a7c0ee81c30046 0x73c00182751556 0xf61f186288023 0x40641a81011089)) (q (w 0x14aa193c02303ed 0x8f40808089007a 0x70c01183270112 0xc00883a504ea) (w 0x125201ec1dd039e 0x1f743e487cd11ea 0x176c01e41018faa 0xc13a80110202)))) (q (q (q (w 0xb62001c1cf0386 0x11b411482450aaa 0x73c065800304ea 0x2a8c41840038046) (w 0x20d408f883d0f42 0xe00183848023 0x8e41e8419107d 0x11dc1aa81ab08bd)) (q (w 0x2b439081290112 0xf636d864312a6 0xf40bdc17b0fad 0xcec24f81ab8046) (w 0x70c00180e90222 0x73c014423d839e 0x2213ac23d03ba 0x2245c7835500fa))) (q (q (w 0x190c0ee80e90e42 0x70c0e780230db6 0xc11e827502f6 0x892004c1cf0386) (w 0x73c00484370ade 0x1da406b87668013 0x5cc03ecdcf0ed6 0x5ec4a980630252)) (q (w 0x35e24f802308a2 0x3a406b849f07c9 0x2400180cb0386 0x27421a423d839e) (w 0xb66217883c84eb 0xa5c13a81750041 0xeec07c860d0296 0x36ac144402188ee))))) (q (q (q (q (w 0x1f423b805507fa 0x224010845100c6 0x1b6c36c864305a2 0x254c16c8129015a) (w 0x7b451b834f01d2 0xcc41f085908043 0x2742388e3f06b6 0xf946d581170962)) (q (w 0xb6409480210e0e 0xd3c16889530112 0x190c36c8a37047a 0x2aac36d81ed0d3e) (w 0x32c0ee820f0012 0xc07481c3039e 0x8623581d68013 0x15604384b51b55))) (q (q (w 0xdb203ec5c70622 0x1f41f7843713be 0x1a7c00480f680fb 0x36ac65040099556) (w 0x7040748721023e 0x4c382809d8112 0x7dc1dd85bb093e 0x190c10780cb01d2)) (q (w 0x4e55587230db6 0x2b3419d849b0319 0x636001811101f3 0x1b6c32181f70139) (w 0xe0462d8118813b 0x1f543ee88f50a92 0x28dc009818d013a 0xc0e1800903da)))) (q (q (q (w 0x1c19d4013837a 0x1e0e980cb0222 0xd7413186151685 0x7dc19a8dab022e) (w 0xfbc00383d7044a 0x24001820f0026 0x1e0de84dd0382 0x14ac01e86a702b1)) (q (w 0x19e401389390232 0x127c2aa81d703a2 0xc0748dd90452 0x138400381c10012) (w 0x1c1fc8007037a 0x72414e40078012 0x4c0aa84468027 0x954149826d003e))) (q (q (w 0x4e1758203062a 0x9e0ec82430a81 0x56201ec72115fd 0xf432a869f1566) (w 0x75c12b81ad004e 0x22411481cf0026 0x1454378401383ee 0x1f4c3ed89bd0fba)) (q (w 0x3640448013007b 0xc440b784d103ee 0x4446ec8229093e 0xc074810f0226) (w 0x4e00381cf0012 0x15a40eb80a905ed 0x4c22081cf0012 0x7da009c0070006)))))) (q (q (q (q (q (w 0xfac044409d8012 0x36626381588153 0x8a406c80a906d5 0x3a4009809d05e2) (w 0x125c2ab40138006 0x7c1364119839e 0x33e41558774803f 0x72414e87c30fb6)) (q (w 0x7c3ff80e30d9a 0x75c189829305d6 0xa442b48167199e 0x354c11482450232) (w 0x3a408981111bb2 0xd0c0e780070006 0x2400981f70112 0x7146d5808681c7))) (q (q (w 0xbc40eb8245199e 0xd0c07184410ad2 0x2400181cf0026 0x2a6c3cc4013800e) (w 0x5cc0e440878fba 0x22407486e512a6 0x1a9c062815881c7 0x38a0c6c52b12a6)) (q (w 0xc004800703ee 0x1f7429b87988013 0x43c24f8009037b 0x1c8400840098006) (w 0x22436d86d90c86 0x74471687cc83a3 0x2436d86d9013a 0xc07480070026)))) (q (q (q (w 0x48c08780988007 0x1e001802b086e 0x73c12e807d0245 0x6dc1b94009800e) (w 0xc0328139014e 0xb4c257879e8027 0x19400983110132 0x4e09180090006)) (q (w 0x34c203ec2430299 0x14ac347826d0302 0x333c06e807c813b 0x71409081fb0522) (w 0x2740d4407d8272 0x6a4572803d087a 0x9c26f844109a2 0x2fc03e81d7035a))) (q (q (w 0xc4c00f8dd90452 0x4c220809905a6 0x73c00380090246 0xdbc08240078006) (w 0xac01b817b025e 0x106c22c40098352 0xa009c0c5081a 0x132453a401f82a6)) (q (w 0xac09c80450282 0x7c0018099004f 0x17406d814c807b 0x43c09d405d8272) (w 0x1904230816280fb 0x31439681a90416 0x27604c843d0352 0x1f4c3ed805300ed))))) (q (q (q (q (w 0xcec1d6865a80a7 0x27402940778196 0x7c02e8aab0e1e 0xe0018007007a) (w 0xc42003c2c10f91 0x73c2ab82ef0206 0x233c1c982ae803f 0x3e4050814f0f66)) (q (w 0x7c2f1849f0386 0xf60b981410b8e 0x76c1cb82eb067d 0x22436d8643007a) (w 0x15a01ec1730bc6 0x5040b9803d13ea 0x233a01ec003093e 0x53c03f87b315ba))) (q (q (w 0xed4343818506e2 0x127c1f884651272 0x13cc2e3801f0bc6 0x1fe1c281c301a2) (w 0x62446483930641 0x1a9c1c2807f02ae 0x7c24f82950a56 0xf6001803d0b8e)) (q (w 0xf40bd81c301ed 0x7c29586a7093e 0x307c703403d8b8e 0x8c22885e30112) (w 0x1b6c5628173093e 0x70c12783a1080a 0x1fe2e3801f030e 0xd0414d844d117d)))) (q (q (q (w 0x116404280a1193a 0x254c2f180890d12 0x2614243807f0252 0x8c10f8a071c4a) (w 0x61c0e1849f08a2 0x1b6c56283a1080a 0xf42e3801f049e 0x70c24f817b0006)) (q (w 0x171c00f803d030e 0x3541f38306803f 0x14bc343403d8006 0x196c0f2823b0996) (w 0xe843448245013e 0xf409183ff001a 0x7c1a184290bc6 0xcea006c003049e))) (q (q (w 0x44407481c30356 0x7e06a849f001a 0x8a40c689f50ffd 0x14ac24f801f1bb2) (w 0x3a400185e30112 0x35a00fc00d021e 0x7c08c80e90386 0x38a01ec5c7001a)) (q (w 0x3400f807f8bc6 0x65434e409d8006 0x6d404e8c0500ae 0x444192844305d6) (w 0x171c00681190226 0x1fc043403d807a 0x7c29586a7007a 0x7e006810f0006))))))) (q (q (q (q (q (q (w 0xbca01ec49f060d 0x24fc27d82290a26 0x1e6467c8911138a 0x7b43e98bbf0fba) (w 0x178c044803d02fa 0x43c00f83430232 0xc2fa800d01d2 0x154091400d8b8e)) (q (w 0x11e200fc5c70622 0x7c014403d85d6 0x8a014c1c1001a 0x2b14134817b0026) (w 0x4e04481c10db6 0x178c00981c30709 0xc006801f0052 0x79415b83ba80ab))) (q (q (w 0xc2f180890576 0x15e192800d003e 0x114418c86bd117d 0x12ac1df407f84d2) (w 0x7c40ed825705d6 0x31403f81c30a56 0x1b6c562898b0022 0x15402b85e30112)) (q (w 0x3400f821f0006 0xc02a85e3000e 0x131202ac00d003e 0x15e2f1808903a2) (w 0x87c4c580030052 0x154074800d003e 0x4c0e184e08053 0x3a401480570bc6)))) (q (q (q (w 0x7c10f898b00aa 0x2ba009c00d0006 0x55a00fc4f10c06 0x3ec297805f057e) (w 0x12d41b184ad099a 0xb541c885c900c6 0xd0c001899f003e 0xccc26f401f8026)) (q (w 0xa60e782e71bb2 0xfbc1ea83b70745 0x15600981c1001a 0x181c15a828d05c5) (w 0x2fdc27f84af0876 0x2f94177847b0052 0xa3c02a81cf0aae 0x342e3800307de))) (q (q (w 0x4e00f80130686 0x105a00fc21b0a4d 0xe1400f81fd04ae 0x262c0e880110262) (w 0xc2f1852b0d4e 0x34009825d043e 0x342f1825d000e 0x74407480130006)) (q (w 0x4c12e85e3000e 0xc18f8003001a 0x4e00180a3001b 0x37c51a83170101) (w 0xf6c2b980430236 0x97402e8139099e 0xc00683f70026 0x6c09b8b968027))))) (q (q (q (q (w 0x118424184f10392 0x6a4001801307ee 0xc18f800d0056 0x361f08e0a8007) (w 0x36ec68481350fe1 0x4e3fa8d211a06 0xb8c0c9837f0565 0x75c0f581b51986)) (q (w 0x30cc593401b839e 0x45c171809304de 0x50423e87111986 0x10841588778803f) (w 0x3a40e282270542 0xa40ab83728053 0x1742f8801f019e 0x82400d8311081e))) (q (q (w 0xe41bb82c703ae 0x17941778be503c2 0xb406a85350b8e 0xca200dc1cf0006) (w 0xb4014c1110226 0xb6091801b0006 0xb422085c70a69 0x6e091801b0006)) (q (w 0xf0c016c2bb0571 0x9c12540558006 0x15602a80a300af 0xa02fc27103e1) (w 0x17c400140818bca 0x2ac0168002813b 0x143448534805b 0x27400181dd005a)))) (q (q (q (w 0x161c2801b00aa 0xb60c782fb03e5 0x29e187814b0e35 0x7b451b834f0796) (w 0xbac32d81930a6a 0xb40f28287002e 0x1400d80550006 0x1fa016c0cb0386)) (q (w 0x1b6c56281a9025a 0x14d40e182bb00ff 0x1d7a057c00303ca 0x2bc00340bf8982) (w 0x14016809d0a6a 0x2be00d800300aa 0x9c41bb83ad017d 0x1c7403180af04ae))) (q (q (w 0x14d400384511032 0x32c0ee802d013a 0xc00d80550386 0x29c029402d800a) (w 0x1cfa053c1eb0036 0x9c40c980a7043a 0xc340ed81f105d6 0xc0168aab0e1e)) (q (w 0x90c11f8270814f 0x7e40cd8376815f 0x18c05f80af0472 0x1c0f882570d9e) (w 0x206438e80a70be2 0x154002802d05c2 0x17a002c0030036 0x17940024007861a)))))) (q (q (q (q (q (w 0x64c1e540058006 0xa1c0f2865b05d6 0x12f41bb402d8196 0x1402e802d04e2) (w 0xb60ee80cb0006 0x32c0c9821b1929 0xf2c17581e480ab 0x63c26f846c80bf)) (q (w 0x32c016805500be 0x6c001800500ba 0x1cfc1148c68805b 0x63c1fa405f85d6) (w 0x1c02f81df00c7 0x17400d802d081e 0x160408003000a 0x6c00183c31795))) (q (q (w 0x330a003c49f03ba 0x1fbc204402d896a 0x123c332836110e2 0x1b6c36c836300b2) (w 0x2be00a8952814f 0x29c05782d70aed 0xb41e3819b0436 0xd3c2f88445089e)) (q (w 0x244451b871d000e 0x70c07481ed1032 0x6c00181d303ba 0x127c002820f0196) (w 0x32003c0030a6a 0x44419d819b00fa 0xc29586a7000a 0x29e09788cc805b)))) (q (q (q (w 0x77400d80690005 0x2fe073822e80d3 0x41c19d819b0019 0x1fc057804d017e) (w 0x29c04e806908a2 0x14ac353802d04d2 0x140e180e902f6 0x1c00d8003033a)) (q (w 0xa62003c0030a6a 0xcec29d80930c2a 0x66c10d82a90f26 0x14ac353800d0326) (w 0x17410781d30196 0x360018005000e 0x3402a805d01e1 0x1e001801b000e))) (q (q (w 0xbe2006c1710185 0x754306402d800e 0x1c0028021031e 0x14d4001830d0036) (w 0x1f401640218006 0xee4650404d800a 0x141e1802d0056 0x156026801b0006)) (q (w 0x5b40ca802f0299 0x4840e281fb0026 0x41c09c801b0006 0x8bc0eb80050216) (w 0x1540168053027e 0x1c3c0108007009a 0x6c0f68a371556 0x1c1568678800b))))) (q (q (q (q (w 0xc29a8003000a 0x6d43c983ca800b 0x4e18681d705d6 0x4c0eb840f00bd) (w 0x1c002805d081e 0x1403180030036 0xe0408003000e 0xc0c4228a971149)) (q (w 0x161178087063a 0x14f2003c05706f9 0xf5c28883750712 0x2dfa009c19f06ae) (w 0x6e143801700ee 0x25744ce86bd0ed1 0x51411781c500ee 0xdf400d8101027e))) (q (q (w 0x17b404481e50d12 0x1c0ee81c30006 0x4943b0401b85ce 0x863b883930eba) (w 0x8200bc0170aed 0x8bc34a84610416 0x10b40a2813f0172 0x70c17580ab0202)) (q (w 0xb9c0f68a371032 0x2840f280170352 0x1c00d837d087a 0x6e1148472800f) (w 0x7c4001800704d5 0x5d463385d4800f 0x9ec0cf835713a2 0x860e780030676)))) (q (q (q (w 0x840d181cf05f5 0x1752016c0cb000e 0xc22017c34b0a5a 0x1a1c002811f0282) (w 0x190c2f68089005e 0x73c29586a70db6 0x68c32d8197005a 0x1c12b80210196)) (q (w 0x32c09340058006 0x32c1b381cf03ea 0x42010c1cf03ea 0x224344810115de) (w 0x1a3c36d86d90bda 0x77400280210a56 0x1c12b81c3039e 0x2bbc069402d8006))) (q (q (w 0x27c1d081010022 0x1b643478021005a 0xc00286db0a56 0x1c0ee81c304ae) (w 0x840034005839e 0x8657781008023 0xac0ee81c30d12 0x73c295868f0352)) (q (w 0x27c1d08020805b 0x15c295868f005a 0x140d4843d0022 0x7740e781c304ae) (w 0xe14001826b000e 0xc2c1998540800b 0x14441a483d6800f 0x382a008c19f06ae))))))))) (q (q (q (q (q (q (q (q (w 0x860e78dbf0a0a 0x1a6c4eb8597166d 0xc10d84f3071e 0x73c26c8021039e) (w 0x37d2010c003000a 0x841f785af0a06 0x128c32d828703ca 0x32c00281cf0006)) (q (w 0x196c008833b0346 0x32c00280030946 0x2b1a010c1cf09b2 0x17b4344402d848a) (w 0xbe0e781dd0006 0x20c441a865d0f41 0x1363e1883d108a 0xd8c029c52906a1))) (q (q (w 0x196c0d1833b033e 0x32c00280030946 0x1561be81cf09b2 0xcec0cf80530dd9) (w 0x1364016865b0346 0xdf40658003000a 0x21a02fc1cf00aa 0x14ac2e686a7018a)) (q (w 0x17b4044805f009a 0xb432d81a3005e 0x841be825700aa 0x73c06580050006) (w 0x7c2002c00500ba 0x141c24007800e 0x210a002c00304d6 0x1f32010c7db07d6)))) (q (q (q (w 0x6c441a402d8362 0xcec088802d07d6 0xc2f680890026 0x73c26c800501d2) (w 0x8400d896a805b 0x44419d85ed0112 0x6e00280e90006 0x1312010c5ed0005)) (q (w 0x6c010808905a2 0xb436d86430db2 0x6e0e7800501d2 0x44408381b1100d) (w 0x3a400180130676 0x4e0d481cf09b2 0x82c4ae8903037d 0x51409f8461045e))) (q (q (w 0x1f426280c501ca 0x1b6c40c86d90ae6 0x6c0d4843d0026 0x4e0e7800501d2) (w 0x196c6e086e50379 0x14c0cc80890946 0xcec0cf85ed0022 0x3a4001810f0222)) (q (w 0x73c26c80050196 0xe3400940118026 0x140c552401b8006 0xc00d83ef07ae) (w 0x74200dc013039e 0xc00d85ed01d2 0xb60088005039e 0x224016820d0989))))) (q (q (q (q (w 0x1407480030bda 0x17400d8011039e 0x46001826b0026 0x4440898167054d) (w 0x7ac1724013872a 0x41c085817102de 0x19e428683d88037 0x11aa016c14704ee)) (q (w 0x4c00d802d0616 0x44002800309aa 0xd7c2858678805f 0x4c00d802d005e) (w 0x44002800309aa 0x135401480048037 0xb600d80110006 0xbe220850b04d9))) (q (q (w 0xc002801b005a 0x1f94054869c8037 0x44408984d50bda 0x4400280e90006) (w 0xe45768dd8805b 0xb4406940398022 0xb400280e90006 0xe436d86d90c86)) (q (w 0x1314069404d8036 0xe436d86d9009a 0x3a4001801b005a 0xc2c233402d800a) (w 0x41c085800c8073 0x3600184d502f2 0x7c0ab8c331be1 0x12fc1f7828304a6)))) (q (q (q (w 0x8400988dd019e 0x14008800309aa 0xb40028039001a 0x13543f0400d8022) (w 0x4400281110226 0x14006802f0006 0x94c0b2400d8006 0xba40eb809b0b2a)) (q (w 0xc2c6ec80c3036a 0x37d2009c00309aa 0xfbc33c83d70a0e 0x4401680050026) (w 0xdaa006c00d0006 0x8a412380890dca 0x140748dd90bda 0x340018011005a))) (q (q (w 0x1c32009c057001b 0x42c11382cf0432 0x201a00fc0e9020e 0x3a400f80590052) (w 0x135436d86d90352 0x1400180130036 0x3402e800d0022 0xc2f7800304d6)) (q (w 0x4440898170800b 0xc2f08004801b 0x162e382408007 0x231c4678ca51b89) (w 0x2d042e64011908a 0x4e40c863f053e 0xbac0fa80170095 0x6e3c18002802f)))))) (q (q (q (q (q (w 0x153c3c188e50e2d 0x2aac38786050ab2 0xb2c3e380170006 0x9441e7401f8006) (w 0x1c5c49383db1a92 0x70c30285590466 0x19dc555870f0396 0x10f409c800303da)) (q (w 0x34c2010c01f002e 0x84014c7d716c2 0x18fc00f81a9087a 0x183200fc0031032) (w 0x7c00b86050402 0x18403282ca802f 0x29545f586211432 0x5e0e180170006))) (q (q (w 0x8cc70c89270655 0x6c33b843d1b96 0xc2e3867d03da 0x7e50787c68037) (w 0x4ac0d840218596 0x386449389e50fa6 0x6a40f686770466 0xa4016c003087a)) (q (w 0x840d4843d005f 0xc00d88190c7e 0x2bdc3e340218386 0xe60a4816902f6) (w 0x8c01b80090021 0x18fc0f689110292 0xc01c802b1032 0x2401681148013)))) (q (q (q (w 0x5ec01c81a9018a 0x70c00180210046 0x107c0254009802e 0xfc0f740178012) (w 0x10f400181450286 0xb601f87d28043 0x1a7c33b863f0042 0xc55581ed1032)) (q (w 0x15cc00b4021887a 0xfe12b81de806f 0x312412687111a51 0x2cfc462404d8006) (w 0x8cc10f8985009a 0x2aac38780030ab6 0x130c0758880809b 0x23141ee887880a7))) (q (q (w 0x156c52d804d00a6 0x20c00281490022 0x10f40148233034e 0x244431f80170352) (w 0x7b440c870f0cee 0xc00480371556 0x260e181da800b 0xa008c6690501)) (q (w 0x34c40444017941e 0xde40c863f0bc6 0x2d8441f87d7000a 0x562026c0170006) (w 0xf443e440538466 0x1561ed83c50702 0x2a1c39f83010501 0x10ac00082790ce2))))) (q (q (q (q (w 0xfa444f8b1f0702 0x372c03680670cfa 0x1843b588d50a7e 0x19dc45787d71002) (w 0x384464400183da 0x70c0f8405780de 0x286423287b080b3 0x16202ec0030316)) (q (w 0x1741528e1904ae 0x6a4062813f028a 0x18fc0f68677087a 0x14fc01680031032) (w 0x2aac34f8043087a 0x206431f81ed0cee 0x174698402d8006 0x10f40d4813f028a))) (q (q (w 0x33e202cc8190c7e 0x296c54e833d0fda 0x1f744e2818b0be6 0xb402c87d30faa) (w 0x2aac37e870f0ae6 0x10f40d48003043e 0x16002804d0086 0x142b582bb0c09)) (q (w 0x17610a896a809b 0x9e202fc0031a4a 0x22ac543829f04ca 0xf643f540638ffa) (w 0xcf4273838100a2 0x134c2f9810d12ee 0x19dc493807300c6 0x206431f8b2b03da)))) (q (q (q (w 0x1a6109864c80c7 0x9941d5406380c6 0x229c462829f12d6 0x17c59580630ff2) (w 0xc40c863f0c12 0x1564209860480bf 0x1de555869f0e8e 0xcf40398b6d1061)) (q (w 0x1d5c03b82170a02 0x20ec560883d00c2 0xc0f6891100be 0xbac0e1803e80bf) (w 0x12c0c58077053e 0x17c3e987c30faa 0x1402688190c7e 0x1cc3c4403f8006))) (q (q (w 0xc17f8337133e 0x340c6c6887a809b 0x1e743a840778ed2 0x139c02885590fd6) (w 0x1dc6e285f30e8e 0x249c03980610452 0x244433b80690316 0x36346e9407783da)) (q (w 0x348403ec0610ece 0x18241bc807700ff 0xcb403982d480ef 0xde45df407780ee) (w 0xfc2fa804d00ee 0xfe00285c70006 0xa8c033828b1279 0x203445d896b1656))))))) (q (q (q (q (q (q (w 0x62c40c863f11b6 0xc7401e829e809b 0x1a7c40c863f0316 0xa8a01ec0031556) (w 0x2cac4b5893d0516 0x206431f88750fd6 0x3ba03bc06700e6 0x2a4c2da808186d2)) (q (w 0x34842de831d034a 0x1fe445388c5118e 0x2aac34f8723007a 0x1417f803f0b0a) (w 0x2042be403d8b8e 0x1a7c391831d0b6a 0xf541c0842a8103 0x8d43db83f3106a))) (q (q (w 0x210c03087571056 0x1f8c41b87c3108a 0xfc0028003007a 0x71c1a981fe807b) (w 0x17cc5918051039a 0x203445d88cf09a6 0x62c59581ed1222 0x16d2041c8190c7e)) (q (w 0x1c8c1c1823509ce 0x16f440c871d1556 0x20c151829f02ba 0x20e0c588190c7e) (w 0xcf40398b6d1101 0xfb40308a1f0ede 0x20e0f689110106 0x16f44b5822d0101)))) (q (q (q (w 0x1fe445388c5118e 0xc55585850106 0x157c02080cc8127 0x1063a38977014a) (w 0x99402080190191 0x2c8c50f85ad1656 0x1f543ee89c50316 0x1f3c3e986470fb6)) (q (w 0x7b448880930f7a 0xc40c871d0c7e 0x64112882a8033 0xfc0028003007a) (w 0x62c29982a48033 0xf600188190c7e 0x13f41b28d31068d 0xeba020c18b143e))) (q (q (w 0x62c01b40938866 0xbfc001807f0006 0xde2e380050032 0xc8c31082eb0011) (w 0x1d3c555869f0462 0x31cc42540099b1a 0x30140048beb189a 0xdc3e9818b05fe)) (q (w 0xc2e380050032 0x1da471880928013 0x1adc02084d30b52 0xf40ae826502a2) (w 0x18fc0f689110a66 0x19c039806d1032 0xa8a01bc00300c2 0x37142f983650892))))) (q (q (q (q (w 0x21ec43a87eb09a6 0x62c0398067006e 0x7b448885f50b0a 0xde00188190c7e) (w 0x16741048c4705e9 0x1d9c69083f30492 0x1cc030807d10f2 0x122a03fc003006e)) (q (w 0xc0f6891118e6 0xeba04ec7d30faa 0x271450f809d19f2 0x7b4488807f0fa6) (w 0x6401f80030012 0x36344154009800a 0xbfc57c80610eae 0xfcc245407f8f86))) (q (q (w 0x1fc41e882b1512 0x20ec3e181ed1222 0xc01f80190012 0xeca004c0050b8e) (w 0x24c19e847516da 0x54435b80410b52 0x54c036807300ce 0x18fc152815d04ca)) (q (w 0x62c0f688191222 0x6a421e80c50006 0x114a00cc0050012 0x6401fc13f0286) (w 0xb2200cc009000a 0x171c17f8153133e 0x26b43e440418272 0x1f4c02087d50986)))) (q (q (q (w 0x4e40d4843d0032 0x1600280030012 0xcca004c01f0005 0x22dc13940198386) (w 0x95c143401f834e 0x1400481a1007a 0x1060018aab0d3e 0x283c460818b0001)) (q (w 0x1413f85c70082 0x30e43eb40018006 0xc555869f0002 0x461c883e8003) (w 0x60018aab0d3e 0x1f1a020c3650181 0x1a7c0da8b091872 0x3040ff407f9556))) (q (q (w 0x7340ad851900e6 0x24446e2836509ce 0x1f1c0c585f303da 0x235201cc1490072) (w 0x283c40088af00ae 0x62c03f80390bea 0x1a7c0d081ed0cee 0x2342d840399556)) (q (w 0x2940648265054a 0x62c6e285191c32 0x1f4c3eb87d5138a 0x19dc13f80390f9e) (w 0x1c7431f81ed1222 0x32b44bb40399032 0x248410b833d07b6 0x7b44888777156a)))))) (q (q (q (q (q (w 0xe041e985f280af 0x296c54e821707b6 0x210c58488450046 0x8cc175882b00ae) (w 0x20fc560883d1816 0x28dc00080391076 0xc55581ed0e1e 0x62c3104001800a)) (q (w 0x9e414582608073 0x206431f821500ce 0xc3268a87127a 0x229c3fc800504fe) (w 0xbac19140578fa6 0x70c01e825703be 0xc555869f0072 0x34ac1c586ca80ff))) (q (q (w 0x9945e48a1e8127 0x9fc365803d067a 0x8b4033806d000a 0x1fc0f689110456) (w 0xf6001800100ae 0x9e4145826503d1 0x1fac43a8a87127a 0x1413f807f007a)) (q (w 0x19c03988190c7e 0x98201ec00300ae 0x1dc440407f8176 0x2f24280833d0d96) (w 0x1934116822b00fe 0x1b40398067007a 0x62c000800504fe 0x206431f81ed1222)))) (q (q (q (w 0xe201ec00300ae 0xfcc6b540198032 0x71423c406d8f3a 0x1401e8087053e) (w 0x18fc555869f0316 0xf600180571032 0x14e40e182290071 0xc02b803d144e)) (q (w 0xa02043c0010b8e 0x854049409d8ce6 0x8a403087571056 0x24443e1800101b2) (w 0xc043883b03da 0x27e5a187d08127 0x317c2eb86811056 0x21c04981b50ad6))) (q (q (w 0x21e00080050006 0x70c0ef8257053d 0x62c40c863f0072 0x740644093836a) (w 0xa7c151805104ca 0x1ef43e787d50be6 0x1824049822d00c6 0x9fc02b818b007a)) (q (w 0x21c40c863f000a 0x85c2f9401d8006 0xf5c1c0833d0a96 0x20ac54483f307aa) (w 0x1f0c41d81ed146e 0x21c00e883d1582 0x1f4a000c0030002 0x6401f401d8032))))) (q (q (q (q (w 0x10f4001801d0006 0x34c200ec0050002 0xf60c588190c7e 0x10f40d48003007e) (w 0x25c0e4403f8002 0x20643a7863f0546 0xfc3e9818b0462 0x421e802b0006)) (q (w 0x6c017401d803a 0x70c40c802d0c7e 0x10f40d480050666 0x6e001801d0002) (w 0x1f4c18d814b1a91 0x140ba8006805b 0x8cc02140078036 0xc00381c30072))) (q (q (w 0x6c016801d087a 0x190415e40078002 0x230409f8d4900b2 0x743e988c70636) (w 0x6421e401b8002 0x6c00180050002 0x10f469881a88033 0x645c488190c7e)) (q (w 0x421e801b0316 0x4f200cc003003a 0x5ac1a287db00fe 0x1ddc0d384e70a32) (w 0x371407985f3039a 0x62c01480211c32 0x640da802d1612 0x206433b89110c7e)))) (q (q (q (w 0x10f400e800703da 0x1413f80010352 0x26bc28740018006 0x9e408e8236800b) (w 0x11fc04287b10372 0x1404485f70d52 0x23a41eb889b067a 0x9fc030876707e6)) (q (w 0x171c51185850a7e 0x21e446388a70ff2 0x4074800300e6 0x1e2de8080800b) (w 0x69403e88c51556 0x229c46380051a42 0x171c17f85850ff2 0x8d43b740058006))) (q (q (w 0x6603087510ec6 0x139411a87110f29 0xf5c19e8a1f02be 0x14cc026801907e6) (w 0x2ec05a81ed1222 0x286a00cc00312a6 0x220c43a87eb046a 0x31405d80890032)) (q (w 0xc039800512a6 0x1f32002c00101d2 0x155c5de8381091e 0x662e3800101d2) (w 0x8a4118806d0e9d 0xc00c81c30072 0x25c1e040198fa6 0x6e3e9818b0546)))))))) (q (q (q (q (q (q (w 0x2a1c14f82650279 0x6c04485e306d6 0x1f245f4806b00e2 0x1b6431f8b2b0032) (w 0x1f4c0c586db1032 0xc00287bd0f9e 0x20d41c0848e800b 0x1b641f988e907aa)) (q (w 0x18436d88310eae 0xc00287c300e6 0x272002c00101d2 0x1f1c13c83010466) (w 0x178c02681a70096 0x2ec0f686770a7e 0x190c390808912a6 0xc0c580e90db6))) (q (q (w 0xc00280010322 0xcc18080108033 0x62c5958c510466 0x1f3c3e987dd0fae) (w 0x1a7c29f80190f7a 0x18fc0f686771556 0x4600180051032 0x1a7c0088053107d)) (q (w 0x1600180051556 0xe7c21d809f0671 0x83c30d84970762 0x289c2b581e31296) (w 0xcc00f40118b8e 0x12c5958af70466 0x6840c585e30f8e 0x19dc555869f015e)))) (q (q (q (w 0x2ec40c863f03da 0x444a980c50112 0x40748003000a 0x1fec24b894a8033) (w 0x30e441187d68037 0xc00c8aab0d3e 0x5c41f4019800a 0x40028011003b)) (q (w 0x10427e40058032 0x2444400806f143e 0x18f2008c18b03da 0x1fe445388c7046a) (w 0x1b6c32187210006 0xdc041401981d2 0x3a44a983830032 0xc00288190e3a))) (q (q (w 0x283c008401f8002 0xe0c0338019003e 0x4074807312a6 0xc00288190e3a) (w 0x84c2f1836a8023 0x33e41e480890a96 0x271451b86cb0f92 0x1f542f9833d03da)) (q (w 0x296a00cc7d30316 0x643eb8a9d00aa 0x1f740c585f3067a 0x443e987d5138a) (w 0x7b451b8aab0e1e 0x17ca008c003000a 0x1824031401980a2 0x18405a81ef0316))))) (q (q (q (q (w 0x7e00180e912a6 0x1f540c580690031 0x7c3e987bd0f9e 0xc00080110c12) (w 0xd340064011800a 0xf5c1ea83a31b82 0xfcc02f825301ea 0xcb4507883f0016)) (q (w 0x1cc41880610eae 0x1f0c00280030002 0x2b4c28040018022 0x85c109858f0702) (w 0x20fc011855b153a 0x206452e8aab0e1e 0x20ec560821f0dfa 0x1202005c845107a))) (q (q (w 0x20c4000800b07e6 0x20ec03080730eae 0x29740088ac10f86 0x600180051032) (w 0x14ac491872101a5 0x2e25a8da0800b 0x1a7c0398c3910f9 0x17403b40119556)) (q (w 0xa8a00fc0731102 0x4c41908021842a 0x14ac34f868f000a 0x8e00080031556) (w 0x2a1c132843f0a91 0x2cac14f8559002a 0x854109853b0546 0x12c1b582eb0452)))) (q (q (q (w 0x1f3c3de80010bc2 0x87c37e852b0d1e 0x5600180230faa 0xb2a014c2cb0005) (w 0x560018023002a 0x1f0c54483f31005 0xc00a80011056 0xe1c00ac015003a)) (q (w 0xc00f801d8052 0x1200fc0010bc2 0x2cc1e68a0f0016 0x7400080150006) (w 0x2400e4005803e 0x1a3c0104005800a 0x12004c52b0c9a 0xa002c015070e))) (q (q (w 0x1a941b1400b9056 0x2a2400b883f0ad6 0xc00a80050f86 0x8b400340058002) (w 0x2aac3e787bd06d6 0x1e2c285e10fb6 0x2606280090005 0x1f7400380230051)) (q (w 0x427a80030046 0x2e0058007800a 0x1a9c08f8c530f41 0x2114001883f0a56) (w 0x2a2200ac007000a 0x20d4588877d0e22 0x47c09988430f42 0x17b404480030bc2)))))) (w 0xb3434382c2803b 0x5400e86db0db2 0x1f0c00585ed0112 0x60008005000e))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12214755360),(1,46),(4,47832447057951),(6,120408671215750),(7,657604719695413264),(8,1080977163420958751),(9,1035911480870322223),(11,925728),(12,2515303549404408924389004628246562),(13,9335137998015013961883),(18,544983388365463574),(19,136353334665249),(21,1761313),(24,1657386792527921199),(26,409845160357314579),(29,14698537099),(30,463918594066341919),(34,118761148645533),(35,2535583481010590713603295122047008),(36,1080984320984793200),(37,491552),(39,311),(45,117661637206151),(50,16980238369),(55,8855491124144945102947),(58,1139547061341741225),(60,1085480763048337439),(61,10268844062),(68,14362787926),(74,109416937345678468174405730),(75,132501419991070),(76,10469916705),(77,12617859219),(81,16711802913),(85,1794081),(91,131951261278320),(99,136903023370287),(108,1135007165279764512),(114,1042420474522404676952757035030),(118,9150512885652033036366),(126,981898528757071896),(127,113809721376796),(132,8321769502),(136,14698111123),(160,13892821145),(165,16979796113),(166,10201727009),(176,91819019944070),(182,92918531571846),(185,14698094737),(187,48384350765078),(191,224308023312483),(199,12282405043),(211,166042362306595),(212,704545),(215,36574175475925384050245657),(217,136899936362641),(221,846825948315760485068392259672),(228,117659959230487),(237,12617859226),(243,70730646913613844368941103),(251,1761394),(258,1116976276444995614),(264,932345188691918864),(271,416),(272,1135020915282640920),(273,1950115267191627798),(279,9298276037809067155484),(282,309521583516948913875558064146),(294,136349643374625),(300,76473708761182572614697112),(303,309521583996843522005055995938),(307,1085481319917690911),(309,1892466),(312,100617327837352),(318,2535600816102105216254874847871010),(322,11437445244293988343833),(323,139100369076378),(365,1053940179675463727),(366,129207784521867),(367,21475328048),(374,1053945678844493871),(379,139103456174248),(383,132506923581613),(386,4612231017210795745367),(390,16980041901),(399,2039922),(401,175925887369248),(428,856757878349465093005342154783),(437,136342663331870),(443,100617327558790),(445,282280554353289553171869614098),(456,139104395919520),(461,7464236255727811446930856802123810),(468,1630361895557537869),(478,175929444237359),(481,13893034119),(495,15053052125886106181711),(509,120410348920879),(515,50033282244637),(517,819738698756382743),(536,916151799441142539984130727986),(542,12214255649),(549,3154452512),(551,1666451723256750181),(554,10537279577),(555,1540279456911376406),(562,16711393425),(564,626472622171607629907098492975),(574,14564294809),(578,68727262289997),(661,432),(666,1499250),(668,139104396075184),(681,14698553551),(697,2072609),(721,1139540460714762354),(730,206716307144808),(739,15436898419),(742,3691397142),(744,47832447205401),(750,15906717885),(773,136903157612701),(774,626472622134709627167352127603),(797,15089887040847405711394),(800,10537345169),(803,1135043453391888414),(806,393248),(811,614088989542148389490777800792),(823,9298276019114752237646),(829,3547439),(834,3383607),(839,3547447),(840,1085497266461548689),(842,491568),(851,3547457),(872,111230473644551594096066590),(876,3514715),(877,428),(878,1080944184179867760),(879,63779392602162),(887,927827290380050463),(888,13245325261404917006384),(894,3416427),(899,16174522521),(900,15089999657227509891106),(904,13892788369),(910,3449203),(917,113259898847265),(918,1116971880075763743),(927,4026925088),(930,13577348635934796931113),(1004,16980254927),(1019,136905372205213),(1021,9335137998015014060238),(1027,119857237147681),(1036,420),(1045,113261911916591),(1094,68727597850732),(1118,124528251687765581783891993),(1140,129207314809039),(1146,1080992561818869790),(1183,68722698223645),(1193,17594266632214),(1198,113259361976353),(1205,8120565792),(1212,931042135330241528719900909616),(1250,1053905541636317214),(1253,9150670557827942449320),(1257,10470228001),(1285,13651153631026661179442),(1292,8486322008206566809616),(1300,1693419988130340967),(1306,563012083009585200),(1331,9150670557827942711496),(1348,819734300642893855),(1353,68727597850712),(1365,413),(1375,9298244509318241714380),(1378,3514711),(1387,129206576603341),(1403,66528037167136),(1406,4464621029226359152672),(1424,1135020364116910111),(1433,1558295504352436253),(1471,10470162465),(1485,1080977165501472815),(1488,1085480771773603887),(1511,1035945575932190859),(1518,1049465171377447046),(1524,9664323631),(1525,13825605679),(1541,62126433886240),(1564,175929444130848),(1579,886440030384621484793053626398),(1586,9150548930945954291766),(1594,15503081502),(1629,9298122849998177460310),(1639,124806650757288),(1648,1540347076943732758),(1659,132506722099376),(1668,927840490828922958),(1669,8486430115490425069607),(1688,1396163716931960863),(1700,126454038577185),(1715,118761148645521),(1730,131951059927087),(1737,27505091709235301881978902),(1765,131955220676655),(1809,8671005662968670707846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2002c0730005 0x17c400040078bde 0x562f280008017 0x2faa008c0110005) (w 0x1f2c0d7877500f6 0x17943ed85f10a2a 0x43eb80070fa6 0x1832008c0110006)) (q (w 0x282a00ec2ed031e 0x254c11a8091011e 0x1b7a00fc8190e3a 0x7c11a808b011a) (w 0x342413882868043 0x220c00d85391742 0x4400082ff000a 0x6e00180070b8e))) (q (q (w 0x6610982150031 0x21d43f5887b0c9a 0xc00d800510f2 0x19bc010401b800e) (w 0x1cc43a87eb1102 0xc00a801b0c12 0x1f2c45e87748037 0x1d3c2f880970802)) (q (w 0x44555864d0462 0x543ed80030002 0xc445740118036 0xd200dc4e709d2) (w 0xddc16d4023817a 0x82014c0030076 0x8644988951976 0x1b72016c39905b9)))) (q (q (q (w 0x171c0168017016e 0x5c024402d8786 0x76186801c805f 0x302c46080191191) (w 0x182400e82eb0646 0x14ac33d81a70d4e 0x1bc18288d48033 0x5c469888f113e)) (q (w 0xbc2f8844f0032 0xb400188190e3a 0x40088015000e 0x6600080110786) (w 0x8400f80bd0469 0x57c21887ee803b 0x22f4110401f82ba 0x741f788950ee2))) (q (q (w 0x8602d8e22803b 0xfbc234869114cd 0x6ea016c0030ad6 0x2ccc38887b908aa) (w 0x228c030840d0ede 0x8436c8ac51126 0x5400385f10db6 0xbe00180010022)) (q (w 0xbc00f80610039 0x17c4010844f005a 0x1c7455580190006 0x4400a80071032) (w 0x5cc162401d8002 0x5b4056800f0566 0x344a9806102c2 0xa41bb80e90222))))) (q (q (q (q (w 0x45a006c0030076 0x79c04d81db179e 0x81c55f85dd096a 0xd7467b8599065e) (w 0x341f783d717ba 0x1c00e800b00b6 0x4400080030032 0x24fc3ee400b802a)) (q (w 0x1d3c23487990462 0x22f43ba87110e0e 0x1f6c2f887cb07de 0x2aac00b87d70bca) (w 0x400580110006 0x642f28094801b 0x1f4c4e2821f0dfa 0x2c00687d5000e))) (q (q (w 0x8ba000c0010022 0x4fc2f0849f0942 0x97c13e40078002 0x16d4231825b0306) (w 0x22042e68d31090a 0x145cd887d0cde 0x69c00d85731642 0x1a3c387872301ca)) (q (w 0x14ac55588190cf6 0x10f406285e1000e 0x1e400180010352 0x34c2003c0010006) (w 0x14ac34780731a16 0xc00081a9087a 0x2ac0004007800e 0x1e2f780068017)))) (q (q (q (w 0x12d43378a291101 0x1bbc43e887908ca 0x2aac391800512ba 0xc03c80070002) (w 0x103420340078002 0x2c0d48807045e 0x400380a300ca 0x3e0a180fc801b)) (q (w 0x2b1409c83590089 0x3c0d486db0db2 0x2c0008007001a 0x28c01389d28017) (w 0x1c005800104ce 0x2e5498108800f 0x364e9807b16fd 0x1c0008003018e))) (q (q (w 0x1f7418182de801f 0x274c5bf87990296 0xc29586a70466 0xe6a008c0070002) (w 0x118c290863b07be 0x2a4c17e89790602 0x1ef41de84b50fba 0x14ac35382330f9e)) (q (w 0x4455587230e1e 0x6a400180070fb6 0x1f5c3e4800f0002 0x97c446400f800e) (w 0x2a4c2da82fd08c6 0x1f7432387db077a 0x1ef400780650146 0x2aac391852b0d4e)))))) (q (q (q (q (q (w 0x6a400180070fae 0x814005400f8002 0x343fb87070fb6 0x40d48139001e) (w 0x342c1514001800e 0x2e000831e800f 0x7da006c0010a69 0x4135400f8002)) (q (w 0x81403980ec8023 0x20ac0398006802b 0x372c61c869f0d0a 0x1f4c57e87da800f) (w 0x1e00a80070fae 0x12d4667824902ad 0xbdc4e583910b46 0x15ac03a87fb04b2))) (q (q (w 0x7242b98007093e 0xc008800f0112 0x429a800b0002 0x102c111852a800f) (w 0xc002883110f2 0x8ac02340058022 0x62c00bc64d002b 0x1f3c3e187d30fba)) (q (w 0x1c00080050f7a 0x115a003c0110006 0xa8c3468ac508aa 0x7246a4818b0682) (w 0x26421e814d0e56 0x44003802b0352 0x429a80010006 0xdec05882a2800f)))) (q (q (q (w 0x443e980130316 0x1934025868f0456 0xc000852b0896 0x1f0c3ba87cf0f7a) (w 0x2b1467086568027 0x8142e886db04ae 0x5340e481b3049a 0x4e401581a90132)) (q (w 0x143ba87c30026 0x429a80070002 0x1df40128842800b 0x1dd401287da800f) (w 0xf5c19e80070012 0x2240e4800b0fb2 0x40028535001e 0x24411a40058ae6))) (q (q (w 0x3194422895302ee 0x243f188371086 0xc00780890392 0x429a800b000a) (w 0x1ef400a896a800f 0x1f0c00080030f9e 0x1f4c3ed87dd0316 0x2c00880070f86)) (q (w 0x1400085350006 0x4401e8d48800b 0x1421e81a90006 0xa12003c0010a6a) (w 0x1dd41358d49009e 0x140d4843d000e 0x1600085350006 0x14ac039822310f1))))) (q (q (q (q (w 0x3c04480c50006 0x154c47440078022 0xc1fd80048023 0x1c41540118022) (w 0x364c3a640078006 0x4e03087611432 0x359a00acaf70edd 0x5541f88ad708fa)) (q (w 0x546c24019800a 0x1c001801900c2 0x1c4400940158016 0x22406280150e0e) (w 0x9ac0028003001e 0x4600380010022 0xc002814b1511 0x36411882108027))) (q (q (w 0xc00380110026 0x2c1b54011800a 0x52c009c74f0462 0x560018011000a) (w 0x62c00a80170fb9 0x1f3c3e18c750fa6 0x400180110f7a 0x2572008c0010a6a)) (q (w 0xc05181b317d2 0x4400ac0990272 0x19044ae40178002 0x264002800300e6) (w 0x1d9a00cc0110002 0x514000826b0e22 0xc00c803d000a 0x4400681a9087a)))) (q (q (q (w 0x1bc40a08c568033 0x1f6c0c582330a2a 0x31d43e987dd0fae 0x1c1c25a80170032) (w 0xac04c800d087a 0x1400080030022 0x1c240bf83a8801b 0x24544401184fa)) (q (w 0x3c00bc0030112 0x52c00980050296 0x12009c0050006 0x5e007801702e6) (w 0x20d442280230469 0x243f188371086 0x2c00b800f0112 0x3fa004c0130006))) (q (q (w 0x8c439f8beb0606 0x243ee807b0e9e 0x2600280030026 0x1a005c001002a) (w 0x2c39680050e22 0x1a52003c0090002 0x1f6c28a87450022 0x1c3c1ed86d10c16)) (q (w 0x87c5558a350dfa 0x1f743eb88f50466 0x1c3de87cf0faa 0x4e404c8707096a) (w 0x1400080030012 0x8535001a 0x0 0x0))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h28 h31 h32 h55 h59 h61 h79 h95 h96 h97 h110 h112 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4009,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1109 82),(R u112 Z2057 112),(R u123 Z3099 123)⟩,⟨⟨(R Z403 u71 71),Z4112,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u18 Z1293 18),(R u112 Z2267 112),Z3559⟩,⟨Z638,(R u32 Z1515 32),(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨Z917,Z1852,Z2804,Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1178 u71 71) u119 119),(R Z2111 u97 97),(R u63 Z3265 63)⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u112 (R u110 Z2359 110) 112),Z3615⟩,⟨Z703,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2665,Z3854⟩,⟨Z966,(R Z1901 u97 97),(R Z2911 u128 128),Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4047,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1212,Z2171,Z3335⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,Z1440,(R u63 Z2398 63),Z3697⟩,⟨Z782,Z1763,Z2706,Z3882⟩,⟨Z1021,(R u98 Z1950 98),Z2969,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4081,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1247,Z2223,Z3489⟩,⟨Z614,(R (R Z1495 u95 95) u125 125),(R Z2539 u97 97),Z3765⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2767,Z3908⟩,⟨Z1065,Z2021,(R u127 (R u123 Z3049 123) 127),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4013,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),Z2070,Z3177⟩,⟨⟨(R u1 Z417 1),Z4117,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1322 82),Z2294,Z3575⟩,⟨Z651,Z1525,(R u123 Z2634 123),Z3816⟩,⟨Z934,Z1867,Z2875,Z3932⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4032,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1182,Z2117,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z498,Z4142,Z498,Z498⟩,(R u123 Z1376 123),(R u110 Z2364 110),Z3620⟩,⟨Z725,(R u34 (R u1 Z1668 1) 34),Z2679,Z3861⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),Z2932,Z3950⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4053,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1224,Z2177,Z3385⟩,⟨⟨Z541,Z4158,Z541,Z541⟩,Z1452,(R u112 (R u110 Z2472 110) 112),Z3721⟩,⟨(R u32 Z789 32),Z1777,(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨Z1037,(R u7 Z1971 7),Z2991,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4093,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1259,Z2239,Z3498⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3786⟩,⟨(R u18 Z890 18),(R u34 Z1813 34),Z2779,Z3913⟩,⟨Z1074,Z2041,(R u127 (R u123 Z3056 123) 127),Z3986⟩⟩⟩,⟨⟨⟨⟨Z88,Z4017,Z88,Z88⟩,Z1130,Z2080,(R (R Z3200 u46 46) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4121,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),(R Z2302 u61 61),Z3589⟩,⟨Z663,Z1535,(R Z2643 u119 119),Z3827⟩,⟨Z940,Z1881,(R Z2884 u55 55),Z3936⟩⟩,⟨⟨⟨Z176,Z4038,Z176,Z176⟩,(R u32 Z1190 32),(R u98 Z2145 98),Z3319⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,(R u123 Z1387 123),(R u112 (R u110 Z2369 110) 112),Z3639⟩,⟨(R u7 Z735 7),(R u98 Z1736 98),Z2691,Z3868⟩,⟨(R u82 Z998 82),(R u110 (R u98 Z1936 98) 110),(R (R Z2938 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4058,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1232 u96 96),Z2185,Z3445⟩,⟨⟨Z548,Z4162,Z548,Z548⟩,(R (R Z1470 u31 31) u61 61),Z2488,Z3732⟩,⟨(R u112 Z816 112),Z1782,(R (R Z2747 u119 119) u125 125),Z3898⟩,⟨Z1044,(R (R Z2006 u71 71) u111 111),Z3001,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4103,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1268,Z2253,Z3521⟩,⟨Z626,(R u32 Z1503 32),(R u98 (R u82 Z2586 82) 98),Z3792⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),Z2787,Z3917⟩,⟨(R u18 Z1081 18),(R u112 Z2046 112),(R u127 (R u123 Z3063 123) 127),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4023,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1151 u31 31) u55 55),Z2096,(R u110 Z3223 110)⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1337,(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨(R Z670 u79 79),(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2654,Z3833⟩,⟨Z951,Z1894,(R (R Z2906 u119 119) u128 128),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4043,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1200 32),(R u110 (R u98 Z2154 98) 110),Z3327⟩,⟨⟨Z522,Z4150,Z522,Z522⟩,Z1428,(R u110 Z2375 110),Z3670⟩,⟨Z777,(R u98 Z1742 98),Z2696,Z3876⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),(R Z2963 u125 125),Z3959⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4062,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1236,(R Z2196 u59 59),Z3463⟩,⟨⟨(R Z588 u28 28),Z4166,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1479,Z2513,Z3739⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1793 u97 97),Z2753,Z3902⟩,⟨Z1053,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3015,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z396,Z4108,Z396,Z396⟩,Z1283,Z2258,Z3542⟩,⟨Z632,Z1510,Z2604,Z3800⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2795,Z3921⟩,⟨(R u18 Z1094 18),Z2053,(R Z3092 u59 59),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4010,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1113 82),Z2060,(R u123 Z3105 123)⟩,⟨⟨(R Z404 u71 71),Z4113,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u18 Z1305 18),(R u112 Z2268 112),Z3560⟩,⟨Z640,(R u32 Z1516 32),(R u123 Z2628 123),Z3808⟩,⟨Z922,Z1854,Z2805,Z3928⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4029,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2112 u97 97),(R u63 Z3266 63)⟩,⟨⟨Z486,Z4131,Z486,Z486⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u110 Z2361 110),Z3616⟩,⟨(R u110 Z707 110),(R u32 (R Z1632 u28 28) 32),Z2670,Z3858⟩,⟨Z967,(R Z1903 u97 97),Z2912,Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4048,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,Z2172,Z3337⟩,⟨⟨Z530,Z4155,Z530,Z530⟩,(R Z1442 u96 96),(R u63 Z2399 63),Z3706⟩,⟨(R u32 Z783 32),Z1764,Z2719,Z3883⟩,⟨Z1023,Z1958,Z2977,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4083,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1248,Z2226,Z3493⟩,⟨Z615,(R (R Z1496 u95 95) u125 125),Z2541,Z3773⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2768,Z3910⟩,⟨Z1069,(R Z2033 u48 48),(R u127 (R u123 Z3050 123) 127),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4014,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1121 82),Z2074,Z3195⟩,⟨⟨(R u1 Z420 1),Z4118,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1323 82),(R (R Z2297 u46 46) u61 61),Z3577⟩,⟨Z652,Z1532,(R u123 Z2635 123),Z3817⟩,⟨Z935,Z1868,(R Z2880 u55 55),Z3933⟩⟩,⟨⟨⟨Z172,Z4033,Z172,Z172⟩,(R u32 Z1184 32),(R u34 Z2119 34),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R Z510 u66 66),Z4143,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1381,(R u110 Z2365 110),Z3632⟩,⟨(R u7 Z726 7),(R u34 (R u1 Z1669 1) 34),Z2680,Z3862⟩,⟨(R u18 Z982 18),(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4054,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1227,Z2179,Z3432⟩,⟨⟨Z542,Z4159,Z542,Z542⟩,Z1453,(R u112 (R u110 Z2474 110) 112),Z3722⟩,⟨(R u32 Z791 32),Z1778,(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨Z1038,(R Z1979 u55 55),Z2992,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4095,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1260,Z2243,Z3500⟩,⟨Z621,Z1500,(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2781,Z3914⟩,⟨Z1075,(R u112 Z2042 112),(R u127 (R u123 Z3057 123) 127),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4018,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1132 7),Z2083,(R (R Z3201 u46 46) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4122,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1331 82),(R u110 Z2307 110),Z3591⟩,⟨Z664,Z1536,Z2647,Z3828⟩,⟨Z948,Z1886,Z2898,Z3937⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R u32 Z1191 32),(R u110 (R u98 Z2148 98) 110),Z3321⟩,⟨⟨Z517,Z4147,Z517,Z517⟩,(R Z1388 u95 95),(R u112 (R u110 Z2370 110) 112),Z3641⟩,⟨Z737,(R u98 Z1737 98),Z2692,Z3873⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),(R u123 Z2942 123),Z3956⟩⟩,⟨⟨⟨Z275,Z4059,Z275,Z275⟩,(R Z1233 u96 96),(R Z2191 u59 59),Z3452⟩,⟨⟨(R Z564 u79 79),Z4163,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1471 u31 31) u61 61),Z2499,Z3733⟩,⟨(R u112 Z818 112),Z1789,(R (R Z2748 u119 119) u125 125),Z3899⟩,⟨Z1046,(R (R Z2007 u71 71) u119 119),Z3003,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4104,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1273,(R u112 Z2254 112),Z3524⟩,⟨Z628,(R u32 Z1504 32),(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2788,Z3918⟩,⟨(R u18 Z1083 18),Z2047,(R u123 Z3068 123),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1156,Z2102,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4127,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R u112 (R u110 Z2356 110) 112),Z3602⟩,⟨Z671,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2655,Z3835⟩,⟨Z960,Z1898,(R (R Z2907 u119 119) u128 128),Z3941⟩⟩,⟨⟨⟨Z194,Z4044,Z194,Z194⟩,(R u32 Z1202 32),(R u110 (R u98 Z2160 98) 110),Z3328⟩,⟨⟨Z524,Z4151,Z524,Z524⟩,Z1429,(R u110 Z2380 110),Z3684⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3879⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),Z2965,Z3960⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4063,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1239,(R u123 Z2210 123),Z3465⟩,⟨⟨(R Z590 u28 28),Z4167,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1481,Z2525,Z3741⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1795 u97 97),Z2755,Z3904⟩,⟨Z1058,Z2011,Z3016,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4109,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1285,(R u112 Z2261 112),Z3543⟩,⟨Z633,(R u32 Z1512 32),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),Z2800,Z3922⟩,⟨(R u18 Z1095 18),(R u112 Z2054 112),(R (R Z3093 u28 28) u59 59),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),Z2064,(R u123 Z3106 123)⟩,⟨⟨Z406,Z4114,Z406,Z406⟩,(R u82 Z1316 82),Z2273,Z3572⟩,⟨Z643,Z1519,(R u123 Z2629 123),Z3810⟩,⟨Z924,Z1860,Z2859,Z3929⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2114 u97 97),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z488,Z4132,Z488,Z488⟩,(R (R Z1367 u31 31) u59 59),(R u110 Z2362 110),Z3617⟩,⟨(R u110 Z713 110),(R u34 (R u1 Z1663 1) 34),Z2673,Z3859⟩,⟨Z970,(R Z1904 u97 97),Z2920,Z3947⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4049,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1215,Z2174,Z3339⟩,⟨⟨Z531,Z4156,Z531,Z531⟩,(R Z1446 u96 96),(R u63 Z2401 63),Z3718⟩,⟨(R u32 Z785 32),Z1766,(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨Z1025,Z1959,Z2978,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4088,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1251,Z2231,Z3495⟩,⟨Z616,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2776,Z3911⟩,⟨Z1070,(R u112 Z2039 112),(R u127 (R u123 Z3051 123) 127),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1126,Z2076,(R (R Z3198 u46 46) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4119,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1325 82),(R (R Z2299 u46 46) u61 61),Z3578⟩,⟨Z653,Z1533,Z2636,Z3823⟩,⟨Z936,Z1874,(R Z2881 u55 55),Z3934⟩⟩,⟨⟨⟨Z174,Z4034,Z174,Z174⟩,(R u32 Z1187 32),(R u34 Z2125 34),Z3317⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,(R u123 Z1382 123),(R u112 (R u110 Z2367 110) 112),Z3633⟩,⟨(R u7 Z729 7),(R u34 (R Z1729 u2 2) 34),Z2683,Z3864⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4055,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1229 u96 96),Z2181,Z3437⟩,⟨⟨Z546,Z4160,Z546,Z546⟩,Z1455,(R u112 (R u110 Z2476 110) 112),Z3724⟩,⟨(R u32 Z794 32),Z1779,Z2732,Z3896⟩,⟨Z1039,Z1985,Z2997,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4097,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1262,(R Z2245 u48 48),Z3505⟩,⟨Z622,(R u32 Z1501 32),(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),Z2782,Z3915⟩,⟨Z1076,Z2043,(R u127 (R u123 Z3061 123) 127),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4020,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),Z2089,(R u110 Z3220 110)⟩,⟨⟨(R u65 Z440 65),Z4123,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1332 82),(R u110 Z2309 110),Z3593⟩,⟨(R Z665 u79 79),(R Z1552 u96 96),Z2652,Z3829⟩,⟨Z949,Z1892,Z2901,Z3938⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,(R u32 Z1197 32),(R u98 Z2151 98),Z3324⟩,⟨⟨Z518,Z4148,Z518,Z518⟩,Z1423,(R u112 (R u110 Z2371 110) 112),Z3644⟩,⟨(R u7 Z742 7),(R u98 Z1739 98),Z2693,Z3874⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),(R u123 Z2953 123),Z3957⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,(R Z1234 u96 96),(R Z2193 u59 59),Z3460⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,(R (R Z1473 u31 31) u61 61),Z2511,Z3735⟩,⟨(R u112 Z821 112),Z1790,(R (R Z2750 u119 119) u125 125),Z3900⟩,⟨Z1048,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3004,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4106,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1274,(R u112 Z2255 112),Z3536⟩,⟨Z630,Z1507,Z2594,Z3794⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2793,(R Z3919 u79 79)⟩,⟨(R u18 Z1087 18),(R u112 Z2051 112),Z3071,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1176 u71 71) u95 95),Z2103,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1355,(R u112 (R u110 Z2357 110) 112),Z3613⟩,⟨(R Z695 u46 46),(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2656,Z3837⟩,⟨Z961,(R Z1899 u97 97),(R (R Z2909 u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4045,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1205,(R u110 (R u98 Z2161 98) 110),Z3331⟩,⟨⟨Z525,Z4152,Z525,Z525⟩,Z1430,(R u63 Z2394 63),Z3686⟩,⟨Z779,Z1746,Z2699,Z3880⟩,⟨(R u82 Z1010 82),(R u110 (R u98 Z1948 98) 110),Z2966,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4064,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1242,(R u123 Z2212 123),Z3467⟩,⟨Z612,Z1490,(R Z2537 u97 97),Z3756⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1796 u97 97),Z2756,Z3906⟩,⟨Z1063,Z2014,Z3017,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4110,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1286,(R u112 Z2262 112),Z3546⟩,⟨Z634,(R u32 Z1513 32),(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),Z2801,Z3923⟩,⟨(R u82 Z1103 82),(R u112 Z2055 112),(R (R Z3094 u28 28) u59 59),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),Z2065,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z411 1),Z4116,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1319 82),Z2276,Z3574⟩,⟨Z650,Z1520,Z2630,Z3813⟩,⟨Z926,Z1866,Z2872,Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2115 u97 97),(R u63 Z3269 63)⟩,⟨⟨Z497,Z4141,Z497,Z497⟩,(R u123 Z1371 123),(R u110 Z2363 110),Z3619⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),Z2678,Z3860⟩,⟨(R u18 Z971 18),Z1905,Z2922,Z3949⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4051,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1218,Z2175,Z3341⟩,⟨⟨Z532,Z4157,Z532,Z532⟩,Z1447,(R u63 Z2402 63),Z3719⟩,⟨Z788,Z1768,(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨Z1027,(R u7 Z1962 7),Z2990,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4091,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1254,Z2233,Z3496⟩,⟨Z617,(R Z1498 u125 125),(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2778,Z3912⟩,⟨Z1072,Z2040,(R u127 (R u123 Z3055 123) 127),Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4016,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1129,Z2077,(R Z3199 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4120,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1328 82),(R (R Z2300 u46 46) u61 61),Z3579⟩,⟨Z654,Z1534,(R u123 Z2640 123),Z3826⟩,⟨Z937,Z1880,(R Z2883 u55 55),Z3935⟩⟩,⟨⟨⟨Z175,Z4036,Z175,Z175⟩,Z1189,(R u34 Z2131 34),Z3318⟩,⟨⟨Z513,Z4145,Z513,Z513⟩,(R u123 Z1383 123),(R u112 (R u110 Z2368 110) 112),Z3635⟩,⟨Z731,(R u98 Z1735 98),Z2690,Z3866⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4057,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1230 u96 96),Z2183,Z3439⟩,⟨⟨Z547,Z4161,Z547,Z547⟩,(R (R Z1469 u31 31) u61 61),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3726⟩,⟨Z814,Z1781,Z2736,(R Z3897 u79 79)⟩,⟨Z1043,(R (R Z2005 u111 111) u119 119),Z2998,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4099,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1267,(R u112 Z2250 112),Z3517⟩,⟨Z624,(R u32 Z1502 32),(R u98 (R u82 Z2583 82) 98),Z3791⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z2783,Z3916⟩,⟨(R u18 Z1077 18),(R u112 Z2045 112),(R u127 (R u123 Z3062 123) 127),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4022,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1141 7),Z2091,(R u110 Z3222 110)⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1334 82),(R u110 Z2311 110),Z3595⟩,⟨(R Z666 u79 79),(R u32 Z1620 32),Z2653,Z3830⟩,⟨Z950,Z1893,Z2904,Z3939⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4042,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u32 Z1199 32),(R u98 Z2152 98),Z3325⟩,⟨⟨Z519,Z4149,Z519,Z519⟩,Z1424,(R u110 Z2374 110),Z3651⟩,⟨(R Z747 u31 31),(R u98 Z1740 98),Z2694,Z3875⟩,⟨(R u82 Z1007 82),(R u110 (R u98 Z1942 98) 110),(R u123 Z2954 123),Z3958⟩⟩,⟨⟨⟨Z288,Z4061,Z288,Z288⟩,Z1235,(R Z2195 u59 59),Z3462⟩,⟨⟨Z572,Z4165,Z572,Z572⟩,Z1478,Z2512,Z3738⟩,⟨(R (R Z824 u79 79) u96 96),Z1791,(R (R Z2752 u119 119) u125 125),Z3901⟩,⟨Z1051,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3010,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z353,Z4107,Z353,Z353⟩,Z1280,(R u112 Z2256 112),Z3540⟩,⟨Z631,Z1509,Z2598,Z3799⟩,⟨(R u82 Z909 82),(R u98 Z1838 98),Z2794,Z3920⟩,⟨(R u18 Z1089 18),(R u112 Z2052 112),Z3085,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1177 u95 95) u119 119),Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z452 65),Z4129,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u112 (R u110 Z2358 110) 112),Z3614⟩,⟨(R u110 Z701 110),(R u32 (R Z1630 u31 31) 32),Z2664,Z3849⟩,⟨Z962,(R Z1900 u97 97),(R (R Z2910 u119 119) u128 128),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4046,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1211,Z2170,Z3333⟩,⟨⟨Z528,Z4153,Z528,Z528⟩,Z1436,(R u63 Z2396 63),Z3691⟩,⟨(R u32 Z780 32),Z1754,Z2700,Z3881⟩,⟨(R u82 Z1011 82),(R u110 (R u98 Z1949 98) 110),Z2968,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4079,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1245,(R Z2218 u111 111),Z3488⟩,⟨Z613,(R Z1494 u95 95),(R Z2538 u97 97),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1798 u97 97),Z2762,Z3907⟩,⟨Z1064,Z2017,(R u127 (R u123 Z3045 123) 127),Z3981⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4111,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1288,(R u112 Z2266 112),Z3553⟩,⟨Z637,(R u32 Z1514 32),(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨(R u82 (R Z916 u66 66) 82),Z1850,Z2802,Z3924⟩,⟨(R u82 Z1107 82),Z2056,(R (R Z3096 u28 28) u59 59),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
