import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12214255646) (lf 155655) (lf 155655)) (lf 1384585) (lf 14832738507) (lf 1108019665061036242)) (node (node (lf 1171595) (lf 12885450816) (lf 1171595) (lf 1171595)) (lf 133603213631667) (lf 14832804051) (lf 139104597410012)) (node (lf 119307817394327) (lf 136901614297257) (lf 68725987057749) (lf 3391803)) (node (lf 35736342732825) (lf 175926223011872) (lf 127008828350631) (lf 3408249))) (node (node (node (lf 4764917767) (lf 12482723875) (lf 4764917767) (lf 4764917767)) (lf 7315234859) (lf 14966907023) (lf 136905641320661)) (node (node (lf 5570256915) (lf 16107044931) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 5973385241) (lf 3449251)) (node (lf 50029725442059) (lf 1414162721943142426) (lf 139103322218709) (lf 3293509)) (node (lf 123705863905425) (lf 1745101) (lf 136905372803273) (lf 10939924496))) (node (node (node (lf 1138699) (lf 16107462768) (lf 1138699) (lf 1138699)) (lf 1581229) (lf 14027399313) (lf 16712130743)) (node (node (lf 99516071190675) (lf 15033253984) (lf 99516071190675) (lf 99516071190675)) (lf 101717107957927) (lf 1008925627771322520) (lf 3522845)) (node (lf 981870491076804746) (lf 68723570860085) (lf 1585320401054597152) (lf 3359067)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 68726792233005) (lf 10939990040))) (node (node (node (lf 13624369291) (lf 131953610063926) (lf 13624369291) (lf 13624369291)) (lf 1080969475229286544) (lf 133605361361107) (lf 136905641107641)) (node (node (lf 2080563207) (lf 16913309820) (lf 2080563207) (lf 2080563207)) (lf 66524279136297) (lf 122610245066907) (lf 3244331)) (node (lf 1288047087694594070) (lf 139100906021021) (lf 860261) (lf 3309929)) (node (lf 100616656707719) (lf 58829979623499) (lf 7584161873) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 14630469662) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 15906513101) (lf 1099011914909499570)) (node (node (lf 14026940557) (lf 15369502784) (lf 14026940557) (lf 14026940557)) (lf 8929061901273753084066) (lf 16443449557) (lf 1139544861982818492)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 68725987057693) (lf 3522875)) (node (lf 53330676293661) (lf 106115490054304) (lf 1044962122311188646) (lf 3539321))) (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 11611234445) (lf 122059750949006) (lf 134706483601589)) (node (node (lf 12013707411) (lf 123159932829786) (lf 12013707411) (lf 12013707411)) (lf 12416622741) (lf 8120901705) (lf 3244303)) (node (lf 32437673615371) (lf 102816351084699) (lf 139103322218653) (lf 3293511)) (node (lf 1008894837687255184) (lf 1630279) (lf 9150634525732254580904) (lf 119856431841296))) (node (node (node (lf 1812062219) (lf 16644333688) (lf 1812062219) (lf 1812062219)) (lf 1384593) (lf 132506252353741) (lf 1117028513516142774)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (lf 100617327796375) (lf 1794139) (lf 3490079)) (node (lf 1286173) (lf 68723839311925) (lf 1013431976714764496) (lf 3539291)) (node (lf 1417385) (lf 14027399367) (lf 139104127393965) (lf 10201096216))) (node (node (node (lf 42333143965709) (lf 105565599039546) (lf 42333143965709) (lf 42333143965709)) (lf 63225878470707) (lf 119860996235410) (lf 9187586568371679461560)) (node (node (lf 100615582834835) (lf 136354877866086) (lf 100615582834835) (lf 100615582834835)) (lf 35737953443865) (lf 999920078253801626) (lf 3309875)) (node (lf 1318945) (lf 139101174472877) (lf 1908965) (lf 3285391)) (node (lf 15503515783) (lf 13758980235) (lf 16175145169) (lf 10469531676)))) (node (node (node (node (lf 1335443) (lf 15435874334) (lf 1335443) (lf 1335443)) (lf 12550774955) (lf 14027415751) (lf 66528306159701)) (node (node (lf 7674566190327676371080) (lf 133053792796736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074931) (lf 16443416725) (lf 3187075)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 123709890977997) (lf 3440961)) (node (lf 53330676293649) (lf 811075) (lf 1908841) (lf 3391869))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 53331750395921) (lf 139104664330421)) (node (node (lf 14161207443) (lf 14630600794) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424759956) (lf 136904298930389) (lf 3277079)) (node (lf 85232590957988797898440714) (lf 103366643761306) (lf 15101321435) (lf 3162451)) (node (lf 352291) (lf 13490512007) (lf 7315742763) (lf 9664544784))) (node (node (node (lf 5033517067) (lf 105565330604086) (lf 5033517067) (lf 5033517067)) (lf 1974417) (lf 8855446076609772716176) (lf 1693419988130267192)) (node (node (lf 17044108140563) (lf 1876074) (lf 17044108140563) (lf 17044108140563)) (lf 1107986675685179542) (lf 1558296054712647754) (lf 3227941)) (node (lf 121508719763613) (lf 106115557187765) (lf 1013430876934635680) (lf 3408225)) (node (lf 1876141) (lf 14564335817) (lf 9298240007367613317292) (lf 15369175064))) (node (node (node (lf 1171471) (lf 12483076154) (lf 1171471) (lf 1171471)) (lf 92487031319405306755432466) (lf 5973385299) (lf 68727329235005)) (node (node (lf 100065759912070) (lf 16643981418) (lf 100065759912070) (lf 100065759912070)) (lf 94300641436780481642561560) (lf 53332555817037) (lf 3424567)) (node (lf 53328528793629) (lf 7084401006900703232156) (lf 7047274567) (lf 3391859)) (node (lf 3825541159) (lf 5436448843) (lf 1666395641519816786) (lf 126454307012636)))) (node (node (node (node (lf 2617319431) (lf 16643981342) (lf 2617319431) (lf 2617319431)) (lf 837764100167843978) (lf 14966988943) (lf 112434528969722038816768052)) (node (node (lf 3422724115) (lf 15033172035) (lf 3422724115) (lf 3422724115)) (lf 7852204085) (lf 188022394503190) (lf 3285391)) (node (lf 32437673631771) (lf 33539064487963) (lf 121510733455517) (lf 3178821)) (node (lf 106113677893777) (lf 11953940565911115726914) (lf 132506789404873) (lf 3383707))) (node (node (node (lf 1122313) (lf 15436374118) (lf 1122313) (lf 1122313)) (lf 1400975) (lf 16174948557) (lf 9298262528114529304756)) (node (node (lf 7748434236364146507923) (lf 138553095848026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828646) (lf 123709622395033) (lf 3522841)) (node (lf 120407060603019) (lf 35738222026797) (lf 53332555800657) (lf 3408215)) (node (lf 1400995) (lf 5436416071) (lf 7181262891) (lf 138548129792016))) (node (node (node (lf 10403045515) (lf 12214640694) (lf 10403045515) (lf 10403045515)) (lf 12953395345) (lf 7718264915) (lf 136905775554777)) (node (node (lf 30238650327059) (lf 16242221170) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136309) (lf 122610379350227) (lf 3162407)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 126459139874978) (lf 3539297)) (node (lf 56628540137479) (lf 14564270217) (lf 201218144944230) (lf 133051108442136))) (node (node (node (lf 9731956875) (lf 131953878499386) (lf 9731956875) (lf 9731956875)) (lf 102816485367955) (lf 7852499029) (lf 1711436585126035516)) (node (node (lf 48932092911641) (lf 138554572243056) (lf 48932092911641) (lf 48932092911641)) (lf 106115288719529) (lf 51133398294557) (lf 3277113)) (node (lf 35736342749201) (lf 1581121) (lf 128108608643271) (lf 3309941)) (node (lf 1384615) (lf 7315529805) (lf 135806129692883) (lf 136349911810076))))) (node (node (node (node (node (lf 548871) (lf 12482723870) (lf 548871) (lf 548871)) (lf 1908905) (lf 15906480331) (lf 1108019665061036210)) (node (node (lf 1171591) (lf 119859653066816) (lf 1171591) (lf 1171591)) (lf 133602945163411) (lf 16443416787) (lf 139104597409980)) (node (lf 119309428007061) (lf 136901614297241) (lf 53332555767837) (lf 3440955)) (node (lf 53328528777241) (lf 175926222979104) (lf 135805189808295) (lf 3424633))) (node (node (node (lf 4765048839) (lf 12483584058) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 122059750981830) (lf 136905641320629)) (node (node (lf 5570453523) (lf 16241279043) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 6510288969) (lf 3514795)) (node (lf 50031738724379) (lf 103916399648939) (lf 123709890928797) (lf 3342661)) (node (lf 123708011454617) (lf 1876173) (lf 136905372803241) (lf 100065222246416))) (node (node (node (lf 1006739467) (lf 16241279011) (lf 1006739467) (lf 1006739467)) (lf 1417361) (lf 16175079633) (lf 16577880295)) (node (node (lf 99516339626131) (lf 131956428636256) (lf 99516339626131) (lf 99516339626131)) (lf 101717107957911) (lf 1117015867454554264) (lf 3359007)) (node (lf 981886983818403986) (lf 33539064438813) (lf 123709890961617) (lf 3391835)) (node (lf 1384611) (lf 5436416009) (lf 110016382146554406048989228) (lf 100065759117336))) (node (node (node (lf 13624500363) (lf 133053121708086) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 120410819158163) (lf 1121531563521933528)) (node (node (lf 3691241495) (lf 15435907174) (lf 3691241495) (lf 3691241495)) (lf 66524279136281) (lf 999920078253867210) (lf 3326251)) (node (lf 1288047087694594062) (lf 106115557138589) (lf 893029) (lf 3457387)) (node (lf 127005875314855) (lf 58829979607051) (lf 132507057856721) (lf 100066027552796)))) (node (node (node (node (lf 1335431) (lf 15033171998) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 14027432077) (lf 1108019114164240562)) (node (node (lf 10805715081) (lf 126456722931776) (lf 10805715081) (lf 10805715081)) (lf 8929043885775664726162) (lf 14564368533) (lf 2023647)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 35736342700049) (lf 581699) (lf 9076843046387410583718) (lf 3187075))) (node (node (node (lf 10134610055) (lf 14630469667) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 122059348295822) (lf 139104933028053)) (node (node (lf 14161191059) (lf 14630559834) (lf 14161191059) (lf 14161191059)) (lf 16443187381) (lf 5973286937) (lf 3178773)) (node (lf 50029859659787) (lf 846779546229620890) (lf 139103053717661) (lf 3342663)) (node (lf 1008911880453062800) (lf 6912811079) (lf 9150666052578913616040) (lf 123154966773776))) (node (node (node (lf 5033287691) (lf 16912449571) (lf 5033287691) (lf 5033287691)) (lf 1974441) (lf 123709085556881) (lf 2039929)) (node (node (lf 117110136316053) (lf 15435874405) (lf 117110136316053) (lf 117110136316053)) (lf 828762948696850582) (lf 51133398278219) (lf 3522847)) (node (lf 85837127537679366701088780) (lf 35738221912093) (lf 1013431976714764448) (lf 3244381)) (node (lf 1482921) (lf 14564270279) (lf 1135039063399366860) (lf 119856968712216))) (node (node (node (lf 86321394720907) (lf 12482797626) (lf 86321394720907) (lf 86321394720907)) (lf 63225610002451) (lf 133055135768722) (lf 1121531562716496056)) (node (node (lf 100615582834823) (lf 138553901154406) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023593) (lf 999919527894007962) (lf 3326259)) (node (lf 18144022470681) (lf 139101174472861) (lf 1941733) (lf 3309935)) (node (lf 127005875298439) (lf 14698504331) (lf 132506990739664) (lf 119857237147676)))) (node (node (node (node (lf 89070240874630) (lf 868382) (lf 89070240874630) (lf 89070240874630)) (lf 11611234443) (lf 14027415695) (lf 68727329415253)) (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 9003002018649834406036) (lf 3195139)) (node (lf 1269787) (lf 7084382990303170461848) (lf 139103322218715) (lf 3506497)) (node (lf 88521223381137) (lf 598083) (lf 66528037642343) (lf 3416479))) (node (node (node (lf 13355901063) (lf 1876003) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 53331750363153) (lf 9298276040563618513108)) (node (node (lf 12013756563) (lf 131956025983066) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 123709622493337) (lf 3375385)) (node (lf 102814874558611) (lf 102816283967642) (lf 1843423) (lf 3277139)) (node (lf 417827) (lf 15503777927) (lf 59930565173323) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 12214362166) (lf 10403029131) (lf 10403029131)) (lf 12953428113) (lf 1728595) (lf 1693419988130136120)) (node (node (lf 30238650343447) (lf 16107044965) (lf 30238650343447) (lf 30238650343447)) (lf 1107986125593821334) (lf 1558296054712647706) (lf 3260709)) (node (lf 121508719730837) (lf 106115557187757) (lf 1859683) (lf 3440993)) (node (lf 1876149) (lf 15638077641) (lf 925803) (lf 126454038577176))) (node (node (node (lf 17043571204107) (lf 15369453626) (lf 17043571204107) (lf 17043571204107)) (lf 102816619602099) (lf 6241820755) (lf 1711436585663037532)) (node (node (lf 100065692762246) (lf 16912449642) (lf 100065692762246) (lf 100065692762246)) (lf 106115288719541) (lf 68725987057755) (lf 3506487)) (node (lf 18144022437905) (lf 9298023808194401697964) (lf 7047274535) (lf 3424627)) (node (lf 7046766631) (lf 6241755211) (lf 1666395641519816754) (lf 10469851164)))) (node (node (node (node (lf 1543626759) (lf 16912449566) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 14966939847) (lf 112434676543674628493180980)) (node (node (lf 1812127763) (lf 1876035) (lf 1812127763) (lf 1812127763)) (lf 7852236853) (lf 188021991850006) (lf 3293443)) (node (lf 50029859676187) (lf 1414163272303001642) (lf 139103053766861) (lf 3195205)) (node (lf 123705863938193) (lf 1679561) (lf 132506789404841) (lf 83572547584016))) (node (node (node (lf 110511187435657) (lf 868387) (lf 110511187435657) (lf 110511187435657)) (lf 1368207) (lf 14027432081) (lf 9298276040562678857908)) (node (node (lf 10182981059645284720658) (lf 15033213024) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1396146674501828630) (lf 136904298930329) (lf 3244315)) (node (lf 120409073885339) (lf 35738222026781) (lf 1585320401323098192) (lf 3424599)) (node (lf 1466531) (lf 5973286983) (lf 13355929156955920744490) (lf 85772107743256))) (node (node (node (lf 11476787339) (lf 15369420854) (lf 11476787339) (lf 11476787339)) (lf 16174817449) (lf 6107586579) (lf 136905775456473)) (node (node (lf 2080563219) (lf 16643981413) (lf 2080563219) (lf 2080563219)) (lf 35737953558569) (lf 121510733439179) (lf 3211559)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 1089997568963535010) (lf 3162467)) (node (lf 10847144904496058220550) (lf 15638012041) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 9731956875) (lf 133053390143546) (lf 9731956875) (lf 9731956875)) (lf 133603213615283) (lf 6241820693) (lf 139104664527069)) (node (node (lf 84628054252200188107210772) (lf 136355683172466) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719513) (lf 68725718605901) (lf 3309881)) (node (lf 53328528793617) (lf 1441187618913452064) (lf 128108608643239) (lf 3342709)) (node (lf 12416524455) (lf 5436448781) (lf 135806129692851) (lf 138548935098396))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885426206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 13758980237) (lf 1108019665060905138)) (node (node (lf 44531361898509) (lf 123158187999296) (lf 44531361898509) (lf 44531361898509)) (lf 133603213598867) (lf 14295916693) (lf 139104597278908)) (node (lf 119309428072601) (lf 106115288703129) (lf 68725987057741) (lf 3473723)) (node (lf 35736342732817) (lf 12953559225) (lf 1108013067185963206) (lf 3449251))) (node (node (node (lf 9597689991) (lf 12885426211) (lf 9597689991) (lf 9597689991)) (lf 1417387) (lf 114362766901390) (lf 139104664576213)) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (lf 16443154611) (lf 8120967257) (lf 3547567)) (node (lf 32437673615379) (lf 103916399648923) (lf 139103322218701) (lf 3162439)) (node (lf 123708011454609) (lf 1876181) (lf 136904835670185) (lf 102264245534736))) (node (node (node (lf 2885787659) (lf 16241680498) (lf 2885787659) (lf 2885787659)) (lf 1974445) (lf 15101206673) (lf 16577880247)) (node (node (lf 117108525670547) (lf 133055940280416) (lf 117108525670547) (lf 117108525670547)) (lf 101717107859607) (lf 1117012018828214424) (lf 3408159)) (node (lf 981886983818403978) (lf 68723570860077) (lf 123709890961569) (lf 3440987)) (node (lf 1417379) (lf 7047159881) (lf 139104396091597) (lf 102264782405656))) (node (node (node (lf 7453250302387237781643) (lf 136351656640566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610018867) (lf 133605361344659) (lf 1121531563521933496)) (node (node (lf 3691175943) (lf 131956831289446) (lf 3691175943) (lf 3691175943)) (lf 35737953542169) (lf 8191345281055680184474) (lf 3162419)) (node (lf 1288047087694561294) (lf 139101174472885) (lf 958565) (lf 3309933)) (node (lf 12282290311) (lf 12175328511995280900106) (lf 16175177961) (lf 102265050841116)))) (node (node (node (node (lf 1204363) (lf 827422) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 15906611405) (lf 2007157)) (node (node (lf 14026940553) (lf 12885770304) (lf 14026940553) (lf 14026940553)) (lf 8929061900174174208146) (lf 16443482325) (lf 2015454)) (node (lf 7969822186296669536392) (lf 136902151184553) (lf 105181121531399715324264476) (lf 3375425)) (node (lf 53328528744465) (lf 614467) (lf 1108013067185733798) (lf 3219847))) (node (node (node (lf 11208351879) (lf 14631067738) (lf 11208351879) (lf 11208351879)) (lf 1548461) (lf 1712209) (lf 139104933028021)) (node (node (lf 10403111059) (lf 15369715802) (lf 10403111059) (lf 10403111059)) (lf 12685058197) (lf 8120901657) (lf 3277077)) (node (lf 50031738740763) (lf 103366643826858) (lf 139103053652125) (lf 3162443)) (node (lf 1008911880453030032) (lf 12027736542807803314182) (lf 7315742819) (lf 15369109520))) (node (node (node (lf 2885902347) (lf 16912769148) (lf 2885902347) (lf 2885902347)) (lf 1581201) (lf 132506252353737) (lf 66528305946681)) (node (node (lf 954862087519248530) (lf 15436914790) (lf 954862087519248530) (lf 954862087519248530)) (lf 1107986675685277862) (lf 51133398278171) (lf 3178789)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 1013431976714698912) (lf 3318163)) (node (lf 1876137) (lf 15638012103) (lf 1080994217999302828) (lf 123155503644696))) (node (node (node (lf 112711552966797) (lf 119859250413626) (lf 112711552966797) (lf 112711552966797)) (lf 92484965266054652776169490) (lf 133055538421906) (lf 1121530463204868280)) (node (node (lf 83573018345606) (lf 16107044970) (lf 83573018345606) (lf 83573018345606)) (lf 66524816023577) (lf 1810525) (lf 3359031)) (node (lf 18144022470673) (lf 139100905971869) (lf 2007269) (lf 3482023)) (node (lf 8486322021408760414342) (lf 119860459298954) (lf 1990771) (lf 123155772080156)))) (node (node (node (node (lf 1105927) (lf 16107044894) (lf 1105927) (lf 1105927)) (lf 102815948431499) (lf 14966988999) (lf 68727597867093)) (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (lf 4094107701) (lf 188022394601542) (lf 3227907)) (node (lf 17044376608787) (lf 9150449853405299277976) (lf 123709890977949) (lf 3522881)) (node (lf 106113677893785) (lf 630857) (lf 108807456308923179341512744) (lf 3506557))) (node (node (node (lf 13356032135) (lf 1876131) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 62128917192721) (lf 9298276040563618513076)) (node (node (lf 14161240211) (lf 133055537627226) (lf 14161240211) (lf 14161240211)) (lf 31339772796951) (lf 136903762026649) (lf 3424537)) (node (lf 120407060603027) (lf 1548349) (lf 1827035) (lf 3342675)) (node (lf 811043) (lf 126457260597382) (lf 7181459531) (lf 133050571571216))) (node (node (node (lf 11476770955) (lf 119858981978166) (lf 11476770955) (lf 11476770955)) (lf 16174817453) (lf 6107603027) (lf 1693419987324829752)) (node (node (lf 2080579607) (lf 16108003440) (lf 2080579607) (lf 2080579607)) (lf 1515577) (lf 1558296054712582170) (lf 3309861)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 63229100089443) (lf 3490145)) (node (lf 1026919682631073954) (lf 14027399305) (lf 925799) (lf 10201415704))) (node (node (node (lf 17043571204103) (lf 126456320278586) (lf 17043571204103) (lf 17043571204103)) (lf 100617462112403) (lf 7852433491) (lf 1711436585663037500)) (node (node (lf 1253401) (lf 133057014022256) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 53332555816989) (lf 3522871)) (node (lf 35736342749209) (lf 9298010295745849426076) (lf 6913024071) (lf 3506547)) (node (lf 7046897705) (lf 7315497035) (lf 1666395641519685682) (lf 131951865233436)))) (node (node (node (node (lf 2617368583) (lf 12214255651) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 13624729743) (lf 112434676557187076642734132)) (node (node (lf 5570224147) (lf 15435874371) (lf 5570224147) (lf 5570224147)) (lf 7852171285) (lf 1777753) (lf 3326211)) (node (lf 50029725442067) (lf 1414163272303001626) (lf 121510733389981) (lf 3227973)) (node (lf 123708011454621) (lf 1745097) (lf 136904835915977) (lf 85771570872336))) (node (node (node (lf 110512261243017) (lf 1335402) (lf 110512261243017) (lf 110512261243017)) (lf 11476983951) (lf 15101206729) (lf 16712130803)) (node (node (lf 10182981059645553156114) (lf 15369764960) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1396146674501730326) (lf 136903761928345) (lf 3391773)) (node (lf 120409073868947) (lf 68723839311931) (lf 1585320401323098144) (lf 3490135)) (node (lf 1859747) (lf 7047028807) (lf 1941613) (lf 10200793112))) (node (node (node (lf 13624270987) (lf 126456051843126) (lf 13624270987) (lf 13624270987)) (lf 16174620817) (lf 7718199315) (lf 136905641238745)) (node (node (lf 3691175955) (lf 16644874360) (lf 3691175955) (lf 3691175955)) (lf 35737953558553) (lf 121510733439131) (lf 3309863)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 133056209641634) (lf 3342691)) (node (lf 12282306727) (lf 8560262142083443769480) (lf 7584194665) (lf 138548666662936))) (node (node (node (lf 9731956871) (lf 136351925076026) (lf 9731956871) (lf 9731956871)) (lf 133602810945683) (lf 7852433429) (lf 139104664395965)) (node (node (lf 84628054252200188107210760) (lf 138554706460786) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184567) (lf 51133398229021) (lf 3326265)) (node (lf 53330676293663) (lf 175926223011896) (lf 135805324288199) (lf 3252619)) (node (lf 15637749927) (lf 7315628109) (lf 134706483716275) (lf 286750))))) (node (node (node (node (node (lf 1138823) (lf 548894) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 14832771277) (lf 9076897096180008894642)) (node (node (lf 10805715087) (lf 12885729344) (lf 10805715087) (lf 10805715087)) (lf 6863008549520194945170) (lf 14832836821) (lf 139104060407996)) (node (lf 6789122479188201341064) (lf 136902151184565) (lf 53332555702301) (lf 3506491)) (node (lf 53328528777233) (lf 12953559201) (lf 1108013067185963174) (lf 3506553))) (node (node (node (lf 11208302727) (lf 12886237248) (lf 11208302727) (lf 11208302727)) (lf 12684992683) (lf 122059750981774) (lf 139104664576181)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 12685090997) (lf 6510288921) (lf 3383707)) (node (lf 50029859659795) (lf 103916399583387) (lf 123709890863261) (lf 3211591)) (node (lf 864779649611399312) (lf 125358554317000) (lf 8855486620552901755048) (lf 105562780467216))) (node (node (node (lf 5033271307) (lf 16643981347) (lf 5033271307) (lf 5033271307)) (lf 1581225) (lf 16174948497) (lf 16577781943)) (node (node (lf 99516339658901) (lf 136354475212896) (lf 99516339658901) (lf 99516339658901)) (lf 135802102669463) (lf 1117015867454455960) (lf 3440927)) (node (lf 981886983751221386) (lf 68723570860061) (lf 123709622460577) (lf 3490139)) (node (lf 1482915) (lf 7047028745) (lf 139104396091565) (lf 105563317338136))) (node (node (node (lf 15944059559947) (lf 138550679928886) (lf 15944059559947) (lf 15944059559947)) (lf 63225878454323) (lf 133055538430163) (lf 1121531563521802424)) (node (node (lf 84022336846697872777953286) (lf 133056342933606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524816023605) (lf 999920078253867162) (lf 3277107)) (node (lf 1288046537603203086) (lf 106115557073053) (lf 1876195) (lf 3342701)) (node (lf 15503646887) (lf 14698520779) (lf 16175177937) (lf 105563585773596)))) (node (node (node (node (lf 1335435) (lf 1875998) (lf 1335435) (lf 1335435)) (lf 10994736873683535806474) (lf 15906480269) (lf 68727597867123)) (node (node (lf 14027071633) (lf 131954281152576) (lf 14027071633) (lf 14027071633)) (lf 1482805) (lf 14832803989) (lf 3162371)) (node (lf 7969822190145161576584) (lf 136902151184537) (lf 123709890978005) (lf 3408193)) (node (lf 53330676293657) (lf 680003) (lf 1108012517094375590) (lf 3375485))) (node (node (node (lf 13355835527) (lf 15033172003) (lf 13355835527) (lf 13355835527)) (lf 1941677) (lf 62128917192781) (lf 136905641074869)) (node (node (lf 12013723795) (lf 126458467762266) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 66526963769369) (lf 3326229)) (node (lf 85231410240267290920763402) (lf 103366643826842) (lf 8265136760400524181660) (lf 3342667)) (node (lf 319523) (lf 15503794375) (lf 7315742795) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 1974465) (lf 123709085524113) (lf 1693419988130267224)) (node (node (lf 1237015) (lf 868453) (lf 1237015) (lf 1237015)) (lf 1107986675685277846) (lf 51133398212635) (lf 3195173)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 1013431976446263456) (lf 3375457)) (node (lf 1482925) (lf 13490512009) (lf 1135037413527748780) (lf 10201374744))) (node (node (node (lf 918828891648401546) (lf 123157785346106) (lf 918828891648401546) (lf 918828891648401546)) (lf 92487031301390908245950482) (lf 1744981) (lf 2072701)) (node (node (lf 100065759912082) (lf 16241279082) (lf 100065759912082) (lf 100065759912082)) (lf 66524279021593) (lf 53332555817045) (lf 3408183)) (node (lf 35736342749213) (lf 139100905906333) (lf 1892455) (lf 3359091)) (node (lf 1384489) (lf 1679437) (lf 64329148424243) (lf 15369207836)))) (node (node (node (node (lf 1006706695) (lf 16241279006) (lf 1006706695) (lf 1006706695)) (lf 12550758539) (lf 14027382927) (lf 68727597867061)) (node (node (lf 1812111379) (lf 14630469699) (lf 1812111379) (lf 1812111379)) (lf 3825639445) (lf 188022394601494) (lf 3260675)) (node (lf 17044376608779) (lf 1531963) (lf 139103053766869) (lf 3547567)) (node (lf 123705863938201) (lf 696393) (lf 136905372803303) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 15435874339) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400999) (lf 15101206733) (lf 9150688575524852891828)) (node (node (lf 14161436819) (lf 136354072559706) (lf 14161436819) (lf 14161436819)) (lf 31339772698647) (lf 136904298930377) (lf 3490073)) (node (lf 102814874558603) (lf 35738222026805) (lf 1843297) (lf 3359063)) (node (lf 1368227) (lf 1646665) (lf 7181459499) (lf 136349106503696))) (node (node (node (lf 13624254603) (lf 123157516910646) (lf 13624254603) (lf 13624254603)) (lf 16174653585) (lf 7718215763) (lf 136905775554793)) (node (node (lf 3691192343) (lf 16241279077) (lf 3691192343) (lf 3691192343)) (lf 35737953558581) (lf 1558295504352788506) (lf 3326245)) (node (lf 8117288054694580748428) (lf 139101174472891) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 1368103) (lf 15638143177) (lf 876647) (lf 131951596797976))) (node (node (node (lf 1215980696489771014) (lf 12483117114) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 133602945179827) (lf 7852466261) (lf 1711436585662906428)) (node (node (lf 48929945346069) (lf 136355548954736) (lf 48929945346069) (lf 48929945346069)) (lf 136901614297269) (lf 68725718605909) (lf 3211577)) (node (lf 53328528793625) (lf 9298023808193998979228) (lf 6912794663) (lf 3539315)) (node (lf 7046766601) (lf 6241787981) (lf 1666395090623021106) (lf 133051376877596)))) (node (node (node (node (lf 4764852231) (lf 12215148598) (lf 4764852231) (lf 4764852231)) (lf 3020251149) (lf 14966939791) (lf 139104933028083)) (node (node (lf 3422773267) (lf 868419) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 6510288981) (lf 3350935)) (node (lf 32437539397643) (lf 1414163272302936090) (lf 139103053766813) (lf 3260741)) (node (lf 106113677861009) (lf 1876169) (lf 136904835915945) (lf 9663922192))) (node (node (node (lf 900812294115631238) (lf 16107044899) (lf 900812294115631238) (lf 900812294115631238)) (lf 11409866894) (lf 16174948553) (lf 16712130791)) (node (node (lf 86321931657363) (lf 126458870415456) (lf 86321931657363) (lf 86321931657363)) (lf 1396146124410372118) (lf 1117015867454554312) (lf 3490077)) (node (lf 120409073868939) (lf 33539064504349) (lf 1585320401323032608) (lf 3539287)) (node (lf 434221) (lf 5973352521) (lf 68727060930667) (lf 10200834072))) (node (node (node (lf 11476885643) (lf 12214681654) (lf 11476885643) (lf 11476885643)) (lf 16174817425) (lf 102158438020455122562727954) (lf 136905641238713)) (node (node (lf 30238650327047) (lf 16912449637) (lf 30238650327047) (lf 30238650327047)) (lf 66524816023607) (lf 121510733373595) (lf 3326247)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 827491) (lf 3178857)) (node (lf 15503532199) (lf 1663051) (lf 7584194641) (lf 10469228572))) (node (node (node (lf 1187983) (lf 138550948364346) (lf 1187983) (lf 1187983)) (lf 102816619585683) (lf 14564368595) (lf 139104127525053)) (node (node (lf 101715631349911) (lf 138555109113976) (lf 101715631349911) (lf 101715631349911)) (lf 101717107875993) (lf 68725718605853) (lf 3359035)) (node (lf 18143888220177) (lf 1441187618913452064) (lf 128108608413863) (lf 3375481)) (node (lf 1515689) (lf 14027432139) (lf 133605898215603) (lf 1335326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x109a480c3d1074d 0x1b0a481c42b0792 0x241e38689058f32 0x241c1c0490982c2) (w 0x243609681609217 0x22dc40c887d02fa 0x1fc21d8426921f 0x1c5635287149223)) (q (w 0x1a8c38949138706 0xcba48ac6c90706 0x1e143c149178226 0x194448dc7111233) (w 0x4b4437491d8706 0x24863c28752923f 0x194c2a087838f06 0x24960be85409247))) (q (q (w 0x21d22c9c5930c9d 0x1d3a493c8af025a 0x1e643bf4929920a 0x1bfe3cc86fe9257) (w 0x24b647284350f5d 0x24be40a84350f3d 0xb3a495c92b0dd9 0xffc480493185aa)) (q (w 0xfb249ac4291267 0x11041d349378736 0x1a94365443b8876 0x3ac0f282d08883) (w 0x24e6140832c8d97 0x24ee45984f50fe9 0x5f449ec0e31219 0x250619d87f4927f)))) (q (q (q (w 0x1faa4a1c3a90851 0xb3a4a2c37f0676 0x175c4724947819e 0x58a4a5c5d31293) (w 0x24d4215494d825a 0x5f40bc87aa926b 0x6ec1428012929f 0x254e222842892a3)) (q (w 0x1b34372c78b0dc9 0xdf24aac1c104de 0xaac31d4957867a 0x245e19a891692b3) (w 0x256e0bb80d302c9 0x22524aec6ff0e19 0x257e44188850a26 0x152c2a6847f1265))) (q (q (w 0x24ce29884e909ce 0xe643a5877d0e39 0x258e0f3858692c3 0x214444586410b2e) (w 0x5924b2c893111e 0x7524b3c381120e 0x1e4c3a84969860a 0x110c2a7496b8f22)) (q (w 0x25be1b0832e92db 0x1d52353c6a70f1d 0x25c638987558eae 0x1bc24b9c44d0a9d) (w 0x1a9c36146a18d42 0x1bc6494853e8d87 0x25d63c887930e1d 0x4e400949778702))))) (q (q (q (q (w 0x1e643a04979826a 0x1c1a4bdc74f0e83 0x1e4c380497d8d46 0x1d1a4bfc6c50e03) (w 0x25e4436497d92fa 0x20b400949799046 0x4ec0998137105b 0x1d043c7497992f2)) (q (w 0x260e42680129303 0x4a413c8270025 0x208c00948319062 0xe2411683749047) (w 0x261621e83a686eb 0x152c2a785250a42 0x26162888984930f 0xe9c29284370a99))) (q (q (w 0x14cc4c384b90966 0x149429083a69313 0x25a618589689317 0x263628d83e709d1) (w 0x50a4c7c9710701 0xe9a0a1c145001a 0x20d40094145886e 0x1e643764835874e)) (q (w 0x264648d86528ddb 0xaf44c9c6ed0e19 0x265e131831c932b 0xaf44ccc6a30de5) (w 0x15b4340499b8d92 0x1e1439d499d8ad6 0x12644d0c6c7133f 0x1cde3cc87369347)))) (q (q (q (w 0x1a8436349a58efe 0x26a605680f2934f 0xb4a40fc81f0025 0x146c1d349ab83ce) (w 0x215c2528864935b 0x26c639b874e935f 0x1b223c8c7930f21 0xb7c46346a38d46)) (q (w 0x1b3a364c857110a 0x1bde0e086f70f1a 0xd5c470884d12d1 0x9040ea49b386a6) (w 0x9c434c86e6936b 0x1c641cc46998da6 0x6e40dd832c8da7 0x15ac2b68682936f))) (q (q (w 0x25a64db89691373 0x2136470884d03a9 0x25a6182830b12d2 0x1a7e0e0869f0dad) (w 0x1b5e10b8081047d 0x8fa4dbc6450d19 0xb0400989bb80b2 0x844198832d0166)) (q (w 0x26fe30f8666937b 0xcb24dac2471369 0x180a4e0c353044a 0xd5c19749c38ada) (w 0xcbc02f832c938b 0x272630f8602938f 0x1d0a4e5c5330d19 0x273e39c89cd8f26)))))) (q (q (q (q (q (w 0x165c47c49d189a6 0x116426949d391d6 0x275e12788f893ab 0x276631e861f0cc5) (w 0x276e0ef859b0b19 0x27760db81bb0599 0xab424781530199 0x108c20083a693bf)) (q (w 0xa8416649e18a9a 0x27964d1816493c7 0x277a4f3c43713c1 0x278c4da49df814a) (w 0x138a4dac9dd03ce 0x174c40949dd87d6 0x79c2c649e3902a 0x27ae0f3823e93d3))) (q (q (w 0x10a421383b500c6 0x116445749ed8102 0x1fea4f8c8e713df 0x1fc24f9c33d0676) (w 0x21ea4fac8750676 0x8fa4fbc7f70676 0x1b5c00949f9842e 0x24540b246d79006)) (q (w 0x85c4dd833093f7 0x27f62aa88c09377 0x27fe3f6811b1151 0x28062b3856d0c01) (w 0x280e2eb85d511d9 0x21d440881190fe1 0x281e139832c940b 0x28262b4856d0cc9)))) (q (q (q (w 0x1fb446484ff1151 0x10fc2cc83dc9417 0xe741d08450941b 0x28461d98428941f) (w 0x1dca509c4110bd5 0x285638187738f0a 0x10a421583ff07d9 0x1e663cc876e942f)) (q (w 0x286633b897506fd 0x1dc450dc7930ddd 0x1a9e353876e943b 0x10a23b7c77f0ca9) (w 0x15ac2e74a1f885a 0xa7c153832e9443 0x28963c887809447 0x289e1bf895d0639))) (q (q (w 0x194a514c78b0d1d 0x12bc3294a2b8c22 0x28be3078818945b 0x3323b8c7930ee1) (w 0xf6401f4a318916 0x28d638683809467 0x12517ca2f1035 0xed2347c6910d1e)) (q (w 0xcc21446918792 0x28e630785f4946f 0x28ee15e892b0ca9 0x1a462158691084d) (w 0x162251ec2250431 0x28f411f4a139426 0x6dc0dc823e947b 0xb7c3ed4a3d947a))))) (q (q (q (q (w 0x257418f4a3f85ba 0x290e21f83a69483 0x19da352c6a50e11 0xb8c51647098c1e) (w 0x291637f878e945b 0x8fa523c2df0705 0x1a12524c1d70412 0x2012525c60d066a)) (q (w 0x191c2ad4a4d85be 0x145c4d6455b8c8a 0x293e4c982ba935b 0x2946276860d0d09) (w 0x1d8a529c13d09cd 0xabc34047638eda 0x17c11f476d8d0e 0x295e134831c94ab))) (q (q (w 0x10a252cc48308d5 0x179c2e64a5b887e 0x297e2de85ea94bb 0x1cc2530c48d0d0d) (w 0x1e2c39647318f16 0x261628789848e5b 0x298e345854b0a9e 0x1a12532c4430a91)) (q (w 0x18ac3424a6786ae 0x29ae171889294d3 0xe9a536c3af0b09 0xd1c3f34a6f8a22) (w 0x29ce24383a694e3 0x16a253ac1cf04c1 0xe9a53bc5eb0406 0x12dc1d34a798912)))) (q (q (q (w 0x29f61e583a694f7 0xc5250dca1b0e85 0xaac31c4a7f8392 0x29ba540c6630cd6) (w 0x12b4329450f8a1e 0x2a0e101866a94df 0x108a0a2c43d0289 0x1f040094a858886)) (q (w 0x1451487188f83 0xabc31d47198732 0x70c0094a298cfa 0x113622683a68387) (w 0x13142a784070a95 0xcca543c39b0742 0xf442a54a898502 0x12243404a8b8a9a))) (q (q (w 0x15662b38558951b 0x1502547c98f0a79 0x19141694a91886a 0x12343004a938502) (w 0x26fe31e89be952b 0x2a5e33182050ccd 0x14f234cc6990381 0x2a6e0b08a999252)) (q (w 0x2a76275840109cd 0x182a54fc0d502c1 0x9d41674aa18502 0x2a963c986c49547) (w 0x9a42698a1b0575 0xf242c64a1b88b2 0x25fc18f4aa787a6 0xaec4d381649553))))))) (q (q (q (q (q (q (w 0x2ab61a7837e9557 0x173a4c8c99106fd 0x14cc54245cf881a 0x12644d88540950b) (w 0x2ac60ca8388955f 0x24343a1caa50e85 0x1992552c12d09aa 0x12cc1d34ab38c7e)) (q (w 0xbb41c14ab58972 0x29ee2588a7a956f 0x173a226c4490899 0xcb255cc5eb045e) (w 0x150255dc2a5055e 0x2afe0b18abd9252 0x268a560c11902c1 0x2b0e54f80d5094e))) (q (q (w 0x2b163cd816d0f75 0x8fa563c4f309a9 0x1642134ac983f2 0x25ec29e4acb80c2) (w 0x1cba567c4d3159b 0x141f2869d0e16 0x2b4e140860295a3 0x1cf256ac2630c09)) (q (w 0x269c15d49999332 0x14f256bc161134f 0x59239dc73b1242 0x2b6624b89219342) (w 0x58255ecabd02c1 0x2b6e07189a39346 0x2ac256ec2ff05a1 0x1c8c1cc4adf86aa)))) (q (q (q (w 0x2b861b58ab08e47 0x26224bac9750cf1 0x18f43464ae38346 0x2b9e2f1866295cb) (w 0x153a39ec7570e79 0x1c545564ae98342 0x1c5c37a4aad8eb2 0x109c01784228deb)) (q (w 0x2bb6181866695d7 0x2baa577c3470639 0x1bd415f4af18886 0x108c57583b495e7) (w 0x2bde1da842495eb 0x14fa57cc49d0a91 0x38c0b04afb92f6 0x1034204854895fb))) (q (q (w 0x1c843a6877895ff 0xb42580c3990c36 0x267c24b4b0383fe 0xb3a583c753160b) (w 0x78c2c34b098162 0x1c7638e83989617 0xcba586c3b30b1d 0x165c3314b0f855e)) (q (w 0x2c4e30f86809623 0x19ac58ac1fd0b4d 0x2c663068676962f 0x2c6e31182770c09) (w 0x14ea58ec12d09a9 0xe6258fc4991362 0xa9431d47218e42 0x193a590c6010c16))))) (q (q (q (q (w 0x14d43464b238f06 0x1d1e3ab8746964b 0xaea593c13f09d5 0x2ab429e4b2981c6) (w 0x2cae48d837e955b 0x2cb62a684870a9d 0xd541974b2f8d16 0x29962998a649663)) (q (w 0x1502599c6430d19 0x165c2f54b35885a 0xb3c01882cc966f 0x15660de85589673) (w 0x18ca146c1bb0519 0x15b431b46338ada 0x18e62b686388c6f 0xa2a2aec1bd0ab9))) (q (q (w 0x6e410c428b8376 0x7b60db81ec8433 0xa2231ac56d0c69 0x6ec14342898376) (w 0x25662b68958850f 0x173231dc56d0c75 0x15a42d345cd8ad6 0x16ae2b485aa8b4f)) (q (w 0x172a2e8c56b0ba1 0x15a42d445cb8ad6 0x263629a898c8b53 0x156a4f4c64713d1) (w 0x1914550455b837a 0x28a62468a289543 0x83a588c63f1621 0x15842ca420f8362)))) (q (q (q (w 0x186e2b2861a8b2b 0x18721f2c38d07c9 0x159430c461d8aca 0x9c60d982708c33) (w 0x9b2137c1b304dd 0x158c2e1426d8366 0x117e1c7845e8b87 0xeb20edc1af03b5)) (q (w 0x6d42ab43ad8716 0x155e1d78a0c836b 0x29724eec53513b9 0x14cc5784a0d8ad6) (w 0x25a64d9896894bb 0x25524c3c533130d 0xe144da49558366 0x26d61c68ad09367))) (q (q (w 0x26f236bc7ff0dad 0x14cc4f049bd838a 0x279e1cd89e693c3 0x1234dc69b0009) (w 0x1a4c002469d8d3a 0x1a5634a80048d27 0x702002c6970009 0x1b3c0e046978d9a)) (q (w 0x1b3e36881c08d9b 0xe620e0c6d50381 0x1c7c1cc46d18e36 0x17663b585d88733) (w 0x1ad235ec7930d79 0x1d5c35b46b58f0a 0x1afe3ab86be8d6f 0x1b0235cc7170d71)))))) (q (q (q (q (q (w 0x1e2c3ad46c18e2e 0x1c5e3c587248dab 0x1a4a36cc78b0db1 0x1e3436646938f1a) (w 0x1b463c686d08d9b 0x1b3a34ac77d0d29 0x1df438e46cf8efa 0x163b480048e37)) (q (w 0x1ca21ccc7690731 0x1d3434d471d8e9a 0x1c7e3a687208d37 0x1b7a357c70b0d5d) (w 0x1c2c37146df8e16 0x1bae38586ea8dc7 0x1a7237ec70b0df9 0x6dc009469d8e16))) (q (q (w 0x71e0e38012836f 0x4a0dec1bd0025 0x6ec00941b98372 0x7160e280128377) (w 0x4a385c8290025 0x20e400947218ffe 0x1ca642280128e4b 0x4a3a6c8410025)) (q (w 0x212400947578fc2 0x1da641e80128eb7 0x752009c7a10025 0x3c0ea400b8016) (w 0x4600881d4801f 0x6d62af83910369 0x28a20eac5670ab9 0x1024506455d8ada)))) (q (q (q (w 0x1dae32389b28813 0x2b0a3bec00713d9 0xe8c4f3478582ee 0x1e361178a208f17) (w 0x6ea3c9c12315dd 0x2a7a3d0c00f0016 0xcec1bf47e1825a 0x11a405b86028fff)) (q (w 0x20e62e28a769053 0x58a41ec7150701 0x1a6c37448418e86 0x194c4d284968dd3) (w 0x21261f38af4908b 0x2bf24d9c9190ca9 0x120454a49e78236 0x180c241860a93db))) (q (q (w 0x108c02e83ec941b 0x1e342f54a298852 0x1a1411985cc952b 0xd361a6869e9587) (w 0xdfa568c6211621 0xe02577c33d05da 0x2c42344af192ea 0x112c0cd854c9677)) (q (w 0x1b0c0b14b3d8a4e 0x246c32a46c38cf2 0x17ac2c88b3f8706 0x2d0e22986049683) (w 0x2ae25a2c11b153d 0x98c4984b478b2e 0x17ac2de8af09263 0xba44aa4af18b2e))))) (q (q (q (q (w 0x1b1c2568b0492ab 0x2d261ab8686960b 0x134a5a5c4b115a1 0x35c4224b4d9302) (w 0x2d3e31f868c908b 0x19da5a8c74309a5 0x2d361a38123169a 0x13442f885b30ce5)) (q (w 0xed421445b38f22 0x1a125a9c05d000e 0x9a456b4b558906 0xd3c4bb867696af) (w 0x1a124bbc60f09fe 0x3545824b5986c2 0x2d6e06b8496960b 0x21124a3c263128d))) (q (q (w 0x5cc56c484585c6 0x194a5aec4ad01aa 0x1c543bf837f1496 0x1a32525c73f0e6e) (w 0x1c7c3b24b5f8c8e 0x2d8e1118b618b86 0x250a5b2c5750be1 0x17bc329494380e2)) (q (w 0x5cc54f4b678576 0x2dae3868ab696d3 0x13fc5a64b6d920a 0x2dbe39583ac969b) (w 0x1a025b8c11302c1 0x2dce3158ac39586 0x199a5bac62b0d01 0x19dc16a8b778c1a)))) (q (q (q (w 0x46c27f84d296f3 0x1a1c157863696f7 0x6245474b7d8d02 0x7d60fa859496ff) (w 0x2e06295852d074d 0x2b725c1c3df09a1 0x121c5464add83c6 0x161a5c2cb7d151b)) (q (w 0x63c1bf4b8783f2 0x19cc2c88a5e9713 0xa941974a5f8c9e 0x46c42084d49717) (w 0x2e3e22984d2971b 0x17aa5c8c1b50be5 0x186a5c9c3cd0792 0x186e32786550532))) (q (q (w 0x117a5cac6270c05 0x2e5e24a8499013a 0x7d632781f50ca5 0x142e38d874b0a15) (w 0x19dc5ccc96b0a79 0xdfc4b8853c9737 0x2e7e36e81da973b 0x2e862c783cd0b0d)) (q (w 0x2dfa583cb070a79 0xa841454b7f8676 0x5825d1c3330662 0x4dc19846f18de2) (w 0x13a405a846a974b 0x2ea6226854c974f 0x139c3028113132d 0x2eb606a84989757)))))))) (q (q (q (q (q (q (q (w 0xe2408789df0221 0xe6c2cc8a9493bf 0x1e4448c8a5e975f 0x2ec62e28b7c94bf) (w 0x2ece32282810599 0x43c08880a50199 0x147428c83a6976b 0xb543068ab2976f)) (q (w 0x1c543c8837f0cee 0x10b429f87590ea2 0x1b841074af195e2 0x165c57846cf8d9e) (w 0x2bc62e286808dc3 0xb4c168829f0519 0x2eee2ce85849773 0x2ef625e84b5074d))) (q (q (w 0x18fc588848d1501 0x101c4804a818b2e 0x2e9c2714901890e 0x2efe19e837e974f) (w 0xe025e0c13509cd 0xbdc3324bc3867a 0xd6c3424bc58c5a 0x2cc1454bc78c5a)) (q (w 0xb4a5e4c32d0662 0xbdc3334bcb84fe 0xd64139832e979b 0x2f461578638979f) (w 0x19aa5e9c36f0d0d 0x2a3a5eac5a303fe 0x188c5e64bd7867a 0x11943054bcd8c7a)))) (q (q (q (w 0x2f6e19e86e097b3 0x1a125eec3d1175d 0x2ccc2ac4bdf8466 0x5825f0c63d0c02) (w 0x100c2714be381a6 0x101c1d34be5881a 0x2fa6140832e97cf 0x2fae311827b0c09)) (q (w 0xcb25f6c63d0cc5 0x171c3414bef845a 0xe9c2e28b1297e3 0x20a6414860097e7) (w 0x2bd25fac2030b4d 0x2e9a5fbc4230796 0xe541d64bf987ce 0x26c34e89b50e56))) (q (q (w 0x13442698021009e 0xe9a04dc497092a 0x1cb41f243958906 0xa4c30e472d8da6) (w 0x2d6a5fdc5f10bee 0x2dcc1d34b5b894e 0x2ff61d08bf896e7 0x2dd64d68b75074d)) (q (w 0x13a25ffc2a5161d 0x841d64c01976e 0x19ca601c497092a 0x3016307864f0bba) (w 0x1d4a04dc4590135 0x14f452fc75114be 0x302602d8426980f 0x1d4c3c889191809))))) (q (q (q (q (w 0x14f2602c53b0ea2 0xd5c19647838f06 0x19cc512864e9817 0x183c60285df0bc2) (w 0x30162f782ba944b 0x1862606c0e302c9 0x29ca607c71f0ef2 0x16442c64c118802)) (q (w 0xa6c23b8c0e9827 0x11de31086008537 0xa6e33c829b0ce5 0x290a60ac4030bd5) (w 0x168454a4a438872 0x1d6260bc3a7087e 0xe8425f4c199226 0x100c3c64c1b8736))) (q (q (w 0x305660a8a948f1b 0x29b23c6c78d14ed 0xa141994a6d8b32 0x1cdc3a0809a983b) (w 0x134a04dc53d0e9e 0x1b9c13648419082 0x1b9e38f877884db 0x139260fc4a50a81)) (q (w 0xea450f4c21883a 0x309629a8b4e9847 0x2f02613c1eb1619 0xecc2c64bc188ca) (w 0x16320f5c1eb1853 0x2c8c2a04c2b83f2 0x30b639e87749647 0x19aa5d8c3a11761)))) (q (q (q (w 0x30be31f859f0622 0x17325ddc3af1775 0x116424b4c318742 0x30d622c84949867) (w 0xcba61bc60f1321 0x116456c4c3992a2 0x273c24d4c3b81aa 0x25f418f4c3d89a2)) (q (w 0x2e9e2888ba692fb 0xe6c61fc3cb1451 0x310e32189ca9883 0x1a12622c62d0ccd) (w 0x12dc4c54c478c5a 0x2aaa624c54f0a9a 0x189c3424c4b81a6 0x313e3138682989b))) (q (q (w 0x17aa628c5e30d01 0x286a629c3a7081a 0x19743404a1b81ae 0x29ea32ec5c50bd6) (w 0xc343354c55886e 0x31662898a6498af 0x2f4262dc22f0d05 0x2f463338389091a)) (q (w 0x199462ec4890c71 0x3186320868c98bf 0x1ba631c5091735 0x48c2694405880a) (w 0x319e320866a98cb 0x31a601880b1036d 0x2f5a635c16f1001 0x30642a04c6d89e6)))))) (q (q (q (q (q (w 0x85c1984c6f85da 0x2ab62848aac98e3 0x31ce1a78509151d 0x219a63ac2ed10c9) (w 0x25d45e14c77869e 0x12bc1768b9c92eb 0x494094869c973b 0xa6614c867698f3)) (q (w 0x2f0a63dc34906fe 0xe9a63ec33d1482 0x2dfa63fc5270a46 0xb941bf4c8189ea) (w 0x249440042e5866e 0xcc41508332924b 0x321619d8a349907 0x321e42f85d710b9))) (q (q (w 0x249419d8189131d 0x4d409e87e3109e 0x18fc0f489af103e 0x215c1f5823f190e) (w 0x24963458429085a 0x17d4198845912f1 0x183c13187e3109e 0x219c158834f1786)) (q (w 0x32c0868a8d0912 0x3c40f40cb866a 0x1f8a4c7c85b0022 0x13b45db884f16fe) (w 0x215449284e70662 0x33c24b845308b2 0x1f0c1d3803f0196 0xcd42158439087e)))) (q (q (q (w 0xe0c1c082d505da 0x1d3c38a87370f32 0x10b42f385410eb2 0x1e8c0c8868b10b6) (w 0x215c127885104a2 0x8fc0fc8245131e 0x149463b87e28197 0x183c2f841f98a4e)) (q (w 0x174c54a8860924b 0xf5c1cd866f10be 0x11a43024c7787a2 0xfb4342800d0542) (w 0x2ccc21286270a6a 0x7540f4823b131e 0x17ac11785850b1a 0x8ec2c44c898496))) (q (q (w 0x190c49a8c8b83aa 0x21746448c8d8d16 0xe6c42d885f0bae 0xf441e583d7073a) (w 0x21842e9885e9913 0x31dc4338c89191f 0x9344284c7789da 0x1d0458e884e9923)) (q (w 0x14f4030874f0662 0x10940be83df07da 0x8ec11b867f10a2 0x200442a8c89049e) (w 0x127429a8a950bd6 0xf441e583d70736 0x217c2e9886118ee 0x31dc11d893498ef))))) (q (q (q (q (w 0xf5c1ce885b0b1a 0x2174646885d0796 0xf2c1eb839d10b6 0x31de2eb885e926b) (w 0x144c6444935926a 0x175c430885d17ba 0x14cc42f8a290ba6 0xf2c1e8893510ae)) (q (w 0x190c2c649358736 0x175c42e8c8b0476 0x322e2148c8990be 0x1a140d58365131d) (w 0x219c0838a8d0b8e 0x193c32a860f05aa 0x2b40b186c71232 0x28a42738113026a))) (q (q (w 0x121c245848908fe 0x5ec25f84c71836 0x2004038849d10ae 0x1e8c211805d103e) (w 0xfc2cb88650b22 0x175c42e8c8b0b36 0x1fc49a85d310c2 0x218c42f84290106)) (q (w 0x278659789e0991b 0x21543f1897710a1 0xf9c0cb81a310ce 0x216c1d384c51762) (w 0x21942e98861126a 0x2cbe2a2816910c6 0x4d4649c24f034d 0x12cc23f8a2909ce)))) (q (q (q (w 0x27842a28b2f0742 0x207c03f893510b6 0x10a4211805d0106 0x174c4308c8b0b2e) (w 0x323442f85d710ba 0x175c42e8b330d1a 0x100c212454590be 0x306c2cb8c890bd6)) (q (w 0x175c42e85d310c2 0x278642f85450a66 0x15ec15086851529 0x2b2411f8245001e) (w 0x14d420f83ed00c6 0x2cbe122898e883f 0x322440f859b04fa 0x107c21280830102))) (q (q (w 0x218442d86050c02 0x217c2eb885d0ba6 0x13cc603441f8d16 0x13d45674c078c1e) (w 0x253c60388669913 0x9442f28851170a 0x16142cb8865049e 0x11fc20f886303aa)) (q (w 0x27841d384870912 0x14d4400885710aa 0x21742a2868b0a66 0x217c2e985d710c2) (w 0x107e49a849d10b6 0x21422a2c00b131d 0x5ec0be87a304be 0x2e16603880113c3))))))) (q (q (q (q (q (q (w 0x1802645c1771001 0x1e8a646c48908fe 0x2ad442b4c95849a 0x26d426b4c978f86) (w 0xa844c74c9988b2 0x16340ea81e90c0a 0x41a64dc9db0b0a 0xa9c1b683650356)) (q (w 0x7a4067803f131e 0x11642c4849703be 0x190c263886303aa 0x178c2e38c9b0c7e) (w 0x21744808a8d0d0a 0x11fc244848b0bae 0x216c49a8439074e 0x5ec2a0874f0e6e))) (q (q (w 0x215c24e84470f46 0x218420f842d0886 0x193a64dc85f0ba6 0x16442cb88650c1e) (w 0x218443181d50b0a 0x217c2eb885d0ba6 0x327e2dc8320993b 0x2cba650c12d163a)) (q (w 0x276c2f4858d03d2 0x98c650884f04f6 0x175c42e8c9d0c0a 0x10e41d3847f0912) (w 0x13cc352885b126a 0x1d4c48c8c9b10ce 0x15043ac874f0e82 0x111c3d1817b085a)))) (q (q (q (w 0x174c430844310ae 0x2cbe24e885f083e 0x116433985ad0be1 0x190c43288630c1e) (w 0x219c2798b2f0c7e 0x1d443cc87911936 0x12740bd85410e9e 0x215c2eb885d085a)) (q (w 0x218422387a30886 0x200442f841f0ba6 0x16145f081d48b5b 0x1632597c5970c7e) (w 0x2cc40f81e90bd2 0x2f8629a84e70c0a 0x161443385e31519 0x24645f081d5193a))) (q (q (w 0x20040bd85410ea6 0x215c24e84470f46 0x16b442a842d0886 0x10e41d3848908fe) (w 0x21842eb885d126a 0x107c480885f0ba6 0x8dc0654be190b6 0x104c2f4858903d2)) (q (w 0x190c271886303aa 0x2194221849d17c2 0x16b442a8535165e 0x10e41d3848908fe) (w 0x21842eb885d126a 0x107c480885f0ba6 0x20421540cb90b6 0x32c20fc3eb0827))))) (q (q (q (q (w 0x32e2d688550a6a 0x10e41d3847f13b9 0x14d42138901126a 0x16b6647885b0102) (w 0x1a324eec47f08d1 0x2a32597c23f0b06 0x190c56a4be18bce 0x30d440088631942)) (q (w 0x1d3c35287370e82 0x219c279853b0eb2 0x32c1d4849d17c2 0x2b5623f8489085a) (w 0x213a5f0c17b1001 0x2cbc10b885f15aa 0x215c42a80810196 0x24d421c83a70886))) (q (q (w 0x7b411f4ad590b6 0x2b546434c9b9592 0x16b40408427191e 0xcd441e873e95ab) (w 0x2a544318685186a 0xe842438489191a 0x20f606583a9093a 0x13cc55d8bdb109d)) (q (w 0x171418488671566 0x20f41d384bf0982 0x15fc4c788510bd6 0x8fc122824f0b02) (w 0x32c49a885b1592 0x31f4433457f90ae 0x17ac12785c510a2 0x216c1d384bf0b2e)))) (q (q (q (w 0x32344314581926a 0x219c54a8b850af2 0xe8434580cb093a 0x32342a985ba907b) (w 0x30d429e88630996 0x1d8c39e8755092a 0xcd418f87050e0e 0x20f454686850b7a)) (q (w 0x121c24484b510ca 0x4b43c287c30b02 0x82410b885f109e 0xea424e89e10afe) (w 0x2bdc34585ad10aa 0x2040038935082a 0x14cc42b88010196 0x32a265cc8f15aa))) (q (q (w 0x175c42e8063165e 0x204265841b10be 0x2bbc428441b8196 0x2742265c8650f86) (w 0x1f0a2bfcc3508b2 0x127442d8ab5175a 0x21422c0c0cb0752 0x2e9c1d345ad849e)) (q (w 0x16044d08a9e8b77 0x139c0b481131002 0x121c23f87c30a9a 0x24d442d83a7156a) (w 0x174c43084430a6a 0x1194271470590be 0xe841f385110b76 0x207c49a885b0e0a)))))) (q (q (q (q (q (w 0x217c2eb885d0766 0x16ee29a841b0196 0x218a382c5b10ce9 0x14f43038a5f0c1e) (w 0x2a54284857d0af2 0xa9c083476390ce 0x9444c781ab007e 0x1a142e3824b049e)) (q (w 0x2ef44328763151a 0x1f8c3c281710f86 0x4d405989a91002 0xea424e84e70226) (w 0xecc40f85d310c2 0x106c42f85d710ba 0x10442dd88570a6a 0x11fc244848b0196))) (q (q (w 0x216c49a83e7074e 0x13a405a84e28ec7 0x21741d9881f0ec6 0x106c065885f0bae) (w 0x2d1c25f44e38a6a 0x138c2438901135a 0x218449a885b0b76 0x217c2eb885d0ba6)) (q (w 0x24140fc8a3489c7 0x46c0b6816310a2 0x1f8c03887a3049e 0x14cc29384271222) (w 0x10044008b37097e 0x121c48083a7081a 0x174c430893510b6 0x215442f85d710ba)))) (q (q (q (w 0x9f430341f989c6 0x193c43184530c1a 0x1cdc48c8c35092a 0x219a2ddc70d0e22) (w 0xe0419a834f0d0e 0x15e4122898f0b76 0x17ac2c8857d0b36 0x13fc36145bb8752)) (q (w 0x109c4338071069e 0x16ec2de84030b8a 0x200442887e30236 0x2ea40b481a3032e) (w 0xe8460d84c50a66 0x218449a849d10b6 0x21741d9881f0ba6 0x106c065885f0bae))) (q (q (w 0x21940fc84e310aa 0x1f0c38a8ab68b77 0x216c2c08ab50e7e 0xdb434245819002) (w 0xa1418e884e8c0f 0x1334321860504c6 0x30d424a853d10c6 0x1c4c37f87370eaa)) (q (w 0x160442b83810e1a 0xecc40f83a9093a 0x32c42f85d710ba 0x122427188550836) (w 0x216c49a83a708fe 0x1d8e210868c8d87 0x7e412286851441 0x216c49a83a70912))))) (q (q (q (q (w 0x20f642f85d310c2 0xac4603827d10c5 0x91416a8867131e 0x17ac5a086890b36) (w 0x1b0c42b8335107a 0xecc40f849d0b02 0x122c0fc84e310aa 0x216c49a83a70912)) (q (w 0x175c42e824f10a2 0x106c42f85d310c2 0x5f464b45818196 0x93c428858102ea) (w 0x218442d85bb1002 0x1606432885f0ba6 0x16b22ddc4150d19 0x1cdc3a785410322))) (q (q (w 0x1e8c5998863186a 0x1054221844710ae 0x21841d4849d085a 0x217c2eb885d0ba6) (w 0x16b627188550196 0x18b433282a71079 0x263c59b863f0b8a 0x91406583b30496)) (q (w 0x16042eb885d0b2e 0x217c2e988610b5a 0x1f8c099815c8d87 0xcd41a780c1109e) (w 0x13cc37084c117b6 0x106c40f89350a6e 0x263c0fc84e310aa 0x91406583b30496)))) (q (q (q (w 0x5e420783a110ce 0x2cdc3618a951002 0x93c42882510f46 0x16042eb885d0b2e) (w 0x217c2e988610b5a 0x7e606a89e48183 0x12ec21387c300e2 0x5e406088570a66)) (q (w 0x1b0c54a84031002 0x93c12888510f46 0x16b42c08597166e 0x174c2eb886110ba) (w 0x32c1d4849d10be 0x121c23f84e68183 0x11fc59d40cb8d16 0x156430486488837))) (q (q (w 0x16064bd84d089c7 0x273c24a45ad8a7a 0x9ec19646c389ae 0x130c1ce84c6907b) (w 0x131e373861a8987 0x15322a2c85b0a89 0x5f4400461b888a 0xd8c18283888dcf)) (q (w 0x25ee142832e926b 0x109c214840114f9 0x2cf455a498f8d16 0x279631f89ae93c3) (w 0x151252fc3630711 0x7b253ec36706c6 0x188c30141ed8b06 0x2cc1964a8d84f6))))))))) (q (q (q (q (q (q (q (q (w 0x8c40374ad58662 0x1512577c15702b2 0x58a57bc3050616 0xebc1d34b2f8236) (w 0xe024c6c98d1677 0x61c3ef4b85866a 0x2e9e4d684e6830f 0x108a5d6c34f0fbd)) (q (w 0x287415e4c07887e 0x19ac30682d50be2 0x75c51d4c978cc6 0x28ee2c2858f0b22) (w 0xe0a520ca410701 0x2bc0dd4995932a 0x13a42408be6993b 0x85c5d14be789d6))) (q (q (w 0x328e0f382d09943 0x32960dc81b7047d 0xe024cac2dd1329 0x1632653c33b030a) (w 0xf245f34ca987ae 0x17d25f3c42b084e 0x282446e4cab84d2 0xae613482b8995b)) (q (w 0x32be016802f0b1d 0x2c9c235848109d1 0x32c630288c4964f 0x10a252dc3b114b5) (w 0x32ce21f8a95079a 0xe7428b8b55174d 0x2d562cb85868a2f 0x153c5d3c5230289)))) (q (q (q (w 0x32a61d78ca8996b 0x262a2e4c5c90d0d 0xf341da4cb7875e 0x32ee1e583b49973) (w 0x125a65ec5a10bd5 0x5ec3d34cbf81c6 0x1fd2660c885100a 0x330e43c88150232)) (q (w 0x1992662c5090a79 0x38c5554cc783fe 0x1ed412688909993 0x3c00587289997) (w 0x9040054ccd91b2 0x9043d04ccf848e 0x203c0084cd1848e 0x3c005882299a7))) (q (q (w 0x2c3904cd590e6 0x334e669880f001e 0x2b3a66bc4a5159d 0x4466a4cd988b2) (w 0x336e10b81b899ab 0x123431b4cdd8662 0x209a66fc6870d06 0x85c0058ce18022)) (q (w 0x3382671c8890422 0x3386444800b001e 0x33960f280eb05a5 0x339e3018a0d12b1) (w 0x194a5a6c60f1699 0x89c19747838f06 0x191c2c74ce98666 0x33b6153832c99d7))))) (q (q (q (q (w 0x335a677c3a90b1d 0xd7c5e44cd788b2 0x33ce240846899e3 0x1a02530ca610c6d) (w 0x8b41984bdf97be 0xa7c6764cf58422 0x18d6530863499db 0x298627984f50ff5)) (q (w 0x1f9267bc1e5047d 0x1f8a67cc86f09ea 0x102c0af4cfb89ea 0x22e267ec5270a9a) (w 0x298653087eb0a12 0x30ca67fc61f0d05 0x1b643af473b8e76 0x43c51881068ebf))) (q (q (w 0x34061a883889463 0x1a14341840d0b99 0x34161ad832c9a07 0x441a882790655) (w 0x341e11c8241048e 0x2d0a271c64309c5 0x7542c44b438c1a 0x29845054d098c86)) (q (w 0x181432185589417 0x29864bd80b50c12 0x1824685c4dd19e5 0x112c22783a69a1b) (w 0x92c1228cd28897 0x262c4d6852e9a1f 0x101e2468b81080e 0x34462eb81e71021)))) (q (q (q (w 0x199433383d71629 0x12241ce8b169a27 0xcba58bcd130c72 0xa941578abb00be) (w 0xe742268bae9a2b 0x1a0c20386869a2f 0x18b41ad8682880f 0x346e2eb88109a33)) (q (w 0x306429e4d1d8c7e 0x1ef4402818f1a3f 0x12745de82d5060e 0x203c68e86630cca) (w 0x204a68ec4ed0c5a 0x168c6634d218bae 0x348e0e58d0e998f 0x19b2692c30118cd))) (q (q (w 0x34844084d2783fe 0x334c3168b111a43 0x165c6904d239a46 0x29ec68e880a9a53) (w 0x17ac40788130b8a 0x348c687880f1202 0x2acc68d4d1d9a52 0x18b44098685054e)) (q (w 0x346e6948d1d1a1e 0x202268ec13b09cd 0x167c5c34d2389e6 0x34ae10185869a53) (w 0x12b44224d2d83be 0x34be2768686908b 0x109a698c061028d 0x34ce299844500fe)))))) (q (q (q (q (q (w 0x30f269ac2fd0599 0x12b43e14d3788b2 0xf4c2d54d3990ca 0x129425687cc9a77) (w 0x1f6c25388c69a7b 0x84c11f4d3f9a7a 0xf4c2f485a69a83 0x351615282cc9a87)) (q (w 0x1f52353c6a70ce9 0x35264608d47894e 0x352e3ec84a71189 0xb4416680af0519) (w 0x35361ea803e851b 0x353e1b3836319a5 0x25ca6a8c40f00dd 0x334a4b9c39b156a))) (q (q (w 0x334a12ac25b04aa 0x17da6a9c30d060e 0x355622c8c33185a 0x240a659c39b1965) (w 0x2f8a6abc39b07da 0x19ac69f4be382d6 0x13043314d59893a 0xe7c2b683a50ad2)) (q (w 0xcc410b8c9c9ab7 0x1b8c3974d5d865e 0xc3c1aa83888e5f 0x1e7c0c8880a9abf) (w 0x1454499494f929e 0x358606381109267 0x13026b1c631074d 0x156a6b2c39b0742)))) (q (q (q (w 0x8bc204455b8ace 0x101602b84048813 0x2c522e7c56b0b9d 0x19045e24b158ad2) (w 0x2eee31f8bba978b 0x330257bc2fb15ed 0x65449a4cc1929e 0x7b601a81ec926b)) (q (w 0x27224f2c64713c9 0x6546af49c98c7a 0x2c6e3208b1a9abf 0x32f23d0c0110f41) (w 0x5ac5a24d67887e 0x31061e88c40968b 0x2c823c5c3a10f15 0x15946074a019402))) (q (q (w 0x1cb61c6872c9643 0x145a4c7c487131d 0x28246894517874a 0x31ce0c48c72981f) (w 0x2f9a424c39b1091 0x240784be78a6a 0x18f454640ef81de 0xa161428a6081e3)) (q (w 0x263a3c5c5330f15 0x34650498f9202 0x212629a884894c3 0x1732546c18f1739) (w 0x1aa403b4b9d8456 0x137c1f640778d2a 0x21cc66a44df80c2 0x283431d86028d53))))) (q (q (q (q (w 0x33561a78a189943 0x712689c4ed09cd 0x9dc1418ce10426 0xea41ef86c29ad3) (w 0x2e842d54d6b884e 0xea44f44d6d8b0e 0x14d44044d6f8b22 0x35ce29a84289ae3)) (q (w 0x1c826bac2af0cc9 0x28da6bbc0830102 0xa941674a378106 0x328a6bcc6410cca) (w 0x353c1c44ca38c8e 0x35ee1a387089a9f 0x3c6bec0111949 0x35fe1208247199e))) (q (q (w 0x333c00780110e49 0x1d6a667c2470482 0x2374005800f0022 0x360e61988a89b03) (w 0x103c54a4d85918a 0x260433b4d878bd6 0x2b4197498196f6 0x339e1408ce69b13)) (q (w 0x18d62e3863517e1 0xe1419682391afd 0x236430788e09b17 0x183c6664d8d91ba) (w 0x3c008875b1306 0x6f24c1cd8d0016 0x159c005800f0022 0x191c0f38d6c9b1f)))) (q (q (q (w 0x364e13987a09b23 0x23d26cac011036d 0x21926cbc8f90c1e 0x1840a04d998c1e) (w 0x30ca6cdcad50662 0x151c5fb4d9d81aa 0x14d427545478a66 0x45c08a869c9b3f)) (q (w 0x368621a853e822f 0x364a6d1c6450c09 0x3696199833106ba 0xa045d98031059d) (w 0x36a62568c329b4f 0x340c66f8c310c6d 0xb401582d09863 0xec61d88424805b))) (q (q (w 0x3b2616cc2d0be9 0x9cc31c4dab8976 0x2b41994dad8502 0x36c613f82cf1b5f) (w 0xb326d9c2031ad9 0x36de3238db583ce 0x30ca6dcc4531a25 0x78c6c94dbb8e6e)) (q (w 0x36f632382cf05a2 0x2d0e2698b430ced 0x25ae29e896b0e11 0x19aa6dfc24719a5) (w 0x18fc2cf8ab318ba 0x8044ef4c5d861a 0xaea6e0c1a30a96 0x1a9c2f94dc384d2))))))) (q (q (q (q (q (q (w 0x33b40ff8d8e8d4f 0xbdc1808d8e9b8b 0x37261ad832e9b8f 0x1f02587cb0f15a5) (w 0x2c3e8800f0022 0x2c3b44dcb8fa2 0x37364688011001e 0x1a2c17f81dd05a1)) (q (w 0x37461088ad49b9f 0x374e008800b0371 0x1faa6eac2750599 0x1dcc3634dd78232) (w 0x18f430f86649bb3 0x37765de866c9bb7 0x21d26ebc12d1bad 0xd5c3414ddf8bae))) (q (q (w 0x20c427a882c9bc3 0x3c008800b0eae 0x4400588308eaf 0x14c0374de3801e) (w 0x1f7a6f2c15f02b2 0x1f926f3c123025a 0x3544014de98236 0x3543e14deb8f8a)) (q (w 0x5dc3d54ded81c6 0x3c0094def82e6 0x378e45e8de29be3 0x3c008800b0e49) (w 0xd941c44df3919a 0x33360088ccc9beb 0x37126fbc0e30579 0x5d41bf4df9845a)))) (q (q (q (w 0x103c2e84dfb85ba 0x315e2cf8c569bfb 0x23046ffc5d31185 0x36d63458db49c03) (w 0xabc68a8d89036d 0xaac16682cf0062 0x2dea701c2a50d16 0x12243194e058e86)) (q (w 0x32ae22c8caa8c67 0x9bc30c86eb0ef5 0x15a433146eb8526 0x149c55a4e078ada) (w 0x1f4c0ba88109c13 0xd3c27f89809c17 0x368e1408da29303 0x135253fc1cf14fd))) (q (q (w 0x1024340497d92fa 0x383e280871e9c1b 0xd325c4c2ed1711 0x140439143498692) (w 0x1414707434d8a0a 0x38462f6828c9c1f 0xcba586c1e91619 0x36cc2c34e1384f2)) (q (w 0xb8416c869e9b67 0x385e1ef8b1c9c2b 0x14fa36cc6d903b5 0x20c51e4e1989e6) (w 0x387663c81629c37 0x2aca70fc1290d1d 0x12ec3334e218b2e 0x389611b85869c47))))) (q (q (q (q (w 0x389e29984450a9d 0x1d7c2ca49e193c2 0x2834234475f83b6 0x75c15f4e298c16) (w 0x38b65a5844c9c57 0x2d0e3c889cd1685 0x2122717c2a91bc9 0x2ad45314e31886e)) (q (w 0x14445fc4a638346 0x199a288c5310742 0x38625fcc623060e 0xb7415d4e19886a) (w 0x38d606f868e9c67 0x1c6271bc4371569 0x11f404a801b077e 0x14fc33b83fb0086))) (q (q (w 0x5340b181610a7a 0x1a8c3aa878f029e 0xc7438386ff0d7e 0x10e1a381190a12) (w 0x25609684f30de1 0x28ca1fdcab50a95 0xab40858107004e 0x5142a44e39854e)) (q (w 0x38f627a8c649c77 0x187271fc5b70be5 0xa94342461d88ea 0x293c1bd4e418542) (w 0x293e29884e686f7 0x390e5d484b10a95 0x152c2a684b30895 0x391630f86848897)))) (q (q (q (w 0x391e38686ff14ad 0x38d270fc1251c3d 0x14cc4b640d981b2 0x38d6183838892db) (w 0x153a724c741158d 0x148c293814514f6 0x153c2938a7a8a47 0x1b540da4e4b8a9a)) (q (w 0x393e3158a429c9b 0x6d42f9861d0bed 0x1a5c34f86d50ef6 0x1b5605b82868c3b) (w 0x186a312c6250d09 0x2d4686477b834a 0x4b45a14d0d8c12 0x265e096899709e6))) (q (q (w 0x2c5e60782a5162d 0x1bfc48689470639 0x4b41c0870d120a 0xaac1538682928f) (w 0x191c1028b0a9687 0xa8415382cc9617 0x394e55a85489ca3 0x112a72ac1dd0519)) (q (w 0xbd46b0444b8342 0x280c4714d61811a 0xb7c1bf4e579296 0x396e16f87e29cb3) (w 0x22da374c6e904e1 0x194a72ec8ff09e6 0x19c63bf837f0ce2 0x57272fc4f31531)))))) (q (q (q (q (q (w 0x11642fa4d519aa2 0x1c942eb87688beb 0x2e9610b8ba49cc3 0x3692365c68b0d95) (w 0x6dc1694da5826e 0x364c008800b001e 0x174c3fa4e638d16 0x1aec0984e658fe6)) (q (w 0x17543fa41318d2a 0xcc2734c7f11ccf 0x175c478422b8456 0xe2c1c7849a9cd7) (w 0x6cc04f86e89cdb 0x6ce2e988b2813f 0x2b5a374c2db0705 0x2045644e6f81c6))) (q (q (w 0x39ce27986769ce3 0x32fa73ac44115f9 0x2a646064e778e6e 0x39ee2e9888e9cf3) (w 0x38aa73ec083047d 0x1c46064e2b8d42 0x3a0622c88fa9cff 0xfa741c4a50a79)) (q (w 0x34540074e8587b6 0x2a6e08d8a9a9a2b 0x14f421a84a511ed 0x167c2c64e878a7e) (w 0x121c1eb84c09d13 0x1cea745c6670cca 0x31d43e14e8d89e6 0x29ac3e34c75947e)))) (q (q (q (w 0x35c3de4a3f947e 0x7745814a6b9bda 0x2ce2747c68b1607 0x3c6e94b398d16) (w 0x18b418486669ba7 0x187c4144e918d16 0x279c27a8a989d27 0x4400781409d2b)) (q (w 0xd7c1ad8de29d2f 0x3a6e39383ac9d33 0x304a74ec3a91869 0xbd47314c138752) (w 0x3a7e34582cf05fe 0x333254dc4f51535 0xd7c1154ccd91b2 0x1edc16f87a28457))) (q (q (w 0x3a8e0db82cc9d43 0x337a752c00b001e 0xcbc3d082810456 0x14bc4ce422b9372) (w 0x23a21d2c3a3074a 0x13cc3d4452f9cd6 0x348c40d4ea78f72 0x1fd41a788f89a47)) (q (w 0x3aae02c81409d53 0x3ab63fa811b1165 0xcca5c5c3591715 0x1c8a757cdd31d2e) (w 0x3a7a281c5070a06 0x39e40604e9f9b26 0x78c1464e79893a 0x15942b0864e9d63))))) (q (q (q (q (w 0x3ad62cb866a9d67 0x2d8a75bc0e310a9 0xfe6339867707f2 0x199a579caf30e7d) (w 0x8541984b639716 0x1c00481409d73 0x3c6c98dc89d77 0x3abe3d08eae9d7b)) (q (w 0x37c275cc35d1d71 0x1fda6f8c00b0022 0xa943d04ebf8a12 0x3b0e31586669d83) (w 0x1722762c5a30cd5 0x3a922e4c36f0a5a 0x3a8a752c68b0f42 0x4cc4184ea38376))) (q (q (w 0x1ac0484ec7826e 0x36b66d686669d93 0x4be34a86bb025d 0x3b1234ac0e90e41) (w 0x199a35dc68b0622 0x23aa762c3090c46 0x129432a4ecb89e6 0xd646694ecd85be)) (q (w 0x396c3fc4ecf86ba 0x151416f8d809cb7 0x2c008874c9da3 0x11642fb4ed3801e) (w 0x13cc4584ed584d2 0x8c40ab4ed791e6 0x1bdc178423186e6 0x3b6631186648def)))) (q (q (q (w 0x1c62677c1d719dd 0x5c43f34edb88ae 0x3b7e27a87e69dbb 0x135a770c5c5166d) (w 0x2b721f1c12b07c6 0x4dc4134add8d16 0x3b961128dd29dc7 0xcbc19983531ba5)) (q (w 0x3ba612788ec9dcf 0x3bae0b8817b0f39 0x3bb60e783651a05 0x180a777c7a11c51) (w 0x180e34582a1055e 0x1e7a752c0111d49 0x2b020c3ceeb030e 0x5b43f64ef182e2))) (q (q (w 0x2ce407481b69de7 0x3bd634582cf059a 0x340a74ac1711d29 0x3be60e78ef78c4e) (w 0x50277dc4f50fbd 0x1a1277ec32f138e 0x5dc3e34eff9d16 0x63c3de4f0182fa)) (q (w 0x363c7774f0382fa 0x2c4164eef8022 0xa32416c011001e 0x1a2c0f1859f1bb6) (w 0x5dc0b887ba851b 0x1ef40c187de9e0b 0x235476941839e0a 0x20b6456882c9da7)))))))) (q (q (q (q (q (q (q (w 0x302a622c2f71889 0x1eb46f84c0b9ba6 0x1f7425788fe9e0b 0xec61f683b09e0f) (w 0x3b4a784c4a70fb9 0x1ef2785c25304be 0x1e6a786c17b031a 0x3c36786879f02ee)) (q (w 0x1e82787c4a70fa5 0x1e844e44f11995a 0x32342d284c09e27 0x24322d2cddb137e) (w 0x3c5e6198f159342 0x3c6643f812d1171 0x1fe275fcebf11f9 0x211c46d88ff0086))) (q (q (w 0x3ac278dc87d114a 0x3652758c1cb0c8e 0x340a6cac00f0016 0x33e44364f1d98b6) (w 0x1eb449a8df099f3 0x21b26f8c17b1dd6 0x2a8a775c7e50236 0x5c478d4aa381d2)) (q (w 0x24343f54f1f8ff2 0x4cc3e04f219582 0x191c0f18d2a8f83 0x3c8e25387d69a57) (w 0x1302792c4a70f89 0x100426f4f278b3a 0x37f611a8dfc89bf 0x315a69ac6411a69)))) (q (q (q (w 0xacc5354c578c7e 0x3ae609b8eb894d7 0x345a785c2591e15 0x23346674d17873e) (w 0x1dee299877a999f 0x35e268ac56d1a29 0x2bc6c44d7985ee 0x31760e58c5c9b13)) (q (w 0x2c3a6e0c30b1b81 0x72c71c4b0f84e6 0x18d60e786349c73 0x27822b1c56316c1) (w 0xc0414649e18326 0x10e0b88042851b 0x2c5a291c5330a45 0x3acc2634b179412))) (q (q (w 0x2d863228da6898f 0x258a569c64515a5 0x18f45f549638c8e 0x25ce1cf897297d7) (w 0x339a587c645161d 0x72c1464ce78c8a 0x2a6e0b88a9a851b 0x228a556c1891559)) (q (w 0x302a6d3c38b186a 0x48c6444c0b8f42 0x1a145d88d629e53 0x37d2795c1d3135a) (w 0x1a9418e4df585e6 0x27343b885b29e5b 0x3cbe06a8ac08b67 0x13162a78b2d0989))))) (q (q (q (q (w 0x20243d481730f95 0x3cc60b9879c965b 0x1fd2562cac50f79 0x3602799c81502d6) (w 0x333279ac35306a2 0x153a79bc35306a2 0x5ac7984f39956a 0x12cc5d44f31958a)) (q (w 0x30fc26244b38a96 0x22ba5d4ca870a9e 0x153261fc7f10246 0x191c72b4f3b8a26) (w 0x23a279fc68d1e7b 0x3d0e47b8f418baa 0x23c27a2c27f0375 0x3d2647b8f478ba6))) (q (q (w 0x230c7a5c5d5117d 0x7546c88e569e9b 0x12944374f4f848e 0x9b6002826c9ea3) (w 0x3b27a9c4ad0fa5 0x93c7a74f55815e 0x23cc2eb88ea9e9f 0x344668888129eaf)) (q (w 0x239e47785d711cd 0x61c3d58ef31015 0x3b4c2ea8cce9de7 0x35340884ccf848e) (w 0x26dc7a74d4d8a9e 0x1fc479788109e9f 0x2322797c8750fa6 0x3ccc3eb4f59894a)))) (q (q (q (w 0x377e6ef88769e67 0x3d6e3f885d70fe5 0x3d7645785d71161 0x1a9a7afc16b0fd9) (w 0x3a9a353c60f0aaa 0x3c6c4634ea7886a 0x3d8611c84269e37 0xc7272ac1cb1ca9)) (q (w 0x3d961a38f638232 0x35ea7b3c2f314bd 0x5fc3cf4d7b89fe 0x5fe7988ac50fbe) (w 0x21e4562c5d510e9 0x36042528de29e63 0x3dae2ea8df29ed3 0x3db647b84a51185))) (q (q (w 0x22da7b7cf5110f9 0x375c4044f7189ea 0x5ec5484de79bce 0x3dd60568d5c9ee7) (w 0x8dc1964f7781da 0x8446e94f79859a 0x3df66c98f789ef7 0x26ce36385711365)) (q (w 0x3c067808f031009 0x223a0c6c18d0f4d 0x32827bfc88b0baa 0xa043228559161e) (w 0x1d342ea8724961f 0x32860be88148e4b 0x2e662798b991ce5 0x13a2600c1391801)))))) (q (q (q (q (q (w 0x18c5698e290cfa 0x19f619783330ab2 0x39ce198835f1d79 0x19f27c0c4f50e75) (w 0x3af233ec6450502 0x3b8a10ace73042a 0x20140b887e70266 0x19f6006867c9ce7)) (q (w 0xcc4197827f0371 0x114c2768b069d7b 0x2a3a583c4eb09d2 0x6343e34ee393ea) (w 0x3b7676e8804831b 0x1d04214874f1669 0xf7c36184d70752 0x178459f46c38d22))) (q (q (w 0x220a59acc190a82 0x5f43ef4b3f9dbe 0x1c8276ecedd0312 0x147c2734edf82fa) (w 0x222c0be88109f07 0x3e1e76f88269f0b 0x41a7c4c3611d79 0x3b7a519c10b1466)) (q (w 0x39ce76e8e730266 0x1e1201dc03b0121 0x2f62048ca9f1366 0x2c3a5ecc6450506) (w 0x175c446467d8cfa 0x46c66b4b0f9116 0x19f44738f5b09ea 0xea41ef841299af)))) (q (q (q (w 0x1cdc3a08c3509a2 0x3b7e22c853d0e9e 0x13cc7ab83611749 0x19f447384a51dbe) (w 0x19f67ae8d2119ae 0x302266bc1ab0211 0x15d44714c0980c6 0x1e642d98c350be2)) (q (w 0x14f43a787510e6e 0x239c279860f08b2 0x127c5c4a51eae 0x2e2407386b10ffa) (w 0x4740108ebd066a 0x369c61a81210236 0x116438a8737159e 0x3d6c3ac874f0e76))) (q (q (w 0x39e159853d11ce 0x2c3c07384f51eb5 0x3e2c7c48f4f0cfa 0x3d744db84a50cfa) (w 0x476175838281cf 0xe9a090cb6d1219 0x175c3ea467d9072 0xe8c2018a768d63)) (q (w 0xe8e51484230736 0x15042168c350752 0x1b1c482899f0e9e 0x4b43618071129a) (w 0x395c2eb88131073 0x39c22c8ddf094a 0x2e2441c88109713 0x395c6ef88e708b2))))) (q (q (q (q (w 0x1aa2073c0e7094a 0x92c00848398496 0xe8421c867c9713 0x369e19e8a188cfb) (w 0x39a048c2ed0121 0x3af2073cf5d136e 0x3d3c5874c7198e2 0x341f58b269d7b)) (q (w 0xb5411b82ca9f1b 0x9fc0588c370666 0x3af42738e6111ce 0x3af60738c71066a) (w 0x13b45cd860f11cd 0x3d5c63883351d7a 0x37ca75ec0e71f1a 0x3e466e68f8f8bae))) (q (q (w 0x3e4e473896b1ead 0x338275ec4a51d79 0x13b45474f958496 0x2e247304f97866a) (w 0x3e347cb899d1713 0x914638835b1f2a 0x395c0738f4f1d7a 0xf5c0864ebd894a)) (q (w 0xe9c5218a9507b6 0x3e3605884630156 0x1f541f383eb0ed2 0x39827cac5d711a2) (w 0x1f4c1f383eb1f1a 0x139c2748f95119a 0x30dc27682d505da 0x239c6ef833d1f26)))) (q (q (q (w 0x64c0854f8d9eae 0x3e367c68b0e9f27 0x3e32584c0b71611 0x3d3c72b80e71d7a) (w 0x38743954f8d894a 0x1cae2148c0300e2 0xe2c41b88751022 0x125c24a80210752)) (q (w 0x6ac71c4e1d88a6 0x3734214836d00fe 0xb2c231824b1486 0xb543ea8e610d0a) (w 0x3541f5860d04c6 0x204c2f885f70caa 0x26742eb85750ae2 0x38e61d480cf08a6))) (q (q (w 0xe9c52183b70e55 0x20441f58e6108c6 0xea40108e39106e 0x246424b84950716) (w 0x1d4c22087370f32 0x267427487590e9e 0x866ef84e708a6 0x11040b181190a15)) (q (w 0x17c43c4807108f2 0xea42ba8e390852 0x19bc2648497092a 0x227c4678ddf08a6) (w 0x432395c5d71026 0x10a241bc3cb079e 0x3e5641b8e398476 0xb5417682cb0faa))))))) (q (q (q (q (q (q (w 0x15c43cc876e9f2f 0x3e5c52584950e56 0x118c05583a7076e 0xfac73080b70162) (w 0x114c4ce84e90bae 0x7d2395cb0f09ce 0x1b443b0891908f2 0x3874393871d0d8e)) (q (w 0x232c44e84531806 0xb2c7ca87d28e3b 0x1c7452582d505da 0x118c05583a7076e) (w 0xfac73080b70162 0x150421683f70e56 0x2c3c47380210a7a 0x139c25285db0a6e))) (q (q (w 0x3d3c5d8899d09d2 0x395c7c682451d7a 0x2dfc7ad402181ce 0x13b428f8b0f1bbe) (w 0x3af47c684a50042 0x864db80e71e9e 0x3d72073ca430845 0x4fc730471d9f16)) (q (w 0x14243f3472b827a 0x31cc7ad476f912a 0x232e09c8f57161e 0x3d6c30789f318c5) (w 0x239c7ab8ddf161e 0x1cac4658e61026a 0x847a7871d094a 0x232e252896a8e3b)))) (q (q (q (w 0x1e5c631c7151785 0x25aa70ec5bd0cea 0x13d476f4ebd868e 0x4dc7ae88e71eb6) (w 0x336276fc0211cc2 0x239c7ad8cd989ea 0x44c76f81331eba 0xb2a76fc4a50042)) (q (w 0x1cac76f4f8b85aa 0x164348472b8042 0x8469881471dbf 0x3e2c1c14d318e56) (w 0x125439f823b0e2a 0x34827c5c3a30752 0x15043ac8441129a 0x1b0c0388f8b085a))) (q (q (w 0x239c6ef8b0f08b2 0x1cac25281131eba 0x34c405980ad1e9e 0x3792361ce570042) (w 0x18476f4d31835a 0x38e441b83b49dbf 0x1f527c5c2f50596 0x3cba048c5d70122)) (q (w 0x3e2c04887d316da 0x4405380ad0166 0x3d6c5bf84ed133a 0x377c7a78b0f026a) (w 0x1c74122824b0226 0x39846908e570e56 0x24636180211dbe 0x24452186311c19))))) (q (q (q (q (w 0x2dfc276899d0022 0x398409a824b1eb6 0x377c58782451dbe 0x1cac72b80211e9e) (w 0x26dc252871d0d86 0x2cc05a860a8043 0x6440c7879a8123 0x1c760be8ce08d87)) (q (w 0x1cae76e81371ce5 0x33025bfc47f074d 0x395c29b8e0d84a2 0x867a780211ce7) (w 0x3cbe407817d1111 0x14ba22ec45d1db5 0x24c418e4edb8042 0x24c6389870706fe))) (q (q (w 0x386a7c5c3e714f5 0x7fc7bd4f8d83ca 0x85c1994f7b847e 0x3409f8b269f2b) (w 0x1e342b48c14964f 0x15a42b585ea8f1b 0xfac56584e89f2f 0x3ac65858eb09f33)) (q (w 0x2c9a50aca1514ad 0x1c1f64b2787d6 0xd3c3078a189f37 0x3e7e2568b409f3b) (w 0x2f227d0c2171935 0x23541d34fa38c7a 0x138e27186049f4b 0x42408782a90199)))) (q (q (q (w 0x43e51f8850819b 0x1e7251fc2e30fa9 0x134a3cec17902de 0x24343a18fa7825a) (w 0x1f346f7880a9f53 0x5f44464def9e1a 0x5d43e64f0d9182 0x3c344094fab910a)) (q (w 0x38d61b18e349f5b 0x3ebe404816f0fd5 0x1f9c3e3816b1009 0x3ece0ba87ba9f63) (w 0x25f6091834712f9 0x3ed66fd80d31211 0x1eaa7dbc6231621 0x1b0e36187cd0316))) (q (q (w 0x34927dcce351bc5 0x113c2a74fbb8b46 0x3efe09688189f7b 0x392a4cbc701132d) (w 0xc345414e4b833a 0x3ece0b78fb29f83 0x202a574c44f15d1 0x3b7444287ed02de)) (q (w 0x266e4cd81609f87 0x2212796cf2d0eb1 0x3ef20c6c6c3031a 0x9346f741a5834a) (w 0x3ef616f8b408d87 0xe0a4a0c941111d 0x6043ef4fc598ea 0x2eb440d4fc78f7a)))))) (q (q (q (q (q (w 0x3ec47d98fc6975b 0x3f1e08d8be29f63 0x3f2613d82110f41 0xcba61ccba51871) (w 0x2d1a7e4c3311f92 0x4cc0dc4b479f2e 0x3f2e49c8be900be 0x6f27e6c2030b55)) (q (w 0x77c7444fcf8266 0x4cc0dc832c9d13 0x30e65d28c3912a2 0x3a7e7c1371f9d) (w 0x6143cf4eb99d72 0x1b9c42b41858fbe 0x3c4e6c78f128dcf 0x3f465f4805f1271))) (q (q (w 0x1e4a0c2c79d0309 0x20623c9cd7b148a 0x98c513479d9e36 0x79c65182d305aa) (w 0x364c67682ce944f 0xac11f4a459cc6 0x35ee13f82c90376 0x26ea67bc02b19ed)) (q (w 0x1d0c26a4f1b845a 0x2b9e57386809fa7 0x20025f9c99d17e5 0x3e2a7eacded14d6) (w 0x14c42218bf71f2e 0x3f5e2b3844c9f17 0x7e24bec4ff12f9 0x7fc77741f982e6)))) (q (q (q (w 0x8bc331866b0c46 0x18f47038cbd0b42 0x3f6e4d0849a9fb3 0x96017802507b9) (w 0x3f5c4c58a7b1fb1 0x149428988290ace 0xf7631e861f0a42 0x15225fcc63d17f1)) (q (w 0x24346f44fd78a1e 0x1ac0ab4de982c2 0x3f7615583129fb3 0x2efa224c4491dc1) (w 0x1a7a770c94d120e 0x35143334fdf85d2 0x241c0b14fe185ee 0xe527f1c119194e))) (q (q (w 0xe5633586670b42 0x39527f2c11902c5 0x35147104fe783fe 0x340764d4585ee) (w 0x28438c4fe9800e 0x25c38c4feb88e6 0x18ac588447b88f6 0x3fb61178b368e33)) (q (w 0x5827f7c5351169 0x25e06880fb012e 0x34648c85911d99 0x33327f8c17d102d) (w 0x1ed27f9c30b060a 0x224440b817b049a 0x2240af4ff19fe2 0x1ed40b988168113))))) (q (q (q (q (w 0x332a7fac7d9049a 0x33341b187f702da 0x5a41c4822d048e 0x3fca665c81706f2) (w 0x332e7fa8ccb0482 0x332c4488179102d 0x1ec7644ff38f6a 0x5bc4f087f69d93)) (q (w 0x3fc446288d9102e 0x3fc67f98ccb1122 0x3fc43ec8175102d 0x3332665cccb1122) (w 0x13cc2684ff185ea 0x3fd61558f7a9fe7 0x368a7fbcc331105 0x2040dd4ff988a6))) (q (q (w 0x9fc6d74ffb9cfa 0x3ffe0b987c69ffb 0x3b26d8c68b1b61 0x9fc0db500199ee) (w 0x400e16882cf03ca 0x36a430789a514dd 0x1ce44e684d09b53 0x3fe63068ff8a00b)) (q (w 0x3fb2675c1e719d5 0x183c53750078886 0x1a2c17a82cea013 0xafc677849aa017) (w 0x33be34586a1133e 0x1a2c22984591961 0x331e3458cc69963 0x403613481191cdd)))) (q (q (q (w 0x1262807c2691cdd 0x1cf461a50119332 0x405622c84d6a027 0x32aa80bc2a70d09) (w 0x346c40c4a15942a 0x406e3a184d6a033 0x35f280ec64115d9 0x9146bec00f0016)) (q (w 0x30241f68f60a03f 0x32de65b8a289ec3 0x101a810cced1791 0x1a0a2f1c66d0bc6) (w 0x1812811c5e50cbe 0x1432812c61f0c7a 0x2bf24b0c4ab12c2 0x168c693502792fe))) (q (q (w 0x40ae184866ca053 0x192012c02514b5 0xfac5658c090102 0x40b6131832080cb) (w 0x28a2817c63d0c01 0x3e6c5fb5031879a 0x138a5fbca291976 0x138e30486050ab6)) (q (w 0x88e1118221063d 0x2ec2087cc75021d 0x18f4749455b8a4a 0x125c4d081609d27) (w 0x2f9427484530226 0x66c2a549a18806 0x171c5e94be58a52 0x3c040ba888497a7)))))))))) (q (q (q (q (q (q (w 0x40ce31f8bd49f37 0x40d6096901b1299 0x20d2628cc510cd9 0x3c00585c51776) (w 0x3fb459b8d8f0022 0x40cc2b6862d1486 0x398238ccb110e32 0x40de008800f0016)) (q (w 0x198c2e381ff0c5a 0x40e67cb85eb0cd6 0x40e42d18f97206d 0x26b43425037848a) (w 0x199c1539022a077 0x408e81c90370c5a 0x40de5a9840107d9 0x195c2f28af50d02))) (q (q (w 0x195e811868b0b42 0x2c3a81cc41d047d 0x261c7d5503d93f6 0x109a7d5c1691e02) (w 0x3eac81e80712072 0x171c7cb8d1b1faa 0xb5451481cb03da 0x17147b086410612)) (q (w 0x195c336868b0bd6 0x326a0f6c62d2046 0x326e21383ed000e 0x20481cc0111cc1) (w 0x171c7cb802f0496 0x326c34585c51452 0x1a2c2e28f610c82 0x408c32b85eb03da)))) (q (q (q (w 0x359c5ba402f8e32 0xa9c2f2866c83db 0x40a43428f970016 0x124a32bc5c70c56) (w 0x40e415681c708c6 0x18ac34290290cae 0x2bd41d389ad07d6 0x21240f685c70d16)) (q (w 0x2e22249cf972046 0x171c3458f971f32 0x40a400790388caf 0x171c7cb86570cf6) (w 0x136c26f80b88caf 0x109c038903c935b 0xfac6cf49ad935a 0x26b40e3846b1596))) (q (q (w 0x1a147ea80ef1f56 0xa7c15482a70612 0x195c316866d05aa 0x124c1ce85a1004a) (w 0x21240f685c71a36 0x1a2c31e8641005e 0x967cb87192046 0x3382017c2451bc5)) (q (w 0x111c2218cc10702 0x1d6438a822d066a 0x111c660842d0a7e 0x175c46044938886) (w 0x124c4d6c8bf0caf 0x124e38c80250886 0x221443787ff0fd9 0x7442e3840696eb))))) (q (q (q (q (w 0x29a25c4cf91087e 0x29a621f8a431702 0x1c6401284931711 0x290c3158d268927) (w 0x9424981cd0b46 0x2e266f4886c8927 0x18b415385e90cd9 0x2e267908b889937)) (q (w 0x110437881131446 0x26b4216853f0eb2 0x178c18482f71faa 0x346c64d8a692076) (w 0x124c0e781d30c5a 0x111c2218cc1087e 0x393a249c0250e32 0x27fc7da45e38ada))) (q (q (w 0x29a644288570f9a 0x326e15381ff0625 0x2c3a693c36f1f21 0x2e24482870d06fe) (w 0xc44693875706be 0xa9c16a83351936 0x1d5c2e386809937 0x3f523abcd2709da)) (q (w 0x330464d87570622 0xdbc77d4757854e 0x1d5c80c880b1012 0x179c0f647578c96) (w 0x111c22184390eae 0x13b42f1868518a2 0x7b43208ae683db 0x13b44ce84ed0bc6)))) (q (q (q (w 0x9601287190926 0x26520f6c6411889 0x3ed2249c0d302ea 0x35424b45e382ea) (w 0x98c7374719895a 0xf94397820e8eaf 0x87402883f307cb 0xc8418e8fa709ae)) (q (w 0x1ddc3ba86a50e8e 0x2a7a397c12d0bee 0xdfc48b899582ea 0x245e0ba87150882) (w 0x1a2c15782a10c09 0x1a2c1238f7c95cf 0x74c1a88c458482 0x25cc63f84b298a3))) (q (q (w 0x25ce48581608967 0x13cc29e4c9b819e 0x367e1858ade9a4f 0x58a484c9090705) (w 0x3bee0388e4f922a 0x3b626bac2a71ae9 0x3f743354ed9860e 0x138423446638cc6)) (q (w 0xcbc3058a0d016a 0x2cea270c27b0c06 0x10ec213842907ce 0x2ba625c8ae88c07) (w 0x288a59dc44b1316 0x14d45fe4f7d8226 0x3e660f48e7c97fb 0x73c7d5c62d1a05)))))) (q (q (q (q (q (w 0x3f762f285889f6b 0x408e1ad8abb0d05 0x2472259c1970965 0x377248ec5eb0b22) (w 0x18b468c840d0bca 0x38e42c44ddd978e 0x3f2468584e29c73 0x342e14281cb04f6)) (q (w 0x58c0b280df022d 0x137405a846882c7 0x16bc26a50298902 0x193465550398cf2) (w 0x1bd40718cbf1b86 0x1d143b9899f0e92 0xe6c818474588b2 0x40dc57a47738d16))) (q (q (w 0x100421150318d16 0x25164a28882a06f 0x40f624f84a30e45 0x40fe1c481ff1dc9) (w 0x129c2a089b11865 0x410e1018d3aa083 0x10ce21884330da5 0x109c21483cb1821)) (q (w 0x22cc75684d4a08b 0x2734823c4ed0a26 0x93444750498d8a 0x5ec0be904b8f66) (w 0x191c4d5504d9186 0x413e0b787fe9357 0x2052828c1e71cad 0x1d32829c7f502de)))) (q (q (q (w 0x395a82ac133026e 0x8b476950579946 0x415c82cc2a703fe 0x8fc02c8c70a0b7) (w 0x414410b905b000e 0x23540418f7aa0b7 0x416c13f874d04e6 0x27aa82bd05120ae)) (q (w 0xbfc7694caf995e 0x26ac72b505b85ea 0x3b4a82bd05720bb 0x304c72b505f83fe) (w 0x1cdc48c84990caa 0x12b41c1870d0e22 0x20540ba88f7019e 0xb1416382d50fae))) (q (q (w 0xbcc447905b20ae 0xc0476942c7a0be 0xcb2163c2c705ee 0xb0c163821120b2) (w 0x1643a642c7a0ae 0x304e82b823f19ee 0xd44447816f12e5 0xcd446a822d1afa)) (q (w 0x1643fa8113102a 0x7740f2874d20aa 0x3ff406783331826 0x5e44b34973a0ae) (w 0x33443d9888f102a 0x8fc6bd807100f2 0xcd44b982730592 0x415c7fe80cf11aa))))) (q (q (q (q (w 0x8fc02c8d7a80f3 0xcb419889738592 0x2a8203cd05700f2 0x2ecc0f38c690ab2) (w 0x34ac72b4c13842e 0x235479e82cd1b26 0xb1c60981d50422 0x1e6828807920ae)) (q (w 0x2c12163cc5f18cd 0x3ebc4414b0588b2 0x1fc8228e269827 0x401262fc533088a) (w 0x1532668cc3508b2 0x317e299844518be 0x30d424c8eb71011 0x21f416f88689af7))) (q (q (w 0x3ebe08d87f29e7b 0x25164368c131289 0x304e459812d10f1 0x139a75ac63f1d69) (w 0x17ec2fc832f0aba 0xc6a2aec63d0d16 0x17e638087910e0a 0x3d922fdce051f8d)) (q (w 0xbcc628470592fe 0x38164cc8dc298a3 0x415e06b90058932 0x41666e18993177d) (w 0x126424d847108bd 0x416e19b81c088e3 0x1f6447d8bbd1d69 0x236416a82dd05be)))) (q (w 0x418608c87f6a0bf 0x27ea831c5d311dd 0x3aaa832c2dd01a6 0x25a45584eab8166) (w 0xb740ba8c4a92d3 0x20cf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(16,74961887318280646809296993),(18,1139547611097399488),(22,1107986675684991111),(23,1085490667579572320),(29,62871558931738411075223692),(33,2535548817783202240660741470543901),(50,999919527759282315),(59,19948530483311984024567814),(60,131953946189936),(68,66498631664592116614594705),(72,1108019114163789971),(74,309514329630138465305336471574),(75,708186330525489717430808944659),(77,19109802627395240610011181248663535648),(79,282270278373146871828672757766),(96,14564114486),(101,1112509519048122522),(102,534854175943384603354314457224),(104,15533207915303583359031),(108,117570471175457090184601610),(115,8892357586303063769286),(119,12215058583),(120,1121529913046163637),(135,1116998272919207993),(139,123615100178952994481725446),(142,1441218405574451232),(144,299608994967800718893835821078),(151,1338782645162543749576811622776838),(152,1825580289944514897476308764278790),(161,119859250954395),(162,125359426797777),(177,8296213649545309759541139105619982),(191,85772108693537),(193,85772108308513),(194,85771571175457),(195,85771571437601),(198,1008911879848984609),(210,8302034751047320739985),(217,131956025942106),(218,194620672491619),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(234,1982691),(237,1324114368224616454),(245,1108013067185610887),(246,1139547609419407541),(250,931039717331005828323848421448),(252,3246942225990905110542),(263,1342130966025822218),(266,76472970648196653763477643),(268,102266125508746),(273,1414190210337841178),(277,626472620216036571570293244058),(280,41875144472763757057525538908229812372),(298,132504104632350),(310,1338782651207984607975840436797446),(311,11289920813158069854226),(312,11289920815357093109778),(322,1099011912359174291),(323,837769598330101906),(324,1089973376620331187),(325,1089971177462849682),(326,76473745609628124609700009),(332,14020088496554242416693),(333,517249969341432039186687935647780430217282),(348,11437499272096421175334),(355,623997044508990752145905475764),(370,11806208973589042167833),(420,123617277192009961460531234),(422,123315045737123898500644930),(442,76169447916704787734986908),(445,19647258430258388293386262),(458,616568497394383259598470086840),(460,14794739153262386675778),(465,74962293182700511552995526),(466,1139536614840287388),(470,1468229558448218118),(472,65894131933376787627720839),(494,9335174031211086225629),(497,12765628834200420605963),(498,3911052058432744284170),(508,517249969260297448407461202620828797698114),(509,68917073752787109503303833),(514,111611974123661),(515,9335115476167445512380),(516,1941713),(521,122059348295819),(525,119861331779735),(527,122060489146507),(537,117269494288329120636485649),(541,125358554357905),(544,3547423),(548,9335174030110903509197),(549,8412728729588269785233),(550,1085492869623087313),(558,2332724717515814161207132285911046),(559,12470512453668838203410),(568,103375628089504462335557650),(571,9187586567821520969938),(573,16617236399593237087901235419493253126),(585,292764214899236889),(601,8892357587953001930905),(609,136354476007576),(610,74961702850853658038632600),(611,62476231120297846563851675032787419202),(613,6490985149463174725240367836741664),(623,14832722075),(624,9076892583234331173045),(625,1117026864315646130),(641,123314123386407213708361757),(645,2515266406971510306941989988876316),(647,1026944424931451080),(648,133056008249549),(651,9335052420825128337562),(657,9187505493132287672477),(663,16644882552),(674,819754099772031030),(675,1035951623917617313),(683,1085494518286459016),(684,1884387),(685,9335169527061703041229),(686,9113795087926585417882),(689,277331515939597768003812868140),(703,4243165518152600174618),(704,1589821252104241226),(713,13872496542763753201752),(714,13282160193960348811304),(722,5132066198221340778491744863199384),(723,1080992019110232232),(724,1117020816129196200),(725,1117024664621220008),(726,29319845736440270149992480),(729,1032479775976032704315389599826),(733,16510492871),(737,13429734148749316948012),(740,139101979648157),(741,138554573168844),(742,131957301805228),(743,138554371711148),(744,1135039063399170220),(748,222108865871974),(753,2398346975798534291481),(762,1666395641519759410),(764,126035128903319903525101618),(765,37782289539703984942719001),(769,69823878797961974422577294),(771,1139544860908757149),(780,13724918087124272185396),(781,1013431976714305681),(782,4125806661722910743014263376384913609589063714),(786,1139544311153205436),(793,1135043461982863577),(794,9335169527061702738093),(795,1117027414004367540),(796,1135041812513849524),(797,1135043461982617780),(811,15033229408),(814,76473745654662473696542925),(817,616568497062287809880083726488),(824,8357145076113027251948350610014240),(830,76473708761179824573751496),(839,14351864145614343323654),(840,1035949973643051142),(841,14499438098204019736582),(842,6752197464743073595422),(843,14315123789751604543522),(844,2312442300355490579888528234397714),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,3449143),(849,3514655),(850,3547451),(851,309521584070625995801053593650),(852,837768498281513018),(855,3350805),(856,10201391128),(858,3449113),(859,3514649),(860,3547417),(861,9187564038827596390553),(862,3416349),(863,3514653),(864,3547421),(865,123158255566881),(868,9150593972441799458873),(869,1004403884255551623),(870,14499591230488700059682),(871,262473513392650549699564290058),(872,14499591248083033849922),(873,14315123807345938333762),(874,950361788171845811),(875,747677811485392926),(876,1751956332824813574),(879,3350823),(880,5050916748228279694518374927663136),(881,3350827),(882,3186995),(883,1008906376451637281),(884,1441187618577784864),(885,36272091640008663909163026),(886,3383607),(888,29319845686869884500394006),(890,3547447),(891,2434136759790973803798492227059736),(894,3350841),(895,3383611),(896,3416379),(898,10588994080701652656157),(900,14020088512500852293692),(901,80273610948675),(906,3547457),(907,3187015),(908,1540297598517370905),(909,14647165200672710262850),(910,58035080944080237218766879),(911,14942313105852063088706),(912,80273610948638),(913,15052993570294320398402),(914,1080990364205138054),(916,1089951383434608754),(917,7084391982655930638369),(918,32040223946946570214768650),(919,284758249185828961997027688479),(920,3187027),(923,3383639),(925,34760196396652087828807702),(926,3514711),(928,3383643),(929,2842911),(930,104878779481598907503796255),(931,3514715),(934,1080944184179867760),(938,3514721),(939,6604186610205869727770),(941,1116972981198831736),(943,33853797224871842992676870),(945,16510410895),(948,80273610948714),(949,1040456871201710263),(950,139104060407989),(951,9298023790046486437952),(952,3416435),(953,1112517215696584905),(957,123709823656081),(958,999913479908810891),(961,36574286124867380446691360),(962,436887648842498073),(965,123708817064096),(966,76171477306276165937881288),(968,3416445),(969,37783396492986988307562525),(972,3383667),(974,623996741465626865880520867872),(976,1026919683100868776),(992,56523075042764573104979992),(1008,10551947470165694996505),(1023,11806208973589243494429),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1044,9076897096180008960212),(1046,981883686357368922),(1048,1008886590141939808),(1050,7822338331537795268742),(1051,7416487435122425118868),(1052,1085469776858677306),(1054,1094478076094881962),(1056,27808651527870649867649038),(1058,544999332089618457),(1060,126458535739597),(1062,1135006073687965820),(1125,37783396492990289057120288),(1139,16242229362),(1152,125359158403281),(1153,122059348320398),(1154,3383583),(1155,2629919),(1156,2398328948755641090070),(1157,157784281153568),(1158,10551947470165694996502),(1159,708176663915671775896394014742),(1160,122059549655185),(1161,238048629948448),(1162,157784281120800),(1163,130873119857243647092449305),(1164,3449209),(1165,3088705),(1166,596758433233301089616807788576),(1167,8264979067335235330075),(1168,1544752266454679566),(1169,36574286124865180886564896),(1170,13651153631026661310546),(1171,8486484160886587252763),(1172,2892063),(1173,3088695),(1174,8855473062466563088465),(1175,1080943081916342302),(1176,8681480432176133911903036615426074),(1177,8412728727934975844506),(1178,106115020071065),(1179,119860392173706),(1180,1094478076094898346),(1181,8855419025868775497821),(1182,10551947470167238508575),(1183,86441775180659589822996511),(1184,8855301932278463569979),(1185,122059749908495),(1186,96722109214379864847237176),(1187,4989928379744481791789851662876703),(1188,131956831289451),(1189,16108011627),(1190,10551947470165694996494),(1191,123154966519841),(1192,1094477525801844870),(1193,1013431975237787790),(1194,18943527341844850648433164718503567378),(1195,1441220604597854264),(1196,1135043461982617785),(1197,10551974489564368805902),(1198,2629947),(1199,8154325639884241059904),(1200,20605062413339159549049246343288291353),(1201,127558852821175),(1202,68311392898444387619962934),(1203,2398346963154150539278),(1204,58337607614445271326597244),(1205,309521584070576447957808676896),(1206,132506252411040),(1207,1139513522008596634),(1208,2892097),(1209,6899906540716881567895),(1210,37782916774043986845720608),(1211,37783396492986988710068253),(1212,707150362641645626),(1213,1094478076094660755),(1214,4612095886679368613917),(1215,2580767),(1216,37783211917454912755327005),(1217,76171477310752275358351477),(1218,1026944424931451089),(1219,1139536065151565984),(1220,1139536065151107225),(1221,1139536065151606984),(1222,76473081513328474905436314),(1223,1112514467118915726),(1224,36574286084320138514333728),(1225,2629943),(1226,1288065229636452377),(1227,8458373944668930638387599567708191),(1228,2810167),(1229,16926990787607296603275286),(1230,16980418780),(1231,3449175),(1232,4807480787941889275312747428700182),(1233,3246942226541063651350),(1234,3088727),(1235,1292563883072307222),(1236,100065961238662),(1237,127005875388566),(1238,15436873824),(1239,1117015865104736310),(1240,2892119),(1241,10588976090494949449784),(1242,32039338462675541940060166),(1243,16309272759),(1244,16980418748),(1245,103366643728523),(1246,6936818046562217599110),(1247,1139547611231617208),(1248,106115422896301),(1249,1108019114365698226),(1250,1139516821147631770),(1251,103366643826827),(1252,1139547611231699122),(1253,2015457),(1254,3416411),(1255,2842967),(1256,1544785255830536218),(1257,9298280537558256320614),(1258,1558308699163549722),(1259,138551418126448),(1260,1139547611231748312),(1261,1108018014988058793),(1262,119861331779730),(1263,66801121396443998319747208),(1264,8412728729584041926801),(1265,1966110),(1266,1112516116586635318),(1267,10551947467966671740957),(1268,127558852591799),(1269,127005875323022),(1270,1108019114164330709),(1271,1035947768780996691),(1272,1089997568291422291),(1273,1134992872366907451),(1274,8486340029205837258813),(1275,8929061886975671803965),(1276,102815478431883),(1277,2398328948755641057294),(1278,1008869545362612320),(1279,8265123215508995563547),(1280,76171477328801312108347602),(1281,1966183),(1282,1035930179346415643),(1283,846779546565255338),(1284,136905708314808),(1285,1135030266030686301),(1286,1108019114164265138),(1287,1080987070167130256),(1288,1040453573673074823),(1289,72846488539946320995639462),(1290,35063091929821754662772762),(1291,999918977332396170),(1292,37783211921949166198521888),(1293,284754017687061764280986845209),(1294,3039543),(1295,122059079401553),(1296,138554371571884),(1297,102816753819802),(1298,37783396492999085485949016),(1299,4990044746110351333336389907644442),(1300,999918978003992774),(1301,13872496542212319518776),(1302,13872496542762679066649),(1303,1135043453391888414),(1304,455616342022563348727372857480),(1305,455612715245090992391564951686),(1306,226503757889568),(1307,122059750563975),(1308,13651153631026661179442),(1309,4990044759108075033841701747089430),(1310,102265722617994),(1311,684613670927802423),(1312,2398346977998295793690),(1313,132506453704913),(1314,4990037330560739407748822897852566),(1315,1441218405574565920),(1316,9529810983),(1317,849303339624973870246088081440),(1318,864757652734271518),(1319,1013430877135978650),(1320,139100838338653),(1321,8191345281055680061587),(1322,91269868142731),(1323,11585073225236054728730),(1324,134706416476306),(1325,1085489569477017735),(1326,132506252296327),(1327,869295895300276381),(1328,1089973926375932043),(1329,74659582089931289467035801),(1330,132506252443864),(1331,1139544860908855483),(1332,37222805922695227471906260298668179487),(1333,10200997911),(1334,1108018014988288201),(1335,1693419988129873945),(1336,7084252354570109820987),(1337,1026942225639637192),(1338,1080969475833266320),(1339,74962293209726508034818248),(1340,1103507267595632840),(1341,1121521666642092236),(1342,7121294492848293650486),(1343,1116998273120706712),(1344,623997044361412295409798979800),(1345,1121531561642492073),(1346,132506252296390),(1347,9150598492535645274264),(1348,1094477526070542490),(1349,1013431976714641568),(1350,4464548965583463874585),(1351,3579082729848245288992),(1352,12987016787981636993041),(1353,1094477526070509718),(1354,1135039612819472588),(1355,1121531563521802409),(1356,1292586425544015904),(1357,3579078226246335963158),(1358,999919527894032538),(1359,1288047087694594073),(1360,1094498968359362743),(1361,9076626847213997465747),(1362,27808651491856696322809878),(1363,1108012515953549478),(1364,1292566082363932698),(1365,16926990841650492131688462),(1366,4612122915974116999197),(1367,3579064711052024610838),(1368,869298094524833945),(1369,1121530463204991160),(1370,1026944424662892697),(1371,1441218405574377497),(1372,9298244508218461757648),(1373,134702725243050),(1374,29319698112917294823981078),(1375,29319698112917294823981070),(1376,10551803340134145040406),(1377,1139544862251253964),(1378,126456320368698),(1379,12765709902292852490266),(1380,11409891470),(1381,122059750596747),(1382,1562802403186245664),(1383,29319845736440270149648410),(1384,9187573055923462799573),(1385,1099011914909311159),(1386,103366643761299),(1387,16926990841650492131721238),(1388,3246996269736592064526),(1389,3246942239185514520602),(1390,8523400165387373060246),(1391,869297544769020057),(1392,1139516820946133145),(1393,1139536065151377561),(1394,16712098014),(1395,1094497319091937461),(1396,1013431975439179921),(1397,122059750981767),(1398,9187586568370605449369),(1399,544755278406032920444406988938),(1400,1139544862318362829),(1401,1544764912113598486),(1402,1035949974046195912),(1403,869296444452053046),(1404,1013431976714698841),(1405,1562802403186180128),(1406,1288059732145463322),(1407,1067476821644869837),(1408,2515308503280075497729613917339700),(1409,135252212523158),(1410,10588976097092220215321),(1411,549711573584510956456020017174),(1412,1108001519159402643),(1413,1040455771153162409),(1414,135255434215559),(1415,15436611648),(1416,1121530463808970968),(1417,1139547611231781084),(1418,1080992019110232231),(1419,5111783788617652277633343510962343),(1420,1711502556964552764),(1421,1121529911972389045),(1422,12765561280205473407007),(1423,3579082729849252003862),(1424,297140974714950986839901093940),(1425,36574286156395326617550880),(1426,2015451),(1427,1089993170312716427),(1428,1396146674501828639),(1429,1697892797673570336),(1430,981868291314892833),(1431,10551947455322220896270),(1432,869297544366366874),(1433,16309346526),(1434,36574175444400737622622240),(1435,1121528814205984976),(1436,1004403884255756423),(1437,9335079445722031136913),(1438,1013431975707648145),(1439,8043645193034236928064),(1440,596758433233301074223644999712),(1441,139104060121269),(1442,1288079523287638041),(1443,9298280541963484373200),(1444,1139540462862344379),(1445,9187573055923462873301),(1446,37783396492986989851140125),(1447,16711999710),(1448,1292583676697788442),(1449,8486502187386504020107),(1450,9187586566722344992934),(1451,284744042757759830836367278102),(1452,1139544860908806301),(1453,1540284404378034201),(1454,4464481378051263963150),(1455,15503966391),(1456,1094477526137757831),(1457,616568496471861390734070620314),(1458,13651113095330674655303),(1459,7626953570371634206016490371997718),(1460,1288046537603227665),(1461,1855549571292463129),(1462,1292599617871151129),(1463,1837524727892598790),(1464,1288114707726852118),(1465,76473745650163272316977352),(1466,792349332072929274772731658272),(1467,1121531561642492021),(1468,940909694565930950099722534969),(1469,12765709898993713274909),(1470,9335169527061367455956),(1471,1026940026213728456),(1472,1139536064882999453),(1473,1558357077675171922),(1474,175934544551968),(1475,1108013067185963177),(1476,86446239720617418101612566),(1477,1103484725190959258),(1478,27808651491841852848709646),(1479,1558361475721682970),(1480,111838699131638170830815282),(1481,132506990485703),(1482,9335160520411197120690),(1483,103375628089504463544025158),(1484,37783211944481459865616416),(1485,37783211944482009621430304),(1486,131957301805227),(1487,1819510327235371014),(1488,1108012517094400166),(1489,8929066404872709161106),(1490,103366643654795),(1491,1026944424931369117),(1492,74961702850859156133642392),(1493,52177188911508635928551162068634927163),(1494,1134992872366907422),(1495,1135039612752363721),(1496,9335169527061703000269),(1497,1094477526137757862),(1498,534854176828936409132123234440),(1499,1026942225773822109),(1500,74357866968201516813566098),(1501,136904701657289),(1502,1121521666105114777),(1503,11806479192865622130720),(1504,8966117539901095518355),(1505,1441220604597854240),(1506,1139547610493149365),(1507,1139547609687875765),(1508,8929070911221921120426),(1509,9076640358011872919699),(1510,1121529912375042229),(1511,842273747780214938),(1512,5111783788617652192057254613549216),(1513,1139543211641249949),(1514,1121531563320475817),(1515,37782510945687009954848800),(1516,1094498968963309715),(1517,5050916748228279694518374927654944),(1518,1135039612752437449),(1519,139104597278893),(1520,819708462119526417),(1521,10551785325185745502233),(1522,9335065933273478963345),(1523,1026941125120966798),(1524,1094478076094898330),(1525,1121529911972421813),(1526,1121530463943196888),(1527,102816283992234),(1528,1139544862318100653),(1529,76473745663681218024734920),(1530,131957033582792),(1531,8486502192885001748684),(1532,1121529912375124149),(1533,921139219441970303187357958226),(1534,133055672705229),(1535,134702725243034),(1536,68916963058801972490772619),(1537,12619041175976855355464),(1538,93696068076206599713513494),(1539,1085489569544609990),(1540,122059750727819),(1541,76472970675220451356410024),(1542,1288059732145463310),(1543,75264709168105197135134887),(1544,1026942225639629000),(1545,8855419042361449373723),(1546,1135039612819472587),(1547,9298280541963282972876),(1548,194068164837408),(1549,136354476007629),(1550,1094477525197996179),(1551,1585333595798110240),(1552,67103500542408131869884559),(1553,122055320805447),(1554,16711999707),(1555,1108012517094252679),(1556,1108013067185471623),(1557,1108013067185733801),(1558,1544798451580682290),(1559,1121523315305160857),(1560,76473708765688919074701484),(1561,1540294300586934294),(1562,1540294300586934342),(1563,309521584070535900715876286496),(1564,1094478076094685318),(1565,34759975017676365386424334),(1566,3394610782213591580694),(1567,8486484144393913065499),(1568,122060422193353),(1569,16309346529),(1570,68916999835188832144654519),(1571,1139547609687883957),(1572,76473745596118427655340192),(1573,16926990841650492131713038),(1574,1139544311153000629),(1575,1139544312226742453),(1576,1004408832326557877),(1577,72846340947973834312122568),(1578,1121521666642092241),(1579,1121523315305357481),(1580,1139543211977171160),(1581,139104597016749),(1582,9298280542513239957673),(1583,125359426371729),(1584,16711925943),(1585,1950127362490720288),(1586,12765561280206010277917),(1587,1121523865061097655),(1588,116009685147786),(1589,819690869933482013),(1590,37782510941183410327478304),(1591,36573585108053584223928345),(1592,846779546565034118),(1593,563003285641371677),(1594,1116992773347090489),(1595,12214657078),(1596,123615100291544634567647238),(1597,114859759342597481028821024),(1598,4611978784841578840090),(1599,1026944424931295389),(1600,3579078226248617910301),(1601,102816485294234),(1602,1855518784564232221),(1603,15436529718),(1604,29319808829438021958082586),(1605,819708462119526425),(1606,1108019114164297941),(1607,16107618358),(1608,100065289437238),(1609,1085456031352553616),(1610,106115086336016),(1611,41377211416037469320923458104017076246),(1612,57491443557272825640143496269403340806),(1613,5571209477223560241178),(1614,98416425255046),(1615,11585037204685372932122),(1616,1080925489730166817),(1617,127005942538390),(1618,80273879416966),(1619,1441187618846122001),(1620,1108012516490420390),(1621,13651113095329869160503),(1622,135255299653752),(1623,9076838540036118233223),(1624,73752740142237981417889875),(1625,1135039612148326542),(1626,68917073752787660064424093),(1627,5132021626939096215733318169788620),(1628,128108541304966),(1629,126458401448070),(1630,1121528814205796553),(1631,1540279456575709215),(1632,123158188392481),(1633,1080966175620202523),(1634,12987070831177165439005),(1635,1121530463808905385),(1636,2066283061724913590286),(1637,133055806062625),(1638,1089970077414260850),(1639,1080990367359598764),(1640,4243165518152600207430),(1641,98967590600734),(1642,37783211921949165929889821),(1643,4543794599349140874029354768793736),(1644,34760196392146835175874586),(1645,102815814008966),(1646,846779544618811526),(1647,9335169527061367193780),(1648,864790096045736000),(1649,7084391996402309595200),(1650,1107986125593714823),(1651,76171477315281164759933111),(1652,102816283992218),(1653,127008761233591),(1654,102816753819818),(1655,1042415336883305605417190965270),(1656,76473487157030168680571050),(1657,121510666330258),(1658,12550774938),(1659,100616723685511),(1660,8265123232005697019962),(1661,6715317457704702402614),(1662,68010268631032906560807060),(1663,1139547611231781052),(1664,869297544769216672),(1665,1139544862250991788),(1666,1139513522210095274),(1667,8412584595154311209103),(1668,1112516666813104294),(1669,614092012926689670776158118069),(1670,9003105606939358675099),(1671,16174710814),(1672,12282290206),(1673,999919527893614685),(1674,1103484724587069579),(1675,1135039612752502985),(1676,1139547610761617589),(1677,1139547611097038878),(1678,8191345281055680061597),(1679,3579082729848245256224),(1680,1884190),(1681,1135026959375114270),(1682,1121523865061089449),(1683,12987070831177367224352),(1684,1121531562649469097),(1685,127008761110697),(1686,135255434215593),(1687,139104060145757),(1688,37222846517228019213326997614924824720),(1689,15101149329),(1690,1121502422369714342),(1691,4243165518151660650518),(1692,1116992773347287094),(1693,1117024664621293736),(1694,123155503849561),(1695,136354475475033),(1696,95118897037451),(1697,128108541386920),(1698,75264709154589447296557222),(1699,83569998045273),(1700,123155503726681),(1701,1089994265327452249),(1702,37389040611228483354066910387989774470),(1703,7121271967153038532638),(1704,4807475826508591366795195292188810),(1705,1121502422503882782),(1706,4243192539750364233750),(1707,999918977533722762),(1708,9076843042536300937305),(1709,1121531562515234968),(1710,846779544618852486),(1711,1121502422637977753),(1712,534853270097682713612517580945),(1713,9335156008563756302517),(1714,123159866613912),(1715,136905372827849),(1716,601696894284350885131875041344),(1717,549708248927772505289469345818),(1718,74962477695182193261084838),(1719,127005874790471),(1720,14966013982),(1721,120410483507342),(1722,1121531562716274869),(1723,9799065630),(1724,1121523862846480534),(1725,12618554831199376441414),(1726,1026919682631073934),(1727,125357279051918),(1728,1116991675178483832),(1729,103371422700243763445039126),(1730,103372086810108639601950742),(1731,1135039612819472525),(1732,103366643605651),(1733,8412584595156391854258),(1734,1135043461781430389),(1735,124806650757288),(1736,9150666051479267631272),(1737,8412557571359201657000),(1738,1026919682631073959),(1739,9298249016208954138736),(1740,9150404784419448447030),(1741,8043694750228364476572),(1742,12618090910408165810201),(1743,869297543762387097),(1744,12987016787981905428497),(1745,1099011913835569335),(1746,68915671624569631903293579),(1747,37783211921949166131413024),(1748,37783396492986988106031126),(1749,9187491977930661314694),(1750,5111783788616692920817081547940019),(1751,842270998262898835),(1752,8228090131172130373779),(1753,9150693078025170075814),(1754,1040454121818611890),(1755,127005942538418),(1756,999919524135018579),(1757,1860049874130239510),(1758,69823878640316744065187990),(1759,106114953084958),(1760,8302034751046783672473),(1761,11437499272096421175318),(1762,1022419932166848682),(1763,1121521114201645228),(1764,1139513522210095258),(1765,810742502202212376),(1766,98967590600810),(1767,1004403333560213654),(1768,103366643785875),(1769,1026919682631098536),(1770,9076626847213997572243),(1771,981870484633411611),(1772,3039519),(1773,1139547611231748280),(1774,626472924403030996824813379737),(1775,15436562490),(1776,1139544861982597307),(1777,1008905284121591904),(1778,544755279439118145865691332752),(1779,119857236893723),(1780,86445058993852977741291542),(1781,102264782405655),(1782,100065758928919),(1783,123155504037921),(1784,477896845173195353846318374943),(1785,1035926881885814886),(1786,1139516820879220896),(1787,1396146674501730335),(1788,1022421031812800682),(1789,11806208974138932191257),(1790,138554573168781),(1791,131956428595296),(1792,16107962464),(1793,1103504516803125429),(1794,12654984380961251581974),(1795,136905708314840),(1796,8412728729038312677529),(1797,1035911484024561697),(1798,132506185105441),(1799,122408351372412926619615298),(1800,74355800923858063028699251),(1801,846779546430816403),(1802,123617129618052973334986786),(1803,12766061180315008196639),(1804,106390084321065885076029457),(1805,102265722585223),(1806,71633467020638500919140384),(1807,117570471193471488694116358),(1808,1121530463808970936),(1809,9187586568371209437337),(1810,1108013067185963179),(1811,123709554950289),(1812,9076892583233995554962),(1813,1896107256035295254),(1814,75264598474125008059506897),(1815,4462635249165735560861499163648144),(1816,126458938482893),(1817,11437274089915626496022),(1818,1121502422235349149),(1819,1026944424662933657),(1820,8560329705974868345030),(1821,8412728729588270301396),(1822,12765583798204147130397),(1823,13651113095330942828587),(1824,139102986346675),(1825,75264524628598619127906464),(1826,1139547611231649980),(1827,11843327642267988451354),(1828,15237573608169932406810),(1829,75264044999740253590266013),(1830,213862125977699),(1831,2398328948755641090062),(1832,1107989424464371878),(1833,68917073752787109772099737),(1834,9076888057641853968553),(1835,1966310),(1836,11806461178467179749408),(1837,9150404801458388541468),(1838,9298276025712023183453),(1839,10588994101595125514272),(1840,126453636219014),(1841,564568062428483462197262221462),(1842,16107405340),(1843,131951865159708),(1844,131956831649820),(1845,16643981415),(1846,22951780374),(1847,2066283061724913590298),(1848,11409891467),(1849,126456722890785),(1850,1950088877368926234),(1851,1860035030119014431),(1852,65590940765836206542151694),(1853,131954281111616),(1854,11409866887),(1855,1288108112200597535),(1856,1117025756548653139),(1857,1585333595798208544),(1858,1049431081818857606),(1859,106394622792065170368888849),(1860,1121531562649239721),(1861,75264709168096400438132888),(1862,37783175050993312446283798),(1863,122607828803734),(1864,9335174020214291865753),(1865,9335174031210079535316),(1866,3579078226247946592285),(1867,68916815309192502525001883),(1868,9335061411529963667552),(1869,1765467133854670854),(1870,1540340481685938264),(1871,564568062428483457798947152022),(1872,9150404794861318774800),(1873,9076626847211648532614),(1874,68916999794653686249390248),(1875,76170370064718250629636177),(1876,9298239962829606625341),(1877,981883135527706767),(1878,8855419025868774957083),(1879,68916815340722098231640220),(1880,8929264587446643253417),(1881,206716307021912),(1882,1121528813870317752),(1883,981884780364947479),(1884,8412557569709195894923),(1885,119857237680263),(1886,2535600816706162261670368614023197),(1887,9298248970028995846237),(1888,1103507265045233832),(1889,9335174032858675847352),(1890,9187586567820849619097),(1891,8264983604474263158880),(1892,7674566196924947456136),(1893,9298194897145512566875),(1894,13872496536165609381943),(1895,851283145185796126),(1896,74960116241692341310070841),(1897,1080962878159519856),(1898,13651108582384392953911),(1899,1135026959979126877),(1900,9187586567821923459253),(1901,9150621010532305518689),(1902,105563586043937),(1903,1035949970488909958),(1904,309512515282083774287235506190),(1905,4665414769686368896631452127993888),(1906,125356406562984),(1907,68915893003518413156712602),(1908,12952928362),(1909,8043618171433854951451),(1910,1139544862251032757),(1911,74357904050860090975420584),(1912,10551974491763392094230),(1913,123155772473377),(1914,8228076619823156764810),(1915,9335147007960497430700),(1916,1139544312495177909),(1917,5276061569845184159770),(1918,8043627195683594010770),(1919,626472924587570515497180397720),(1920,105563317608481),(1921,83569393803297),(1922,810742502202146832),(1923,9298275989428407902297),(1924,1134990677303369817),(1925,106114952863856),(1926,1008911876761067551),(1927,1035911484024823897),(1928,74355727118865170120900728),(1929,76473745663674068514472104),(1930,12654876294568583880726),(1931,34759975017691208860557334),(1932,9298140900131283918875),(1933,102815948390539),(1934,139104597442748),(1935,623996740063539188497021026335),(1936,86446239585456102966550550),(1937,1080947480969617497),(1938,837753100084912186),(1939,75264229494203688565768344),(1940,29319808829438023770046493),(1941,626472622208528145703354466485),(1942,1589803657770450970),(1943,125906967076897),(1944,131956831895610),(1945,1080949682677350433),(1946,9150454359204419666040),(1947,8929093430319905046642),(1948,68917073752780512433537177),(1949,9335065933273680707744),(1950,9150449853946866901047),(1951,16107946167),(1952,136354877866097),(1953,136355549855864),(1954,842273747645841542),(1955,16643981425),(1956,16644964472),(1957,126458870505568),(1958,131956832206944),(1959,136354341593271),(1960,1008908579233275962),(1961,1035911485299933273),(1962,98416492470406),(1963,16913318012),(1964,1135030259722166361),(1965,15436316700),(1966,15436824666),(1967,8264843959342521901081),(1968,999918978003992747),(1969,11584825526706189361181),(1970,11585118260681968443421),(1971,869295345544462493),(1972,9150593965844059193433),(1973,1035926881885814897),(1974,1117024664016519257),(1975,1117015865373171770),(1976,9150566911255912357917),(1977,12987016787981636984849),(1978,846779544417493126),(1979,846779544484634758),(1980,9076644863811731775666),(1981,8412557572458780344462),(1982,102816753819675),(1983,131956831944768),(1984,34760196392146835175874582),(1985,9335052420824926757018),(1986,1035933474257379361),(1987,7084207325725359611937),(1988,76471457997153916479946886),(1989,9187564042676491477209),(1990,102266863435911),(1991,1035926881885814891),(1992,126455918198952),(1993,65288783368158364753363089),(1994,102816283836555),(1995,16175112400),(1996,15503540359),(1997,8265006119715432816665),(1998,309521584070553915114117136413),(1999,596758433233301061578657103897),(2000,8486344547101800751238),(2001,75264745809362625142096042),(2002,1080980472493310064),(2003,12765561280206010277919),(2004,27808651527885493341773846),(2005,9335174029558261653676),(2006,123158188081185),(2007,702619822093230107),(2008,105563586494497),(2009,702645109115854879),(2010,1139547611030061237),(2011,9187573055923462799541),(2012,616561846531235720091057496160),(2013,1121528812863414441),(2014,596758433233301074223644991520),(2015,1116958684392939547),(2016,1121531561642565801),(2017,123158188490785),(2018,11807033199947460124704),(2019,10551947467966604615705),(2020,8966144543904526303386),(2021,8965964399369407144070),(2022,136355549880520),(2023,1022419930287661190),(2024,1094478076094898315),(2025,1292583676697722906),(2026,12215058455),(2027,68917073752786560553189576),(2028,66496823744058005491163275),(2029,157785422086166),(2030,8892398123648451920038),(2031,1012665177679264893948108488729),(2032,9187586552975228051622),(2033,19647221428670654268448782),(2034,10551803340134145040398),(2035,1108018561723850921),(2036,10201784459),(2037,16617236416925606785221221818539524102),(2038,1121528813870252205),(2039,133055873171546),(2040,73146838206245638688153714),(2041,12765709902292852555850),(2042,9039931519649474461838),(2043,103371201222221288081719318),(2044,1094477526070108243),(2045,806237802928947343),(2046,842273747041968275),(2047,7084234306634415071249),(2048,824252200498946194),(2049,9076640358562769584266),(2050,34759864256161974921388054),(2051,1121528813870391469),(2052,13872514559911175585817),(2053,8228072115124017766550),(2054,34758794281953104350142493),(2055,34758794281953104350142490),(2056,170979964272662),(2057,1932107468168167494),(2058,1558308699096301594),(2059,1139544860908789941),(2060,1139543208419590174),(2061,1292583126337929242),(2062,1121530462130856089),(2063,1085492866602827918),(2064,8929070911222122463402),(2065,1139540460647653546),(2066,1139547611231568050),(2067,1418664121339207706),(2068,14832787611),(2069,9187577554574280925337),(2070,1414228693244788762),(2071,1121530463943147730),(2072,9113727521837480018120),(2073,1121528813870317737),(2074,27506087995559712257204238),(2075,999920627271442630),(2076,940939006552453628518105317402),(2077,9335151504965135564988),(2078,15052993577442018426946),(2079,8412584595705812050080),(2080,34760196392142437129330710),(2081,136355549880529),(2082,8412715218239430983822),(2083,7018340193067207576197054755061791),(2084,5821678026451759021184166929186847),(2085,131948912050192),(2086,1080987063387693087),(2087,11806208973589243486237),(2088,16107626663),(2089,1080949679992610849),(2090,8855279414832968810608),(2091,34759864256161974921388057),(2092,309519768837001462063827255318),(2093,1000285777286429109445917474850),(2094,131953677713558),(2095,599235825318070393513273925687),(2096,8928926755893415239707),(2097,16241279089),(2098,2398324445156013711374),(2099,2398324455051618361358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c08583d914e5 0x29ce39b8b5a87b3 0x3032044c08f0111 0xb1a834c0e31fb6) (w 0xa0410182c78c82 0x36b2835c2c304e6 0xb1c2d3839d07ae 0x36b613982810c82)) (q (w 0x41b612582450f41 0x3c6c3d0506f84e6 0xb0c3208a0904e6 0x125a835d06b0592) (w 0x92c72b4c2d985a 0x7547728d2b20e3 0x3d14139828119ee 0x41ce16186411412))) (q (q (w 0x3c043e68f9b1015 0x27f64fe88be9e03 0x3e6e4628d551151 0x3e6a83acbbd01d9) (w 0x230a4fec8c513fa 0xb244dd4f9b9e46 0x41ac83949bba0e6 0x223c7548380a0d7)) (q (w 0x3b0e2588ec2a0ef 0x3f6283ccd231015 0x5a47e18cc1026e 0x41f679788bca0f7) (w 0x19045048e710429 0x41cc4dd8323064a 0x36b210ad06b0586 0x39c44f5823f0582)))) (q (q (q (w 0x35f2192c2170102 0x8fc12282c11412 0x190410b80810496 0x168c16349bb84e6) (w 0x26ec1924dad8602 0xb446de8b16864b 0x19043d083011b5a 0x26ee10a82730502)) (q (w 0x190450483031ab5 0x26e412387a09413 0x2c5e120827306ae 0x36446adc5d51199) (w 0x311412380790ace 0x16fc3534c45849e 0x3c446c888cd1b9a 0x1e844268ccd1b1e))) (q (q (w 0x1e412382630d16 0xcd412782730502 0x16fe58b8241188a 0x1e642f9855511a1) (w 0x12bc46686530efe 0x260c6e585690b0e 0x33346c78de31b02 0xb0417d82f90f42)) (q (w 0x98c34585bf05aa 0x2c5c12082730502 0xbf465689ba85f3 0x90458b82f90c96) (w 0x77475242f98d16 0x32b42aac9c118a2 0xbe469a868b0c96 0x155416645bf85fa))))) (q (q (q (q (w 0x36c22aac2f90d16 0x386478246a7846e 0x934456817111aa 0xccc09f880f049e) (w 0x1d5435381b7042e 0x1fbc28487090f2a 0x1a2c166833506aa 0x159c5698ccd1672)) (q (w 0x23840e689c103a6 0x23742b6856b1bc2 0x1a2c2aa88bd1ef2 0x23522aac5bf05f2) (w 0x16fe466824f0baa 0x1a9e2b3856912c6 0x155435382f31b15 0x93c72b42f985f2))) (q (q (w 0x2d0c1528db50aab 0x90475246a78d06 0xb5430687829377 0xbec69f86c31376) (w 0x1a1c27686a71376 0x1a9e4dc82470d06 0x27b430084d91051 0xe1475244d98d16)) (q (w 0xe1429a83a4870b 0xda41b58365048e 0x35b439243698d4e 0x3c6c7824f036e) (w 0xe16345800b0022 0xb3412782a51dd9 0x35421d2c2f30d16 0x2b405282b10cf6)))) (q (q (q (w 0x9d455182cf0352 0xe92052c68b1d46 0x91c1c2824f20a2 0xda411783690ad6) (w 0x20643f088b684eb 0x58440c43698a6a 0xe960b480cf070b 0x11041d28ca31e81)) (q (w 0x23dc3db8da10eb2 0xbcc0b4824f049a 0x9d41238d811bea 0x36d47a043a58482) (w 0x23dc1d284ed1c82 0x91c6c082f3049e 0x21f47df82750482 0x22da1d2c27505f2))) (q (q (w 0x9d41d286a78a6a 0x91c1208d8084eb 0x2a641b443a59ece 0x5a40ca87db1a7e) (w 0x21f435384f3074a 0xda613a88ff05f2 0xefc21884550e59 0x2a947d48a9b0bae)) (q (w 0x10406788e90de2 0xbec77a82cf1b6a 0x1a2c78f81a904c6 0x1fe409184f311b6) (w 0x9d447f86a706d2 0x1edc0b482f910fa 0x17bc37540419032 0x3ca45cd80a308ea)))))) (q (q (q (q (q (w 0x34fc1d2c34709e6 0x5a4020819f0f3a 0x1a9c1b487f90566 0xbe443e827511fe) (w 0xbec07b87da8083 0x33c36082cf029a 0x1a2c71e8fa90e92 0x2b9c74040f78246)) (q (w 0x114c17d838906ea 0x1e7413180f71a7e 0x23fc1a384f31032 0x3de17c887d0ff2) (w 0x3dc66283a51e59 0x48c47f83470566 0x3de17c887d0ff2 0x10407b81711031))) (q (q (w 0x9d435383690ff2 0x3de12681868083 0x363c7698d911ed5 0xda67b38241049e) (w 0x3de0b4824701ee 0x334a1b4c24706d1 0x14f43ac84410fc2 0x3daa1bacdcb095e)) (q (w 0x15a412788d512c6 0x13cc1ba82fb1d4a 0x91c354884d1b1e 0xdd613b900a85f7) (w 0x33c1d2cca30aa9 0x1d6422082f3121a 0x183c2fa46a78a7a 0x1bae12789e28d83)))) (q (q (q (w 0x3dc17d84a50d4e 0x1a9e17c82750082 0x4b475380d51579 0x1f74783881b13ae) (w 0x282c1b489350332 0xbec26486a709e6 0xbe413a804101ee 0x9dc6da8ac48333)) (q (w 0x21e438c845910f6 0xbcc49a824f0f8a 0x14f43a7873705f6 0x3dc0cc887f09e6) (w 0xda617c82750082 0x9dc16780cf1711 0x1a9e17982f90d16 0x2dec353845910f5))) (q (q (w 0xbec26483690fca 0x1d3c3a087590882 0x66443f84f30a7a 0xbe413a804101ee) (w 0x3dbc17c81991006 0x10612082f90332 0x22bc2ea82451165 0x1f2c06a816481ef)) (q (w 0x230a0ccc5351ae2 0x36d44d642758baa 0x91c6f182f30542 0x14d445442fb8482) (w 0x8248004369921a 0x14d4454812d0642 0x1c047b287ed126a 0x202c46483690d8a))))) (q (q (q (q (w 0x98c15280cf0d06 0x79c6da8ca31baa 0x93c1c481691e9a 0x91c6f182f305f6) (w 0xbe443782410d16 0x9dc0ea8d9085f7 0x1a2c0f38db51fc2 0x4047a586a785e6)) (q (w 0x230c12082471bc6 0x37f4206815c8e4b 0x29406180ad0ba2 0x2967f481a901da) (w 0x39f459c82092059 0x1c9405241a983ca 0x4b40d482fb070e 0xda436287011152))) (q (q (w 0xbcc0b4880b019e 0x21bc12082471bc6 0x93429a824f05f2 0x230c3b58f4a814b) (w 0xbcc45e824f0712 0x6a612082471bc6 0x294651824f1e99 0x91c6f182f30352)) (q (w 0xbcc1d240a58482 0x175429a88b28353 0xda629a88ae85f7 0x93c052804105f6) (w 0x24d45bd87e485f7 0x41043a787c50e82 0x200c22c84351c32 0x21ec43f886d0f4a)))) (q (q (q (w 0x13cc7d443a590f2 0x205447a85d188b2 0xe942ea89d71166 0x2c6c20d8bcc874b) (w 0x33c05282f9074a 0x5a40d4824d049e 0x3bfa1d2c2fb0a6a 0x1a2c0f6862d0202)) (q (w 0x204404a83688e4b 0xe9443a88eb125a 0x93c12682fb0e4a 0xbcc05282f9070e) (w 0xda60b481a9019e 0x1a9a1c3c4a51989 0x93c0d481cb0202 0xb451e43a586d2))) (q (q (w 0x375417c80ed1fd2 0x79c34581a9074a 0xbea016c2f306d2 0x3944157876b181e) (w 0xbcc016824f0712 0x3a92016c68b03a6 0xb412082fd1412 0x91c29a882c8353)) (q (w 0xb405282410082 0xb412381a8805b 0x7447168fec805b 0x7ec5118dd28083) (w 0x6a60408c9c814b 0xbce17b86231c41 0xbe618184bb18cd 0x129c17dc0d70931))))))) (q (q (q (q (q (q (w 0x17c4f58ede85fb 0x1a2c3208f4e86d3 0x102420343a58d1a 0x2e72353c903084e) (w 0x1a9c26f8b490806 0x340c6bf82a5065e 0x10a2201c3570482 0x3c721ffc42b07fe)) (q (w 0x1c1456046a78c3e 0x1534620898a8e0b 0x110c7cb89871e76 0xe94299802c8e4b) (w 0x85610a82d0805b 0x3622168c4431f2d 0x270a1d2cffd044e 0x89c052876b9b1e))) (q (q (w 0x7ec14086451512 0x36240dc40a5854e 0x2945f4479d9272 0xa0432282cf05a6) (w 0x1f8628d8bfc814b 0x1734426c1cf19e1 0xd7c666492d973a 0x190410a82cc9377)) (q (w 0x270631f8d28842b 0x8524e1c5311675 0x23c20f0c1e10602 0x1dac6e949d7894a) (w 0x27b67c18fc28ed7 0x1e9a54cc4531ced 0x6143f3880502da 0x1a560758694958b)))) (q (q (q (w 0x40ba569c63f1d11 0x93c0124b178c3e 0x2a8e17a8aa29687 0x32ba28dc51b1761) (w 0xf4c3b94b498c8e 0x1e767e8879c8ee7 0x3f82593c535164d 0x19046a24b9d8c82)) (q (w 0x25a61aa89689763 0x317a270c68b09c1 0x5d483241a18342 0x31163208fa2981f) (w 0x2ae2392c5330e49 0x3e5c53b4ab99f2e 0x2d4e5a98af494ef 0x2912203c9b9080d))) (q (q (w 0x6c43674a458d16 0x1b3e0b78fe28363 0xda24b9c32912e5 0x24b42e5436980b2) (w 0x24b61c78fea8b97 0x169222ec38f08b9 0x10344d045a58c7a 0x314631e8ed89343)) (q (w 0x192010c64b0041 0x1c1b440658a6a 0x317e1848ddc86d3 0x2882513c647144d) (w 0x15743044a218466 0x167c2ac455d8c16 0x319e52584968c17 0x363a656c4a50f05))))) (q (q (q (q (w 0x3e52657c35f06b6 0x10b43784cf1827e 0x293652688009a53 0xdfc69ac9711d05) (w 0x1a126a2c8051016 0x7404f4d51995e 0xb7c48a4d8b8092 0x24d40ca903e9b43)) (q (w 0x31361b28c4c9b5b 0x302e1ab89b91815 0x23e26d8c16d0fd5 0x36f64758db58baa) (w 0xe5600690750729 0x129c78484f30f95 0x1f326eec5410a7e 0x1e826f0c1831ebe))) (q (q (w 0x264c1c14df59c82 0x1f7451688669327 0x57a6fec8c911fe 0x14e0a3814300a6) (w 0x30e20a1c23102b1 0x350451e423186c2 0x386682688149a83 0x38b60b4815b1f85)) (q (w 0x213a526ca4d1031 0xb7c47b4e3d9e7a 0x330273bc861111e 0x122431d4e818486) (w 0x39141198b129d13 0x2c4e16f8bbe8467 0x28c2753c33d0bc5 0x3a9c4424a318356)))) (q (q (q (w 0x2e3e0898b8e9d4f 0xd4476cc2851df9 0xa9c76c4edf84f6 0x21fa76cc27b0556) (w 0x27ce4f987e5069e 0x562303c6270c0d 0x2dac3ee405380a6 0x3c467fd823e9deb)) (q (w 0x3c7e6f789351de5 0x16a24bac33d12e9 0xfac60045a98406 0x30262218c089803) (w 0x3cb615f89990935 0xbd455186cb1d45 0x38c4084f3b8d16 0xf45da4f3d90ba))) (q (q (w 0x121c4808c52807b 0x2ed61238cc09203 0x1812629c63d1d89 0x2dfe3138e4116fe) (w 0x363c0088a0d1069 0x2dfc00787a10016 0xe9c2e28686906b 0x9246694a0d9702)) (q (w 0x9444f14b7f8486 0x112c5748c109d8b 0x30462998d331c4e 0x14a45f28a8b14f1) (w 0x2a2e7c58fd694f3 0x2a062cb89011501 0x1e4a5f2c6471395 0x93c402479384d2)))))) (q (q (q (q (q (w 0x1e5c38a837d1e97 0x206427688170e12 0x206c4f18c431502 0x9521bec80f1316) (w 0x1ef40d1838906a2 0x200416a8a4d05c6 0x11644224f4f9032 0xdf41a78f4a9ebf)) (q (w 0x20643c988031e9e 0x310c40b89e31502 0x143c4048be51002 0x31fc3ef898b1036) (w 0x388a1becd21101e 0x27d23c9c6410606 0x2f96798833b1cce 0x14844c58d5b1f49))) (q (q (w 0x46c7e94d5b8a4a 0x22bc3f887d3168a 0x1d0c5a24e239022 0x1fd445987d7208e) (w 0xf7c71185d5102a 0x14a42768d3315d2 0x1d0e6ad85330a26 0x1e47bf8be50701)) (q (w 0x2bf43eb88610346 0x1d2438a8441153e 0x144c2948ead208e 0xe7c1e5898702d2) (w 0x1ac43e94be59ab6 0x1c941288c929c47 0x2052733c0f50a52 0xf7c7338be597ca)))) (q (q (q (w 0xcec1988dde9ccf 0x13543a487150702 0x3d6c26f8b0f0236 0x19fc6908f611eba) (w 0x5a40d1898b1726 0x14cc22187251f2e 0x13b47338e2317ca 0xf7c28985250a52)) (q (w 0x3dfa26fce570bb6 0x12b47118ae31b42 0x26dc47b886115b6 0x210422c88f513b2) (w 0x22cc40a8ead165e 0x144c29484ed0fea 0x240c03883cd0752 0x261c0b484df0a66))) (q (q (w 0x2f966ad839f0796 0x2b8c7bf82df13f5 0x217479e8adb1ea6 0x27c44ec89b711d2) (w 0x1fc4408811b1082 0x5a45f285d5115e 0xf341e58071130e 0x356c2998903073e)) (q (w 0xea4289852909da 0x32146ef43cd89be 0x2c3c5978ad5120a 0x2041278d211cc2) (w 0x19fc7b08f5d1eb6 0x5a4038898b1726 0x1c9452e84271f2e 0x149429485330886))))) (q (q (q (q (w 0xf361e684df0a26 0x22bc3f88b8d1021 0x14cc2218a2889bf 0x19fe1e685130a4a) (w 0x22cc40a9049165d 0x13b426f85d50fea 0x108c1ef85130a52 0x356c21e842900e2)) (q (w 0xf3633f8533079a 0xf340b4898902fd 0x19fc6ad8743073e 0xf44c543cd8a52) (w 0x72c0e6830b156a 0xf629285210a52 0x137e43c85d310ed 0x223442f8a4711e1))) (q (q (w 0x19fe16f891c8a43 0x3bf23a1c35b1df1 0x3aac19648419b12 0x5bc1c1491d8662) (w 0x7447cb8260930f 0x1fbc4c549f1839a 0x375c7754a478a52 0x1ec40b687f2971b)) (q (w 0x2d465a8816097cb 0x220a642c61f152d 0x1e8a6adc7cb05ba 0x1ea26ebc85102f2) (w 0x852733c88302f2 0x318466f4eab83c6 0x8bc1af81cf0a66 0x349a117c533136e)))) (q (q (q (w 0xaac80b4cdf893a 0x3d2e19d890a9dd7 0x21404e801b00ed 0x134c58e853f008e) (w 0x1afc3a38755029e 0x2e2459780cf1262 0x48c264868b1e96 0x1a2c4e540478676)) (q (w 0x231c27a8046810b 0x211c45288b7010a 0x1fe443e802d1126 0x2bf443240478a6a) (w 0x1fe443e8119008e 0x30cc4e78c64808f 0x373c74f408588b2 0xcc413d903e813b))) (q (q (w 0xc1c68046bf865e 0x1bb4602849698cb 0xa9c7894c058e6e 0x39144df8c851c0e) (w 0xa0c05689aa9a03 0x14ae29586249c0f 0x189642b8e6f1015 0x338274fc3c308f5)) (q (w 0x2ba42874f4b85ea 0x34061198d0095d3 0x3a1241ec3511079 0x5e440a4207840e) (w 0x2002742c88f0f66 0x12cc7ff4dd79bae 0x12ca7a7c8890f4e 0x5d40bc879b0f5a)))))))) (q (q (q (q (q (q (q (w 0x1d147d34f4f9e9e 0x183c6554f5388b2 0x3dae2e9888c9ecf 0xb41288f79911e) (w 0x3dae0168f6a9f2b 0x116426bc12d09ad 0xb47c688269f2f 0x3e9617a8ee49f47)) (q (w 0x2c3c613c647184d 0x3f460168fbf83aa 0x3b6472883a11a61 0x3dec2348481090a) (w 0xa046d18ce51396 0x20c016864516c2 0x3fd40f28e7d0422 0x12060f2808316c2))) (q (q (w 0x3f4601688891fa2 0x3f4429a89b71f7d 0xb44138f951f46 0x24144ca8e229f47) (w 0x6141c18d210e1a 0x288c17a81130276 0x22fa7dfc2d51ef6 0x3f463e988e918de)) (q (w 0x23c43ea8c6f1181 0x253c69f8fd10bae 0x3ac51b842d0886 0x72c13982610596) (w 0x309c73e8211005a 0x79410a89b703aa 0xb2c8388d7c8597 0x309c0418e7d0422)))) (q (q (q (w 0x3efc0f289b703aa 0x754613808303ca 0x23424a7c535136e 0x309c637c8cd0bae) (w 0x253c29a89b703aa 0x9cc18a494f9f46 0x42623f81089f7f 0x3f4640989950fa9)) (q (w 0x37d27e9cc271cad 0x94472b4fd7933a 0x14d44db81d5184e 0x253e0048007129e) (w 0x3f864db81d5184d 0x1c1cd83d30761 0x3f8e25284948763 0x3f846308d570b51))) (q (q (w 0x16a6041894f000e 0x1ea43db86c10f71 0x6442798cac8d83 0x22f447088dd1b1a) (w 0x33020c8c7ad115a 0x399c40447b9805a 0x399e7f08e569b1b 0x3fae4748c1f117d)) (q (w 0x297422187251829 0x2baa7fac1690f72 0xb2c7b44ffb8f1a 0x1cdc1c18c3505aa) (w 0xea43ac874f0e2a 0x3fd42218f5d11ce 0x20c1258a170b52 0x79473e82111cce))))) (q (q (q (q (w 0x1c0048fa3136e 0x3a0a165c94f1fc2 0x175c47888c11dae 0x10b422182cb1fd6) (w 0x3fd47f08a5b1ff6 0x253c73380830b52 0x101c1ad8f908597 0x19f47b044078812)) (q (w 0xb4165840713e2 0x39f41088a5b1fc2 0x20c4a781e50496 0x364a165cc611cce) (w 0x78434582d3048a 0x79416585331412 0x85417b8f7a880f 0x2824203802b0062))) (q (q (w 0x982203c2cb0a66 0xb40f28e7d0422 0x23820f0c1e1080e 0x41b439d84f30456) (w 0x395c4738f5d0496 0x9cc4b9832313fa 0x34fc5b08b3904c6 0x36ec386422b819e)) (q (w 0xe0c71488e71eba 0x33c11582d50586 0x34fc2ac868b0012 0x400c7df82d28457) (w 0x1c016822b1d1e 0x642115c1e50d16 0x27419182d51372 0x3ac67286cb1526)))) (q (q (q (w 0x8440f2868b0456 0x15a424081d48323 0x39f40c881eb184e 0x247d181e103ca) (w 0x1ee4345894f000e 0x20620c8c2cb0a66 0x78645b87db1b3a 0x8ae3ed81751031)) (q (w 0x7aa161c3b10b55 0x9441618e570c8e 0x64403e894f0492 0x8546e38fd280fb) (w 0x1f40f2824304a2 0x1c51e807d8322 0x1f5a0c8c08303ca 0x79640a8c13132a))) (q (q (w 0x7ae5df89071219 0x223a161c49d1e2d 0xb2e44287a71522 0x3e32084c4850211) (w 0x2c405242d3800e 0x19145508e29016a 0xda427443b18502 0x1c0408fa0880f)) (q (w 0x203c0b787ee8813 0x68456244819112 0x12062408fb11f86 0x14cc59d45a9805a) (w 0x1fbc0b48c108cfb 0xde47e18fb3030a 0x2bf43ef46cb8fbe 0x23860e58a748f73)))))) (q (q (q (q (q (w 0x8162c382051ad9 0x1b621edc3db0b19 0x1c5433845738ae6 0x152a338c73f0e6e) (w 0x2efa36cc54d1c6e 0x363c5aa494f92e2 0x34c48649719b2a 0xd8c1b3801092e7)) (q (w 0x27f678788be93e3 0x387a504c2771c51 0x29d60b2816100ea 0x23d2548c0810eb5) (w 0xecc3944aa18ba6 0x2f8c17189a69673 0x4ec59849a781a6 0x17a4684868c9663))) (q (q (w 0x239c4f580f29677 0xe044484b618102 0x1ca464e8dae99cb 0x16242f488f49b3b) (w 0x75447385d3146e 0x36be018803311de 0x2d8610b800d16c1 0x362c0b04d9d9b3a)) (q (w 0x205c6c5c8a302ca 0x241437682bd0576 0xa3c16f837f0e1a 0x3cdc66688fb1122) (w 0x2d7c125863f10c6 0x239c2e988f50d1a 0x36741088d5d066a 0x332c5b08729015a)))) (q (q (q (w 0x36bc4778317019e 0x357617182bc96c3 0x23d412582451999 0x1d9a6cec8ef0ba6) (w 0x83e10785c30dc6 0xf92371c24f19c9 0x135410f804500d2 0x1c044e6814f063e)) (q (w 0x12b417d40458d7a 0x53e1ad89ba80d3 0x87e29981a30db1 0xbee29990450a9d) (w 0x290c5c086310d11 0x333446c85e7087e 0x218a1f2c24b048a 0xa946db88fb0cfe))) (q (q (w 0x239c30682ab0c5a 0x2e04344467f8d12 0xc0c32082ce8ecf 0x33966c582ba9377) (w 0x3baa6c5c2ff1fe1 0x418443d4daf89da 0x3fba6ddc35b06da 0x8b4198887b025a)) (q (w 0x328a71bc113044a 0x38c3ec88631b16 0x38926c5c0cf01aa 0x3896345833103aa) (w 0x9e40ea8b390b1d 0xcc41978a61046e 0x1fdc43d8359179e 0x44c345811b025a))))) (q (q (q (q (w 0x38dc1258ccd1fde 0x2f3e83188f49673 0x3ad259cc8e71672 0x352c25288fb0612) (w 0x23f26a5c537093a 0x14f42f283351a5e 0x1d3c2c286e31a4e 0x268c48283a90e1a)) (q (w 0x22d46c58d4b02c2 0x7542998535118a 0x1ed44488ccd02f2 0x914128824f0496) (w 0x2f3c4738b390d16 0x2f3e14f89aa9673 0x285a59ccb39102d 0x301a666c42b00c6))) (q (q (w 0x3afc5474c07875e 0x332c19a814f06b2 0x22446ce81cb1672 0x23bc2e988f5049e) (w 0xecc59d8a10829f 0x53c19782790e52 0x352c6418239046e 0x36745118ca314c2)) (q (w 0x23bc2e988f511ce 0x367259dcb3916c2 0x174c47a88e71a96 0x2b543944b6191de) (w 0x53c11c80810106 0x308c2a0414f96c2 0x24144cf874f0932 0x44c59d4c238d8e)))) (q (q (q (w 0x362c0a78c2302c2 0x205c59c8ccb16c2 0x53e4738d9d039e 0x1d5428084330a81) (w 0x2f0c19e8713151e 0x145c4c684288a03 0x140447e8dbb07ca 0x29d408987f7116a)) (q (w 0x308c0b08ac1121a 0x236446b88a31086 0x93c4488b391996 0x53c43d82510f6a) (w 0x23bc2e988f51a96 0x205c6ce81cf1b16 0x3f7433f450191ce 0x14f41f283a909da))) (q (q (w 0x267c3a788fd0932 0x241419a833d13ee 0x8ec0b289670d8e 0x352c6c5850100e2) (w 0x75440b8b391996 0x22444738d9d039e 0x23bc2e988f5049e 0x30aa0a7c14f10f6)) (q (w 0xfd410743e58406 0x25d426a822100a2 0x83e5e1870d0e82 0x2b0447a84b30fed) (w 0x332c46c890520c6 0x8860a788c51672 0xb7c82f844911f5 0x2a821fac14f118a))))))) (q (q (q (q (q (q (w 0x366a280c8ef049e 0x1c462c84271ec2 0xfd42ad89fb156a 0xcd41a788fd18be) (w 0x224459c8ccb11b2 0x174c47a84430a02 0x362c0a788c511de 0x1fdc40b8d9d039e)) (q (w 0x45c39a847087eb 0x5844f383a9022a 0x1d448287370852 0xe044b3870d00e2) (w 0x210c3fb81a707ea 0x224459c8ccb1146 0x53c46284430a02 0x205c6ce81cf1b16))) (q (q (w 0x174c47a82510f6a 0x1bb4672411591de 0xb741c1870d120a 0x4540cb87d90926) (w 0x231459c8ccb062e 0xa3c2808891029e 0x205c6ce81cf1b16 0x8fc6048a3c822b)) (q (w 0x303c249807103ae 0x1c344fb86e287eb 0xfd43ec8221032e 0x2ce4665811510f6) (w 0x1404448814f118a 0x362c47785d311ea 0x45640b8d9d039e 0x2a8c16a8f9f0fb1)))) (q (q (q (w 0x23ec3be87291baa 0x309c5d88ba10bca 0x218c32381e712c6 0x367447a8443022a) (w 0x231459c8ccb0ba6 0x224447781d5029e 0x2d5426241158a02 0x231459c8aa10886)) (q (w 0x2e8408a88ef029e 0x8860ea81e70c8e 0x2a8c221877d0e51 0x8842e98d9d11ea) (w 0x191c0f38ba1184e 0x7540a788c51672 0x3ef447d422191de 0x12745ee8a810b9e))) (q (q (w 0x110c4b687250a9a 0x174c6ce88f5039e 0x231459c8ccb11b2 0x140444888ef029e) (w 0x4561108863022a 0x239a0a7c1a31e71 0x171453b4115822a 0x37e419642218736)) (q (w 0xbd47f443f59b6e 0x192c2e9896488e3 0x22342b782b30927 0x268a262c02d03aa) (w 0x2214660812d094a 0x1942998883100a 0x9442f48065884e 0x33c26288931ada))))) (q (q (q (q (w 0x3402a80631772 0x21a47588239147a 0xea44b181e70c8e 0x140601681d519d6) (w 0x14041088d2b1b25 0x140601681d51112 0x338c0e38e511ee9 0x29fa28bc02d042e)) (q (w 0xb410c81c501d2 0x17a402d80648b9f 0x173c02a806304a2 0x33c4b18893040a) (w 0xcc585851710d2 0xea428089ab1b6e 0x191c0f381d519d6 0x27aa02dc4c5005a))) (q (q (w 0x7e2032c05b0102 0x3a43e38805095a 0x1e9c6708065038e 0x224c6b68251048a) (w 0x34b40f38ceb0752 0x1c40ea8b490c8e 0x124c016805b13d6 0x754446856f0566)) (q (w 0x41b473d405b805a 0x16c65189ab053e 0x16e016888d1112 0x25c47f6841713d1) (w 0x191c17985970602 0x19546b7849880cb 0x223c0328893095a 0x1b1c48c899f1ed6)))) (q (q (q (w 0xb543e3817302ca 0x26ac6db80cf01d2 0x20440288270506 0x16c01688890106) (w 0x41b2032c02d0f4e 0x3de20fccdb704ee 0x11c40fc4205805a 0x338413b89ab1112)) (q (w 0x27ac11282050496 0x105e016805b00ca 0x368c402845316b9 0x224c3e38417147a) (w 0x338417982ab05ea 0x89410281f90496 0x79c444806513d6 0x19601687a700b6))) (q (q (w 0x3dec51180ad1f45 0x222451e8bb31526 0x3d2a102c071005a 0x39ea20bc02d03fe) (w 0x2224076841703f2 0x340038225111a 0x27ac0f3805b040a 0x105e016806500e2)) (q (w 0x191c4d58b031ad1 0x105c01689eb00b6 0x1c402d8205000e 0x1967ca81e700ca) (w 0x452102c22d06e5 0x14a42a543739886 0xcf45bc8bbe882f 0x124e0f3821488e3)))))) (q (q (q (q (q (w 0x1b4a262c3591b11 0x1f32280c4ef09e2 0x38d46e545179e06 0x4522e7c25904a6) (w 0x174c3ea467f932e 0x90477b8c0a8dc7 0x1ca61ab824f048e 0x1cd612783571a05)) (q (w 0xd5e1ab89b90805 0xd5c3458d6d1cad 0x18b40ea8239046e 0x91c60587351576) (w 0x21321abc729049e 0xb439483570422 0x100e31f858686af 0x1ca63eb80d710c1))) (q (q (w 0x1cd62898533196d 0x11643e584ad116d 0x36123dac4990936 0x231a3ecc7cd01ae) (w 0x1d3c2c8853d0caa 0x24140eb85891232 0x2bf44cd83a90d8e 0x4523fbcde115b6)) (q (w 0x15b476048179666 0x14942e286889087 0x218e2898a4e8d13 0x45243dc443084d) (w 0x99c18e46a78d4e 0x37640b34267867e 0xcfe071812d1daa 0x452448d0250229)))) (q (q (q (w 0x174c47b48a395ca 0x2b5245ac8f1049e 0x1eda462c893170a 0x5b43ed88c71822) (w 0x23740b4816b02e2 0xe0444948d78ff2 0x22d438688c491b3 0x26ac4328afd120a)) (q (w 0x206446b8e6b11d2 0x44c05680b30266 0x28c1a58698918b 0xe0416d82d708b2) (w 0x1c3444982bf0936 0x241445a86a1133e 0x38c57e899b0d8e 0x10ac43281d70752))) (q (q (w 0x235c45b87f9047e 0x4dc040806106d2 0x3e643ad8819027e 0xc5c089884711b6) (w 0x3cd446c40a38a5e 0xafc131832d066a 0x1b1c48286a10e1a 0xccc089838485af)) (q (w 0xe04150870d120a 0x224c19a822d1b02 0x281c80f48d99e6a 0x23a446e85d511ee) (w 0x23be46c88e793d6 0x1d6c462827f0655 0x236447780810106 0x236646c833091df))))) (q (q (q (q (w 0x21940eb82d70709 0xb5e46c811311de 0xb5c73e8a91047d 0x2b5216bc8d9118a) (w 0x5e40388967066a 0x23744628d071126 0x206473880830eb6 0xe16564807f0f6e)) (q (w 0x219246cc24b1e85 0x236465188ef81c6 0x20640ff8385019e 0x236607182d6870b) (w 0x21941ae881911ae 0xccc641827f1b02 0x23161c288c515aa 0x320c198822d1b01))) (q (q (w 0x291447748f5870a 0x235c16b80a3019e 0x23741168d8106b2 0x2362051c8c5070a) (w 0x9343db42d7870a 0x1f6c11581731126 0x1d6c0188027020e 0xb5c0b488d7174a)) (q (w 0x364c14f82a310ca 0x3c441c288dd1b02 0x231447a80a3065a 0xb5c4738864804f) (w 0x90c44987b702f2 0x3c4411d80270482 0x23d41c280a3065a 0x452013c819118a)))) (q (q (q (w 0x149439a40a3983a 0x3fb47db89708457 0x224c3e386bb05af 0x127425284a7085a) (w 0x46c0718e950de2 0x1944418b3f10a2 0x174c5878535111e 0x20143458481111a)) (q (w 0x14cc44288890fce 0x27343c89038870b 0x363c6578c5a918b 0x239e1208e8091b3) (w 0x353a477c5170f8d 0x9642e781771aa6 0x5a40c18def0482 0x9dc5bf45cf8a6e))) (q (q (w 0x1c745bf48f59b6e 0x35f238ec2430492 0x222a47dc2490486 0x200a3d7c7af02f2) (w 0x23f6402881b12ae 0x37920f2c1e5111d 0xaa4153815f0816 0x1e7c0ba879a854f)) (q (w 0x62c0bc87bc8553 0x3fe4537418b8552 0x245c39f87890e32 0xc72154c1150502) (w 0x363a205c12d067a 0x191408a471986b2 0x18f631e81148c8b 0x45213bc2770229))))))))) (q (q (q (q (q (q (q (q (w 0x9f408a427b84f6 0x188e311811484fb 0x452314c6290229 0x180408a46278c4e) (w 0x181630281148c03 0x18da304c6090229 0x17b431c46378bda 0x1e6e4a881148c73)) (q (w 0x4520eac5ed03a9 0x17fc08a45fd8bfa 0xa2e2f6828a8bff 0x45230fc61f0229) (w 0x17b4233446188c2 0x11ae2f6846a88cf 0x452236c5ed08d9 0x190c08a446588ca))) (q (q (w 0x19262f686488c87 0xa22140c2810229 0x188408a42898bda 0xa0e14181148c43) (w 0x4523cfc5ed14b1 0x26dc08a49519402 0x259e549811492cb 0x2df24b6cb1b0229)) (q (w 0x2b4408a49758bda 0x26de5a58114932f 0x4524fbcbab0229 0x2f3408a48299052) (w 0x281e64681149403 0x2f42522cbc10229 0x17b45dc4a4f8bda 0x3c6078811494b3)))) (q (q (q (w 0x452530c5ed14c1 0x25ec08a4a779a1a 0xa16142811492f7 0x4524e4c9c90229) (w 0x17b431a4a7f99ce 0x2a462f68d968c6b 0x4524c1c5ed1305 0x2ecc08a49399272)) (q (w 0x2a8667f81149527 0x30c2568cb950229 0x17b462e4ae58bda 0x2c2e6d181149607) (w 0x45258dcddb0229 0x391408a4b3397d6 0x26fe4df81149673 0x144259dce290229))) (q (q (w 0x17b45e445118bda 0x2d2677c8114967f 0x4525a5c5ed1e55 0x17b472a45a58b4a) (w 0x2d865ec811496bb 0x3ac228dc5ed0a35 0x17b45934b798bda 0x2460488114964f)) (q (w 0x4525becc390229 0x3f2408a4b7f9f96 0x2e867db8114972b 0x4522adc5ed0ab5) (w 0x17b47f34a899512 0x2ece77781149757 0x4525dcc5ed2041 0x2c5c08a4bc19d26))))) (q (q (q (q (w 0x138e2718114962f 0x4524ecc9d90229 0x2fcc08a43dd87ba 0x2f365fc81149793) (w 0x452270c4e10229 0x342c08a4bd198a2 0x2f765f4811497b3 0x2ff2573cae70229)) (q (w 0x17b42e54be98bda 0xbce17981148b97 0x18ca26cc4d90229 0x17b416346338bda) (w 0x1060208114858f 0x4523b5c76b0229 0x1e7408a40a5814a 0x1f862f687e08f3b))) (q (q (w 0x4525d1c5ed1745 0x17b4426455d8aba 0x11de23b8114909b 0x452119c2330229) (w 0x8c408a47438e86 0x2fae78981148463 0x4525f9cc4d0229 0x3b6408a46078c0e)) (q (w 0x1afe35f811497f3 0x4525fecedf0229 0x20d408a4c0f990a 0x14ae2958114906b) (w 0x452540c5ed1501 0x282408a483d907a 0x307668081149413 0x452613ce070229)))) (q (q (q (w 0x17b471243b18762 0x2fb65f681149857 0x45202dc5ed00b5 0x17b43ec41f983f2) (w 0x1f6662781148bdb 0x45216bc2d70229 0xdd408a4c3198a6 0xe161c2811486eb)) (q (w 0x1e9a08ac8f50229 0x2ba422548f59d42 0x30e6299854a95d3 0x1a2c15588430599) (w 0x161a621c1cf0396 0x1a2c3d08d8f0ad2 0x31364a088788b0f 0x2322627cf71118d))) (q (q (w 0x25ec66e4c519e0e 0x314e16f8f9c92f7 0x316e1248243001d 0x317638686ed1b85) (w 0x73c10c8e41065d 0x1a142e28d62990b 0x22da646c1d30d0e 0x572657c8a9094a)) (q (w 0x26c461a4cb78186 0x26c627a84a51d06 0x21820d9c1b31161 0x1c450f4ccb8ba6) (w 0x63e0c78516943f 0x2132582cb05153d 0x1e8a66ec5450422 0xd5c4334ce58cfa)))))) (q (q (q (q (q (w 0x1f8c0b5880099cf 0x322c42b852919ff 0x339442b4d018f86 0x200442d817102da) (w 0x2f8442b4ce59a02 0x33943f1852917c3 0xe241298af69a0f 0x1e8c373885106d6)) (q (w 0x33943f185291a0e 0x3242672c1691a02 0x216c33e8c918dce 0x340467f87c29a03) (w 0xdac53c868499ff 0x215c4288533167a 0x33fc400817702ea 0x5a442d8d010f86))) (q (q (w 0x40c67e4a7999ca 0x30e41c48533156a 0x5ec1b587c310ae 0x216c4008dd702e6) (w 0x29e43d18ce502d2 0x1f8c0b6880099cb 0x29e653c87a319ca 0x325229dc74f0a75)) (q (w 0x32563f1880102da 0x1f8c64a8c6b10a1 0x324442d89e118d7 0xe241238a7c9923) (w 0x3256635816914fb 0x20040bd83fb10ad 0x2bdc1b3815f00da 0x31ac0b4885b192a)))) (q (q (q (w 0x32446eb8c910f46 0x57e6488dd680db 0x1e8a1fdc24115ed 0x31ac42d8ba717c2) (w 0x53a57bc06d1922 0x57c57b8be10a4e 0x1e8c635885b00da 0xfec1c4406d9922)) (q (w 0x375c0b48c3902a6 0x1e8c400817b10ae 0x54e635806d1922 0x375c0a9810314f9) (w 0x31ac0368c9102d2 0x904123854480db 0x14cc3738851126a 0x30c2036c06d18d6))) (q (q (w 0x5cc40041538976 0x153c63f844f0f46 0x31ac0b4885b0a96 0x304299806d0f86) (w 0x57c645885682bf 0x132c036c06d0f86 0x2df41f68aea82bf 0x1f0c7ea8da9174a)) (q (w 0x385c48143fb90aa 0x3b8438680710e82 0x20041fd884f02be 0x10f442a854f02a2) (w 0x31fc293851510ce 0x1b442d84ed0a52 0x2144060853310ca 0x2994647415f821e))))) (q (q (q (q (w 0x6742a743fb8182 0xfec63f815f087a 0x57e299885b0182 0x21821fdccb51871) (w 0x57a265c85d0baa 0x216c1fd8197169e 0x1b9e2998c870182 0x19d638787910ce9)) (q (w 0x6747258c5507f5 0x38241fd49038a66 0x216c0af81970db2 0xd5435f415f8a66) (w 0x29f61278fc28d7f 0x21bc7a88e951005 0x1fe2575c7e510da 0x2cac3284af7989e))) (q (q (w 0x170433c465185be 0x1b4436683450b83 0xef401183ad0e4e 0x3e1445f46cd83e6) (w 0xde40b487251657 0x2f861b68c46974f 0x2b42627c0d31021 0xaec6e182630c7a)) (q (w 0x2b4643a8559189e 0x21745e285e50d01 0x14f42768bc715a2 0x1c3438986ed0eaa) (w 0x2e9c5a1849d0706 0x9141258df30c5a 0x22fa568c24f1116 0x13b41e68b811dc6)))) (q (q (q (w 0x17942d08d190d02 0x233416e885d178a 0x18b45d38b43093a 0x222c122824b1be6) (w 0x4052340ce57049e 0xf7c43a836d187e 0x2f1c34488af1792 0x3e2c25884b70a8e)) (q (w 0x1d0439283cd14f6 0xe0c568870d117e 0x2e9c5a188cd0d02 0x9141258df30c5a) (w 0x12c672b824f1116 0x32043f8836d0ecd 0x17144248875115e 0x2ef462f8a43117e))) (q (q (w 0x1f4c25a84bb097a 0x9146f9862d0962 0x2d0c445849d0496 0x12c672b88cd049e) (w 0x38b225bcf1f1981 0x42340cfc306da 0x26e41ec83050616 0x1bc05f8155015a)) (q (w 0xdac122825f1bde 0x340b4852d1c1a 0xc2c007468994fa 0x5ec0094767860a) (w 0x96c00540139062 0x1bc0aa80c70026 0x1a240b48147049a 0x25a41b5852d0a3e))))))) (q (q (q (q (q (q (w 0x51e122866f14fa 0x5a40a387670711 0x1b0c1228a7d06d6 0x24d412a41479c1a) (w 0x29f40a38e0d0d86 0x3cbc1b589b8828f 0x51e53e8147117a 0x203c0bd824d0f59)) (q (w 0x16744ec4255917a 0x12dc1208dbe84b7 0x3d4c3fc452d849a 0x1f2a344c7eb0fca) (w 0x1a240b587c5010a 0x113c0d28c49093a 0x38c299817f02d2 0xd5c6f0802d14f2))) (q (q (w 0x144c276898b1f62 0x5ac3f741a59bc2 0x3c020d2c1a50fa2 0x694294844f8d86) (w 0x3c04294852d034b 0x1a267d8852d8a52 0x35c50d80f90109 0x1f7c1ab88030246)) (q (w 0x13b428987bd1012 0xb453c852d034a 0x60c40540858d12 0x694296808501f3) (w 0x48e684858a810b 0x1aa20c1c2411589 0x3604669882d1ea6 0xd5c4ef830f060a)))) (q (q (q (w 0xf428984ed07aa 0xb453c808502d2 0x3bcc2a18183158a 0xdf40b687ac807b) (w 0x53a0c1ca471316 0x2b140c1839f007a 0x21477985330a4a 0x11644e88c32807b)) (q (w 0x53e43189ec810b 0x7d20c1c8170ab1 0x21647078d990ec2 0x69648c886510a6) (w 0x56415180a90515 0x11fc233437d865e 0xa861508288873f 0xd9631683651dfd))) (q (q (w 0x370a233c60f1089 0x149642b886f01ae 0x1e641bf83190bed 0x1d643a785b50e2a) (w 0x3a0c567809b0b5a 0x1612296c4a508b2 0x16b6345858b83aa 0x2bca344cb771955)) (q (w 0x12740608c3304d2 0x149637a85248ecf 0x3ad458882ab12e1 0x17b23d6c24b048a) (w 0x17b639e87550a7a 0x231a331d0330cc5 0x75458647d19cba 0x26e62e98f9a92d3))))) (q (q (q (q (w 0x29c444a49d19a92 0x13fc4ea49df93e6 0x286e2e988d093db 0xb4650d82d111a9) (w 0x190c2df425584aa 0x295c08c880e948f 0x237474187590d4a 0x95452385bf0c7e)) (q (w 0xb41b5885b0fde 0x1a0c19a82d1117a 0x2674276856b0ada 0x3b44296425590e6) (w 0x233431f864711ba 0x7440e681d30bae 0xb4445e889b1066 0x175c466881720fa))) (q (q (w 0x73467082d10d16 0x22b446881d103a6 0xdc428f84ed10e6 0x1a0c0e881d304aa) (w 0x9564ce856b0ada 0x3e3a1b8cd351cb1 0x7440e981cd0c7e 0xcd41b8885a8b7f)) (q (w 0x1fbc0c4899d09da 0x15ac2b6868306c2 0x302c67082d1117a 0x7440e981cd04aa) (w 0x3e3a0c4c5bf11ba 0x74c0e681890c8e 0x31ba0c4c8d103a2 0x286c46a42558c7e)))) (q (q (q (w 0x3b4412788888adb 0x190c32389831246 0x7340e881d31ed2 0x15a42b685eb085a) (w 0xb4445e88dd0ad6 0x6260c4825518de 0xb442b6824f20f9 0x145468e41898312)) (q (w 0xb4c01041cd8a62 0x23342dd858483a3 0x6242b388d10bae 0x6262b585690bd6) (w 0x74e16f84a51669 0x19f40c4c1890ad9 0x1ec7c3883084ab 0x2c9c23642d19982))) (q (q (w 0xe54507456792ca 0x3b21cac1890742 0x15ae05885698322 0xb322b6ce0d1a4d) (w 0x37d45d98d1105ea 0x92c2b6881b17be 0x125c39b874f13c6 0x202c0168819094a)) (q (w 0x120c2b58aed0312 0x2774679846908da 0x1a2c29985351ae2 0x15b60588453019e) (w 0x191c18181150729 0x1c7208ac69501d6 0x2abc83c8cc10d02 0x45440c84a5163e)))))) (q (q (q (q (q (w 0x10b466680550752 0x33c1b4877d13d6 0x33cc4058695005a 0x2c42368469073a) (w 0x1a54040856d1a42 0xda40318be6822b 0x35dc4f58695022a 0x6242b68d210162)) (q (w 0x195208ac0b10ad2 0x278a1cac497134a 0x1a546bb89eb1812 0x2c42b68d210ad6) (w 0x160429f4115822a 0x1ec21d84248ad3 0x2434096901a8adb 0x15ac0758e608b03))) (q (q (w 0x6440de40eb8162 0xe9a2b5c6470b1e 0xffc0ea8aa708c2 0xac2c78535146e) (w 0x15ac07545bb8312 0x1b62075cc690162 0x15ae0c485350a2a 0x16a42b582d10855)) (q (w 0x1c016853507d6 0xda40ab456b82d2 0x12040b48cc100d6 0x1840ab406b805a) (w 0x152c035406180ae 0x3584007406b82d2 0x9242128053045a 0x14cc1688cc120f6)))) (q (q (q (w 0x1214240806100d6 0x15ac4ee8cf308d2 0x624003802d02d2 0x23417a811080a7) (w 0x1867f4818918b6 0xfc08882f5203d 0x1c0308a0f0496 0x11a4242839d13ba)) (q (w 0x14cc7f480810162 0x2822030c18901d6 0x7e4122800f0ab2 0x6243228a0f0496) (w 0xb242ac8b3a80d7 0x3fc047806a811b 0x11b4234842500c2 0x14cc7f480810162))) (q (q (w 0x23411f406181d6 0x204030806313d6 0x2c4236864501d6 0x22a42c0886e80c3) (w 0x1ac5328e5680d7 0x350c16286691db6 0x1df44f5823f1ce2 0x14c0038453019e)) (q (w 0x33cc4ee81151fd2 0x19142348483073a 0x2c4030856708da 0x3ac02e806307be) (w 0x14e07580610826 0x107a02ec1890ad9 0x14e07580530a6a 0x2f9c24d80711241))))) (q (q (q (q (w 0x13741f583a908a6 0x3b2466040618312 0x300428a83c9079e 0xb403081690b52) (w 0x14d420381890a6a 0x14c08a80cf07d6 0x18e0c98fd880c3 0x18c5c48cdb1511)) (q (w 0x27aa035c1610226 0x1ac240806300be 0xb424d873f0882 0x114c1d4848500f6) (w 0x11b4234839d076a 0x174c3d8405f99e6 0x18c0bc806480c7 0x27aa031c02d1d0a))) (q (q (w 0x1c40cb815700aa 0x5840b28b890226 0x29942b380631fb6 0x33cc4ee84530a66) (w 0x36da02ac469090a 0x36cc13085ff03fe 0x10844f581e70426 0x283c3be8645005a)) (q (w 0x3e940fc4063873a 0x18c04089eb0496 0x17c02a901d0312 0x11b41ce8483076a) (w 0x33c03089dd08d2 0xcc07683a9022a 0x2eca02ac0530162 0x7140e1846d0c8a)))) (q (q (q (w 0x14c0198055038e 0x27aa02fc1890162 0x3da40108ad900e2 0x7140e181b90eb6) (w 0x20c40be8535038e 0xc0c75140619f46 0x18622980610c82 0x1674241850f1c75)) (q (w 0x36ac17c87931972 0x15402f80610a6a 0x454029803301da 0x18e0c480cf0162) (w 0x143c53281010db1 0x14d432383af1ada 0x1840318e610312 0x31a40e181bd00be))) (q (q (w 0x14c01980ed00aa 0x14e05880cf022a 0x118402ac6490d19 0x3cc29a8a37028a) (w 0x17e0c480530162 0x109426d83e71ca5 0x3f32030c1890a6a 0x2844684843d0886)) (q (w 0x14d4018805f0b76 0x2c4079802b0066 0x18fc5fa405f80a6 0x120c07f866d0cce) (w 0x26140a284431872 0x17c25d8061087a 0x3cc015803301de 0x17e0c480530162)))))))) (q (q (q (q (q (q (q (w 0x19b48158f7b1479 0x3bc2f480618312 0x3cc0158031000e 0x11443cf80ef177a) (w 0x17c51b846b073a 0xcc29a802b07fe 0x62402980b101e6 0x1c5fa806080c7)) (q (w 0x1e7c1ce8063088e 0x2ef451b803108d6 0x14d401583ff01de 0x14c05880f30066) (w 0x290c72b40618312 0x28dc030806388c2 0x14c29a80b101e6 0x3d6447f40618312))) (q (q (w 0x14d40318a3680d7 0x62402980b101e6 0x277c4f9886880c7 0x14d402a8062811b) (w 0x410a02ac06100a6 0x17a42284061888e 0x1861e9863f00c2 0x3422031caef1de5)) (q (w 0xffc02a85bb00c2 0xcc29a8031146e 0x14c05880f30056 0x62435f405580be) (w 0x10ac2998a0e80bf 0x17544574061884a 0xfb4030408f9166 0x3cc0158033000e)))) (q (q (q (w 0x15423483a100a6 0x243c44940618162 0x18e0b4806281d7 0x163407fc55909c1) (w 0x386c12585e91dca 0x10ac212868b1cfa 0xcc018800707da 0x3cc03081890056)) (q (w 0x11a41d0846d00a6 0x3072030c0b100aa 0xfb421541018c7a 0xe840158033000e) (w 0x2c4079805508d2 0x3fc70d411180a6 0x30c42d5858d000e 0x444345824911f6))) (q (q (w 0x11b41ce806104a2 0xac02a89dd08d2 0x3cc07780310066 0xae0c480530162) (w 0x213a009c0130e41 0xe9a018c8550b02 0x1741f480570076 0xee0c4843b00f6)) (q (w 0xb2a029c6451395 0xf9c2344055970a 0x3b5c04d40578742 0x176458889f1076) (w 0x2622030c189074d 0x6244c5407b8312 0x4560c481448223 0x29ea0a2c1890899))))) (q (q (q (q (w 0x62455a41578312 0x460c480108387 0x2a007c189001d 0x62460b400b8312) (w 0xb160c48b7284c3 0x2ef2164c189176d 0x6245c042cb8312 0xbe60c4898e85a3)) (q (w 0x1e821b4c18917cd 0x62457143a78312 0xf3e0c4898c8793 0x290a1f4c1891309) (w 0x6246bf43ff8312 0x107e0c48d92880f 0x298a21ec1890a45 0x624225444d8312))) (q (q (w 0x11460c489e08897 0x3aba234c1891cc5 0x62474b446b8312 0x120e0c48dd288db) (w 0x3b9a242c1891d49 0x62407344dd8312 0x148e0c48b9481cf 0x143a2b3c1891d71)) (q (w 0x62463f450f8312 0x15b60c4903a8ad7 0x2eca2d4c1891af9 0x62425945bb8312) (w 0x16fe0c490448967 0x24ca0d0c1890341 0x62481f45ff8312 0x19a60c48ee48c8f)))) (q (q (q (w 0x10ea1ecc18907b1 0x6245ec443b8312 0x1a060c48da48cfb 0x41ba34ac1891b29) (w 0x6246d646bf8312 0x1e860c489c28efb 0x2faa04ec1890139 0x62454547ef8312)) (q (w 0x20c60c48a0c901f 0x41b2419c1891201 0x624301485b8312 0x21ce0c48c108c07) (w 0xbea41ac1891069 0x62454042fb8312 0x226e0c489709113 0x27c2456c1891c75))) (q (q (w 0x62436c48bd8312 0x87e0c4821e8db3 0x2ba2466c1891c85 0x62447d48d18312) (w 0x7e60c481f891ab 0x8aa16bc18905ad 0x62439a422b8312 0xfee0c483fa8e6b)) (q (w 0x1eb246ec1891205 0x35c6ae41898312 0x23ee1278e008f5b 0x8441ac824b0ed5) (w 0x2ca41318333065e 0x241c560476b9326 0x24060b780e3209e 0x215a481c4531121)))))) (q (q (q (q (q (w 0x371c0eb80d51336 0xb545dd8ca90f9a 0x51c41982cb025a 0x202c710859717e2) (w 0x10342e988c31686 0x187c31e8b391542 0x51e43788c11152 0xfdc07d8e9f01f9)) (q (w 0x278c01c8556881b 0x3f543ac86b901fa 0x1ef432a859113d2 0x34841d787531232) (w 0x27a417188008073 0x34841d780390b32 0x410201cc7bd13c6 0x36fa2abc7bd1faa))) (q (q (w 0x612487c241126a 0x2f1c83c41859d8a 0xe44492492189da 0x38c4034925871e) (w 0x24943ba873d1cda 0x1d7a492c63f114a 0xe1c9800303e6 0x2994221855b0e69)) (q (w 0x1954766849d1132 0x1bd43bf8df70006 0x38c736873f0e6e 0xb7c49288a7100e) (w 0x176c346863f114a 0x205c12788810ade 0x265418c8b288007 0x148a0f9c2dd1bf6)))) (q (q (q (w 0x183408985f10496 0x1dc41b08b5915fa 0x21ac45387e90882 0x13cc27a873f0e72) (w 0x5f4736858109da 0x225c44c80e3187a 0xc29a8533100e 0xe341c5824f1102)) (q (w 0x1cfa001c38f0722 0xe3426b43939226 0xe347f944d7871e 0xe0c4404735871e) (w 0x125439f8715049e 0x1d7e1c7838b094a 0x199a26bc4d7100d 0x175c44f49258c42))) (q (q (w 0xe001889d913a 0x24ce1c7838b1fc5 0x227a4b8c74f1ee5 0xc44fc8a10ba6) (w 0x1c2e613870a8007 0xc429853512c9 0xc4b288529143 0x261612584829307)) (q (w 0x63439a84f315f5 0x10412b842d1132 0x229c181889b05ae 0xbcc4ec8eb51f76) (w 0x214c322802d0b2e 0x10645088970006 0x6361c7838d0ad1 0x1fa43038bd30b75))))) (q (q (q (q (w 0x13b427984f5114e 0x225c00188530c8a 0x5f440342579142 0x220412b818d0ad3) (w 0x225c0018853005a 0x14cc4c1418d9142 0x636216818d1132 0x78c2c6841512c9)) (q (w 0x214c322818d0b36 0x273c499418d8006 0x14c44c41e38e6a 0xc42988a703c6) (w 0x10445288a1112e 0x14cc115854884af 0xb542b4875e9307 0x95c4c1889903f2))) (q (q (w 0xc429802d1102 0x10602088a5031a 0x281c450863b1051 0xc42986450082) (w 0x15a613b89aa84af 0x281c4a8841b04ae 0x228400188530c8a 0x25640fc42578082)) (q (w 0x15a420d86050912 0x5522b4c64504ee 0x84c08281030e16 0xc543f48229044e) (w 0xb4c0ff897d1b1e 0x225c016838d10d6 0xc42982091142 0x259c20d8b0a8207)))) (q (q (q (w 0x3a240f381f90206 0xc42982570ad2 0x40e45380411142 0x135a109cdc514fd) (w 0x21ac4ab870d0e82 0x7e416a82450426 0xc429802d1102 0x40c45388a1112e)) (q (w 0x3fb4125889a8207 0xc429864505e6 0x78c44c41038206 0x229c45088970886) (w 0x1d0429d41e38206 0x512109c73509e6 0x22941098899136e 0x229c081842d03c6))) (q (q (w 0x10424e88a1112e 0x1fbc0ff8b1a8207 0x5162cb82f31fda 0xc42986450b75) (w 0x106c4d541e39142 0x78c13b86270c0a 0x104450864503fe 0x17ac2e3800310a6)) (q (w 0x214c0fc8103031a 0x2f7c41a41e38006 0x12fc60d8489090e 0x78c2cc859b06e6) (w 0x104081818d028a 0x10600188530c8a 0x2272081ca071051 0x337c23840418082))))))) (q (q (q (q (w 0x106020889e828b 0x22943e483031945 0x125449980cf094e 0x214c1c7838b1cda) (w 0xcec7b1418d8006 0x1dd439e818c83c7 0xe3c1c882630bee 0x10644e88990082)) (q (w 0xb54489873f0319 0x201c0be80411b6e 0x214c44c802d1102 0x2992020c89d0006) (w 0x2d7c429418d8a1e 0x104299889d0006 0x23241ab88848007 0x14cc33d85488083))) (q (q (w 0x89e1ac8e128427 0x89c670835d1ba1 0xbce3b1858c84af 0x77c179859b1cf5) (w 0x2040de8fcf04ae 0x95e44686430106 0x129457e8e5f1129 0x12dc44288930fb2)) (q (w 0x163429985970bca 0x2df408983b3142e 0x338c13d8359065e 0x214411f8251042e) (w 0x92c441864300ca 0x25ec67a871885e7 0x92c17981e91f9e 0x20144468e7b04ae)))) (q (w 0xbce38c852284af 0xb1e2cf8301058d 0xe2e0b0890706fd 0x5821c6c07910f1) (w 0x176c0d9438f9552 0x723 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,8264798949741574537249),(16,8486502173637977514081),(18,1139547611097399488),(19,136351992594552),(21,1728663),(22,1581239),(23,1085490667579572320),(24,4422025862299828705672540457263126),(28,874050957146013395355175223326),(29,7822311287950268309643),(30,9335047882586253582369),(32,1008909129190473792),(33,2535548817783202240660741470543901),(34,69288159443515199456957103638206169105),(35,708176664100139236426242064415),(41,15100993650),(42,7140200534654344815623182222032928),(43,116012235710610),(45,127005874872384),(46,623987670500229230434481537056),(47,7121285473553672781938),(48,14228750536),(49,554663636046894385549053870113),(50,15503646784),(52,1540297597712261145),(53,1135043460572610649),(54,12214255649),(59,19948530483311984024567814),(60,131953946189936),(61,139103321718937),(62,12550856839),(66,4243165518152599814166),(68,8117508748118953459857),(70,1135012671697158205),(71,131956832157786),(72,1108009763550158962),(74,309514329630138465305336471574),(75,708186330525489717430808944659),(77,19109802627395240610011181248663535648),(78,8228090130621636223126),(79,282270278373146871828672757766),(81,842266599142613106),(82,842273745968218226),(96,14564114486),(101,1112509519048122522),(102,534854175943384603354314457224),(104,15533207915303583359031),(108,117570471175457090184601610),(115,1085489570215706822),(117,708176663915698833779585720342),(119,12215058583),(120,1121520564580032626),(123,126458468343898),(124,1008892088638775326),(127,1035950522392551538),(128,1139547609688113266),(129,9076897086833623244914),(132,7859263322892843270280),(135,1116998272919207993),(136,139103322218696),(138,15101231313),(139,123615100178952994481725446),(142,1441218405574451232),(144,299608994967800718893835821078),(145,1044962122311188646),(151,1338782645162543749576811622776838),(152,1825580289944514897476308764278790),(161,5111711971772808855189187672096916),(162,4237620758467613838740568924691081802153418784),(163,5132066193687167942613496400592992),(167,76472749431397802342301729),(169,1121520014421336178),(171,136904298930380),(175,1117016414861107254),(177,8296213649545309759541139105619982),(191,85772108693537),(193,15235530866),(194,85766269313054),(195,85771571437601),(196,1121531563320598744),(197,83572547919905),(198,1085491219953025224),(199,1008889885924794401),(200,1499271),(204,10552541996447690915854),(208,15100747921),(210,4694644454641154232316379653527020616353906742),(212,98416425296006),(216,32040223802813787805122570),(217,16107913306),(218,194620672491619),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,123709622419609),(226,95117554827398),(227,99515601338502),(230,1013430326775996573),(232,8486502175290533290081),(233,4464621025926280831008),(234,1859699),(237,1324114368224616454),(240,103372308143979644079464536),(241,11584848044704326213661),(242,86447051521491650942795888),(245,309512515282083774287235506198),(246,1139547609419407541),(249,792375327445493886273406099481),(250,931039717331005828323848421448),(252,1085494516138827890),(258,1135012671898730676),(259,128102769434758),(263,20771459326486016481161409988053434394),(265,9335156013512968044752),(266,1121499123901980838),(268,102266125508746),(271,123709823656089),(272,9335169526511208890573),(273,1414190210337841178),(275,842272646657949843),(277,1139537714419048656),(279,1139534413333717165),(280,1139513520599122034),(281,1139547609687761010),(298,139103321661585),(299,571996912733754027289753829440),(301,9335174024612338540658),(304,1135044011469996236),(307,11585073224685896048666),(310,1338782651207984607975840436797446),(311,11289920813158069854226),(312,11289920815357093109778),(314,131956428562528),(315,100617462112370),(317,102816485367922),(318,99517816004722),(320,102816619585650),(321,100617327632498),(322,1098981675721973874),(323,837769598330101906),(324,837769598330101875),(325,819754100241612915),(326,76473745609628124609700009),(332,14020088496554242416693),(333,517249969341432039186687935647780430217282),(336,851282596369686643),(339,544756790485752738703819907216),(340,463044887513605104030133248025),(348,11437499272096421175334),(353,65588468875090589756153878),(354,9335174029560409325768),(355,76171514154702476680700019),(356,121510733349021),(357,136903761952921),(360,139103053611165),(361,12483747975),(363,616568497394396770397150576754),(370,11806208973589042167833),(377,68613440120125278458691698),(380,135804518867086),(381,1013431426153185422),(382,1540284403572727833),(402,9298280512273448853643),(415,34760233285619041219895310),(420,123617277192009961460531234),(422,123315045737123898500644930),(427,16980123835),(434,626472924587480426461934297240),(436,120410080493710),(440,36573585126059736060846112),(441,15503990898),(442,8228072115122340020338),(445,19647258430258388293386262),(446,544750443698991235197847158899),(450,1004408280489803840),(451,12987070844371908952093),(453,19647258430245742634549270),(454,131953677172794),(455,18136064199188913963876374),(456,14630658138),(457,188570606698528),(458,4464580488582973030422),(460,14794739153262386675778),(463,119861331779699),(465,74962293182700511552995526),(466,842273747243294867),(467,98968060395688),(470,1468229558448218118),(472,1017933375104016498),(484,139103321989273),(486,139103657795805),(487,9335092953221707653274),(492,66800678634040638034854036),(493,9076838526293229486217),(494,9335174030110500823154),(497,12765628834200420605963),(498,135255433986217),(500,123709890978001),(506,8523418181985845526698),(508,517249969260297448407461202620828797698114),(509,1013431976445870237),(511,16174973137),(513,1121523866068074662),(514,111611974123661),(515,12953485454),(516,126456388042891),(517,94905288935630121780789279),(518,209530010150096005081521412084636491548285924710367238),(521,122059348295819),(523,9335065933273478987933),(527,842273747646120104),(537,117269494288329120636485649),(541,14228791441),(542,1121520017105748125),(544,3547423),(548,9335174030110903509197),(549,1013431976714248337),(550,9113705002738891890841),(551,15033630753),(552,1013431972486389905),(558,284756435243629658348332335110),(559,12470512453668838203410),(560,120410819158130),(562,120410684416114),(563,4612231017209721708569),(564,67404514350056843261575318),(565,8043622688235273388188),(566,8043591158639566749851),(571,9187586558474799693938),(573,16617236399593237087901235419493253126),(576,12886179873),(577,98967590625448),(578,8228076619823291138216),(585,1121523313359126711),(600,139104932905062),(601,1085491220153868441),(603,123157450194977),(609,136354476007576),(610,842272646657925267),(611,62476231120297846563851675032787419202),(613,131956831862838),(620,1099002568859426930),(622,7121285484550198460570),(623,16107651130),(624,1017936123883069554),(625,1117026862100791410),(640,117269494288334069109948482),(641,123314123386407213708361757),(645,2515266406971510306941989988876316),(647,123709890977992),(648,123709756645491),(651,1008889883777048600),(653,9335169526510470668403),(656,11807033205447031865376),(657,846779545558401138),(658,1072123780730046251076921262105),(661,1139527816330846322),(662,1349351631349510899553808425538494926392934432),(663,16644882552),(674,819754099772031030),(675,1035951623917617313),(682,1884353),(683,450656117724211812122119897118),(684,1884387),(685,9335169526510873321587),(686,68312389427989571186147442),(689,277331515939597768003812868140),(691,842272097640358027),(693,123709890822301),(694,1139544860841803964),(697,1751957982092255238),(703,4243165518152600174618),(704,27506087995559712257204246),(707,69823694141348060060778662),(709,1108013067185733747),(713,13872496542763753201752),(714,13282160193960348811304),(722,626472923849610658564743037042),(723,1080992019110232232),(724,98967590600846),(725,1117024664621220008),(726,1044962122109862003),(729,1032479775976032704315389599826),(733,9076779967951456764018),(735,999920627875446926),(736,14020088496555383291949),(737,13429734148749316948012),(740,139101979648157),(741,8855504620655008465011),(742,131957301805228),(743,1121502420288675873),(744,309519770017737199617038344214),(748,222108865871974),(753,2398346975798534291481),(758,8701708382996231959396763923046432),(762,1666395641519759410),(764,126035128903319903525101618),(765,37782289539703984942719001),(766,134705409581170),(767,1013430323420307610),(768,1108019663920054386),(769,8523395681581840605326),(770,1108019662846050418),(771,1139531664151781490),(772,1099002567986659442),(773,136904835883177),(780,13724918087124272185396),(781,1013431976714305681),(782,4125806661722910743014263376384913609589063714),(783,139104933027954),(784,136905641074802),(785,136905640812658),(786,67706560945638417969184794),(787,139104664068210),(788,134704470073458),(793,1135043461982658675),(794,9335169526508390031475),(795,1117027411990839411),(796,1135041810500321395),(798,16712130674),(801,16577781874),(802,16577388658),(803,869298094256513184),(804,1117028512710443123),(808,36574286156377732552253472),(811,15033229408),(814,76473745654662473696542925),(817,5050929130654935304139999012110488),(820,12080996520),(824,849264650346164774728439889952),(826,1445724207648178236),(830,74962403822613863385702514),(831,8458373909005213131386417303740447),(832,6899906535768945041547),(836,7505108121847589904702478972575799),(839,14351864145614343323654),(840,1035949973643051142),(841,14499438098204019736582),(842,98967590600871),(843,14315123789751604543522),(844,2312442300355490579888528234397714),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,3449143),(849,3514655),(850,3547451),(851,1139547611030061170),(852,837768498281513018),(855,3350805),(856,10201391128),(858,3449113),(859,3514649),(860,3547417),(861,9187564038827596390553),(862,3416349),(863,132503702003891),(864,916151800548384049514617913360),(865,123158255566881),(868,9150593972441799458873),(869,85766269313052),(870,34712057826119396263493039813858120101784226947106),(871,2398342459004633096206),(872,14499591248083033849922),(873,14315123807345938333762),(874,950361788171845811),(875,747677811485392926),(876,1013431976714305689),(879,3350823),(880,5050916748228279694518374927663136),(881,10201473048),(882,3186995),(883,123707273224246),(884,1441187618577784864),(885,1581086),(886,3383607),(888,29319845686869884500394006),(890,3547447),(891,2434136759790973803798492227059736),(894,3350841),(895,3383611),(896,3416379),(898,37781108803955435071840278),(900,14020088512500852293692),(906,3547457),(907,3187015),(909,14647165200672710262850),(910,864790094233215009),(911,14942313105852063088706),(912,80273610948638),(913,15052993570294320398402),(914,139104395993248),(916,1080963976328511511),(917,7084391982655930638369),(918,32040223946946570214768650),(919,284758249185828961997027688479),(920,3187027),(923,3383639),(925,34760196396652087828807702),(926,3514711),(928,3383643),(929,1139542659670909042),(930,104878779481598907503796255),(931,3514715),(934,1080944184179867760),(938,3514721),(939,6604186610205869727770),(941,1116972981198831736),(947,65590940846900451891003414),(948,80273610948714),(949,334877895836775824241680025161799980810271),(950,139104060407989),(951,9298023790046486437952),(952,3416435),(953,135805324181705),(957,123709823656081),(958,869298093652418713),(961,36574286124867380446691360),(962,436887648842498073),(965,123708817064096),(966,76171477306276165937881288),(968,3416445),(969,1121530462734835865),(972,3383667),(973,842271545871089778),(974,6936818045460558168178),(975,134704335569011),(976,1139534415480955025),(982,1396182408629633049),(983,8486367044206531452959),(986,103372308143979643743551510),(988,10552240201942450798618),(992,56523075042764573104979992),(1000,9298276029017134923869),(1008,139102919434355),(1019,22655851422351906763972570648038901471029424766998),(1023,11806208973589243494429),(1031,616566985831266864190581244104),(1035,15503966322),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1046,981883686357368922),(1048,9335137985368885264541),(1049,1085495068377948360),(1051,7416487435122425118868),(1052,1085469776858677306),(1054,869297544567799922),(1056,8043627195683594010775),(1057,134702188298408),(1058,544999332089618457),(1060,126458535739597),(1062,9334894774494520754291),(1069,16174710963),(1073,1139534415481421978),(1081,123705796796561),(1085,1085491220154237070),(1092,76171514199764863985188979),(1096,1139547609016713330),(1101,75264709154589447095156904),(1105,16711925874),(1110,1013431976714764500),(1114,16644579448),(1118,869298643206906003),(1122,126035128862779262621941786),(1125,37783396492990289057120288),(1126,9187564039927511089312),(1128,1013431976647139473),(1130,12080783502),(1131,1116978477548183583),(1132,9335151504413232103592),(1134,136904298733725),(1136,131954281717904),(1139,15033802785),(1143,1008911879848075288),(1146,9150449851753615007760),(1149,15033966688),(1150,11807051219845809373214),(1152,2398342472750273388573),(1153,1139547606868705363),(1154,3383583),(1155,2629919),(1156,2398328948755641090070),(1157,157784281153568),(1158,10551947470165694996502),(1159,106113409425438),(1160,122059549655185),(1161,238048629948448),(1162,157784281120800),(1163,130873119857243647092449305),(1164,3449209),(1165,3088705),(1166,8043627195683057139855),(1167,8264979067335235330075),(1168,75263897394243223256014878),(1169,36574286124865180886564896),(1170,9187586552977241342066),(1171,8486484160886587252763),(1172,2892063),(1173,3088695),(1174,2028471242300489109506482273075206),(1175,1080943081916342302),(1176,8681480432176133911903036615426074),(1178,106115020071065),(1179,119860392173706),(1180,846779546565165170),(1181,8855419025868775497821),(1182,10551947470167238508575),(1183,86441775180659589822996511),(1184,8855301932278463569979),(1185,122059749908495),(1186,96722109214379864847237176),(1187,4989928379744481791789851662876703),(1188,131956831289451),(1189,16108011627),(1190,10551947470165694996494),(1191,13023964301730452537376),(1193,1013431975237787790),(1194,18943527341844850648433164718503567378),(1197,10551974489564368805902),(1198,2629947),(1199,8154325639884241059904),(1200,20605062413339159549049246343288291353),(1201,127558852821175),(1202,14899667058),(1203,842273746773524594),(1204,135255433470067),(1205,309521584070576447957808676896),(1206,1121511768218574962),(1207,1139513522008596634),(1208,15200626076826783178769),(1209,86441553675610017862246425),(1210,9335169523761758765171),(1211,37783396492986988710068253),(1212,707150362641645626),(1213,846779544618713202),(1215,2580767),(1216,37783211917454912755327005),(1217,1139537714419007696),(1218,132503232151723),(1219,1441187618644811805),(1224,36574286084320138514333728),(1225,170978420654112),(1227,9187564043225643262066),(1228,2810167),(1231,3449175),(1232,586850682084856052810434994198),(1233,3246942226541063651350),(1235,36572035410387666330664985),(1236,100065961238662),(1237,127005875388566),(1238,15436873824),(1239,1117015865104736310),(1240,36574249231378682063618077),(1241,10588976090494949449784),(1242,32039338462675541940060166),(1244,1080987066072653913),(1245,1121496924475826326),(1246,6936818046562217599110),(1247,1139547609419415666),(1248,136904701657257),(1250,1139516821147631770),(1251,103366643826827),(1252,1139547610090455154),(1253,2015457),(1254,3416411),(1256,131956428963929),(1257,9298280537558256320614),(1258,1558308699163549722),(1259,136346556178521),(1261,1108018014988058793),(1262,119861331779730),(1265,1966110),(1266,1112516116586635318),(1267,10551947467966671740957),(1269,127005875323022),(1270,12765709912188456771610),(1271,1035947768780996691),(1274,8486340029205837258813),(1275,52177188911502288994206700416757366843),(1276,102815478431883),(1277,2398328948755641057294),(1278,1035951069798907993),(1279,8265123215508995563547),(1280,1121515066753458290),(1281,1966183),(1282,1035930179346415643),(1283,1108009767711449202),(1284,74357276816506347190370418),(1285,1135030266030686301),(1288,1040453573673074823),(1289,72846488539946320995639462),(1290,35063091929821754662772762),(1291,999918977332396170),(1292,37783211921949166198521888),(1294,3039543),(1295,122059078901775),(1296,138554371571901),(1297,102816753819802),(1298,37783396492999085485949016),(1299,571983612040409045366091284506),(1300,999918978003992774),(1301,13872496542212319518776),(1302,13872496542762679066649),(1303,1135043453391888414),(1304,37222278560237887437003879249375002760),(1305,455612715245090992391564951686),(1306,226503757889568),(1308,13651153631026661179442),(1309,4990044759108075033841701747089430),(1310,102265722617994),(1311,684613670927802423),(1312,2398346977998295793690),(1314,8191345281052122964082),(1316,9529810983),(1317,849303339624973870246088081440),(1318,1116998272918429726),(1319,5111783788616877406275515687633011),(1320,139100838338653),(1321,8191345281055680061587),(1322,91269868142731),(1323,11585073225236054728730),(1324,74355800919345115539062899),(1325,1085489569477017735),(1326,132506252296327),(1327,869295895300276381),(1328,842273196212314227),(1330,132506252443864),(1331,1139544860908855483),(1332,37222805922695227471906260298668179487),(1333,10200997911),(1334,1108018014988288201),(1335,1693419988129873945),(1337,1860039977921339417),(1338,7890565457472423925014783756255249),(1339,9003029042994028437618),(1345,1121531561642492073),(1346,132506252296390),(1347,9150598492535645274264),(1350,4464548965583463874585),(1351,3579082729848245288992),(1352,9298239943588489093232),(1353,842274297670320242),(1354,1135039612819472588),(1355,1121531563521802409),(1356,1860102650486775839),(1357,3579078226246335963158),(1358,999919527894032538),(1359,1288047087694594073),(1361,1107986125795041427),(1362,27808651491856696322809878),(1365,16926990841650492131688462),(1366,4612122915974116999197),(1367,3579064711052024610838),(1368,869298094524833945),(1369,1121530463204991160),(1371,1441218405574377497),(1372,1135039612819579088),(1373,134702725243050),(1374,29319698112917294823981078),(1375,29319698112917294823981070),(1376,10551803340134145040406),(1377,1139544862251253964),(1378,105563586428961),(1379,12765709902292852490266),(1380,11409891470),(1381,122059750596747),(1382,1562802403186245664),(1383,29319845736440270149648410),(1385,136904701427881),(1386,103366643761299),(1387,16926990841650492131721238),(1388,3246996269736592064526),(1389,3246942239185514520602),(1390,8523400165387373060246),(1391,869297544769020057),(1392,1139516820946133145),(1394,76473708756653131980701811),(1395,1004418178309595250),(1397,67707889516590671866576951),(1399,544755278406032920444406988938),(1400,1139544862318362829),(1401,1544764912113598486),(1402,1035949974046195912),(1403,9150593986733705986141),(1404,1013431976714698841),(1406,1288059732145463322),(1407,1067476821644869837),(1408,2515308503280075497729613917339700),(1409,9298280536463375671411),(1410,36574249204324646089080857),(1411,549711573584510956456020017174),(1412,1108001519159402643),(1413,1098993770350174322),(1414,135255434215559),(1415,15436611648),(1416,1121530463808970968),(1417,96718677800160054364004384),(1418,1080992019110232231),(1419,1139547610090717298),(1420,1711502556964552764),(1421,1139547610493157490),(1422,12765561280205473407007),(1424,297140974714950986839901093940),(1425,36574286156395326617550880),(1426,2015451),(1428,1396146674501828639),(1429,1035951072483262497),(1430,981868291314892833),(1431,10551947455322220896270),(1432,986394433817034909),(1433,1121511768487010418),(1434,36574175444400737622622240),(1435,1121528814205984976),(1436,1139547609687883890),(1438,1013431975707648145),(1439,6936818044912748806259),(1440,596758433233301074223644999712),(1441,139104932995288),(1442,1288079523287638041),(1443,9298280541963484373200),(1444,1139542659738017906),(1445,626472622171535567917967384691),(1446,37783396492986989851140125),(1447,16711999710),(1448,27808651527870649867649046),(1449,1035949974046179467),(1450,9187586566722344992934),(1451,284744042757759830836367278102),(1452,1139544860908806301),(1453,1540284404378034201),(1454,9076635854963142369395),(1455,15503966391),(1456,1017933924591100018),(1457,616568496471861390734070620314),(1458,13651113095330674655303),(1459,7626953570371634206016490371997718),(1460,1288046537603227665),(1461,1855549571292463129),(1462,1292599617871151129),(1463,1837524727892598790),(1464,1288114707726852118),(1466,792349332072929274772731658272),(1468,8523413677836462268531),(1469,12765709898993713274909),(1470,846779544820039794),(1471,6936818045460960821362),(1473,1558357077675171922),(1475,1108013067185963177),(1476,86446239720617418101612566),(1477,1103484725190959258),(1478,981886983817388059),(1479,1558361479949549659),(1480,111838699131638170830815282),(1481,132506990485703),(1483,103375628089504463544025158),(1484,37783211944481459865616416),(1485,37783211944482009621430304),(1486,1121515066753458342),(1487,1819510327235371014),(1488,9187564043225642999922),(1489,6899902032168378056819),(1490,103366643654795),(1492,74961702850859156133642392),(1493,1107987775196831859),(1494,1134992872366907422),(1495,1135039612752363721),(1496,9187564043223428407462),(1498,123156644888609),(1500,6936818046562150465651),(1501,136904701657289),(1503,11806479192865622130720),(1504,9335174021863693779058),(1505,1441220604597854240),(1506,1139547610493149365),(1507,1139547609687875765),(1509,9076640358011872919699),(1510,1121515067424546930),(1511,1040433231030558870),(1512,1121523863517569138),(1513,1139543211641249949),(1514,1121531563320475817),(1515,37782510945687009954848800),(1517,5050916748228279694518374927654944),(1518,846779546565034098),(1520,1139547609687826589),(1521,10551785325185745502233),(1522,702640713820807199),(1524,120960977576051),(1526,1121530463204868210),(1527,102816283992234),(1529,1139531664957284466),(1531,8486502192885001748684),(1532,8043622690984656339058),(1533,921139219441970303187357958226),(1534,73752518646206061589266546),(1535,134702725243034),(1537,12619041175976855355464),(1538,124825907931286049741266966),(1539,1085494518689120457),(1542,1288059732145463310),(1543,9335174032858675486834),(1545,8855419042361449373723),(1546,1135039612819472587),(1548,194068164837408),(1551,1585333595798110240),(1552,67103500542408131869884559),(1553,86748618551282849632485398),(1554,16711999707),(1556,1108013067185471623),(1557,70126220937816629493055603),(1558,4280162587441778540566),(1559,1121523315305160857),(1560,1121515066619011186),(1561,1540294300586934294),(1562,1540294300586934342),(1563,309521584070535900715876286496),(1564,123709823844512),(1565,34759975017676365386424334),(1568,122060422193353),(1569,1103504516534673574),(1570,9187591041181961060522),(1571,1139547609687883957),(1573,16926990841650492131713038),(1574,8855301948774091194429),(1576,9298276029012705771609),(1577,309521584070553915114050027549),(1579,1121523315305357481),(1580,1139543211977171160),(1582,11843327641718031310870),(1584,16711925943),(1585,1950127362490720288),(1586,1121502422638174368),(1587,5131994359914411224210022936608790),(1590,37782510941183410327478304),(1592,846779546565034118),(1593,563003285641371677),(1594,1116992773347090489),(1595,12214657078),(1596,123615100291544634567647238),(1597,114859759342597481028821024),(1598,4611978784841578840090),(1601,102816485294234),(1602,76472675504793974727721098),(1603,15436529718),(1604,29319808829438021958082586),(1606,9335137989766931775669),(1607,16107618358),(1609,1085456031352553616),(1611,41377211416037469320923458104017076246),(1612,57491443557272825640143496269403340806),(1613,5571209477223560241178),(1614,98416425255046),(1615,11585037204685372932122),(1616,1080925489730166817),(1617,127005942538390),(1618,80273879416966),(1619,1441187618846122001),(1620,1108012516490420390),(1621,13651113095329869160503),(1622,4464634536726974890016),(1623,1117015867520663641),(1624,73752740142237981417889875),(1625,1135039612148326542),(1627,66497856869814173953056908),(1628,128108541304966),(1629,126458401448070),(1630,1121528814205796553),(1631,1540279456575709215),(1632,123158188392481),(1633,1080966175620202523),(1634,12987070831177165439005),(1635,1121530463808905385),(1636,2066283061724913590286),(1637,131953610022966),(1638,999918977332633742),(1639,1080990367359598764),(1640,4243165518152600207430),(1641,98967590600734),(1642,37783211921949165929889821),(1643,4543794599349140874029354768793736),(1644,34760196392146835175874586),(1645,102815814008966),(1646,76471457992662962175631414),(1648,864790096045736000),(1651,869297544634531894),(1652,102816283992218),(1653,127008761233591),(1654,102816753819818),(1655,1042415336883305605417190965270),(1656,120409074057355),(1658,12550774938),(1659,100616723685511),(1660,8265123232005697019962),(1661,6715317457704702402614),(1665,1139544862250991788),(1666,1139513522210095274),(1668,1112516666813104294),(1671,16174710814),(1672,12282290206),(1673,999919527893614685),(1674,1103484724587069579),(1675,1135039612752502985),(1677,1139547611097038878),(1679,3579082729848245256224),(1680,1884190),(1681,1135026959375114270),(1682,1121523865061089449),(1683,12987070831177367224352),(1684,63169953157563434016129046),(1685,127008761110697),(1688,37222846517228019213326997614924824720),(1689,15101149329),(1691,4243165518151660650518),(1692,1116992773347287094),(1693,1117024664621293736),(1694,123155503849561),(1695,136354475475033),(1696,102266192576654),(1698,554655170503718295347730317342),(1699,83569998045273),(1700,123155503726681),(1702,37389040611228483354066910387989774470),(1704,9335151504415446753448),(1706,4243192539750364233750),(1707,999918977533722762),(1708,9076843042536300937305),(1709,8043645190834743615543),(1711,1121502422637977753),(1714,123159866613912),(1715,136905372827849),(1717,549708248927772505289469345818),(1718,74962477695182193261084838),(1720,14966013982),(1721,120410483507342),(1722,1121531562716274869),(1723,9799065630),(1724,1121523862846480534),(1725,12618554831199376441414),(1728,1116991675178483832),(1729,103371422700243763445039126),(1731,1135039612819472525),(1734,981890281547448353),(1735,124806650757288),(1736,9150666051479267631272),(1740,9150404784419448447030),(1741,8043694750228364476572),(1743,869297543762387097),(1744,1292599617871339552),(1747,37783211921949166131413024),(1748,37783396492986988106031126),(1751,139100637536349),(1752,8043483027159472398353),(1753,9150693078025170075814),(1754,138554572243047),(1755,127005942538418),(1756,999919524135018579),(1758,138554573111420),(1760,8302034751046783672473),(1761,11437499272096421175318),(1764,1139513522210095258),(1765,810742502202212376),(1766,98967590600810),(1767,1004403333560213654),(1768,103366643785875),(1772,3039519),(1774,106394770266968805148852256),(1775,15436562490),(1776,1008892088638775327),(1777,1008905284121591904),(1779,119857236893723),(1780,86445058993852977741291542),(1781,102264782405655),(1782,100065758928919),(1783,123155504037921),(1784,477896845173195353846318374943),(1785,1035926881885814886),(1787,1396146674501730335),(1790,931007081019835655304376189044),(1791,131956428595296),(1792,16107962464),(1793,1103504516803125429),(1794,12654984380961251581974),(1797,1035911484024561697),(1798,132506185105441),(1800,74355800923858063028699251),(1802,123617129618052973334986786),(1804,131956428636193),(1805,102265722585223),(1806,71633467020638500919140384),(1807,117570471193471488694116358),(1808,1121530463808970936),(1809,15436283928),(1811,123709554950289),(1813,1896107256035295254),(1815,4462635249165735560861499163648144),(1816,126458938482893),(1817,11437274089915626496022),(1820,8560329705974868345030),(1822,9150449853955188408377),(1823,13651113095330942828587),(1824,139102986346675),(1827,11843327642267988451354),(1828,15237573608169932406810),(1830,213862125977699),(1831,2398328948755641090062),(1832,1107989424464371878),(1835,1966310),(1836,11806461178467179749408),(1837,9150404801458388541468),(1838,9298276025712023183453),(1840,126453636219014),(1842,16107405340),(1844,131956831649820),(1847,2066283061724913590298),(1848,11409891467),(1849,126456722890785),(1850,1950088877368926234),(1851,9150666030035837517881),(1852,65590940765836206542151694),(1853,131954281111616),(1855,1288108112200597535),(1857,1585333595798208544),(1858,1080969473349779489),(1859,106394622792065170368888849),(1861,75264709168096400438132888),(1862,37783175050993312446283798),(1864,9335174020214291865753),(1866,3579078226247946592285),(1868,9335061411529963667552),(1869,1765467133854670854),(1870,1540340481685938264),(1875,4543735157975533664551676160458777),(1876,9298239962829606625341),(1877,9187518983037966016681),(1878,8855419025868774957083),(1881,206716307021912),(1882,1121528813870317752),(1883,981884780364947479),(1885,119857237680263),(1886,2535600816706162261670368614023197),(1889,9335174032859279827128),(1890,1187870),(1891,8264983604474263158880),(1893,9298194897145512566875),(1895,851283145185796126),(1897,1080962878159519856),(1898,13651108582384392953911),(1899,1135026959979126877),(1902,105563586043937),(1908,12952928362),(1910,1139544862251032757),(1912,10551974491763392094230),(1914,124528657263935275810693152),(1917,5276061569845184159770),(1918,8043627195683594010770),(1919,626472924587570515497180397720),(1920,123158188458017),(1922,810742502202146832),(1924,1134990677303369817),(1925,106114952863856),(1926,1008911876761067551),(1928,98417700552850),(1930,12654876294568583880726),(1931,34759975017691208860557334),(1932,9298140900131283918875),(1933,102815948390539),(1934,139104597442748),(1936,86446239585456102966550550),(1937,1080947480969617497),(1938,837753100084912186),(1939,75264229494203688565768344),(1940,29319808829438023770046493),(1942,3025581310302207918102),(1944,131956831895610),(1945,1080949682677350433),(1949,1004403334365520010),(1950,126456051843095),(1951,16107946167),(1952,136354877866097),(1953,136355549855864),(1954,842273747645841542),(1955,16643981425),(1956,16644964472),(1958,131956832206944),(1959,596755109204125761569277878303),(1961,36574249208860683188756511),(1962,98416492470406),(1963,16913318012),(1964,1135030259722166361),(1965,15436316700),(1966,15436824666),(1967,4464634546622512422937),(1970,11585118260681968443421),(1971,111830250545370408986042423),(1974,1117024664016519257),(1975,1117015865373171770),(1977,12987016787981636984849),(1979,846779544484634758),(1980,16107700288),(1982,102816753819675),(1983,131956831944768),(1984,34760196392146835175874582),(1985,9335052420824926757018),(1988,76471457997153916479946886),(1989,9187564042676491477209),(1993,65288783368158364753363089),(1995,12765664862996902928415),(1996,15503540359),(1997,1080987066072694873),(2003,12765561280206010277919),(2004,27808651527885493341773846),(2005,9335174029558261653676),(2006,123158188081185),(2007,702619822093230107),(2008,105563586494497),(2010,1139547611030061237),(2012,616561846531235720091057496160),(2013,1121528812863414441),(2016,1121531561642565801),(2018,11807033199947460124704),(2019,10551947467966604615705),(2023,1022419930287661190),(2024,1288113063425744922),(2026,12215058455),(2027,1139531664017686696),(2029,157785422086166),(2031,1012665177679264893948108488729),(2034,10551803340134145040398),(2038,1121528813870252205),(2043,103371201222221288081719318),(2050,34759864256161974921388054),(2051,1121528813870391469),(2052,13872514559911175585817),(2053,8228072115124017766550),(2054,34758794281953104350142493),(2055,34758794281953104350142490),(2056,170979964272662),(2057,1932107468168167494),(2058,1558308699096301594),(2060,1139543208419590174),(2062,1121530462130856089),(2065,1139540460647653546),(2067,1418664121339207706),(2068,14832787611),(2072,9113727521837480018120),(2074,27506087995559712257204238),(2075,999920627271442630),(2078,15052993577442018426946),(2081,136355549880529),(2085,131948912050192),(2089,1080949679992610849),(2090,8855279414832968810608),(2091,34759864256161974921388057),(2092,309519768837001462063827255318),(2093,1000285777286429109445917474850),(2094,131953677713558),(2099,2398324455051618361358),(2100,3025581310300999901198),(2104,1884329),(2107,96723363809152957745594400),(2108,1135030266030170142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe461c8824b1165 0x1f1c3d381731009 0x14cc780441b8316 0x1a2c5414471848e) (w 0x2ed2244c4710622 0x122425d84d78492 0x1544bd447188e2 0x1cdc26f87150e9e)) (q (w 0x1264089812d0e7e 0x278c06080e315b6 0xea41d98db7093a 0x395c4e08ad30bfa) (w 0x924101866b0cca 0xe44345824b048e 0x36f202ac31108e2 0x3d347bf8f3118da))) (q (q (w 0x15629980548623 0x2c6a244c9c11cad 0xb1229dc5a50c16 0x32a42608487198e) (w 0x1a2c30f8c0f1aca 0x154299853b03f6 0x1a2c5038bc083f7 0x14ec0fd85588a77)) (q (w 0x40a0fdc68b181e 0x349c43341038d16 0x166e5698e568ad3 0x16f41e88cbd0796) (w 0x183431086730982 0xf44101866487a3 0x13cc69387510f22 0x14cc0ff849d0d16)))) (q (q (q (w 0xe461c8847100aa 0x22fc2ea824b1185 0x13041e58ad287a3 0x11c62cf86650c42) (w 0x7fc345839107a2 0x11c21c8c0550a66 0x15429981ff0d16 0x175412588f880ab)) (q (w 0x7ec1c8805511d6 0x7ee3c8867280ab 0x15434581ff1505 0x1ac59a889480ab) (w 0xe4616f88f91192 0x12641d482030b19 0x77c345874f0e6e 0xe4444a43d181c6))) (q (q (w 0x323c4f183d11a4e 0x28921c8c055094a 0x13bc58043d1894a 0xa74238c00309e2) (w 0x150432a80fb0782 0x23246288dfd0a7a 0x13be32580f511be 0x21e20c0c1810ffd)) (q (w 0x223c43088f71626 0x18641fc45a591f2 0x14fc69383bf093e 0x1b1448287910e9e) (w 0xe9a1fcc00309e6 0xcc467a8cdb044e 0x156426c43a7865e 0x182e30f82330b8f))))) (q (q (q (q (w 0x44c56385af1fa1 0x1d3c3a087590882 0x7e416a89128c33 0x2e3c585463b89be) (w 0xcf4306863b17ba 0x1d6433c8673066a 0x1d443c8874f0e82 0x19ee16a8db68ce7)) (q (w 0x18645ee833506fe 0x19cc3ac87150502 0x13cc29b8065031e 0x18645e1863a8c33) (w 0x1c5429b8065031e 0xb5c4dc46198eb2 0x352469f842d00aa 0x186429e853f093a))) (q (q (w 0x13243458065031e 0x27f20c7c4f30a6e 0x91479146198bae 0x1542dd89fd0baa) (w 0x1a2c24e8d3f1402 0x150231dc5370992 0x142475e4673894e 0x34940fe82148e17)) (q (w 0x3e6c58341fd8602 0x341238cc8c30e52 0x230a394c00b083e 0x1cd627685131d06) (w 0x5b446187a10f65 0x1fd440a8f3302e2 0x269c61288f68ebf 0x21e413487f5102a)))) (q (q (q (w 0x1db43f085cc8ec7 0x9043a78ed30e6a 0x23dc57e8905048e 0x44c40a875f184a) (w 0x1ecc0b68afc8ebf 0x1c1c29886a311a2 0x23e40218f651186 0x2054469883f0ebe)) (q (w 0x1f5c43c82690fea 0x44c09e81350ec6 0x409c0f1475f8006 0x44c3af888f20a6) (w 0x9a409a87f5102a 0x1d7e430813d10f2 0x1ecc298c53111a1 0x3ccc0b8816d1186))) (q (q (w 0x395a3b1c7f5102a 0x26ac3af476d902e 0x2b672b80b3015a 0x2b605685350ed9) (w 0x5dc3afc5151185 0x10ca3b6c8150ec6 0x1812219c00314ea 0x1b1413187911632)) (q (w 0xd1c0718ac10e0a 0x19542bb86cc868f 0x1e4448c87ad0932 0x185430b86f50e6e) (w 0x1d643a787510ea6 0x1db41718e83195a 0x38c27688d3107e 0x2dba30ac003102a)))))) (q (q (q (q (q (w 0x303424c807518f2 0x110439b8a0315fa 0x5ec74387590e9e 0xb241db824d0f66) (w 0x2b427384ed107e 0x2054071887908ca 0x185e0018f6d1186 0x2b04366c9291d05)) (q (w 0x230c30b87f50ec6 0x119405684e709da 0x205407188f710f2 0xd1c3218e568c2f) (w 0x218c3fa876311f2 0x205443c84ed0a2a 0xcf47c188f8868f 0x223c0be8371189a))) (q (q (w 0x20541a388c30c2e 0x119405684e709da 0x31321a3c8f710f2 0x223c2d283711f06) (w 0x3a0c3ac871510c2 0x36dc72b45a591ee 0x228c1a346178506 0xb546d3434790c2)) (q (w 0x223c43c88f90c2e 0x1914302860d005a 0x32b230bc4650506 0x23dc4618e570cf6) (w 0x13b430b88910a26 0x181430680ad09ce 0x11941a382830c8a 0x12040be875e8c2f)))) (q (q (q (w 0xb44478617102a 0x119405684e7068e 0x1e6c0c1855c868f 0x2b423283470012) (w 0x194a0c1c535001a 0x1c121a3cb291256 0x23b230bc7f50ec6 0x3bb4626467b9292)) (q (w 0x6541ec475f9f06 0x3db447b86150fae 0xb2428a8bbb1186 0x185e30b88148c2b) (w 0x230c447817d0b49 0xb2428a86151776 0x13b454e88790c2e 0x218440a80e309ce))) (q (q (w 0x39dc1c545a596be 0x1d7c0a78cc3111e 0x23e47c18fb51dda 0xa7c40a80e30b4a) (w 0x2d7c43082a10512 0x327405482630cf6 0x75429a8009001a 0x53e0c180b7015a)) (q (w 0xa8651e82c91841 0x169612082471da5 0x6aa30ac14f04f2 0xf640a8837710c6) (w 0x1c403f90670fae 0x218459f8ac903fe 0x5467698815111e 0x7344618f6d0f05))))) (q (q (q (q (w 0x13b40c18c530fea 0xdde16f864b14a6 0x1d8c0be81cd1185 0x2a441bb43d9902a) (w 0x23da1bbc8f90306 0xc8c34183770912 0x2a41318ed302a2 0x75413c886114a6)) (q (w 0x14d454e827f0b96 0x327405683d90306 0x18544478009001a 0x37420a8c0b7029e) (w 0x5460a78151045a 0x1d8c0be8b31111d 0x230c606827f902a 0x108c1b4811500e2))) (q (q (w 0x2d3c72b4377902a 0xea41bb44898a6a 0x13ac22984630936 0x1cf43518535015a) (w 0x3db21bbc81501c6 0x18424e8bbb115a 0x114c23184db197e 0x185e1f385350c2b)) (q (w 0xfa43b18e7f0851 0x1d7e40a8535039a 0x9fc29f8a1f1819 0x1a8c29a875f1186) (w 0x9fe27688150eaa 0x126428784891ed9 0x294c13f83a9075e 0x205407183770c2e)))) (q (q (q (w 0x218429a818303aa 0x18424681510e7a 0x1db629a8a5307ce 0x2eec1d7875f1ed9) (w 0x1cf435184990eda 0x754430881501c6 0x1d7e29a8a530306 0x123431b8bbb00c1)) (q (w 0xea413f815104f2 0x218429a8a530ebe 0x18540c181d507ce 0x14d40c183e703aa) (w 0x9fe43088150e7a 0x9fc27580b706ed 0x9fe4308535015a 0x10b408a853f1185))) (q (q (w 0x79c20e8a3c86ef 0x3403c8e5719d6 0x2b40ea853509d6 0xf54211441d8306) (w 0x39e416a8837021a 0x1ecc0bd8cc90e32 0x14541b488c300fe 0x14d427684db0592)) (q (w 0x2392164c2b3102a 0x154c2ba81d70b12 0x4342fb82bf040e 0xea424e87710d42) (w 0x41a456c86c50d8e 0x230a103c0e3181a 0xf56742817b043e 0x114c0c18009040e))))))) (q (q (q (q (q (q (w 0x1ecc05888150156 0x12744568f9a840f 0x13ae3eb817315b2 0x81c16a83d51991) (w 0x114c29a87b309d6 0x81e40a80e308c6 0x14d403f86031cad 0x1d3c1bb842287ab)) (q (w 0x303483489050752 0x13b426d82c90ec6 0x2ac2298535040e 0x118c1ea80b1102a) (w 0x136c1b44207815a 0xdde29a84e88593 0x3cb41e981d70245 0xedc1d783ad0852))) (q (q (w 0xb241bb83e700c2 0x75472b8a030e4e 0x1c403a80730d26 0x24c1ea87b3040e) (w 0x114c29a8183107e 0x2b440a80e308c6 0x14d479f41238006 0x18c7b68540840f)) (q (w 0x10b408a874f1186 0xebc30b84290e6e 0x175c47286031776 0xf9c030820710c2) (w 0x2ac2318535001a 0x75447682c9102a 0x13a40c180ad00e2 0x2b429a80710592)))) (q (q (q (w 0x11040318c0c840f 0x185c214873f022a 0x175c4728603075e 0x342748be900c2) (w 0x205405584630a6a 0x75447682c9040e 0x2182031c183015a 0x2c405b806320ba)) (q (w 0x2dc4d5867a80c7 0x9a409140b18162 0x2c4430818310f2 0x3a1459887628247) (w 0x108c08a8f6c8593 0x267c2c786170c7e 0x41a456c86c70752 0x75411e82c9181a))) (q (q (w 0x38c0918e570666 0x18c03f80b110c2 0x60c0568815040e 0x2dc23184530a6a) (w 0x2eec150858e80c7 0x395c0eb8e770c7e 0x1a84058c2bf1b86 0x75429a800d0e06)) (q (w 0x9a415980ad00c6 0x2de067818310f2 0x14d400686ef0161 0xacc056806303aa) (w 0x33c0c1887904d2 0x16c468986788163 0x3e0c47c888f067a 0x1e4443c88ed0a6a))))) (q (q (q (q (w 0x9a405b831b0162 0x23e4447833d0306 0x14d405680631f06 0x5d482c40b190f2) (w 0xa9414440b781a6 0x2da091c183029e 0x2e405f87d705ba 0x21e40c1888f0162)) (q (w 0x23e41598123102a 0x14d405680631f06 0x2e406185a48163 0xacc0918063015a) (w 0xacc07740b78162 0x91c45e40c3816e 0xb5406181239562 0x145410f40c38162))) (q (q (w 0x3db45488652829f 0xc3c091420791ee 0x3e0c0c1814f040e 0x3bc29a80ad00c6) (w 0x30c6e186ed0efe 0x60c05880b7019e 0x23da058c2b310f2 0x1d3c61284e70e6a)) (q (w 0x2bf4382890511f2 0x9a429a8e5701c6 0x1d8c66187f510f2 0x2b403188150162) (w 0x107443040b18306 0x2cc2058c0630162 0x89c447863902a2 0x1d8c1ec8f830a32)))) (q (q (q (w 0x18c5298183015a 0x210a05bc0b10a6a 0x30e1208151048e 0x27043ca870911ed) (w 0x23b42eb88e504fe 0x13b403c818303aa 0xcd4031853514a6 0xd4476989c511f2)) (q (w 0x90405680c3065e 0x9fc38940c38162 0x2c403c837f1cae 0x2de061888f016e) (w 0xcd405b84891ced 0x2c40568079065e 0x2eec4a440b78186 0x9e4246863700c2))) (q (q (w 0x75447680b702a2 0x2c454e8a530306 0x18e05680630a6a 0x2b6778897f03c5) (w 0x2c618583051da5 0x15aa05bcc5d0ffd 0x1d5449840c38972 0x241c60641238a7a)) (q (w 0xdcc72b414f9cb2 0xfec06186d882a3 0x60e50181da8187 0xeac47b84a91869) (w 0x1a3c05986d31376 0x13dc27d804b0286 0x2fc0cb8aa309da 0x25344ea901501c2)))))) (q (q (q (q (q (w 0x1cf43a3890d03ca 0x20fc04989310d46 0x289c472866f11a6 0x54445988151826) (w 0x223c43c833d00c6 0x30a059c003005a 0x2c143eb80c3832e 0x544059864111ee)) (q (w 0x18c45988151826 0x2054609833d1936 0x18c016888f10f2 0x3e22059c0790a66) (w 0x50e00680090266 0xfcc24b84a112c1 0x1b1c7d48581133e 0x234c22c81e501aa))) (q (q (w 0x1f5c43c88151166 0x52429b80630006 0x23e40a1802d02a2 0x65c03d41438166) (w 0x2ce05988f90286 0x5d43eb84511d09 0xb444788150166 0x1dc465540b38a66)) (q (w 0x79629984508287 0x1d403985b51369 0x304c76a8167202a 0x38c459883f10f2) (w 0xd5473b8652840f 0x4cc03d81591522 0x27343b8877f040e 0x1cfc39c87370882)))) (q (q (q (w 0xfbc2938459197e 0x127425d81c311ee 0x205403188b30126 0x2fc0a880b310c2) (w 0x7960f287b3032e 0x794103c53307f5 0x10f447b4197832e 0x218429488f908ce)) (q (w 0x11640cb87d70166 0x79603188b302a2 0x45408980c515dd 0x11042a68b69086e) (w 0x1274619873f0a66 0x343d981e51872 0x1f5c0a880631166 0x218440a819701c6))) (q (q (w 0x14cc30d40c58166 0x14cc22285bf03cb 0x22cc40a8c3b00e2 0x288c785423d893a) (w 0x44c60983550712 0x79213fc81500c6 0x223c13f808509da 0x38c24e823d02ea)) (q (w 0x2cc43080c5102a 0x22cc0a881970fae 0x2160628e2700c6 0xd843438aff0b95) (w 0x304c5ab40c58a52 0xe4c619423d90f2 0x13ec1f08d3684ff 0x285c34783a90da6))))) (q (q (q (q (w 0x4ac476807100ea 0x24c0068b69181a 0x18c45988d3107e 0x24542998003102a) (w 0xb7413f84ab0942 0x674447819b0f66 0x2184071808502d2 0x22cc40a81510166)) (q (w 0x66e0cb87d700c6 0x127447c85330189 0xb7411e827f0336 0x2140b4819d111e) (w 0x21840cb87d701c6 0x18c45981510166 0x15d42ec4085902a 0xe0c44740b38b6a))) (q (q (w 0x21e43268357018b 0x2cc19f8bfb0be2 0x1c7c3bc842b00e2 0xf7c1d483bb0a66) (w 0x126c47c84f909fa 0x27b44ea90151866 0x1fd445988d308b2 0x267c3628771139a)) (q (w 0x584482870d0d8e 0x205403180851d5a 0x5b482540b38006 0x2143fa80b320a6) (w 0x2ce40a80e3102a 0x2a443eb879311ed 0x2d444c080d50c1a 0x22cc47c84ff08b2)))) (q (q (q (w 0x18c40a8ead0fea 0x2184016888f20a6 0xe320a8c0850166 0x9540cbc7b3194e) (w 0x1d2406a87150fae 0x1fd440a89d516a2 0x1164016888f20a6 0x31345138e568337)) (q (w 0xb4447905310f2 0x21475680b310c2 0x1e440a80cf00c6 0x65a03cc0b310c2) (w 0x30cc24e8549088a 0x1b1c482899f0e1a 0x66c276807902c2 0x205475687f51166))) (q (q (w 0xb4447905300c6 0x14cc04280b310c2 0x5464b2807982a2 0xd2c38686e90d31) (w 0x2b5c1c589050522 0x39dc07189e71202 0x4040a8819790c2 0x22cc469883f0126)) (q (w 0x20540428ead0fea 0x152c0b4807900c6 0x24944564151911e 0xe2c16a8e770c7a) (w 0x152c0b4886101c6 0x5447548965111e 0x3ab42a581a3111e 0x1e40318815010a)))))))) (q (q (q (q (q (q (q (w 0x20fc0cb41518a66 0x2594447816d11a6 0x14cc22587b3043e 0x22cc04981510976) (w 0x20540428ead0fea 0x1b120a8c07900c6 0x1c3c83b4197918a 0x3aa447c88ed118a)) (q (w 0x205475688b3111e 0xdcc1e6419b8902 0x54403184ed0336 0x153a0cdc08500f2) (w 0x904058423d822a 0x123c6e084451a9a 0x544004854f047a 0x1e2a004c19b0346))) (q (q (w 0x1eca058cadb0752 0x70c058816d10e6 0x68c4308009093a 0x3ab43fa819b005a) (w 0x14cc0318815010a 0x1a42bb87ac8013 0xdcc47288a311ee 0x1b1c4cf86a10a66)) (q (w 0x22cc01688611f8e 0xb741c140b18fae 0x223c4b2886102a3 0x8f603c80528337) (w 0x3f1c482870d0335 0x1f5c459823d10c2 0x2479980b10a66 0x1e403188150fea)))) (q (q (q (w 0x98c4814009810a 0x127443c831d197e 0x2ce40808b59066a 0x24ec27988f90c3e) (w 0x1b1438088b309da 0x31203cc6c7133e 0x1c344df82d5061e 0xfe2042cafd120a)) (q (w 0x1d943bc85c3037e 0xfc414d871f0b5e 0x127c04288f9158e 0x1bc424e8f9b0946) (w 0x1e443a780790a7a 0x2bf43628905139a 0x38c46188b311a6 0x11c203cc0030c96))) (q (q (w 0x194c29e8d270526 0x24141dc89190e9e 0x2b6c55e8e6f0d8e 0x2c6071808595fa) (w 0x234c4478e7702fa 0x223a062c8f710c2 0x2ce419a836b0bc6 0x14f469384ed11f2)) (q (w 0x2a6c48287f50e9e 0x66e0bb80d302c2 0x1a6a002c0030009 0xc34e41bf8006) (w 0x9fe001850a847b 0xe62144c0030e35 0xc38f42918006 0xa9600186d28543))))) (q (q (q (q (w 0x1b42164c0030e45 0xc347433f8006 0xdce00186928697 0x2c8214dc0030535) (w 0xc04d43778006 0xe660018c788137 0x45a1d5c003098d 0xc2b141178006)) (q (w 0xd36001834c876f 0x362021c0030085 0xc70f40d98006 0xf4e00185028777) (w 0x27a098c0030261 0xc097409f8006 0xf56001847a825f 0x40f20b1c00302c5))) (q (q (w 0xc03b43d98006 0x9b6001826c80ef 0x14021f0c00314e9 0xc29643ef8006) (w 0xe001840c87f3 0xaea206c3550a45 0x3284447441d84c6 0x112e31f8b54886f)) (q (w 0x11da07ccde101f1 0x18fc44d44518c7a 0x11ee34a858688ef 0x22b20c4c63f0311) (w 0x73c15344898a66 0xb5e32182d6854f 0x29a2247c6451411 0x14d440744b99bc2)))) (q (q (q (w 0x33047a78ac4898f 0x160c52a836889b7 0x1c04086910826 0x1e592853507d6) (w 0xfae0718fdb15f9 0x104e5268d451031 0x13a64f180e3191d 0xa275c45320d1)) (q (w 0xd2c15244f785c6 0x13e615d8a2b04d6 0x25b417b8b0913b9 0x79c5d845019402) (w 0x152c1f4854e8a07 0xb7c5b343e98a66 0xb2436f81da8a17 0xc6c026831c8a33))) (q (q (w 0x149e7238380809b 0x1b142c08701193d 0x38c57e84590a53 0x21e2296c26911da) (w 0x3622a5cc13201e 0x88c33c40d980e6 0x36e429e4223868a 0x1c4c39b8755092e)) (q (w 0x5c098454f8e1a 0x25e02480fd012e 0xf0c00b84f107a9 0x3f407d853d0a82) (w 0x12437986b70eaa 0x5dc62582bb15ae 0x4ac001413181a6 0x256c29e8541002e)))))) (q (q (q (q (q (w 0x1a8c3aa80fd02c2 0xe06981770d6e 0x4ac27885ef159d 0x1b941a5829104e2) (w 0x11f405e86ab0d5a 0x3ec1e380190132 0x5e149817701fa 0x13c41e084f9013d)) (q (w 0x14f42a0812b003a 0x24143ac816112b6 0xa4c00b86b30d72 0x1bcc5168655057a) (w 0x34c09880030f0e 0xe3200bc4af02ee 0x5dc4848815025a 0x266016888f102a))) (q (q (w 0x27e07a8537089d 0x24d412082471e09 0x243c29b8def02f6 0x5de0c385371bde) (w 0x2252138c5371982 0x222149c81b02fa 0x22676e871d06da 0x2b5a1c6c2a30215)) (q (w 0x24140b040d381a6 0x34e17180d2878f 0x27aa1eacbcf1945 0x384433482d51df6) (w 0x34a227c1e71756 0x257472c40d384d2 0xb44646447d94ae 0xc0475544af86da)))) (q (q (q (w 0x21a2146c2c7051a 0x243a163c883025a 0x93447381871be2 0x188c30244f9848e) (w 0xa7c302427d84fa 0x127432942ab8556 0x2c00780128ac7 0x8fc0ff86688027)) (q (w 0xa4e14988c88aeb 0x1d322bbc43b084d 0x7c437b40b38166 0x23d40bc8a4c8b0f) (w 0x93429b8fac8b4b 0x1ec40bd88128b63 0xabc6e6417b8b62 0xabe1c486671f82))) (q (q (w 0x17a2d8c63f13ad 0x1d642208afd0226 0x5ec1ab88f31a4e 0x22c454d87f3032a) (w 0x204c016885f01c6 0xeac2f081f480bf 0x2ce434288f10c1a 0x13c4150836b0ec2)) (q (w 0x349c23984ed1dae 0x1d3c1dc84970a7a 0x2af456d8919133e 0x24f409686c7120a) (w 0x2a6c3f9805f10ee 0x217c071817b119e 0x17e4588813005a 0x25436285df03f5))))) (q (q (q (q (w 0x37320fac0e3127a 0x315c61881fb8482 0x17c24e84a511e2 0x1fca02fc5550ade) (w 0x129408d88f11abe 0xd5c76b873b16a2 0xb442f80e302f6 0x22c402f84591026)) (q (w 0xb5457087f28b7f 0x3ea47378ed709ea 0x16fc43b8269025a 0x5ec458805f08b2) (w 0x204c016885f01c6 0x173429a89a080bf 0x1bdc120824f094a 0xa5410e81f10d0e))) (q (q (w 0x295c19082bf066a 0x1b1436387010d42 0x233c41d8afd1cde 0x38c07a837902f6) (w 0x217c43b82691026 0x17322dfc05f005a 0x1a1c11a840f049e 0x1fcc0ca836b02b6)) (q (w 0x204c2df81130232 0xd0c2c3423590ee 0x295c13382bf1d06 0x241438086a10e9e) (w 0x3bc480686c50d8e 0x13b428f87f30232 0x5ec467883b046a 0x204c07180f506f2)))) (q (q (q (w 0x217c43b826900be 0xd042c34235805a 0x295c11182bf1d06 0x1c043c886a10e9e) (w 0x39bc36286c7120a 0x99e13480e315fa 0x1be41a285c10521 0xa62207c2f10dee)) (q (w 0x128c14cc40f052a 0x3a0c29e81f1093e 0x1a843a78dc3057e 0x1b1436389050f22) (w 0x127c616440f84d2 0x28f22c3c4570c26 0x1c37a82bf03ae 0x5ec251853d0eb2))) (q (q (w 0x204c016885f01c6 0x1da2dfc07100be 0xafc29f801d0866 0x1e5c3ca86f50eaa) (w 0x170e12687b08b83 0x1bcc3aa853f0866 0xa640f882bf0867 0x103c60685c10b7e)) (q (w 0x3d413381250252 0x8d4479858706f2 0x204c071887704d2 0x233c0bd802d10be) (w 0x740df42999076 0xd1437a81c1057e 0xb8416c87090eb2 0x30342e082991d06))))))) (q (q (q (q (q (q (w 0x99c0928129081e 0x23cc2c3837901ea 0x38c43b8269046a 0x5ec016885f1026) (w 0x2ca214cc83b119e 0x20ec20782990866 0x3d41bc817b119e 0x9a411a88f30b0e)) (q (w 0xb442f80e310ee 0xea480242999026 0x103e21685390852 0x128c15283e10b85) (w 0x38c0bd88cf1076 0xf86409802d10be 0x15041dc801f1259 0x38c8028cbf0867))) (q (q (w 0x1cf47378cc90092 0x9a459486f30eaa 0x1bcc35183e10a73 0x5ec467883b1652) (w 0x38c43b82690b0e 0x1414409802d10be 0x16fe11a88f30532 0x7c4178828f080d)) (q (w 0xf8436386a1057e 0x233c25283d90dfa 0x9a42c380f506f2 0xb442f80e310ee) (w 0x23cc14c85051026 0xa3e03885bf046a 0x15041d4842d1ae5 0x24144cf874f0932)))) (q (q (q (w 0xf86038817b0d8e 0xdcc12786db0305 0x1bcc15f81f1003a 0x32fc21984988307) (w 0x4a40c1873d0eaa 0xa3c1f08afd024a 0x204c02f80e302f6 0x21dc13488cf1076)) (q (w 0xa64282802d10be 0x60e2df823511e6 0xf6424c83b90a81 0xaba147c505069a) (w 0x12942d888f10482 0x76424c88e3093a 0xb442f80e30046 0x1a7a0ecc1951026))) (q (q (w 0xe6452b83450682 0xafc0f8828f03b2 0x1c04350899f0e9e 0x303436286c7120a) (w 0xa642df82d50306 0x8d447980430fe6 0x233c41d887704d2 0xb442f80e302f6)) (q (w 0x13b474141839026 0xd5409d88f106fa 0xb40bd81951abe 0x5320ecc05f0306) (w 0x7c41788297052a 0x1af40718e6f057e 0x2bf436386a10d8a 0xe240cf87b0846b))))) (q (q (q (q (w 0x5340a5833500ce 0x9ac132823d0176 0x20ec35786fd046a 0x1b1435e80f506f2) (w 0xc3c016885f15fa 0x97c3d8406791e2 0x52e217843111da 0xcbc196813d19b5)) (q (w 0x99405d814d066a 0x8d400a800104c6 0xf6437d86ad00ce 0x127c0a582a10522) (w 0xe1c28484a30de2 0x1d3c0ec87f3198a 0x2bf436289050d7a 0x3d41bc817b119e))) (q (q (w 0x204c016885f01c6 0x60c1ab88f300be 0x303400e82be8003 0x19e07189050dda) (w 0xd5c47983d11dd1 0x18fc2aa40bb8306 0x17c29a80f58d1a 0xdf205dc0bb11e2)) (q (w 0x14243f9819506aa 0x408980bb09da 0xb40c1835711e6 0x8a46cf8dcc8003) (w 0x4ec13d833102b6 0x2ee0ca8b3106aa 0x31c0a5c24703f5 0x14243f9819502b2)))) (q (q (q (w 0x91c6e640c789da 0x1fcc063836706c6 0x7a470d40c78a12 0x1da41278e57029b) (w 0x2ec0638139026a 0x402f85090fe6 0x2fcc0a540bb89da 0x13b405d88f30002)) (q (w 0x23c431e8b248177 0x14d402f40c7894a 0xffc2c988ec8273 0xea4451842911e2) (w 0x1d4c48c8139075a 0x11bc1b9872700e2 0x1ccc22f8475072e 0x7c41d8049000a))) (q (q (w 0x2840008499181a 0x13243ac844115fa 0x1d3c39b849700be 0x38c05d817b0a7a) (w 0x31c409802d10be 0x351c002c05f0002 0x1bd420e84e28093 0x14f465687590c1a)) (q (w 0x21dc069881280bf 0x370c43b40a18226 0x1cfc4798a670dea 0x21145ad84670c1a) (w 0x143ea80d705c6 0x1fca05dc02d10be 0x23cc40987f70a12 0x44c05083570276)))))) (q (q (q (q (q (w 0x14dc05d845309ce 0x75406b82e302f6 0x12407a88f1102e 0xb442f80050faa) (w 0x32b4602874e8143 0x205c05084ed0a7a 0x23c4171804902f6 0x143ea80d701ea)) (q (w 0x14d42aa802d10be 0x2862ed8ee88093 0x21dc3f981130819 0x204c4b98b4515fa) (w 0x1cdc17e83a90b36 0x1743ac874f0882 0x217c0bd866f1a4e 0x22c400287d5005a))) (q (q (w 0x28450188f10092 0x2af421a85c280bb 0x124458817b025a 0x217c00287d501ae) (w 0xd5c43b8813005a 0x284476805d11e6 0x7dc2b983ee80bb 0x3a0c32a83c30032)) (q (w 0x1d3c3bf80fd0f5a 0x1cfc39b86b90dea 0xb8c06b8069155e 0x370c09680b08033) (w 0x3a5400180170de6 0x20ec02e82e31026 0x124458817b119e 0x217c00287d501ae)))) (q (q (q (w 0x146a44049805a 0x3962002c5370092 0x1c54024c685066a 0x150449187590c1a) (w 0x1a6386852080bb 0x192c1598dc30dda 0x2992050c00502f6 0xafa05dc56f079a)) (q (w 0xf547ea40c784d2 0x174c6a440d3819e 0x12745a18d3e81eb 0x1f3478480f51f36) (w 0x52e48987488273 0x236451190291665 0x33c498415b89b2 0x3e9c19e8fa90e8e))) (q (q (w 0x3d120c1c68b025a 0x52c2694195864a 0xbdc6e58ce90226 0x1a2c3338a9705aa) (w 0xb43e388ef0f96 0x33a20a5c191032a 0x67e6e585670f82 0x34941808b150429)) (q (w 0xe740cf828d1f76 0x26043dd8e030c72 0x3c940ca814b0c1a 0x64447787c70306) (w 0x19bc69f849d005a 0x116409c87cd09e6 0xc4a0a5c7bd0f96 0x2a5c5118dcb0482))))) (q (q (q (q (w 0x34fc24e868b0cce 0x2e2c67a8dca833f 0x3ea47928113033e 0x11645a8811b0f76) (w 0x3f5409c87cd09e6 0x7663de87cb0296 0x356419a82d51431 0x1a2c12e85a31a62)) (q (w 0x1f1c4e881c91a7e 0x123424883a10c1a 0x1eec0cf8b8b0c72 0x19bc5a881130236) (w 0x13cc7ea8fa91e4a 0x1ef43e584590272 0x91c0ec814b0f9a 0x173c477414b83b2))) (q (q (w 0x1f3469f814b033f 0x1a2c5118b628297 0x7de0c7863a83b3 0x52c09c87cd0f96) (w 0x16bc2ef83b683f7 0x1c043c8829b0446 0x2a9404a86c507e2 0x1ef47ea812d127a)) (q (w 0x13cc251849f0f9e 0x1f3469e81fb0f86 0x7ee0a581390f96 0x114c3338f7d16a1) (w 0x88e3458b330c46 0x8a62dd824513a1 0x1ef40fb8fd50446 0x1f3427981fb1e4a)))) (q (q (q (w 0x1a2c24e87cb0272 0x67c0a58d3f00aa 0x4e629a87cd1a7e 0x52e16e89171015) (w 0x56e4df861f02b5 0x15620cfc4a70271 0x56c08041f7828e 0x9ec0a5888482b7)) (q (w 0x52e42b849d179a 0x187c1b781f709b1 0x9046f141018202 0x79c4d641f79f82) (w 0x7ee69f849d173a 0xba45df81810a19 0xa24172869f0e96 0x24141f9870d0592))) (q (q (w 0x3542c0890d1f52 0x241419c8a348303 0x2214780890d0302 0x202c06a88bb105e) (w 0xb543b886888303 0x1a2c48686250d8a 0x215c134880b025a 0x12740c0802d0d86)) (q (w 0x116425084ab1a7e 0x4e440580d51152 0x3ddc6514235833e 0x230c2ea89fd137a) (w 0x34fc0fe8e991686 0x282c5a8425d893a 0x65467481131d8e 0x6447808de304ba))))))))) (q (q (q (q (q (q (q (q (w 0x127401681fd03f6 0x35445484591a7e 0x8d443781391016 0x2d0c7d54195833e) (w 0x7ee0e781cb1d32 0xa9438b86570759 0x2d441f5801509f6 0x1fb40ec81131d8e)) (q (w 0x12740fd88c90bf6 0x128425588bb1a7e 0x202c06a88a908b2 0x215c11a886f0272) (w 0x12e20ecc19f032a 0x2cfc19a835d06a6 0x230a0fdc80b0422 0x12743458bd501ea))) (q (q (w 0x6540fd8de31a7e 0x7640cf823510de 0x3c0463281f681eb 0x8d443780f502d2) (w 0x34fc24e868b033e 0x199c14f8cb081eb 0x1a2c5e686230302 0x40416a8b74832b)) (q (w 0x25542054101937e 0x116c08088c9177e 0xb4442818105ca 0x16ec10d88bb0566) (w 0x1c0402a868b032a 0x2434482870d0d8a 0x202c43788a901aa 0x40475388c88303)))) (q (q (q (w 0x2434482870d025a 0x90443788a901aa 0x16ec405818110ae 0x12ac250886f032a) (w 0x127409c819f1152 0x3d469f80550d16 0x90478041018a6a 0x21bc0ca85bb0202)) (q (w 0x34fc02a849d0d16 0x67c25084ab1152 0x40609c853501ea 0x352400a85d70759) (w 0x288c1528ec70e2e 0x1cfc50584fb0936 0x52c11184530cce 0x1a2c5998a010c46))) (q (q (w 0x128425588a91176 0x232409c880b01aa 0x34fc02a810102b6 0x14d407a819f093a) (w 0x34fc02a868b0452 0x16ea00ac53501ea 0x3c045e681018482 0x14d407a8055002a)) (q (w 0x5624e868b1a7e 0x3d649e8dd91ecd 0x1a2c5118bff0ccd 0x5629980148273) (w 0x9fa0a5c1130271 0x30cc45b418187ee 0x98c30685f4832b 0x1f443fc896f16b2))))) (q (q (q (q (w 0x3e04075811309da 0x110454f87710e76 0x206439f873901aa 0xb446388b703c2) (w 0x13b4633419f802a 0x19ca0ecc4590e76 0xea467541f79832 0x2dac39b849903aa)) (q (w 0x10b45a041fb80ca 0xbb40ec8f5c83fb 0x7ee01681fb161e 0x30cc6d487371de9) (w 0x30da10dc2ed002a 0x21b445c8223867a 0x8a600a82ed0436 0x8a411ac065161d))) (q (q (w 0x7ee016801503f6 0xea40ea8d110b1d 0xfe42768a4b092a 0x20143fe868b0ade) (w 0x34844048459005a 0x974111881a84bb 0xb46f5880505da 0x540cf81fb01aa)) (q (w 0xea439f87b483f7 0x3d740ea8ceb1226 0x8d400a82ed03b2 0x2a7a12ec19f005a) (w 0x110435c8199012e 0x22e48048aad0f12 0xbb410d882b1012 0x3a3444a4199802a)))) (q (q (q (w 0xb412e81991106 0x7ec18b819f002a 0x34445e586d68437 0x97603e83170d16) (w 0x7ec10d80cf01aa 0x86e1c9849683f7 0x221422c80d505da 0x67c0fd88a91016)) (q (w 0x67e29a8015005a 0xd5c131810f0261 0x2434089887d12de 0x11043fc87d115fa) (w 0x35c39f8e950e76 0x211c43281e11032 0x67c00a88b711b6 0x370c3768b6a8263))) (q (q (w 0x35ec39b8b6a83c3 0x7547ae8a3b0752 0x7ee34581d910aa 0x7ec11483170331) (w 0x6667ea801518ea 0x4b42798ce7109d 0x200442a8b050e76 0x7ee7ea82e3021e)) (q (w 0x8a644182c71609 0x15840188821002d 0x2c141ca84cf025a 0xc622c873b1f02) (w 0x19cc12fc3f70a71 0x370c37987550bda 0x20ac455885510da 0x381461940318062)))))) (q (q (q (q (q (w 0x2004404880304cb 0x3e0400b40318062 0x220c4128851110e 0x237c00b426b900a) (w 0x36a443382899096 0x25c606428f9f02 0x1ae4284809795fa 0x183c3c487830882)) (q (w 0x20ac42a88b92012 0x28bc7af428f851e 0xd5c14788011012 0x7ec018831704d6) (w 0x67c00a8fd50332 0xe0c02040318262 0x4b4602886f0e1a 0x3d7c7ea82e308ce))) (q (q (w 0x231c42b8459160a 0x5401888a91016 0x1492018c535033e 0x360c6d4873f0082) (w 0x1b417185351152 0x3c040ba80d5005a 0xc404f880b118e 0xd845bf4031802a)) (q (w 0x4c64a78d268083 0x2f419c8fdf01f5 0xb2413786ad063a 0x116c1fb86e50522) (w 0xb9429e83ef08aa 0x1c343a783b9092e 0x2af438086b5133e 0x1b1436389050f0a)))) (q (q (q (w 0xacc43e80eb025a 0xb4449884711b6 0x206445b80d51536 0xac3068b0a817b) (w 0x397405283351736 0x1047e78b7f11fe 0x1fe405e83b100fa 0x22dc40c80d51536)) (q (w 0x2f60168234814b 0xc541ea802b0555 0xb434581f903fe 0x205406a809881d7) (w 0xbb400a8b3501d6 0x26407588b28133 0x2661768015166a 0x34846ef80d50241))) (q (q (w 0x29405e80991eba 0xaa204cc0150062 0xcd43ce40bd85da 0x1f7c27a825d151a) (w 0x10605e807d0082 0x2ab419a8b7f0fbd 0x10483c881b151a 0x1f417680bd1012)) (q (w 0x2940168099046a 0xc52020c0150062 0x9dc01681f903fe 0x10629a80408133) (w 0x268a052c0bd1015 0x354096890d1366 0x230a05ec8bf1016 0x2f446085d301d6))))) (q (q (q (q (w 0xbb4018801510de 0x22a40168885118e 0x231c01880a50082 0x14d40168041110a) (w 0x3f12020c02d1e02 0x219440c80030e26 0x5445b88db108e 0x2f602080a598ea)) (q (w 0x200c00bc149002d 0x213c410887115d6 0x205460980c48333 0xe4276853c833f) (w 0xe600a84af0c0e 0x1f7c27a833b1519 0xea44ed85bb0072 0x206c69082450032))) (q (q (w 0x4c40908801101a 0x1a2c2618199033e 0x5405e8b3506f2 0x1047ea803118ea) (w 0x1ad427b8a8c8033 0xbf438880230632 0x4a40f982bd0576 0x2dac57e86ed0e6e)) (q (w 0x215443681f716da 0x6441588ab1012 0x10463a80151faa 0x114c5394019817a) (w 0xe629e805f0e9e 0x1d842f085710b29 0x115427882a10756 0xee424b853d1a4e)))) (q (q (q (w 0x2af448c899f0e9e 0x4b436389050f0a 0x21544278801121a 0x2f617182ef10b2) (w 0x1b1c04289191d65 0x11c20f9c90d025a 0x3acc537829d0786 0x3ec07e853d1a4e)) (q (w 0x1cdc35c874f0efe 0x35c17e8aaf0e7e 0x3f645a889281f7 0x21440fbc24f191d) (w 0x2fcc5e98d8e83f7 0x41e43ef8a3b13b6 0xea440289e31a42 0x66407d81f309ea))) (q (q (w 0x13b405e81fb0d16 0x66612781b281f7 0xe407d82359106 0x3f5407e80bd03f6) (w 0x640208031002a 0xc38983828033 0x1d5469384ee8007 0x1c4438989190d6a)) (q (w 0xdc1ed8830817b 0x14ac04181e90766 0xde34583610462 0x217401b80bd1f89) (w 0x323c54d85d70fc6 0x5442a880110be 0x3bc7ea803118ea 0x2f60208019014a))))))) (q (q (q (q (q (q (w 0x3ee5b680370f71 0x3ec135c0c513c5 0x2cd41bc8c67099a 0x206a07dc4f509da) (w 0x2db457e426f8512 0x3ec2668d210513 0x13cc27a826f18ce 0x3ee01c84ed062e)) (q (w 0xf4c0b1801f022d 0x1fac5b683b917c6 0x174525803705fa 0x45e455882b09da) (w 0x58e3b581130511 0x6cc7ae81171416 0x2f401c80fb1012 0x1a2c7ea80ef014a))) (q (q (w 0x31d400c8031002a 0x5c40240a58082 0xb8c4128887070a 0x2f612385ba802f) (w 0x13d400b835704dd 0x3f4171803909e6 0xc400a81fb01ae 0x29400c83170082)) (q (w 0x202a00bc0a5046a 0x21bc47d88850242 0x6642b80d71152 0x22a43f68b6d13cd) (w 0x221440581631016 0x23042e988fb1186 0x231c42b82e30032 0x104018868b002e)))) (q (q (q (w 0x661ae8522802f 0x14d400b403185e6 0x3c0201cc09f002f 0x5e00b803911f6) (w 0x2c1201cc2291009 0x2154400884f1bce 0xe601c802d0dce 0x48a00bc533002d)) (q (w 0x10634584f50676 0x183c04d8b651869 0x1e6439b84f308b2 0x125a04fcd270e9e) (w 0x2464350899f0a16 0x36dc5e98fd6814b 0x175c3eb87d30496 0x31d43dd84ed0ba6))) (q (q (w 0x76454d873b05aa 0x1ef43ea87db002a 0x1f2c29985170f9a 0x328a07dc0170a6a) (w 0x1f4c12580d3062a 0x3f542e985d70fae 0x1f1c3ea80fb019e 0x16cc3a840d3802e)) (q (w 0x116407dc4f31a4e 0x1f5400a85350f96 0x145c00b87db0c1e 0x34c3ee85330f9a) (w 0x1f12069c0170f8e 0x43c07781f3006e 0x2a6c3dd80eb0f86 0x1f3406987db002a))))) (q (q (q (q (w 0x1f2c3e385330a2e 0x174c3eb87bd0a6a 0x5c3ea85d70fa6 0x3f5404c89aa806f) (w 0x1f5c3e98037019e 0x5c3ea85d30bae 0x63c7e2403781a6 0x1d642eb87150fa6)) (q (w 0x5429a87cb1a4e 0x1f7406987c70faa 0x1f3201bc017006e 0xde00b80370a66) (w 0x5c01b853311dd 0x174c12787d6806f 0x5c01b80998faa 0xde19a838a802f))) (q (q (w 0x5c069c68b0a01 0x51c096803681d7 0x14f445488bf10de 0x3a2c16a89130eb2) (w 0x1a2c30f823309da 0xffa01bc017002a 0x3f67f68e210c42 0x33da08bcf551b6d)) (q (w 0x36dc05780ed044a 0x118422841219946 0x187c1af8efe8247 0x29620a3c0170d16) (w 0x1a2c34a801101da 0x21b4746887e82c7 0x45e08b83d4831f 0x5c0fdc2f70322)))) (q (q (q (w 0x3d6c7c08f5c844b 0x3594561836d0b2e 0x7b45e28e8b1dfe 0xbdc00a868b0c5a) (w 0x17447ab4229802e 0x8a40c781171eba 0x35400a816305ee 0x2d7208bc0170322)) (q (w 0x21ba0b1c68b0602 0x45c6c188a91e2a 0x5c0b180d5002a 0x3c5c6ef41178a66) (w 0x5409081639eba 0x27ea114c11701aa 0x73c0f3857500e2 0x35411ac06505aa))) (q (q (w 0x35400a822902c6 0x197c3024117822e 0x7142c684530506 0x1c4040842115b2) (w 0x1a2c09081e70aea 0x16ec00b8191002a 0x5c02a868b01a6 0x8a61228f3082c7)) (q (w 0x8cc47582451b69 0x54693853d09da 0x91413a426f802e 0x24a41374275917e) (w 0x9d407b80d5121a 0x1a2c06985bb0452 0x3540b1801700aa 0x54208bc1170a66)))))) (q (q (q (q (q (w 0x1cfc42788690e2a 0x54606a8c331e2e 0x21b416e89931b85 0x3540a8888310aa) (w 0x21c416e800282a3 0x213c43788691042 0x8247884003802a 0x2acc131857b0642)) (q (w 0xaac13e86010c0a 0x1c044cf849708a6 0x4b448686c50d8e 0x1a2c06a80150006) (w 0x86a001c0170c46 0xb7471082ab08a6 0xc44188550366 0x54431180d50d16))) (q (q (w 0xe00b8015022e 0x199c1318e330181 0x125c22982ab0c0a 0x5434586a1133e) (w 0x377a0b1c0170c46 0xe0a10dc0d5121a 0x1b1c10d88551ab6 0xc58781630e22)) (q (w 0x5408b815101aa 0x349c47940038a66 0x174c44688c1006e 0x4b4482874f00f2) (w 0x540d98c8f121a 0x15bc07e84df002e 0x154189868b0b76 0x9141884037802e)))) (q (q (q (w 0xdc305801501ee 0xc34585bb01aa 0x5408b815100aa 0x11a2001c533002e) (w 0xa3401bc01101da 0x1e600b8191044a 0x48208bc3a501d9 0x10542c5421b846a)) (q (w 0x1e406a821a846b 0x3d747c089ac80f3 0xb3c07684c51eb6 0x5434582f704e6) (w 0x1212076c0170322 0xda0eec21503ba 0x64407681dd0602 0x3b2c39d4037802e))) (q (q (w 0x1e406a803681db 0x86e1228e56806f 0x14cc0018079006e 0x122c13c80b8806f) (w 0x29840dc839f0982 0x1e600b8c830272 0x267c2cb8c330365 0x2a7c1d486c70b5a)) (q (w 0x2eec03c81131346 0x37b400b801503aa 0x1a2c4b4803701de 0x1c461d40b98006) (w 0x7544e0882d0b52 0x2e600b80150172 0x13b42798bc71ead 0x547ae89ad0e76))))) (q (q (q (q (w 0xdc6f68003002e 0x9ce12585a884df 0x3d7472b8c3b00e2 0x2e605c801504de) (w 0x73c108822d167d 0x14cc01b80030172 0x26ac08b85ba806f 0x1a2c14080d30322)) (q (w 0x199205cc01700aa 0x4e4511847f1e4e 0x1cfc2208a9f0226 0x188c5998453092e) (w 0x37b400b80150d16 0x3c6c3cd8bee81a7 0x178c1c241178422 0xcb40898fcf066a))) (q (q (w 0x15ec33285fd19d2 0x9be108868b022e 0xea43638e2b0b1d 0x44c13189a3153e) (w 0x9d63458523065a 0x12e41c28a0b151d 0x9bc13a833506ba 0x8440a38c8f1f32)) (q (w 0x34c2dd8313048a 0x5434580b91bda 0x5c01b80550006 0x51e19a8a8e8173) (w 0x3c2137c5590761 0xb743ab40f18ab2 0x3dfc6478113065a 0x8441228cf5045a)))) (q (q (q (w 0x1a2c13780f10b76 0x5c01b80550006 0xe29a85330172 0x1bd44908dc31005) (w 0xb745ad873b0e7e 0x202c0fd88011faa 0x3fb44f1403788b2 0x79c09085750832)) (q (w 0x2e600b828d19a6 0x200416e839316b5 0x202c22c80370172 0x201429985351ae2) (w 0x34840018017002a 0x1cc415240378006 0x58c3a940b9972e 0x3ac40d8fd51a4e))) (q (q (w 0x5434585bb1a36 0x278c00b80551016 0x35c440289e3048a 0xc01b85330a6a) (w 0x3bfa001c5331e02 0x1aa41b583070c5a 0x5c3458f171712 0x30cc39f844106ae)) (q (w 0x9344974037802a 0x3f5401b880b0aae 0x2eea01bc24f005a 0x18ac2f884c10aa6) (w 0xc342cf86650c1a 0x1ce43b8803718ae 0x5434584591866 0xde0168fd5002e)))))))) (q (q (q (q (w 0x5c345830706c9 0x94c7b987a481d7 0x1d3c78b886f10f2 0xdc4f18c330e6e) (w 0x93c0168fd5002a 0x904416403786ae 0xde0758037048e 0x3c60608139109d)) (q (w 0x1e2090c18f10dd 0x75c2ce858f0766 0x355415f86650aa6 0xd4419782631086) (w 0x5c345830701e2 0x30cc39f86f501de 0x1e60168fd5002a 0x48403c847b09b9))) (q (q (w 0x2c0c78b8a9f0226 0x1cfc2208017006e 0xb47ea80151866 0x348c39d40798006) (w 0x44c67a40ef9016 0x3c5c54f80790242 0x30cc39f844101de 0xdc0168fd5002a)) (q (w 0xde00181990006 0x34c2e98c130335 0x165c4f188fb000a 0x545e68bd10182) (w 0xdc001802d002e 0x34e00288c080f3 0xc34580790201 0x1e600b803700aa)))) (q (q (q (w 0x3c65e885970365 0x3c42dd82450365 0x1a2c01b805500f2 0xde29a8003002e) (w 0x1e645f80ed115d 0x3f5403c824f1405 0xc075802d002a 0x93c6674079806e)) (q (w 0xdc00180790482 0x93c2d340798a6a 0x1545e68bd107ae 0x1a2c02a8101002e) (w 0x1e401b8003002e 0x3ee201bc5330a6a 0x3e46f7824104b2 0x5a400180170b9e))) (q (q (w 0x1f72001c533006e 0x1cec27684f3188e 0x1a2c6ba82251faa 0x5400187cb002e) (w 0x1f745f087ba806f 0x26c27684f309ea 0xdc2cb87d70ba6 0x1f2c2b787bf002e)) (w 0x1bc0150006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,869278848440418401),(1,14966521881),(2,12952879201),(3,1794187),(4,131956496031856),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,67706487500997273905659937),(10,14966521945),(11,16644825240),(12,6899861498672421486706),(16,8486502173637977514081),(18,1139547611097399488),(19,136351992594552),(21,1728663),(22,1581239),(23,1085490667579572320),(24,8375664074963968802930),(27,571995703807884853820405850144),(28,4564081958898269513283227036680217),(29,7822311287950268309643),(30,9335047882586253582369),(32,303562280426482317781604067737259405975578),(33,309515236545769524621889232925),(34,69288159443515199456957103638206169105),(35,708176664100139236426242064415),(36,792358098703735967643838373920),(38,1414163272303001611),(41,15100993650),(42,1121518917392867442),(43,116012235710610),(45,127005874872384),(46,42041297796421577053251128640680681504),(47,337595002674914151487986246419818100293654),(48,14228750536),(49,131956093378672),(50,15503646784),(51,15237258330353533444103),(52,15201234115009589362720),(53,1135043460572610649),(54,12214255649),(59,1254459670602641915910),(61,139103321718937),(62,12550856839),(66,1349350269887736214376938461898709597021224982),(68,626464158510085019016205443105),(70,1135012671697158205),(71,131956832157786),(72,1108009763550158962),(74,309514329630138465305336471574),(75,26127463994133958726140585226959919910185334939670),(76,12953255960),(77,2332739578539458082276755523256352),(78,8228090130621636223126),(79,2535600816706494325583344736419872),(80,299616250035522572343992311830),(81,842266599142613106),(82,127243907144467898371072022),(86,29318849468124207614500886),(88,164715609117155299606559870837244823855130),(89,72543850833281343355224119),(91,284745856257174233466464870422),(92,6936866365004294652354585824919622),(93,1139543211977146471),(94,9076779975098819248242),(96,14564114486),(97,123709957578905),(98,337599988720117791765793691190697962758170),(99,11437499272096353927190),(101,1112509519048122522),(102,534854175943384603354314457224),(104,15533207915303583359031),(105,15033966698),(108,117570065252510226595323919),(115,1085489570215706822),(119,5111721883148521127208052100153366),(120,75264155648663553724792922),(122,309521584070549408215887773727),(123,126458468343898),(125,2535588437306138365268743164674080),(126,9187564043223495450738),(127,1035950522392551538),(128,9076779975098819215474),(129,9003029044096224927858),(132,7859263322892843270280),(135,1116998272919207993),(136,139103322218696),(138,15101231313),(139,842268249215254642),(142,1441218405574451232),(144,5111721883151140672952911658221590),(145,1121520566727778418),(151,143611321533501596293037899782),(152,309514329630174497402702463008),(156,9187482970184066965658),(161,15385107038258567012407),(162,4237620758467613838740568924691081802153418784),(163,6973306159609506439200),(165,9187482970184066965531),(166,127006076387463),(167,36572404390318331136303118),(168,4422040718792915483331486751645721),(169,1121520014421336178),(171,136904298930380),(173,76473745573595479367024754),(175,1117016414861107254),(187,106112536551457),(189,7114334241),(191,85772108693537),(192,307039356319764441765715181596),(193,37055942372974816685754161670769606687),(194,85766269313054),(195,85771571437601),(196,136905372786904),(197,83572547919905),(198,1085491219953025224),(199,5111707018196643172749319422083094),(200,1499271),(202,103372308143962051557654550),(203,86745039725303814443991066),(207,337599989247485222024770203625208102477912),(208,15100747921),(210,4694644454641154232316379653527020616353906742),(212,98416425296006),(216,32040223802813787805122570),(217,16107913306),(218,194620672491619),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(223,1823976541990764550),(224,14905419600110310195234),(225,123709622419609),(226,95117554827398),(227,99515601338502),(230,1013430326775996573),(232,8486502175290533290081),(233,4464621025926280831008),(234,1859699),(236,42039289823015535177171087803289960470),(237,1324114368224616454),(238,75263860361141838255915180),(240,2454456307898109295531083870445590),(241,11584848044704326213661),(242,123709823385745),(245,309512515282083774287235506198),(246,1139547609419407541),(249,164715609056293214607369159134857245483030),(250,20771540473457102832123529650650742815),(251,12953501750),(252,1085494516138827890),(254,596758430023418982762189094944),(258,1135012671898730676),(259,123709554950301),(263,20771459326486016481161409988053434394),(265,9335156013512968044752),(266,1121499123901980838),(268,102266125508746),(269,1884333),(271,123709823656089),(272,9335169526511208890573),(273,309521584070535900715809177632),(275,842272646657949843),(276,126456320860218),(277,1139537714419048656),(279,1139534413333717165),(280,1139513520599122034),(281,1139547609687761010),(282,9076843046387209347187),(286,1841990940500246534),(298,139103321661585),(299,571996912733754027289753829440),(301,9335174024612338540658),(302,1004405533522968606),(303,1282428977981055136910863553870498332892463135),(304,1135044011469996236),(306,34759975017691210471366678),(307,11419263970625660083261361244372781987365931663384),(309,41210936123061253877660362694176997402),(310,143617366974359995321851920390),(312,9664471073),(313,132503232151694),(315,100617462112370),(317,102816485367922),(319,307039356319764441765379637276),(320,102816619585650),(321,100617327632498),(322,1098981675721973874),(323,837769598330101906),(325,819754100241612915),(329,1135030264285593633),(338,1747451636638908488),(339,66498631651092862805975184),(341,1108000969470681202),(348,11437499272096421175334),(353,65588468875090589756153878),(354,9335174029560409325768),(355,8043645209524696244251),(357,136903761952921),(360,139103053611165),(361,12483747975),(363,75264524642104469267742834),(380,135804518867086),(381,1013431426153185422),(382,1540284403572727833),(415,1769969634775760968),(419,36574286084315190376415263),(420,123617277192009961460531234),(421,1751918947952836614),(422,15053106169082507141192),(427,16980123835),(436,120410080493710),(440,36573585126059736060846112),(441,1769933346462318598),(442,8228072115122340020338),(443,36272091640008665385730100),(445,19647258430258388293386262),(450,1004408280489803840),(453,19647258430245742634549270),(454,65288783476259050132545686),(455,18136064199188913963876374),(456,188590712355583382149785844061628555981555139892437024),(465,74962293182700511552995526),(467,6936818037214623776902),(472,1017933375104016498),(477,14351832620417824284678),(483,1860004240370647062),(484,139103321989273),(486,139103657795805),(487,9335092953221707653274),(489,15052993577442286829597),(490,127005875413142),(494,9335174030110500823154),(497,12765628834200420605963),(498,135255433986217),(500,123709756735648),(501,3025581310300999901210),(503,14315123814493904920648),(506,8523418181985845526698),(509,1013431976445870237),(511,16174973137),(513,1121523866068074662),(514,111611974123661),(516,126456388042891),(517,94905288935630121780789279),(519,36888957269950662928503186135892549654),(521,614085966415816465601960083486),(523,9335065933273478987933),(525,105563317993505),(527,842273747646120104),(539,1080969471202172961),(541,14228791441),(542,1121520017105748125),(544,3547423),(548,9335174030110903509197),(549,1121528813870399654),(550,9113705002738891890841),(551,40878446567573616239414646694746513434),(552,1121520566325100658),(558,284756435243629658348332335110),(560,120410819158130),(562,120410684416114),(565,8043622688235273388188),(566,8043591158639566749851),(571,9187564043223227007144),(574,299616248522722925113529073690),(576,12886179873),(577,98967590625448),(580,123709823844564),(583,8338910206652945940594),(585,1121523313359126711),(599,1139543210299138205),(600,139104932905062),(601,1085491220153868441),(603,123157450194977),(611,75264524637605818181222600),(613,131956831862838),(619,15033770017),(621,8892330548208060342303),(623,16107651130),(624,1017936123883069554),(625,1117026862100791410),(628,16107618327),(629,7784841281318064218126),(636,1008912429671522337),(641,1121528813870047413),(647,123709890977992),(648,123709756645491),(652,252569994259103259348777099270),(653,9335169526510470668403),(657,846779545558401138),(659,34759015660898587941011482),(660,47688224791941319975341748846529298454),(661,1139527816330846322),(662,4868063064938717061584215869743130),(663,16644882552),(664,123709756219537),(669,76473745587110128620609650),(674,819754099772031030),(675,1035951623917617313),(677,4868318102952823195198354429837343),(679,794824608684570260364052398102),(684,1884387),(685,9335169526510873321587),(686,68312389427989571186147442),(689,1693472765024043064),(692,871585956698595177194806755360),(693,123709890822301),(694,1139544860841803964),(698,101716906524814),(699,999915679065972878),(703,4243165518152600174618),(704,27506087995559712257204246),(722,74960485185565614680776737),(723,1080992019110232232),(724,98967590600846),(725,1117024664621220008),(733,9076779967951456764018),(739,1099004767882682482),(740,139101979648157),(741,8855504620655008465011),(744,309519770017737199617038344214),(753,2398346975798534291481),(764,126035128903319903525101618),(766,134705409581170),(767,1013430323420307610),(769,8523395681581840605326),(770,1108019662846050418),(771,1139531664151781490),(772,1099002567986659442),(773,9335174024063052259442),(780,1035951069798948953),(782,4125806661722910743014263376384913609589063714),(783,139104933027954),(784,136905641074802),(785,136905640812658),(786,67706560945638417969184794),(787,139104664068210),(788,134704470073458),(793,1135043461982658675),(794,9335169526508390031475),(798,16712130674),(803,869298094256513184),(804,1117028512710443123),(808,36574286156377732552253472),(814,76473745654662473696542925),(817,5050929130654935304139999012110488),(820,12080996520),(824,849264650346164774728439889952),(826,1445724207648178236),(830,74962403822613863385702514),(831,8458373909005213131386417303740447),(832,6899906535768945041547),(842,98967590600871),(843,14315123789751604543522),(848,3449143),(849,3514655),(850,3547451),(851,1139547611030061170),(852,837768498281513018),(856,10201391128),(860,3547417),(861,9187564038827596390553),(863,132503702003891),(864,916151800548384049514617913360),(865,123158255566881),(868,9150593972441799458873),(869,85766269313052),(870,1292599620019126304),(871,2398342459004633096206),(874,950361788171845811),(875,747677811485392926),(880,5050916748228279694518374927663136),(881,10201473048),(883,123707273224246),(884,1441187618577784864),(885,1581086),(886,3383607),(888,29319845686869884500394006),(890,3547447),(895,3383611),(896,3416379),(898,37781108803955435071840278),(900,14020088512500852293692),(901,309521584070576445756839034909),(906,3547457),(912,80273610948638),(914,139104395993248),(916,76471457997162163891142791),(917,7084391982655930638369),(918,32040223946946570214768650),(919,284758249185828961997027688479),(923,3383639),(925,34760196396652087828807702),(926,3514711),(928,3383643),(929,1139542659670909042),(930,104878779481598907503796255),(934,1080944184179867760),(938,3514721),(941,1116972981198831736),(947,65590940846900451891003414),(948,80273610948714),(951,9298023790046486437952),(952,3416435),(953,135805324181705),(957,123709823656081),(958,869298093652418713),(966,76171477306276165937881288),(968,3416445),(972,3383667),(973,842271545871089778),(975,134704335569011),(983,8486367044206531452959),(1000,9298276029017134923869),(1008,139102919434355),(1023,11806208973589243494429),(1035,15503966322),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1046,981883686357368922),(1048,9335137985368885264541),(1049,1085495068377948360),(1052,1085469776858677306),(1054,869297544567799922),(1056,8043627195683594010775),(1060,126458535739597),(1062,9334894774494520754291),(1069,16174710963),(1073,1139534415481421978),(1085,1085491220154237070),(1092,76171514199764863985188979),(1105,16711925874),(1122,126035128862779262621941786),(1125,37783396492990289057120288),(1126,9187564039927511089312),(1130,12080783502),(1131,1116978477548183583),(1132,9335151504413232103592),(1134,136904298733725),(1136,131954281717904),(1143,1008911879848075288),(1146,9150449851753615007760),(1149,15033966688),(1150,11807051219845809373214),(1152,2398342472750273388573),(1154,3383583),(1156,2398328948755641090070),(1157,157784281153568),(1158,10551947470165694996502),(1160,122059549655185),(1161,238048629948448),(1164,3449209),(1165,3088705),(1166,8043627195683057139855),(1167,8264979067335235330075),(1171,8486484160886587252763),(1174,2028471242300489109506482273075206),(1176,8681480432176133911903036615426074),(1178,106115020071065),(1179,119860392173706),(1180,846779546565165170),(1181,8855419025868775497821),(1182,10551947470167238508575),(1183,86441775180659589822996511),(1184,8855301932278463569979),(1185,122059749908495),(1186,96722109214379864847237176),(1187,4989928379744481791789851662876703),(1189,16108011627),(1190,10551947470165694996494),(1193,1013431975237787790),(1199,8154325639884241059904),(1201,127558852821175),(1202,14899667058),(1203,842273746773524594),(1205,309521584070576447957808676896),(1207,1139513522008596634),(1208,15200626076826783178769),(1210,9335169523761758765171),(1211,37783396492986988710068253),(1212,707150362641645626),(1215,2580767),(1216,37783211917454912755327005),(1217,1139537714419007696),(1218,132503232151723),(1219,1441187618644811805),(1224,36574286084320138514333728),(1225,170978420654112),(1227,9187564043225643262066),(1228,2810167),(1231,3449175),(1233,3246942226541063651350),(1236,100065961238662),(1237,127005875388566),(1238,15436873824),(1239,1117015865104736310),(1240,36574249231378682063618077),(1242,32039338462675541940060166),(1248,136904701657257),(1251,103366643826827),(1252,1139547610090455154),(1253,2015457),(1254,3416411),(1257,9298280537558256320614),(1258,1558308699163549722),(1262,119861331779730),(1265,1966110),(1266,1112516116586635318),(1267,10551947467966671740957),(1269,127005875323022),(1270,12765709912188456771610),(1271,1035947768780996691),(1274,8486340029205837258813),(1275,52177188911502288994206700416757366843),(1276,102815478431883),(1279,8265123215508995563547),(1282,1035930179346415643),(1285,1135030266030686301),(1288,1040453573673074823),(1289,72846488539946320995639462),(1290,35063091929821754662772762),(1291,999918977332396170),(1292,37783211921949166198521888),(1294,3039543),(1296,138554371571901),(1297,102816753819802),(1299,571983612040409045366091284506),(1300,999918978003992774),(1303,1135043453391888414),(1304,37222278560237887437003879249375002760),(1305,455612715245090992391564951686),(1306,226503757889568),(1308,13651153631026661179442),(1309,4990044759108075033841701747089430),(1310,102265722617994),(1311,684613670927802423),(1312,2398346977998295793690),(1314,8191345281052122964082),(1316,9529810983),(1318,1116998272918429726),(1319,5111783788616877406275515687633011),(1320,139100838338653),(1323,11585073225236054728730),(1325,1085489569477017735),(1326,132506252296327),(1327,869295895300276381),(1328,842273196212314227),(1330,132506252443864),(1333,10200997911),(1334,1108018014988288201),(1339,9003029042994028437618),(1346,132506252296390),(1347,9150598492535645274264),(1351,3579082729848245288992),(1353,842274297670320242),(1354,1135039612819472588),(1356,1860102650486775839),(1357,3579078226246335963158),(1359,1288047087694594073),(1361,1107986125795041427),(1362,27808651491856696322809878),(1365,16926990841650492131688462),(1366,4612122915974116999197),(1367,3579064711052024610838),(1369,1121530463204991160),(1371,1441218405574377497),(1372,1135039612819579088),(1373,134702725243050),(1374,29319698112917294823981078),(1375,29319698112917294823981070),(1376,10551803340134145040406),(1378,105563586428961),(1379,12765709902292852490266),(1380,11409891470),(1381,122059750596747),(1382,1562802403186245664),(1383,29319845736440270149648410),(1386,103366643761299),(1388,3246996269736592064526),(1389,3246942239185514520602),(1390,8523400165387373060246),(1391,869297544769020057),(1394,76473708756653131980701811),(1395,1004418178309595250),(1397,67707889516590671866576951),(1399,544755278406032920444406988938),(1400,1139544862318362829),(1401,1544764912113598486),(1402,1035949974046195912),(1403,9150593986733705986141),(1404,1013431976714698841),(1406,1288059732145463322),(1414,135255434215559),(1415,15436611648),(1416,1121530463808970968),(1417,96718677800160054364004384),(1419,1139547610090717298),(1422,12765561280205473407007),(1425,36574286156395326617550880),(1428,1396146674501828639),(1429,1035951072483262497),(1430,981868291314892833),(1431,10551947455322220896270),(1433,1121511768487010418),(1434,36574175444400737622622240),(1435,1121528814205984976),(1438,1013431975707648145),(1439,6936818044912748806259),(1440,596758433233301074223644999712),(1441,139104932995288),(1443,9298280541963484373200),(1444,1139542659738017906),(1445,626472622171535567917967384691),(1446,37783396492986989851140125),(1447,16711999710),(1448,27808651527870649867649046),(1449,1035949974046179467),(1452,1139544860908806301),(1454,9076635854963142369395),(1455,15503966391),(1456,1017933924591100018),(1461,1855549571292463129),(1462,1292599617871151129),(1464,1288114707726852118),(1468,8523413677836462268531),(1469,12765709898993713274909),(1470,846779544820039794),(1473,1558357077675171922),(1475,1108013067185963177),(1478,981886983817388059),(1480,111838699131638170830815282),(1481,132506990485703),(1484,37783211944481459865616416),(1486,1121515066753458342),(1487,1819510327235371014),(1488,9187564043225642999922),(1489,6899902032168378056819),(1490,103366643654795),(1492,74961702850859156133642392),(1494,1134992872366907422),(1495,1135039612752363721),(1500,6936818046562150465651),(1501,136904701657289),(1503,11806479192865622130720),(1505,1441220604597854240),(1506,1139547610493149365),(1512,1121523863517569138),(1514,1121531563320475817),(1515,37782510945687009954848800),(1517,5050916748228279694518374927654944),(1522,702640713820807199),(1526,1121530463204868210),(1527,102816283992234),(1531,8486502192885001748684),(1532,8043622690984656339058),(1534,73752518646206061589266546),(1537,12619041175976855355464),(1539,1085494518689120457),(1542,1288059732145463310),(1545,8855419042361449373723),(1546,1135039612819472587),(1548,194068164837408),(1551,1585333595798110240),(1553,86748618551282849632485398),(1556,1108013067185471623),(1557,70126220937816629493055603),(1559,1121523315305160857),(1560,1121515066619011186),(1561,1540294300586934294),(1563,309521584070535900715876286496),(1564,123709823844512),(1568,122060422193353),(1569,1103504516534673574),(1570,9187591041181961060522),(1580,1139543211977171160),(1584,16711925943),(1585,1950127362490720288),(1587,5131994359914411224210022936608790),(1590,37782510941183410327478304),(1592,846779546565034118),(1593,563003285641371677),(1594,1116992773347090489),(1595,12214657078),(1597,114859759342597481028821024),(1598,4611978784841578840090),(1601,102816485294234),(1602,76472675504793974727721098),(1603,15436529718),(1604,29319808829438021958082586),(1606,9335137989766931775669),(1607,16107618358),(1609,1085456031352553616),(1611,41377211416037469320923458104017076246),(1612,57491443557272825640143496269403340806),(1617,127005942538390),(1618,80273879416966),(1619,1441187618846122001),(1623,1117015867520663641),(1625,1135039612148326542),(1627,66497856869814173953056908),(1628,128108541304966),(1629,126458401448070),(1631,1540279456575709215),(1632,123158188392481),(1636,2066283061724913590286),(1637,131953610022966),(1638,999918977332633742),(1640,4243165518152600207430),(1641,98967590600734),(1642,37783211921949165929889821),(1643,4543794599349140874029354768793736),(1644,34760196392146835175874586),(1645,102815814008966),(1646,76471457992662962175631414),(1648,864790096045736000),(1652,102816283992218),(1653,127008761233591),(1654,102816753819818),(1655,1042415336883305605417190965270),(1656,120409074057355),(1658,12550774938),(1660,8265123232005697019962),(1661,6715317457704702402614),(1665,1139544862250991788),(1668,1112516666813104294),(1671,16174710814),(1672,12282290206),(1674,1103484724587069579),(1675,1135039612752502985),(1677,1139547611097038878),(1679,3579082729848245256224),(1680,1884190),(1683,12987070831177367224352),(1684,63169953157563434016129046),(1685,127008761110697),(1688,37222846517228019213326997614924824720),(1689,15101149329),(1691,4243165518151660650518),(1692,1116992773347287094),(1693,1117024664621293736),(1695,136354475475033),(1696,102266192576654),(1700,123155503726681),(1704,9335151504415446753448),(1706,4243192539750364233750),(1707,999918977533722762),(1714,123159866613912),(1715,136905372827849),(1717,549708248927772505289469345818),(1718,74962477695182193261084838),(1720,14966013982),(1722,1121531562716274869),(1723,9799065630),(1724,1121523862846480534),(1725,12618554831199376441414),(1728,1116991675178483832),(1731,1135039612819472525),(1734,981890281547448353),(1736,9150666051479267631272),(1740,9150404784419448447030),(1741,8043694750228364476572),(1743,869297543762387097),(1744,1292599617871339552),(1748,37783396492986988106031126),(1751,139100637536349),(1752,8043483027159472398353),(1753,9150693078025170075814),(1755,127005942538418),(1761,11437499272096421175318),(1764,1139513522210095258),(1765,810742502202212376),(1766,98967590600810),(1767,1004403333560213654),(1768,103366643785875),(1774,106394770266968805148852256),(1775,15436562490),(1777,1008905284121591904),(1780,86445058993852977741291542),(1785,1035926881885814886),(1787,1396146674501730335),(1791,131956428595296),(1792,16107962464),(1797,1035911484024561697),(1798,132506185105441),(1800,74355800923858063028699251),(1802,123617129618052973334986786),(1804,131956428636193),(1806,71633467020638500919140384),(1808,1121530463808970936),(1809,15436283928),(1815,4462635249165735560861499163648144),(1816,126458938482893),(1820,8560329705974868345030),(1822,9150449853955188408377),(1823,13651113095330942828587),(1824,139102986346675),(1828,15237573608169932406810),(1830,213862125977699),(1831,2398328948755641090062),(1832,1107989424464371878),(1835,1966310),(1836,11806461178467179749408),(1837,9150404801458388541468),(1838,9298276025712023183453),(1840,126453636219014),(1842,16107405340),(1844,131956831649820),(1847,2066283061724913590298),(1848,11409891467),(1849,126456722890785),(1850,1950088877368926234),(1851,9150666030035837517881),(1853,131954281111616),(1857,1585333595798208544),(1858,1080969473349779489),(1862,37783175050993312446283798),(1864,9335174020214291865753),(1866,3579078226247946592285),(1868,9335061411529963667552),(1869,1765467133854670854),(1870,1540340481685938264),(1881,206716307021912),(1882,1121528813870317752),(1883,981884780364947479),(1885,119857237680263),(1889,9335174032859279827128),(1890,1187870),(1891,8264983604474263158880),(1895,851283145185796126),(1897,1080962878159519856),(1899,1135026959979126877),(1912,10551974491763392094230),(1914,124528657263935275810693152),(1918,8043627195683594010770),(1920,123158188458017),(1926,1008911876761067551),(1928,98417700552850),(1931,34759975017691208860557334),(1932,9298140900131283918875),(1934,139104597442748),(1936,86446239585456102966550550),(1940,29319808829438023770046493),(1942,3025581310302207918102),(1949,1004403334365520010),(1950,126456051843095),(1952,136354877866097),(1953,136355549855864),(1954,842273747645841542),(1955,16643981425),(1956,16644964472),(1958,131956832206944),(1961,36574249208860683188756511),(1963,16913318012),(1964,1135030259722166361),(1965,15436316700),(1966,15436824666),(1967,4464634546622512422937),(1971,111830250545370408986042423),(1974,1117024664016519257),(1975,1117015865373171770),(1977,12987016787981636984849),(1980,16107700288),(1983,131956831944768),(1984,34760196392146835175874582),(1985,9335052420824926757018),(1989,9187564042676491477209),(1993,65288783368158364753363089),(1995,12765664862996902928415),(1996,15503540359),(2006,123158188081185),(2007,702619822093230107),(2008,105563586494497),(2026,12215058455),(2027,1139531664017686696),(2034,10551803340134145040398),(2038,1121528813870252205),(2043,103371201222221288081719318),(2050,34759864256161974921388054),(2051,1121528813870391469),(2053,8228072115124017766550),(2054,34758794281953104350142493),(2055,34758794281953104350142490),(2056,170979964272662),(2057,1932107468168167494),(2058,1558308699096301594),(2060,1139543208419590174),(2062,1121530462130856089),(2065,1139540460647653546),(2072,9113727521837480018120),(2074,27506087995559712257204238),(2075,999920627271442630),(2081,136355549880529),(2090,8855279414832968810608),(2091,34759864256161974921388057),(2092,309519768837001462063827255318),(2093,1000285777286429109445917474850),(2104,1884329),(2108,1135030266030170142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92c6e582351fd9 0xc00b868b0b2e 0x3ae37187d680f3 0x23bc3e6803700f2) (w 0x35e47ea40378006 0xda03cc017019e 0xde0018e230a6a 0x265c23f82c10c09)) (q (w 0x10541ff858d0c42 0x372c07e8fed0626 0x5c2cb80030d16 0xfb41d7842481db) (w 0x3426083ff00e2 0x114c4ee847f15b2 0x1e47108d650556 0x1ef407686231742))) (q (q (w 0xc47780150d16 0x5c2cb803700aa 0xc711800301d6 0x14cc00180990a6a) (w 0x76c0df86dc8007 0x5667a85a8801b 0x247c45440178272 0x1e67b78120806f)) (q (w 0x394406789f90d06 0x19a41ea8f3b1886 0x10846b689eb0bca 0x7544b18ceb0406) (w 0x14d4001868b03ce 0x38c0ec81208133 0x21f44348e3d109e 0x2d42075c86d1ede)))) (q (q (q (w 0x3b6089813315ee 0x1fe472e811b16a1 0x9e407682271b92 0x9c1088cdb1b02) (w 0x32bc25280e308b2 0xe9a076c535135e 0x1cfc72d844116e2 0x3e661981d91536)) (q (w 0x44c0998cfb159d 0xe3207ec2791b92 0x271c5d28ced0356 0x3f440f8cdb04a2) (w 0x3b41ad80f9019e 0x75458680eb0496 0x214443280030d16 0x14d442a84590182))) (q (q (w 0x366407d40f98132 0x219c07c8cdc81f7 0x215442f845901f6 0x14d4075824b01da) (w 0x26434581d5161a 0x267c052819481f3 0x29846428c8281fb 0x58429e811309da)) (q (w 0x4861ad86c70ea6 0x3f64cf80fd1fed 0x58e64182270371 0x1d4c29e81211416) (w 0x1b1c0b0811314c2 0x1c400ac015032b 0x1b1c0b08c0d0226 0x3b407c80e301fa))))) (q (q (q (q (w 0x1a2c0ea8b0d0496 0x3e629a809901d6 0x6667b684a51e8d 0x44c0ef8cf50d29) (w 0x1b1c0ca81611b66 0x323c274819901fa 0x75458680eb01f2 0x26629a868b0132)) (q (w 0x8243418c7d00d5 0x113c4f58c431ca2 0x258c67585e50842 0xc5c0f3806503aa) (w 0x14d4657812d0d16 0x3e6038857481d7 0x1cfa075c0eb0331 0x3c5c24c88b918c6))) (q (q (w 0x310c72880cf0d06 0x108412285a907aa 0x33ac5bc85e50752 0x79c29a81d512c6) (w 0x36420cdc68b062e 0x66c0ecc1d516f2 0x3ae18b806501d6 0x4b446d83ef16a1)) (q (w 0x129425180e308b2 0x1b1a0cdc9af195e 0x9a422c893d19de 0x26bc65780e303b7) (w 0x7ee3458a6c83bf 0x3ec3f184af10cd 0x215442f84591e52 0x251425788b881f7)))) (q (q (q (w 0x220c38882df1626 0x38c78b80fd116e 0x151207dc31701f6 0x9144164203848a) (w 0x3ec10180e31e2e 0x75412581df03f6 0x3ee04c80eb0a6a 0x6ca101c1d31165)) (q (w 0x3ec0cc84e91e2e 0x26629a809901d6 0x21bc01b8c7d1191 0x310c72882170d06) (w 0x179410486691e76 0x108469588c313d6 0x23044b18ceb0ba6 0xc34581e703aa))) (q (q (w 0x13b45a840378a6a 0x3a642578c8d13fe 0x29840b140eb9152 0x183c4c087ed1d8e) (w 0x22a422c80eb1192 0xbe017885701c6 0xbc43781df1e2d 0x174c461824b03f6)) (q (w 0x38c0ea88c1161a 0x22a4442803710ae 0x14d43458099118e 0x6cc16184de805f) (w 0x38440678503173a 0xc0c0f38ca3042a 0xde29a80030d16 0x2660608189191d)))))) (q (q (q (q (q (w 0x3a440898ed716a1 0x2d42075c0030272 0x2cfc76b835d1f5e 0x3ac6e68211109a) (w 0x24ec5a840eb88b2 0x335a07dc11320aa 0xfc1ae80af0152 0x3b4c03f8dd119d2)) (q (w 0x298409c80170e9a 0x137c07585d301f6 0x2c345dd85350312 0x38c0ea89c10d16) (w 0xbc01b84590132 0x65443f40178006 0x2cdc16584770b8a 0xc0ea89c11fda))) (q (q (w 0x5426f40fb893a 0x1504089842d01f6 0x1c4220874f02c2 0x1cfc39b899f09e6) (w 0x1274619873b15b2 0x2c3429a8459002e 0x38c0ea89c10d16 0x5601780370132)) (q (w 0x6541d4899f1af5 0x62423b8585093a 0x21b40d982450b2e 0x1a2c5868535002a) (w 0x26407181d51382 0x30aa00ac02f006e 0xea46ba8adb0226 0x9142c2849d1bc6)))) (q (q (q (w 0x174c46185970312 0x26400a886f1182 0x7544e080370d16 0x76c0d94015805e) (w 0x5e0ea8c8f09d2 0x38c1348af31af5 0x75c24e80c10752 0x165c22581890b0a)) (q (w 0xdc0ea8015002e 0x5629a868b005e 0x79c12e80e90dad 0x1d4a017c8030006) (w 0xea4741858501a2 0xde34589b109ea 0x71c04cc133044d 0x3b3c1228ba519a6))) (q (q (w 0xbc40080370fbe 0x1a2c5868d711006 0xbe0ea89e30496 0x343c63684af1035) (w 0x7ec0178f290fbe 0x206425281d513c6 0x35c422c880b100a 0xc0c249402f802a)) (q (w 0x394027812e806f 0x33446398bdb01ba 0x41e440d80ef0afe 0x16141ff865d0752) (w 0x12d406082cb1066 0x6242cb8d11093a 0x7544f18bbb0896 0x20144058d71005e))))) (q (q (q (q (w 0x1a2c29a80150ffa 0x94470c40158006 0x546608fad0ba6 0xbe07180c6802b) (w 0x27c5cc833d1049 0x2d72027c4a50c1e 0x27e001868b05fe 0x31e2528f411ed9)) (q (w 0x20645268b351029 0x38c78b40d1900a 0x3be7eb900a81bb 0x13cc8058fd711d5) (w 0x3c5c56780cf09da 0x3ee0968df30006 0x7b44e984f30305 0x127425288e90cd6))) (q (q (w 0x21d46f982f501f6 0x204444588af13de 0x3ba07dc0030d16 0x3c5c7ab84ed019e) (w 0xc252804f159e 0x13e09684591b9a 0x3d747ab8ed70305 0x12bc79487f281df)) (q (w 0x2f1401285a1093a 0x116402788f101de 0x34846ef8f5d1b9a 0x5407d85d7161e) (w 0x91429a809f0bb6 0x2aea027c015135a 0x85c013409f8372 0x345404f40ef8eb6)))) (q (q (q (w 0xc0c35d901d03ba 0x3a424e84a501de 0x3d6a04fc003013a 0x3e0410b8e710d02) (w 0x3a404f8f5d1cc2 0x64429a809d019e 0x13c4d682450006 0x38c63b404f802a)) (q (w 0x14ba04ecd211e7a 0x12742528f57004a 0x348404e8f170ba2 0x546ef85351eba) (w 0x27e00a89ad009e 0x13cc6f9814b16a1 0x940758f570bae 0x1274252852f0d76))) (q (q (w 0x26b404f8003048a 0x3d7422c809d1a42 0x3ae02780150a6a 0x1c47ab812104e5) (w 0x30cc56c84f3133e 0x27422c80eb0e76 0x26b429a8f5d1a42 0x54027809f048a)) (q (w 0x39ca027c0151cae 0x2caa04fc04f002a 0x94446140eb8bae 0x3be45f8cc10baa) (w 0x5600a804f013e 0x22e4433893d10fd 0x27e1b98e9a809f 0x1f8a07dc56b0aa1))))))) (q (q (q (q (q (q (w 0xcf45a6847d0dce 0x5629980148243 0x44009412f849e 0x93412384b70482) (w 0xb400b84de8027 0x323a00bc12f002a 0xb473280ed1d2a 0xb466540ed802a)) (q (w 0x44c24e81388297 0x52c0718b510e76 0xc000845901da 0xd5c50581b3002a) (w 0x90400a4001802a 0x6000846a81db 0x2b7c1aa84831771 0xb40018001126a))) (q (q (w 0x5c0768247002a 0x7543458b0d025e 0x13e429a801511f6 0x14cc00a800311f6) (w 0x54375812f1cae 0xbd413b82cc8003 0x4001868b03ce 0x3a5424e8c30802b)) (q (w 0x213c57587e510fa 0x4001886f10da 0xcec27a8a8e802f 0x7ca076c7e3135e) (w 0x38c72d87f9094a 0x4e619d8380825f 0x2bf4482870d025e 0x3b65c6800101da)))) (q (q (q (w 0xc18486231c41 0xb7c480412f8002 0x52e42a87eb116e 0x215c36489010fd9) (w 0x232076c14b01da 0x1c341c083350d4e 0x4bc0608afd120a 0x5400b80ed1862)) (q (w 0x45c683850006 0x328c07c8b2e8297 0x2a6c3ac80cf0882 0x79c43e8f6f1d06) (w 0x7e426f40f990de 0x33e43f280f90606 0x3e6001800110da 0xbfc0b1c2450b75))) (q (q (w 0x4001868b03f2 0x65646d872c8307 0x3db402885b9085e 0x1bc4252849f0946) (w 0x33c54d838f154a 0x399419d84f5144e 0x60c07c8b8d070a 0xf1a0edc0010296)) (q (w 0xe04513870d019e 0x6ca0eec7ed0676 0x3e40c181dd03b6 0x41c28b8d0296) (w 0x19a41418f1081f3 0x3e418180551b6e 0x52c000800303ce 0x213c575887c81f3))))) (q (q (q (q (w 0x41c281db81da 0x34a47f641dd81f2 0x213c67c84df01c6 0x39920efcb8d10de) (w 0x2bf4482870d0272 0x16ec0ef8245191e 0x52c07c81dd00aa 0x2e3400083850d16)) (q (w 0x24140468a3481f3 0xac30281610c4e 0x1a2c1ba8277019e 0xae5c680010006) (w 0x2a6c35480cf1b9d 0x21b43f28f6f0452 0x58a09cc00310de 0x52e000868b0496))) (q (q (w 0x115425280510329 0x2a941c783bf07e2 0x13d43788b511536 0x1a8c252804680a3) (w 0x14406789310082 0x252c047833b0d16 0x52c7a68b8d1cd2 0x86c2dd40418272)) (q (w 0x104028c055008f 0xae000868b0056 0x30c431185590205 0xc00b80ed0083) (w 0x41c280f90056 0x3e401581da802f 0x5c0288001070a 0x5e000868b01f2)))) (q (q (q (w 0x71414180e91355 0x16ec1698d410102 0xc0f380150002 0x3c74464402b8d16) (w 0x268c63e83350332 0x251c2fe83a9025a 0x34ac1f281b30412 0x33c0748db71e22)) (q (w 0x137c0158add05fe 0x1a2c0f380650002 0xae00180150306 0x328c2dd81a91a81) (w 0xc0c0c880551b6e 0x1a2c0f380150056 0x123a015c0030002 0x43458aa30ab2))) (q (q (w 0x52c72b40518006 0x3a0a015c02b00a2 0x430384ed1832 0x17c54c874e80a3) (w 0x21fc2798d2700bf 0x38c43e800100a2 0x3b660c8d2680cb 0x19407cc2451071)) (q (w 0x38f47b781d3033e 0x21bc427886910fa 0x19600080170056 0x16341ef823b0849) (w 0xebc21f8599163a 0x1a2c30384af09da 0xcf433f41398002 0x273409c806b02c3)))))) (q (q (q (q (q (w 0x1a2c4d7893f0d8a 0x13b456641958002 0x67e00086070272 0x6a647f87d117ad) (w 0x1d442208161009d 0x586000868b0eb2 0x21607182df0109 0x76e693886711be)) (q (w 0x6540cf81a902c2 0x22520cac12d0002 0x24140cf874f1a4e 0x2144449893d094a) (w 0xdb45a44195832a 0x74c2b4419f8002 0x66406281a902c2 0x24f20eec12d0002))) (q (q (w 0x214444984f30d9a 0x67c0ee81df912a 0x4e40cf4195832a 0x7ac36288c9139a) (w 0x215c36480e3127a 0x1b1209cc195110a 0x1ac49f833d0cfe 0x656000868b135e)) (q (w 0x5840ca81db0351 0x5860ef812d0002 0x174c47881d31119 0x52c6478199018a) (w 0x65609c812d0002 0x4e40ca814b1c01 0x19600b802b00ca 0x15041dc80231259)))) (q (q (q (w 0x1d5424c8cbf057a 0x19c428281290dda 0xdc41c5870d0e26 0x4e616f833d1626) (w 0x4e445c80510295 0x32bc0e982df1166 0x215475b886d116e 0x220c41588ab1152)) (q (w 0x146015801700ca 0x430386270b8d 0x32fc2668e8280cb 0x2c4489873f0eb2) (w 0x21c443e8e3d1ede 0x4437884f10d2 0x17540e988e88163 0x31c06284cb1efe))) (q (q (w 0x5c0b080650296 0x2c409680510002 0x368449e40518056 0x1444428857118e) (w 0x602028c02b0162 0x150474183b908e6 0x1cfc3ac8499197e 0x32bc16f81391226)) (q (w 0x215475b886d116e 0x220c41588ab1152 0xac00b814900a2 0x137c09780f880a3) (w 0x4020800280cb 0x10411485ba8083 0x19400080550d16 0x1a2c097816280cb))))) (q (q (q (q (w 0x28f2058c00100aa 0x23840c9807f0076 0x40c55985790af6 0x30c43118309096a) (w 0xee00180010162 0x172416882cb04b5 0x31600080030466 0x3e647c85d311e5)) (q (w 0xd041bb81f5111d 0xefc24f83f1067a 0x2546938ac70cfe 0x27343a780f909e6) (w 0x38c49e86c5120a 0x192c000868b191e 0x38040d98095825a 0x2c401d85bb018a))) (q (q (w 0x14403280550d16 0x5e00080170056 0x3da01dc0010c15 0x91401d8f4d012a) (w 0x19400b80410b76 0x1a2c015805100aa 0x174c21b40178002 0x944786802b9bfe)) (q (w 0x169a00bc0171982 0xc2425e866504a2 0xc3458c310c46 0x104a01dc00100aa) (w 0x202c402833b09ea 0x181c2768d1e8083 0x4c440d80410fbe 0x20140008015149a)))) (q (q (q (w 0x1064058819094a 0x342028c18313c5 0x202402080510296 0x202c40c84a51006) (w 0x10600b8d21002e 0x5c0208ec51981 0x5c05889e28083 0x31b440d40518082)) (q (w 0x12f433285a72032 0x30c43118309093a 0x2024001868b039e 0x19600080550c96) (w 0x194669824513c5 0x200c405880500a2 0x40208055002e 0xec1218cd280cb))) (q (q (w 0x1540328cc100a2 0x5e00080170082 0x6cc47d81991d29 0x24d41278e65191e) (w 0xee00b802d0006 0x1fec47f8f591d29 0x93c00b404190ce 0x66474a81b280a3)) (q (w 0x2f2032cc8f1cca 0x4345803b0482 0xee00b86eb002e 0x30447d8e951cc9) (w 0x461880f1093a 0x1a2c080802d0006 0xec00080550162 0x24d40804095802e)))))))) (q (q (q (q (q (q (q (w 0x2f600080030d16 0x30c45e884bd0b4d 0x25402882410b76 0xec02a80bd0d16) (w 0x1bac00180170002 0x2040dc4017802e 0x259c2ba83f501d2 0xec4140807d1526)) (q (w 0x400181e7002a 0x189c33e8d50802b 0xee00084e106b6 0xec028c24508d5) (w 0x65c4f3407d8496 0x1fe4478834f0236 0x26bc252806b1032 0x396a04aca0b195e))) (q (q (w 0xdfc229804116f6 0x120419a8ae70826 0x6aa020c001070a 0x12fc085810d0116) (w 0xa1431483ff175e 0x148c77e8841014e 0x1f45fc827b0496 0x22e0018001002e)) (q (w 0x104c2298cbf10a9 0x22c19a8ae70082 0x1d3c38a87370e82 0x5404a853d0eb2) (w 0x1f450583850902 0x92c02880170002 0x1944f14041802e 0x28ca028c017002a)))) (q (q (q (w 0x1fc46a40658356 0x106020805080fb 0x135440c8e750e91 0x22e65789af094a) (w 0x246426a864f116d 0x14f43a787530e82 0x3924433408b8116 0x193c16f877f10aa)) (q (w 0x22c3e884a51682 0xfb402b84e30c1a 0x1644660842507be 0x163412885e50bd2) (w 0x44c1d9808303d2 0x95c0188ba516fa 0x9ec04c803b06b2 0x5c00a868b09c2))) (q (q (w 0x58c000824b0082 0xee000868b0496 0x34ec2d589370849 0xecc04181e90b1a) (w 0x72c1ac8ba516fa 0x2df202bc0010d16 0x16ec108835d1f32 0x15c000868b0117)) (q (w 0x1a2c1d983e4812b 0x220c1018854818b 0x3141188f490722 0x15c04a807d1982) (w 0x400a80410076 0xc4270403b802e 0xa12018c0010396 0x12744ee8a0b028e))))) (q (q (q (q (w 0x2ccc61886230e86 0x2c41c28481002e 0x106001803b0002 0x56c30f88d90a75) (w 0x2fba02bc00100aa 0x45f6807d8bfa 0x1f455940c58422 0x1d6438a838305aa)) (q (w 0x15ec062849d0a7a 0x3e641c28481022e 0x15434585bb0422 0x10402b8a0b0002) (w 0x114202bc0170076 0xc07980cd0212 0x244051407d8002 0x40a048c0010d16))) (q (q (w 0xfc03e8a310cc2 0x84404880f30356 0x402a868b0b76 0x2eec12180170006) (w 0x16ec1088f9900ae 0x5c01b868b0082 0x401d80550006 0x2644ee8c30806f)) (q (w 0x10600080031666 0x1a2c00b80370116 0xde000803b00aa 0x24e201dc00101fd) (w 0x15e1088001045a 0x33d41168dd10281 0x1a2c2dd80570812 0x15e00b803b0002)))) (q (q (q (w 0xdc01d868b008d 0xdc8388001002e 0x1a2c00c85ba806f 0x2c470040198002) (w 0x5444283830d92 0x24143868037002e 0x22a43f6848113ce 0x5c00a88571016)) (q (w 0x3304484403b806e 0x44c364809504a2 0x38c44280310082 0x202c00b801510ae) (w 0x3e6200ac03b006e 0x646f18ec70422 0xec01b8017002a 0x541258e00802b))) (q (q (w 0x5601b89ad006e 0x2ff4127862300a1 0x6600a80170002 0x16ec02a824b00a1) (w 0x4120868b0032 0x367c05e4001802a 0x447d40038006 0x600b80150006)) (q (w 0xc000824700ad 0x28ea000c017002a 0x14d400040038752 0x3acc46d40018a66) (w 0x5e0008964802b 0x295a00cc00116bd 0x224c43288ff067a 0xde00088168063)))))) (q (q (q (q (q (w 0x108a01dc33d08f9 0xf7c216899f1d3a 0x253481a8abf0d8e 0x1060008459025a) (w 0x37a2023c0010d19 0x1c441c140518966 0x38c43e8f6f014a 0x1b1c02887c480ab)) (q (w 0x260c24e80a502a2 0x38f407180550886 0x64434887d109e 0x38c29440518002) (w 0x2194478893f04d2 0x116409688c71126 0x9a416f862480ab 0x10a202bc9af094a))) (q (q (w 0x416a03ec0011ad6 0x6fc1c0811d0672 0x1e8c3ac80730e2a 0x1f42168447183e) (w 0x36c070804100e2 0x3c5c42b8859103a 0x1164096805701ba 0x24625280dc8117)) (q (w 0x1540458851110a 0x127406e80c080ab 0x14402a84431306 0x12cc03c40518032) (w 0x38c4c087c50fca 0x21fc30784591ebe 0x144434887d109e 0x24f202ac0010032)))) (q (q (q (w 0x219401887070d46 0xb7c7374031825a 0x22c090886704d2 0x225203cc459025a) (w 0xc403c885101ea 0x146028801900aa 0x15600090371451 0x205a03cc4a51d29)) (q (w 0xe2a028c00100a2 0x219a045cb8d011a 0x237c03588c9010a 0x38c0f5406b91fe) (w 0x22c25987dc810b 0x241416f80e316d6 0x447f804f10ce 0x2f0c48d864e809f))) (q (q (w 0x387430785eb0b22 0x2ca2045c60f067a 0x220c45b82df1326 0x21b400c885504d2) (w 0x146000881700a2 0x14404ac25109b5 0x39dc2a540518002 0x2c600c805110c2)) (q (w 0x21f471e8b3510dd 0x36448640bd9ede 0x18743bb8441129a 0x39ba062c2690d2e) (w 0xce419b80c505b6 0x9a4096856f0a4e 0x1cbc726819a818b 0x9a4463845901ba))))) (q (q (q (q (w 0x174c2b780cd90ca 0x36600c80b1017a 0x36c27887411931 0x26c3a7807500e6) (w 0x26bc60f80411e2e 0x1b2447a881d086a 0x2f4096856f05be 0x1e8c0e987aa8083)) (q (w 0x38c7b988568137 0x24143aa890d00ae 0x26c1c1870d0e26 0x10605e812d0082) (w 0x10ec3f180c91f25 0x3c5c03e8f29019e 0x1b2406089af08b2 0x4b416a82df18ea))) (q (q (w 0x37459a88568137 0x10403f809b00ae 0x174c05e812d01b2 0x2152020c0190162) (w 0x22dc45988a903a6 0x10600c80510082 0x211c46d85d30189 0x39ba02bc86510fa)) (q (w 0x15c3db8255021e 0xc409682690cde 0x27a018c87d10ca 0x49c24d80230952) (w 0x38c6fb8cbf0256 0x1bb439b845915fa 0x15bc1c1870d120a 0xc44278e3d1042)))) (q (q (q (w 0x15e00c80410162 0x405427e80db1369 0x24143a08045121a 0x1d4039870d0e1e) (w 0x1f8c19d86cf194e 0xb7c47a881d0dce 0x26e2e9812d0062 0x11480a84fd1369)) (q (w 0x1c3438780db0e82 0x261c1c5807500e6 0x1e8c3f1833b0d9e 0x403c096881d0dce) (w 0x11609685d30136 0x48469c825510cd 0xea422c807d07d6 0x114222807f12a6))) (q (q (w 0x2c40188057025a 0xc600080410032 0x1c343768eb71b85 0x215416f88550706) (w 0x64018886d116e 0x230c2e98fac8063 0x106018805102fa 0x1f12022c05103b1)) (q (w 0x1b0202bc7a50342 0x169403d8dc3143a 0x1b413481690836 0x12741d780fa80e7) (w 0x111403f807d0852 0x1b2c02b812d00e6 0x1164022806d01c6 0x5d40b7817902d2))))))) (q (q (q (q (q (q (w 0x15e00080410062 0x15c6c681a10f95 0xc601881750082 0x39bc362864d0285) (w 0x10613480dd127a 0xb1c441805b10a2 0x324044405790d2 0x13cc21385770526)) (q (w 0x3c04660888500fe 0x1d72039c00109da 0x1bd40da8b291c2a 0x174c3bb83450e5e) (w 0x22543078f67142a 0x1cc699841b00f6 0x1d147a9901507be 0x1164022806d04d2))) (q (q (w 0x223c02b81690902 0x220c16388691126 0x15bc0188825110e 0xd32018c03700a2) (w 0x46034045847a 0x25ac1b8886680a3 0x38c82c4057894a 0x29203ac8c900e7)) (q (w 0x1cc3fd407b81c6 0x1f9a039c7e31cb6 0x132428a895f0e0a 0x3a0c437407d8a6e) (w 0x20ec022408990fa 0x166471c4045919e 0x118c1ff8061079e 0x26e00081351f06)))) (q (q (q (w 0x86404d8f990eb5 0x1c0ea851b048a 0x6fc5cf802e813f 0x1c3409486ed00ce) (w 0x29613483810a4e 0x211c16d8527024a 0x416447f833d10ca 0x2b43fc809f11fe)) (q (w 0x231c432826901c6 0xc400c856f10fa 0x194c19a8a50813f 0x1d4c3c48e590112) (w 0x3dbc03d89130e22 0x194c48987888113 0x22443f860f0163 0x647b7884f1c7a))) (q (q (w 0x3e6440f4089813e 0x18d43f182190136 0x1c0ea83350676 0x6c7f240bd8a36) (w 0x24140e081bf1de2 0x2904386820b041a 0x26c3f181190702 0xbac003881f0126)) (q (w 0xb7c40e885905ce 0xb7c42f80bd029a 0x6404480070d92 0xc428d81d5013e) (w 0x217c07180a08037 0x17bc60140a19182 0x9fc19f81e30e4e 0x3a0c60f83c107ee))))) (q (q (q (q (w 0x1cdc48c87550caa 0x1c4438986110dfe 0x2f41bf89910e1a 0x19bc264856f10b2) (w 0x103c60f40bd894a 0x33243a980711d06 0x32613480e300f6 0x2f600084a5017a)) (q (w 0x3e0c386879f0091 0x44c376851f0136 0x40343128b290fda 0x2f4000885704d2) (w 0x64044851b0036 0x6e0ea809f0062 0x2c8c3a983bd0349 0x22c2168c1f155e))) (q (q (w 0x126252860f0bb6 0x22c21f824b007d 0x33c086810b0326 0x15bc40f80bf0092) (w 0xcf402b80c1000e 0x1294433870b0fc6 0x31d436482df029a 0x64044800705aa)) (q (w 0xfe00d809f0062 0x129411180c910cd 0x1d442b40498002 0x22400d803f0092) (w 0x1d3200dc019013e 0xb7c05085d300c6 0x323c26f814d1e92 0xc400380190036)))) (q (q (q (w 0x5f46ff8e0d0037 0xf4a00dc01b1f5a 0x295c74183431c2a 0x24141dc87010e9e) (w 0x3bc456d8abd0d8a 0x38c2528119201a 0x12628d809a807f 0x99c3a780670775)) (q (w 0x1ba033c2690a7a 0x5740ac8193048a 0xd1434b806709da 0x4d42528007066a) (w 0x2fc17182d905c2 0x2094443803f0fce 0x7c1e0845c80cf 0x307c65f84990252))) (q (q (w 0x14143278afd181a 0x1e0436287510e72 0x129413485f912d6 0x13aa03ac60f01c6) (w 0x109c27283a900e2 0xf9c21c851d01ce 0x43a044c0010742 0x1f9c09a808900ce)) (q (w 0x20944438893007e 0x183c03a834710a2 0xfc3f38049112a 0x9a40a68827094a) (w 0x1c0ea805b10a2 0x21a444388250062 0x6c442888d1126 0x6c4468e7b1c1a)))))) (q (q (q (q (q (w 0x3a0a00dc001102e 0xfe07184a500be 0x1f1403d8711156d 0x250c664405b90fa) (w 0x16c134805fa00a 0x12740e1810f01c6 0x110c28d8c590182 0x400c801b0062)) (q (w 0x1a2033c4df00b7 0x370c05986ed0ba6 0x38c7a482df029a 0x1c02d8067191e) (w 0x16e00d80190062 0x19e000807f0c05 0x16e000805b102d 0x1b1c3e286b9012d))) (q (q (w 0x1ec07184b30f12 0x183c046834f0ca6 0x21f471e887f186e 0x30424e84c91042) (w 0x16c68b850f14ca 0x400c801b0062 0x1d6071837a80d3 0x46456d4097821e)) (q (w 0xf9c21180730752 0x110c04680970386 0x3040348269093a 0x16c68b850f14ca) (w 0x400c801b0062 0x1bb477a88fe80e7 0x43c07182bb20b2 0x1a413480730966)))) (q (q (q (w 0x345c2878a650182 0x6402d801b0062 0x6464740698002 0x1a426f407380d2) (w 0x39dc16f8f46812f 0x26c82c80f88137 0x1a403980e3012e 0x16e01b805b0032)) (q (w 0x70c08780e300bd 0x110c28d8c59093a 0x16c428886904d2 0x4018801b0032) (w 0x17e02d888d1cf6 0x43c06580032009 0x12cc0448061093a 0x38c0ea8d1714ca))) (q (q (w 0x1f9c09a8e7b0002 0x209c071807d0e0a 0x9a402f8895029a 0x21a401880070036) (w 0x16c428888d1126 0x106a001c0370032 0x40b480c303ca 0x17e240851500b7)) (q (w 0xe018801b0006 0xc297401b9bbe 0x400181d10063 0x1a600189ad190e) (w 0xc01880911eb9 0xc4d6801b00d2 0x1ce00081d080d3 0x1f664382df0141))))) (q (q (q (q (w 0x1c043b88e3f0641 0x25c3878382812f 0x27d428f86850c1a 0xb7c134847d066a) (w 0x129463340978bae 0x3e0c28f845301c6 0x175c04b8113140a 0x1cc64382df00fa)) (q (w 0x6c03480310006 0x1a600189ad0002 0x3d5a03ec2df1c9d 0x112034c00300d2) (w 0x4941e280df0bf2 0x416450c870f0252 0x2c4c01d86510446 0x1cc643826905be))) (q (q (w 0x1a419e80310c1e 0xc4d680031bbe 0x1fc425987d28077 0x218a022c6b10002) (w 0x4b424b8f5d08a6 0x2a7c06a87370226 0x299424e8b6b16da 0x70c7118069879a)) (q (w 0xf342218a650442 0xc401d80031bbe 0xc72b80031eae 0x26e3868bc2812f) (w 0x22a04fc67506fd 0x13b4221800115f2 0x2f0c38787910cee 0x12ca045c33d0c1e)))) (q (q (q (w 0x22c6ef40a18002 0x25c01d80030062 0x2c3a018c0031cae 0x21ea018c0310006) (w 0x110c65980010f1a 0xb7c0f9403b8002 0x3d74643809d094a 0xc400d8017135a)) (q (w 0xfb42a3408b8006 0x3104110854d16a6 0x22c1e6844314ca 0x27d2045c0010006) (w 0x9aa04bc9410baa 0x14bc7a680c703a6 0x4b400184cb0062 0x158c24440bd8036))) (q (q (w 0x2464342852b0c1a 0xe2c3638335012e 0x2f41e680e315fa 0x23c265812d05be) (w 0x6c29780170116 0x1aa045c0030062 0x13c00b88b91e32 0x23ac2ea88f9002e)) (q (w 0x13e00180310116 0x138a035c1130a9d 0x194c14384530c1a 0x1e24522860718ce) (w 0x240448984ed1eb6 0xb7c04e84a5007e 0xfe0008073190e 0x1a448081c30089))))))))) (q (q (q (q (q (q (q (q (w 0x321c62c82df1c62 0x14bc01f8017135a 0xc402780030036 0xc7ab80031cae) (w 0x1cc1b88c86807f 0x14bc7ae89ad09e6 0x6c01f833d0006 0x2534482809a808b)) (q (w 0x1147ae803b00e2 0xc00d803f0cde 0x132c16f8084809f 0x23c7a1804500a6) (w 0x6c0188003009e 0x1ac1c54045807e 0x2c4c16f84a5013a 0x14bc4d68073190e))) (q (q (w 0x6c01f833d0006 0x321a027c001008a 0x20c7308b61029e 0x14bc01d800700e2) (w 0xc4001804f0ab2 0x6c01f833d0cde 0x2c3c0018e57008a 0xc077401b8006)) (q (w 0x382a018c01b02fa 0x1f5a01fc7af0342 0x136a022c41b04a2 0x3a12027c0010342) (w 0x1754022804f0342 0x5d40018031007e 0x2547bf40318036 0x4001801b0062)))) (q (q (q (w 0x18fc5ea82d68037 0x188c1848ab28063 0x1163158060807f 0x3182027c001169d) (w 0x3040c440538002 0x1ae2e9883a80d3 0x32039c0011145 0x17fa006c1f1035e)) (q (w 0x3415f4085833a 0x361348dc3024a 0x7da045c1a307d1 0xfdc28c408f805a) (w 0x14f422b83b90046 0x2b6400a84990a82 0x541278198802b 0x1d3c01781f10a6e))) (q (q (w 0x241448c86a1133e 0x15bc6068cc90d8e 0x8e047826901c6 0x534652824f00c5) (w 0x1c400380050ba6 0x345c0c640058046 0x215c0608c8f18b2 0x28fc4784023805a)) (q (w 0x53412780b2811f 0x1444226808f0ba6 0x2560ea80070b1e 0x299404785d30165) (w 0x1264287849d043e 0x2541d483b3075e 0x1a844cf802f03ae 0x1c6068cc90d8e))))) (q (q (q (q (w 0x23ec011826901c6 0x214732408f800a 0x12641d484290886 0x75c01786f30e7a) (w 0x2bf45608113147a 0x23ec01180e3000e 0x252042c00100e2 0x370c24c81d70752)) (q (w 0x1b1c350899f005e 0x23ec01180e3010a 0x1eea042c08f000a 0x1a8c56087f9095a) (w 0x28f40eb802f0de6 0x127404583e9033a 0x23ec0478071010a 0x1401180e3000e))) (q (q (w 0x93c26f4005806e 0x7c400a4005800a 0x1a844cf874f005e 0x2aac36389051232) (w 0x5613480e3181a 0x1dc37987551ee5 0x360928129001a 0x7400f9011057d)) (q (w 0x7e0168c8e803b 0x8e459809111ed 0x20ac611800d15f9 0x5406e8071003a) (w 0x36000826901c6 0x3465784a50199 0xb400f80230ba6 0x36002856f0a6e)))) (q (q (q (w 0x93439b89710f49 0x213c4368459197e 0x347b78879005a 0x93c01b8537000a) (w 0x2d341e48866801b 0xe43f184590f86 0x219442b885502be 0x560168379109e)) (q (w 0x137c7a4812d0081 0x1400680150366 0x2d3c0008817049e 0x3b0c24440058002) (w 0x174c0318ca4801b 0x5340bb817b00fe 0x56002800711f6 0x1f5200ec1350bfd))) (q (q (w 0x39945f2816b0a62 0x2cc2e98769003a 0xb40368169029a 0x560028015000e) (w 0xbea00ec0130009 0x7e03f877b088a 0x1ea4061816d1cc9 0x30a011c001165a)) (q (w 0x16dc0d840398002 0x12c0f88295043a 0x370c52b83211f2e 0x1bd435289cd02ce) (w 0x1cfc39c855f0882 0x12743b38c331aaa 0x4b4036826901c6 0x40b483fa8083)))))) (q (q (q (q (q (w 0x13b47a988d68097 0x5a40208c390096 0x1f92036c02d00da 0x5cc0b687c50186) (w 0x8a03bc0010f4a 0x7c03b801500da 0x8e002801d02d2 0x1b63d488dd1b61)) (q (w 0xf40bf830f149d 0x1b40208c390096 0x7c03b80230c7e 0xb40b48015003a) (w 0x2302002c24f000a 0x1440b401582f6 0x38ba002ce570002 0x297c1b18a8705f2))) (q (q (w 0x40b480c307f6 0x161278004803b 0x2c5a011c14d0e99 0x152201ec9c90daa) (w 0x421440418002 0x1b6000854c8097 0x10aa03bc00109c9 0x421340858002)) (q (w 0x23e00089108117 0x2bd2048c0011595 0x459e40958002 0x26e00089f6812f) (w 0x28a205ec0011881 0x452240bf8002 0x31e0008a5a8187 0x355a064c0011421)))) (q (q (q (w 0x45d440cd8002 0x860008020819f 0x2fda06ac0010745 0x450b40d98002) (w 0x39e00088cc81bf 0x21ea074c0011999 0x426d40ef8002 0x6000841681e3)) (q (w 0x131c02085a11571 0x199a079c4431f16 0x278a022c59d008a 0x307a002c24f000a) (w 0x2e207ac4a503fa 0x264438684790e6e 0x2e616f8e5906e2 0x60b480010901))) (q (q (w 0x120405082510315 0x15942af85f281ef 0x106c04b8fb081f7 0x600084bb02ae) (w 0x12040b4843d00b5 0xea41ef8084812f 0x59424d84d100e2 0x1d3c22087370e82)) (q (w 0x174444140ff8eb2 0x25fc2054101910a 0x38c0804103927a 0x1e3c0a24101900a) (w 0x1c1c37f87550e1a 0xb7406b90588213 0x43e07187048217 0x206440584a501a1))))) (q (q (q (q (w 0x45e4cc82bc81a3 0x19aa08cc6e90c39 0x11631f82cb008a 0x11da08ec4f317b5) (w 0xb2c75a8c2f0612 0x4960028f788243 0xb12047c3df011d 0x74c46041278fc2)) (q (w 0xc4f141298ba6 0x462001ce57000a 0xcdc19c87710e1a 0x2ca403a86ef0dda) (w 0x23c3d8411984d2 0x6cc22c80c50b02 0x278c325866f0fc2 0x49426f800309d2))) (q (q (w 0x20ec46782b31cae 0x1143ea408f8ba6 0x46416a808f05ba 0x15bc2e988cf1076) (w 0x137c001864b0cde 0x1164f18e57024a 0x49c0d98c130a59 0x230c0568e6505a2)) (q (w 0x2eec4f184e9008a 0x137c134800303aa 0x23e1598e57024a 0x31616e80d704c9) (w 0x37416a849d0019 0x44400381b30a96 0x2eec4f180450166 0xc0ea863f161a)))) (q (q (q (w 0x360478e5709be 0x6c0be80011c01 0x494006800513c6 0x1da404980a4801b) (w 0x1d416d806b0ba6 0x8a022c269067a 0x1f52011c00700c6 0x114011406b8072)) (q (w 0x2c3408181b3000e 0x7544f1801b0c7e 0x3407c8e570ade 0x147bc84df04d2) (w 0x8e0158014801b 0x8c4f180970035 0x200a006c00d000a 0x2012015c0050036))) (q (q (w 0x395a022c0050036 0xa92006c00d006e 0x1741a586550782 0x141c23c811f1232) (w 0x264438880e509da 0x1ffc05b837108fa 0x24c02487df0676 0x34003814d0e42)) (q (w 0x129440687fd149a 0x6c40c804503aa 0x126159802b000a 0xea421685c5017d) (w 0x1d546bd854101ea 0xe0c38687130e6e 0x12941288cc10092 0x202c52688191a42))))))) (q (q (q (q (q (q (w 0x114002801b0566 0x3f540f04049801a 0x2d042e281c30f7a 0x34842218983093a) (w 0x124015800d008a 0x6c40c82b3149a 0x5a4392405d800a 0x126024800d00ba)) (q (w 0x1400d80371a41 0xb5471040498092 0x11dc0eb862d0572 0x9140ea89c10806) (w 0x9a4594405d8b2e 0x14f412f8540811f 0x377c04786f30eaa 0x2d0c24e883b119e))) (q (q (w 0x12425885d700e6 0x1241228d1b001a 0x37468d408f801a 0x1f5416587e11162) (w 0x1274039808f05ba 0x26b46ef85d71686 0x9140028b0f0962 0xbf2047c049001a)) (q (w 0x21bc3e280d7022e 0x1bcc80987ca8127 0x15b4049805d20ae 0x12741e582d50612) (w 0x18b46ba8b111c42 0x2e1c0eb83a908ee 0x9140ea84030b0a 0x3402485970c7e)))) (q (q (q (w 0x23e047803700bb 0x12ec7ae80c50fa9 0x175c05d849d1f16 0x1458784b11bbe) (w 0x24e0478049001a 0xf744e48e410079 0x3415985590126 0x198a01ec08f0092)) (q (w 0x165c22481570242 0x14047803d0c7e 0x12400682450566 0x542eb84b0807b) (w 0x2047c03d0092 0x12401e808f000a 0x5a4392805c8003 0xf60068001007a))) (q (q (w 0x1261cd883315e1 0x6000803d006d 0xf6002801b1a41 0x3d5c159809d20b1) (w 0x377c0028b0f0002 0x1c34376802e80bb 0x1c4524408f9786 0x241437f81650636)) (q (w 0x2f0c047870d056e 0x1746908269067a 0x147ab8b0f1bbe 0x3c4690405d8002) (w 0x34002825100ba 0xffc424826080bb 0x40068123011f 0x24e01e805d0ab2))))) (q (q (q (q (w 0x424096820f063d 0x176c0498f5d1dae 0x377c0008f57067a 0x17431e8005161e) (w 0x243204ec00d007a 0x1b142058bbf056a 0x13cc46281090e1e 0x175c0498f5d124e)) (q (w 0x47ab833d013a 0x18f40028b0f1bbe 0x3732049c05d007a 0x92c3ea8153048a) (w 0x54c1228df2813b 0x178c04e85d70fa6 0x3cc1258f5d025a 0x3d5c19e8093135a))) (q (q (w 0x145878ddf0002 0x348402e803d001a 0x9c404b89ac80bb 0x1401e825100ba) (w 0x284562405d801a 0xff4254892c8127 0x1c241118a39013e 0x3ec0d788190c1e)) (q (w 0x1e4415c8a57009a 0x39437686ff0f32 0x2efc82c870d0e1e 0xcf413480050036) (w 0x4159881b149a 0xac02280050036 0x140068e0d009b 0x6c000881a812f)))) (q (q (q (w 0x35dc025409d800a 0x13b405c80c30752 0x14f421683f70782 0x20243ef86550a82) (w 0x4c455689190eaa 0x2efc25287110e26 0x293440c880d1016 0x25c002801b0566)) (q (w 0x114015809d067a 0xae002800d1c1a 0x116026803700b9 0x6c00680f71009) (w 0xae022802b000a 0x2a54022c41100ed 0x4d4796808908a6 0x6dc1d488890fce))) (q (q (w 0x2eec021800703ae 0x4042258b0d0b0a 0x165c31f81d504d2 0x221444a8887104a) (w 0x30a2021c80501c6 0x10c01b404d83d2 0xac000800510d2 0x112021c05d001a)) (q (w 0x98454a804588c6 0x1c4bc88230112 0x165c31f85850992 0x40ea8bbb1112) (w 0x1de02e800d0056 0x116469b85b5192d 0x63c436849d09e6 0x21bc40180e300ee)))))) (q (q (q (q (q (w 0x75c000887710fe 0x7542c283a90896 0x17401585970c7e 0x12740c44077801a) (w 0xbc379873d0932 0xea422581d701c6 0x165c31f81d50b0a 0x11602283fe805f)) (q (w 0x165c60a823b0115 0x1c8409a80448113 0x206c08e8809000e 0x13403b802f1016) (w 0x165c31f85850086 0x112c0448bbb1112 0x402e802b03aa 0x1424370402f801a))) (q (q (w 0x3443f886f0fca 0x4046802b00ba 0x38c0564045800a 0x136464881b0ff6) (w 0x1eec16a82cb1d69 0x2f6a03bc10f00ea 0x1dc40587df0a12 0x114134804d0216)) (q (w 0x22421c802f011a 0x400281d50896 0x10c02e800d0056 0x377425a8996805f) (w 0x3592026c42d07fe 0x92c54a8477007e 0xc62cb8fed0062 0x81418981c91a61)))) (q (q (q (w 0x6b400082b3054e 0x3c84405403f800a 0x1bfc3aa809b009a 0xdfc3868713120a) (w 0xb5401f808d008a 0x122c23f8e2114d6 0x265c3108487096a 0xbc018843907fe)) (q (w 0x400282510086 0x174006802b0c7e 0x340028e0c805f 0x2b6c47e402f805e) (w 0x1cfc08982d50e2a 0x35d424c8cb71c42 0x11dc53581bd0c46 0x141258c930102))) (q (q (w 0x5a46c390070c7e 0x10425d849d14ba 0x2d1c03680ef010e 0x165c60a8a850752) (w 0x110c044844b03aa 0x1740068001005e 0x3626580018056 0x13c00680530005)) (q (w 0x3341da40038006 0x6c400400d81be 0xae0008c868037 0x1400180690035) (w 0x26b2000c02b0002 0xe482874f0a82 0x6400080530079 0x305404540018002))))) (q (q (q (q (w 0x6e18b8000800b 0x3b12015c3570001 0x1924023402f82e2 0xbe01781868063) (w 0x201ec2790001 0xd44000403f84f6 0x1161ad80008087 0x2026c3590001)) (q (w 0x4fc000405d8f36 0x1de09e800080d3 0x2040c13b0001 0x4dc00040878652) (w 0x2361aa80008113 0x204bc1330001 0xcc4000409b865a 0x2861978000813b))) (q (q (w 0x2052c3610001 0xcac00040ad8666 0x2de10880008167 0x205cc2170001) (w 0xd7c00040bb8646 0x30e1ae8000817f 0x2062c3270001 0x2aec00040cd9446)) (q (w 0x28e051800081af 0x206ecad50001 0x33d400040e5850a 0x3c620f800081df) (w 0x207acd9b0001 0x374400040f79b92 0x406763800081f7 0x2081cc710001)))) (q (q (q (w 0x148c00041098e56 0x43e59f80008217 0x2088d0230001 0x172c0004117988a) (w 0x47667880008233 0x208fc6bf0001 0x157400041219746 0x49642680008247)) (q (w 0x2093c22f0001 0x2d64000412b923a 0x4be41e8000825b 0x9b2098c4090001) (w 0x320c000401b8036 0x9e01380008267 0x209ac2310001 0x734000413799b6))) (q (q (w 0x4ee7a280008273 0x204cc0990001 0x25bc000413d8e52 0x4fe56485a88003) (w 0x50e09980ef81de 0x33520a2c149005d 0x2c3c307850905be 0x321c2978f571eb6)) (q (w 0x26b40a3ce57049e 0x92c063800b1696 0x52672b82450106 0xffc063884900c1) (w 0x11840dc80618106 0x2e472b812308ca 0x1822091c5590062 0x18400584610c52)))))))) (q (q (q (q (q (w 0x1dc0dc800b8496 0x395c12280310246 0x42a091c5590172 0x21c05d80310496) (w 0x2b2085ce570246 0x1f2091c13310b6 0x343c670854500e2 0x1f6125824f027e)) (q (w 0x9c03e8045028d 0x48c0408113048a 0x51e4d68e570216 0x51c04d81490375) (w 0x48c040806900ee 0x39820a3c10b1cae 0x2b408e80770016 0x216a08ec559048a))) (q (q (w 0x42c0a3811d007e 0x93c075410b9cae 0x3ae72b810b002a 0xffc11c8cbb0095) (w 0x93c01280cb00c2 0x18646a44061808e 0x2c3c7ad8f5718e6 0xab408689ad0217)) (q (w 0x554085404d809a 0xa8c4d6810d035a 0xcc014804d0142 0x19b42f4804b1972) (w 0x8e433480cd0c5e 0x32c037824f0496 0x48c030808f0742 0x9440038047048a)))) (q (q (q (w 0x242a014ce5701d6 0x3d6c7ab8afd069e 0xce6908c87161e 0x10b473080830095) (w 0x2b6c57e83a90006 0x346c012849d0182 0x1dc1278033048a 0x395c01481130102)) (q (w 0x3302012c00701d6 0x395c12880250026 0x14bc01089ac8027 0x4c010c0530322) (w 0x9601a80de8027 0xa6182830b0905 0x2b40dd808301dd 0x92019c0a30266))) (q (q (w 0x37402e8f110106 0x31c41840258136 0x29409a852b0106 0x14bc03c8f5a806b) (w 0x321c69080351eba 0x13672b80130062 0xc7ae89e71eb5 0x12409680d9085a)) (q (w 0x2f432c865b1066 0x346c5a1849d0182 0xc02689ac8007 0x395c1228013008e) (w 0xb7c0768f5c8007 0x3d5c1278b0f094a 0xc72b80130a5e 0x1164268404d990e))))) (q (q (q (w 0x13cc11c808b07be 0x2e0c04a405d9eba 0x19e42de8d6708b2 0x18621684f300e6) (w 0x2ca408982630165 0x174030833515fa 0x1e443aa853f085a 0x1c4c48286ed0e82)) (q (w 0x1cc1c1870d0e1e 0x13cc1278b0f190e 0x45a02ecf5d1eae 0x1be335866d01ae) (w 0x1cc071845901fd 0x1e67ae84f3190e 0xea41ef80e31a6d 0x4c411c80df0116))) (q (q (w 0x22e7ae84f3190e 0x1c3c3a0879100c1 0x216a030c3810e1a 0x44c059815d0546) (w 0xfb42028b510802 0x168404a80e308b2 0xcd41a7806f1eb6 0x14fc216808b00c2)) (w 0x127402e82d500f2 0x321c03982510262 0x13cc122824f161e 0x2ecf5d1eae))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139100167577754),(1,1139537164595806240),(2,1135039612819472526),(3,1794187),(4,131956496031856),(5,596756620509095841182113652850),(6,1035947770593230982),(7,98967590600843),(8,98967590600851),(9,15436873947),(10,15033253921),(11,1499250),(12,1892535),(13,16322417255883433553510406),(14,41211078181635849050326323542136832033),(15,123708011446417),(16,15436873911),(17,131956429291553),(18,981888084269416562),(19,16644391032),(20,869296444452200601),(21,2072769),(22,1581239),(23,85768416796701),(24,136354878374003),(25,93468824256626),(26,139104395436146),(27,1892466),(28,15100780697),(29,9298276038363789926542),(30,12148170899),(31,12148170866),(32,123709823844560),(33,12953559221),(34,16980091061),(35,246),(36,9335151512112833700045),(37,13960265870),(38,9150621011631749734432),(39,2040039),(40,132506654949577),(41,2039991),(42,121510666305734),(43,5111617866868770056634002089410592),(45,1013430875323605025),(46,41875732783972779476186743545157386271),(47,123709756538913),(49,131956093378672),(50,37222278560234260659545035361985101958),(51,127008291586193),(52,14698111115),(53,123705595084824),(54,123709823778976),(58,19647258430258388293386271),(59,14698111123),(60,7160307153749882007011452545925151),(61,127243907144467898371072031),(62,596742111701948337266782109722),(64,14698127515),(66,13557612686),(67,12013887643),(68,10537361547),(70,12953559197),(72,13959913611),(73,8892344059007547342881),(75,10537361555),(76,12147990675),(77,12617924778),(78,12617859226),(79,37783211994006760236449824),(80,12617924762),(86,11946770586),(88,4464634531777360625696),(91,1417387),(92,1400971),(93,12685041835),(95,16980091053),(96,14564114486),(97,12684992669),(98,12684976283),(100,127007552815239),(103,9150598490336823345304),(104,74962256262174271277891614),(105,15033966698),(106,9150670554528602521798),(107,16443154602),(110,12617859219),(114,134153036259442),(115,1121528813467697312),(116,119860056383630),(120,100617327837352),(121,9298280541963417297115),(122,981896331814846620),(123,139100369076378),(124,16913399932),(125,12617883795),(126,1042420474522751468967538647062),(127,106691098191773235440508950),(128,1008892638596743264),(129,103366375194758),(132,864776349599670305),(135,846776797584769139),(136,139104060088490),(138,15101231313),(140,1080994216388509811),(142,8892366591850769105010),(143,16174735539),(144,819748601005752435),(146,1139510772894089331),(147,139103321907373),(148,8264686342703560450080),(149,981888084269564047),(151,106115020177522),(152,15436529803),(153,12148097178),(155,11476811910),(156,123709756686493),(157,100617327558790),(158,9334876754598251790471),(159,98967590617230),(161,11409768590),(162,6509830173),(167,36572404390318331136303118),(171,136904298930380),(191,85772108693537),(194,85766269313054),(200,1499271),(204,1117024664016396377),(217,16107913306),(221,98416089710726),(225,123709622419609),(226,95117554827398),(227,99515601338502),(234,1859699),(259,123709554950301),(265,9335156013512968044752),(272,9335169526511208890573),(277,1139537714419048656),(325,819754100241612915),(420,123617277192009961460531234),(436,120410080493710),(453,19647258430245742634549270),(497,12765628834200420605963),(501,3025581310300999901210),(521,614085966415816465601960083486),(525,105563317993505),(550,9113705002738891890841),(566,8043591158639566749851),(576,12886179873),(577,98967590625448),(619,15033770017),(625,1117026862100791410),(628,16107618327),(648,123709756645491),(663,16644882552),(675,1035951623917617313),(684,1884387),(685,9335169526510873321587),(793,1135043461982658675),(803,869298094256513184),(808,36574286156377732552253472),(865,123158255566881),(869,85766269313052),(906,3547457),(914,139104395993248),(925,34760196396652087828807702),(928,3383643),(934,1080944184179867760),(948,80273610948714),(951,9298023790046486437952),(953,135805324181705),(958,869298093652418713),(968,3416445),(972,3383667),(1069,16174710963),(1073,1139534415481421978),(1125,37783396492990289057120288),(1149,15033966688),(1161,238048629948448),(1205,309521584070576447957808676896),(1210,9335169523761758765171),(1211,37783396492986988710068253),(1216,37783211917454912755327005),(1217,1139537714419007696),(1218,132503232151723),(1236,100065961238662),(1238,15436873824),(1239,1117015865104736310),(1253,2015457),(1254,3416411),(1258,1558308699163549722),(1262,119861331779730),(1265,1966110),(1266,1112516116586635318),(1270,12765709912188456771610),(1279,8265123215508995563547),(1285,1135030266030686301),(1289,72846488539946320995639462),(1292,37783211921949166198521888),(1296,138554371571901),(1303,1135043453391888414),(1318,1116998272918429726),(1330,132506252443864),(1339,9003029042994028437618),(1372,1135039612819579088),(1378,105563586428961),(1394,76473708756653131980701811),(1399,544755278406032920444406988938),(1406,1288059732145463322),(1414,135255434215559),(1415,15436611648),(1441,139104932995288),(1480,111838699131638170830815282),(1481,132506990485703),(1494,1134992872366907422),(1522,702640713820807199),(1546,1135039612819472587),(1580,1139543211977171160),(1597,114859759342597481028821024),(1604,29319808829438021958082586),(1606,9335137989766931775669),(1607,16107618358),(1623,1117015867520663641),(1632,123158188392481),(1644,34760196392146835175874586),(1665,1139544862250991788),(1668,1112516666813104294),(1680,1884190),(1683,12987070831177367224352),(1693,1117024664621293736),(1695,136354475475033),(1748,37783396492986988106031126),(1751,139100637536349),(1798,132506185105441),(1816,126458938482893),(1835,1966310),(1840,126453636219014),(1842,16107405340),(1862,37783175050993312446283798),(1866,3579078226247946592285),(1885,119857237680263),(1956,16644964472),(1963,16913318012),(1965,15436316700),(1966,15436824666),(1974,1117024664016519257),(1980,16107700288),(1989,9187564042676491477209),(1996,15503540359),(2072,9113727521837480018120),(2081,136355549880529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3d5c02e80791a4d 0x395c0268d211eba 0xe4d680130006 0x944001824f1981) (w 0x25c0e340039cae 0x8400140138112 0x6c2da85f68007 0x38463d83e309a2)) (q (w 0x1d043cc879101b6 0x1d3c3a880ff0e2a 0x3ea00dc4590eb2 0x2b92010c011017e) (w 0x8e401d404d8176 0x261401f80f680bb 0x1740188e57016e 0xca030c0031cae))) (q (q (w 0xce01880610262 0x186097824708d9 0x4da037cebb0019 0x21c05b80770016) (w 0x3941098b928017 0x3aec0a081c3076a 0x1c9401a8221034e 0x17400184430056)) (q (w 0x944221800b01aa 0xcc00180c51cae 0x2e2ac81310062 0x29dc05a89dd14c9) (w 0xfc06b811d09c6 0x9c72b824500fa 0x44c00185590016 0x120a005c0310066)))) (q (q (q (w 0x150c0674035848e 0x5a402d82070072 0x5fa01fc4810073 0x16e7188081089a) (w 0x191c11c801d00dd 0x5a400f805b018a 0x234030401d8006 0x272c02d801d004a)) (q (w 0x5a4001801f0482 0x12040408038803b 0x4c40188033003a 0x106a005c00b0006) (w 0x201200ec2510126 0x3e2c62c4025975a 0xc0058e5701e6 0x196c32c80488063))) (q (q (w 0x2c0238b4302ae 0x216a019ce570006 0x1dcc55c40398266 0x196c60a4049a062) (w 0x1240738a650a8e 0xcc01889cb0886 0x2e72b80030016 0x144c431846312e9)) (q (w 0xce029800a8063 0x174022824b0041 0x40c09d80ad026e 0xc0058191000e) (w 0x2e411c800c800f 0x2b2006c00b0322 0x34125824501e2 0x395c019800b000e))))) (q (q (q (q (w 0x1dc0c88136800f 0x36006800b000e 0x114008800f1cc1 0x3e093813d0136) (w 0x25c7ae89771eb5 0xec02c8e6100ee 0x14bc5878f570322 0xb400e8007001e)) (q (w 0x395c00b800d0496 0x395c08f800b0006 0xe00580530016 0x4a42e980d31ef1) (w 0x52003cc8f1e92 0x1e03180070ba6 0x6cc07c81991d19 0x2e01588fb09d2))) (q (q (w 0x3994279800101f1 0x230c7b68e950e76 0x13a40d98f790252 0x2c0688c8f1e92) (w 0x2343be86c28017 0x8c47d81451cca 0xd2003c0070016 0x2e05b80a10086)) (q (w 0x183c04f85dd0ca1 0x3de47a480f905be 0xcd408c8031191e 0x3600480a10a22) (w 0x399419a811b0715 0x3992000c0010142 0x183c4c08da900d6 0xb7c22c800101f2)))) (q (q (q (w 0x13a40d98f790ba6 0x346478f4913c6 0x600380090016 0x118c055806715dd) (w 0x3600185150272 0x340c2816f0d95 0xfc0b485111ef2 0x2e400380010016)) (q (w 0x12c82185888003 0x1e0f483b30106 0xc0ea8001026e 0x60568003006e) (w 0x3240e58d3b1a11 0xa2c0f483b30106 0x4dc5868003026e 0xd2005c1d50006))) (q (q (w 0x2dc000800b007a 0x132006c003006e 0x2dc000800b007a 0x183c7b680b0801f) (w 0x3de407c812905be 0x2e4200acc8f1e92 0x244c1a487770eba 0x183c41d88cf00ea)) (q (w 0x3de407c85d305be 0x246478f4913c6 0x120c0f7800f002a 0xc2b7800b007a) (w 0x3400080b704c6 0x3e02f803e8013 0x135a00ac1070835 0x2c01e8483001e)))))) (q (q (q (q (q (w 0x340008009016e 0x42004c003006e 0x91c09981210482 0x3f4363400b8012) (w 0x323c0a78f78801b 0xcd400bc07113c6 0x24013809d0286 0x30c56240218016)) (q (w 0x50c090801100fe 0x84005809d0266 0x2bc00a40098012 0x80414582490152) (w 0x5a400481cb03fe 0xdc000800b0042 0x2612780018006 0x20c2c485e90095))) (q (q (w 0x232a005c1e90766 0x4644a88850ede 0x26bc42b850912d5 0x5643288670fc6) (w 0x17a4023857d0095 0xda41f38a211426 0x7540018239046e 0x27fc1c540218002)) (q (w 0x282c008805705be 0x46c1f5401181c6 0x4445b87f908b2 0x104c11c80e90752) (w 0x120c04c8a0b002a 0x8e19a80b70496 0x8e4074857d0009 0x8401184431396)))) (q (q (q (w 0x2c09b80090142 0xc125848301ee 0xf405b800103aa 0x92c241800b026e) (w 0x75405b80010006 0x93c00e8e0c800b 0x1600080050013 0x2862008c0110029)) (q (w 0x206c51787df09fe 0x564028a4d1012 0x6a00ec0050159 0x26bc42b8d2709e6) (w 0xe400e401b903a 0xc01b80050002 0x1ec0948f6c8003 0x323c57e86c71ef2))) (q (q (w 0x38c0068afc800b 0x260c006c49d0182 0x146818631022a 0x2dc089800593c6) (w 0x1c09b8077018a 0xc015800103aa 0x6cc4e689ec803b 0x323c57e86c501f2)) (q (w 0x74010ce6513c6 0x1c09b809700ee 0x44c0ea80031e92 0x2b94010401d8002) (w 0x4dc03b8097003a 0x2dc0898003000e 0x760ea8001018a 0x7c1c4802902fd))))) (q (q (q (q (w 0x3de40b480b711f6 0x399401789e302de 0xc0038137012e 0x400e81d5018a) (w 0x1dc0058136800f 0x1c0ea80010006 0x11646d784d2803b 0x273469f8caf00ca)) (q (w 0x38c36286c701fa 0x336442b402395fa 0x8c42a87e313ca 0x8ac0288c8c8047) (w 0xa62ad844307da 0x202c22c84a51911 0x8c40c88090fbe 0x44c01580470052))) (q (q (w 0x120c12880c50172 0x744d480b70496 0x2c09b80a7012e 0x4001800703aa) (w 0x27344ea8cae8047 0x38c36286c701fa 0x6c428402995fa 0xa442f886710aa)) (q (w 0x15f455c401b9416 0x414158402980aa 0x29940368633034e 0xb622180470052) (w 0x282c00d80250825 0x29c011824f005a 0x2c2418137012e 0x44c00182510496)))) (q (q (q (w 0x404380c5016e 0x2400e800703aa 0x1e0018037000e 0x3e643b485d30e99) (w 0xc03b80690017 0x4fa00dc0070002 0xac0928045002e 0x2a00bc335004e)) (q (w 0x82005c0970112 0x145724017802e 0x5c013802b024a 0x44c003801b0016) (w 0x2c01080030002 0x1c00081130006 0x71403e40058036 0x44c03b8069038e))) (q (q (w 0x6ea005c0031f32 0x26c06e85e70122 0x49403e80450222 0x5e0018f990226) (w 0x272c014800d0081 0xcd400a80110886 0x160c023400d8226 0x4ac07a823f010a)) (q (w 0x91403e8013001a 0x9c0058017049e 0x1400081131f32 0x43a002c003000e) (w 0x1eca005c013011a 0x5b400f8be50ba6 0x399401789e311f6 0xc7cc81690016))))))) (q (q (w 0x2e0008005000e 0x1204084800f0201 0x40018f990016 0x140048005000e) (w 0xc00c8003006e 0x3009e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  intro h23 h43 h55 h59 h61 h79 h87 h88 h95 h97 h103 h107 h117 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3964 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u88 (R u82 Z1008 82) 88),(R u98 Z1936 98),(R Z2959 u125 125)⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z4065,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,Z1274,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z598,Z1429,Z2341,Z3591⟩,⟨Z789,(R (R (R Z1630 u24 24) u31 31) u64 64),Z2636,Z3859⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3985,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1083 18),(R u103 Z2002 103),Z2994⟩,⟨⟨(R u1 Z424 1),Z4095,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),(R u43 Z2227 43),Z3333⟩,⟨Z627,(R (R Z1473 u31 31) u61 61),Z2367,Z3639⟩,⟨Z821,(R u98 Z1739 98),Z2690,Z3899⟩⟩,⟨⟨⟨Z194,Z4010,Z194,Z194⟩,(R u88 (R u87 Z1210 87) 88),(R u103 Z2044 103),(R u127 Z3051 127)⟩,⟨⟨Z488,(R Z4136 u117 117),Z488,Z488⟩,Z1369,(R Z2271 u107 107),Z3458⟩,⟨(R Z666 u79 79),Z1507,(R (R Z2460 u47 47) u64 64),Z3733⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2773,Z3921⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4046,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 Z1234 88),Z2096,Z3113⟩,⟨⟨(R u43 Z530 43),Z4152,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1403,Z2315,Z3521⟩,⟨(R (R Z747 u31 31) u47 47),Z1536,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z951,Z1860,(R u55 Z2865 55),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3971 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u98 Z1943 98),(R Z2963 u125 125)⟩,⟨⟨(R u88 Z395 88),Z4072,(R u88 Z395 88),(R u88 Z395 88)⟩,Z1283,(R u98 Z2157 98),(R Z3229 u128 128)⟩,⟨Z613,Z1436,Z2345,Z3596⟩,⟨Z793,(R (R Z1655 u95 95) u128 128),(R Z2643 u119 119),Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1108 82),(R (R u103 Z2009 103) u119 119),Z3001⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1328 82),(R u43 Z2231 43),Z3385⟩,⟨Z632,Z1490,Z2371,Z3649⟩,⟨(R Z825 u79 79),Z1746,Z2697,Z3908⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4014,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u88 (R u87 Z1214 87) 88),Z2051,(R Z3068 u107 107)⟩,⟨⟨Z498,Z4140,Z498,Z498⟩,Z1381,Z2276,Z3465⟩,⟨Z671,Z1513,(R Z2482 u128 128),Z3741⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2799,Z3926⟩⟩,⟨⟨⟨Z262,Z4050,Z262,Z262⟩,Z1248,(R (R Z2112 u97 97) u107 107),Z3121⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,Z1411,(R Z2326 u125 125),Z3560⟩,⟨Z777,Z1541,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u87 Z962 87),(R u103 Z1882 103),(R u88 Z2904 88),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3975 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u87 Z1051 87),(R u103 Z1985 103),Z2968⟩,⟨⟨Z401,Z4076,Z401,Z401⟩,(R u18 Z1293 18),(R u98 Z2163 98),Z3318⟩,⟨Z617,Z1440,Z2357,Z3616⟩,⟨Z797,(R u34 (R u1 Z1669 1) 34),Z2647,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1119 82),Z2026,Z3010⟩,⟨⟨(R u65 Z447 65),(R Z4128 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1337,Z2261,Z3427⟩,⟨Z643,(R (R Z1497 u95 95) u125 125),(R u127 Z2411 127),Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1779 103),(R u55 Z2704 55),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4035,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u88 (R u87 Z1218 87) 88),Z2063,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z513,(R Z4144 u117 117),Z513,Z513⟩,(R Z1392 u95 95),(R (R Z2297 u47 47) u61 61),Z3491⟩,⟨Z713,Z1527,(R Z2487 u128 128),Z3759⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),Z2805,Z3933⟩⟩,⟨⟨⟨Z300,Z4057,Z300,Z300⟩,Z1260,(R u34 Z2119 34),Z3196⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z4160 u117 117),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,Z1420,Z2331,Z3575⟩,⟨Z781,Z1547,(R u55 Z2600 55),Z3835⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3979 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1074 u117 117),(R u103 Z1993 103),Z2989⟩,⟨⟨(R u1 Z414 1),Z4085,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1303 18),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3324⟩,⟨Z621,Z1453,Z2362,Z3632⟩,⟨Z817,(R u34 (R Z1729 u2 2) 34),Z2679,Z3881⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,(R u88 (R u87 Z1158 87) 88),(R u103 Z2040 103),Z3016⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,(R (R Z1363 u31 31) u59 59),Z2267,Z3439⟩,⟨Z653,Z1502,Z2446,Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),(R u55 Z2716 55),Z3917⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4042,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1225 88),(R u43 Z2076 43),Z3100⟩,⟨⟨Z524,Z4148,Z524,Z524⟩,Z1398,Z2303,Z3498⟩,⟨Z720,Z1532,(R (R Z2537 u97 97) u117 117),Z3764⟩,⟨Z937,(R u98 Z1840 98),(R u55 (R (R Z2829 u23 23) u39 39) 55),Z3937⟩⟩,⟨⟨⟨(R u87 Z329 87),Z4061,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1267,(R u34 Z2134 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z584,Z4164,Z584,Z584⟩,Z1425,Z2336,Z3585⟩,⟨Z785,Z1606,Z2623,Z3848⟩,⟨(R u88 (R u82 Z997 82) 88),(R u34 Z1917 34),Z2941,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3965 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u88 (R u82 Z1009 82) 88),(R u98 Z1937 98),(R Z2960 u125 125)⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z4069,(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,Z1277,(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z607,Z1430,Z2342,Z3593⟩,⟨Z790,(R (R (R Z1631 u24 24) u31 31) u64 64),Z2640,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3986,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),(R (R u103 Z2005 103) u119 119),Z2995⟩,⟨⟨(R u1 Z426 1),Z4097,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),(R u43 Z2228 43),Z3337⟩,⟨Z628,Z1478,Z2368,Z3641⟩,⟨Z822,(R u98 Z1740 98),Z2691,Z3901⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4011,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u88 (R u87 Z1211 87) 88),(R u103 Z2045 103),(R u127 Z3055 127)⟩,⟨⟨Z491,Z4137,Z491,Z491⟩,Z1370,(R Z2272 u107 107),Z3460⟩,⟨(R Z667 u79 79),Z1508,Z2472,Z3735⟩,⟨(R u82 Z901 82),(R u34 Z1812 34),Z2776,Z3923⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4047,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,Z2097,(R Z3118 u128 128)⟩,⟨⟨(R u43 Z531 43),(R Z4153 u117 117),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1404,(R Z2323 u125 125),Z3525⟩,⟨(R (R Z748 u31 31) u47 47),Z1538,(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z952,Z1872,Z2897,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3972 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u98 Z1944 98),(R Z2964 u125 125)⟩,⟨⟨(R u88 Z396 88),Z4073,(R u88 Z396 88),(R u88 Z396 88)⟩,Z1285,(R u98 Z2158 98),(R u127 Z3258 127)⟩,⟨Z614,Z1437,Z2354,Z3613⟩,⟨Z794,(R u34 (R u1 Z1663 1) 34),Z2644,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),(R (R u103 Z2010 103) u119 119),Z3003⟩,⟨⟨(R u65 Z441 65),Z4125,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1329 82),(R u43 Z2232 43),Z3412⟩,⟨Z633,(R Z1494 u95 95),Z2374,Z3651⟩,⟨(R Z827 u79 79),(R u43 Z1754 43),Z2699,Z3909⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4015,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u88 (R u87 Z1215 87) 88),Z2052,Z3071⟩,⟨⟨Z501,Z4141,Z501,Z501⟩,(R Z1388 u95 95),Z2281,Z3467⟩,⟨Z693,Z1514,(R Z2484 u128 128),Z3745⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R Z2800 u117 117),Z3930⟩⟩,⟨⟨⟨Z275,Z4051,Z275,Z275⟩,Z1251,(R (R Z2114 u97 97) u107 107),(R Z3122 u128 128)⟩,⟨⟨Z546,Z4157,Z546,Z546⟩,Z1412,(R Z2328 u125 125),Z3561⟩,⟨Z778,Z1542,(R u98 (R u82 Z2586 82) 98),Z3824⟩,⟨Z963,(R u103 Z1893 103),(R (R Z2906 u119 119) u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z3976 u79 79) u117 117),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u87 Z1052 87),(R u103 Z1988 103),Z2971⟩,⟨⟨Z406,Z4077,Z406,Z406⟩,(R u18 Z1297 18),Z2166,Z3319⟩,⟨Z618,Z1441,Z2358,Z3618⟩,⟨Z814,(R u34 Z1714 34),Z2652,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1120 82),Z2029,Z3012⟩,⟨⟨(R u65 Z449 65),Z4129,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,Z2262,Z3432⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),(R u127 (R u103 Z2416 103) 127),Z3703⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1791 103),Z2706,Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 Z1222 88),Z2064,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z518,Z4145,Z518,Z518⟩,(R Z1393 u95 95),(R (R Z2299 u47 47) u61 61),Z3493⟩,⟨Z716,Z1528,Z2488,Z3760⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),(R u63 (R u55 Z2808 55) 63),Z3934⟩⟩,⟨⟨⟨Z302,Z4058,Z302,Z302⟩,Z1262,(R u34 Z2122 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z4161 u117 117),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1421,Z2332,Z3578⟩,⟨Z782,Z1548,(R u55 Z2601 55),Z3837⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3980 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,(R u103 Z1995 103),Z2990⟩,⟨⟨(R u1 Z417 1),Z4088,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1306 18),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3325⟩,⟨Z622,(R (R Z1469 u31 31) u61 61),Z2363,Z3633⟩,⟨Z818,(R u98 Z1735 98),Z2680,Z3895⟩⟩,⟨⟨⟨Z185,(R Z4007 u117 117),Z185,Z185⟩,(R u88 (R u87 Z1161 87) 88),(R u103 Z2041 103),Z3017⟩,⟨⟨(R Z483 u2 2),Z4133,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1364 u31 31) u59 59),Z2268,Z3445⟩,⟨Z654,Z1503,(R (R Z2456 u47 47) u64 64),Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),(R Z2725 u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4043,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1226 88),(R u43 Z2077 43),Z3105⟩,⟨⟨(R u43 Z525 43),Z4149,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1399,Z2307,Z3500⟩,⟨Z721,Z1533,(R Z2538 u97 97),Z3765⟩,⟨(R Z940 u23 23),(R u98 Z1841 98),Z2859,Z3938⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4062,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1268,(R u34 Z2135 34),Z3220⟩,⟨⟨Z588,Z4165,Z588,Z588⟩,Z1426,Z2337,Z3586⟩,⟨Z786,(R (R Z1627 u24 24) u31 31),Z2624,Z3849⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),Z2942,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3966 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),(R u98 Z1938 98),(R Z2961 u125 125)⟩,⟨⟨Z357,Z4070,Z357,Z357⟩,Z1280,(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z610,Z1432,Z2343,Z3594⟩,⟨Z791,(R u88 Z1643 88),(R Z2641 u119 119),Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3987,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u88 (R u82 Z1103 82) 88),(R (R u103 Z2007 103) u119 119),Z2997⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1323 82),(R u43 Z2229 43),Z3339⟩,⟨Z630,Z1479,Z2369,Z3642⟩,⟨Z823,(R u98 Z1742 98),Z2693,Z3902⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4012,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u88 (R u87 Z1212 87) 88),(R u103 Z2046 103),(R u127 Z3057 127)⟩,⟨⟨Z492,Z4138,Z492,Z492⟩,Z1375,(R Z2273 u107 107),Z3462⟩,⟨(R Z668 u79 79),Z1509,Z2474,Z3737⟩,⟨(R u82 Z902 82),(R u34 Z1813 34),Z2793,Z3924⟩⟩,⟨⟨⟨Z244,Z4048,Z244,Z244⟩,Z1239,Z2109,(R Z3119 u128 128)⟩,⟨⟨(R u43 Z532 43),Z4154,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1406,Z2324,Z3553⟩,⟨(R (R Z749 u31 31) u47 47),Z1539,(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨(R u87 Z960 87),(R Z1875 u39 39),(R u88 Z2898 88),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3973 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,(R u98 Z1948 98),Z2965⟩,⟨⟨(R u88 Z398 88),(R Z4074 u117 117),(R u88 Z398 88),(R u88 Z398 88)⟩,Z1286,(R u98 Z2160 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z615,Z1438,Z2355,Z3614⟩,⟨Z795,(R u34 (R u1 Z1666 1) 34),(R Z2645 u119 119),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u88 (R u82 Z1113 82) 88),Z2011,Z3004⟩,⟨⟨(R u65 Z443 65),Z4126,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1331 82),(R u43 Z2233 43),Z3417⟩,⟨Z634,(R (R Z1495 u95 95) u125 125),Z2375,Z3661⟩,⟨(R Z828 u79 79),(R Z1769 u39 39),(R u55 Z2701 55),Z3911⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4016,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 (R u87 Z1216 87) 88),Z2054,Z3087⟩,⟨⟨(R Z510 u66 66),Z4142,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1389 u95 95),Z2283,Z3488⟩,⟨Z694,Z1515,(R Z2485 u128 128),Z3756⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),(R Z2802 u117 117),Z3931⟩⟩,⟨⟨⟨Z293,Z4055,Z293,Z293⟩,Z1256,(R (R Z2116 u97 97) u107 107),(R Z3123 u128 128)⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z4158 u117 117),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1413,Z2329,Z3572⟩,⟨Z779,Z1545,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z967,(R (R Z1903 u97 97) u117 117),Z2912,Z3952⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3977 u79 79),Z88,Z88⟩,Z1057,(R u103 Z1989 103),Z2977⟩,⟨⟨(R u1 Z408 1),Z4078,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1299 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3321⟩,⟨Z619,Z1446,Z2359,Z3619⟩,⟨Z815,(R u34 Z1719 34),Z2670,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),Z2031,Z3013⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1344,Z2265,Z3434⟩,⟨Z651,Z1500,(R u127 (R u103 Z2422 103) 127),Z3706⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1796 u97 97) u107 107),(R u55 Z2712 55),Z3915⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u88 Z1223 88),(R u43 Z2065 43),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u43 Z519 43),Z4146,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1394,(R (R Z2300 u47 47) u61 61),Z3495⟩,⟨Z718,Z1529,Z2499,Z3762⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1838 98),(R u63 (R u55 Z2811 55) 63),(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z305,Z4059,Z305,Z305⟩,Z1264,(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z565,Z4162,Z565,Z565⟩,Z1423,Z2333,Z3579⟩,⟨Z783,Z1551,(R u55 Z2606 55),Z3840⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3983,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),(R u103 Z1997 103),Z2991⟩,⟨⟨(R u1 Z421 1),Z4091,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1308 18),Z2223,Z3327⟩,⟨Z625,(R (R Z1470 u31 31) u61 61),Z2364,Z3635⟩,⟨Z819,(R u98 Z1736 98),Z2681,Z3896⟩⟩,⟨⟨⟨Z187,(R Z4008 u117 117),Z187,Z187⟩,(R u87 Z1167 87),(R u103 Z2042 103),(R u127 Z3045 127)⟩,⟨⟨(R Z484 u2 2),Z4134,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1366 u31 31) u59 59),Z2269,Z3452⟩,⟨Z663,Z1504,(R (R Z2458 u47 47) u64 64),Z3722⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z2753,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4044,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1227 88),(R u43 Z2080 43),Z3111⟩,⟨⟨(R u43 Z528 43),Z4150,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1400,Z2309,Z3505⟩,⟨Z722,Z1534,(R (R Z2539 u97 97) u117 117),Z3774⟩,⟨(R u87 Z948 87),Z1850,(R u55 Z2860 55),Z3939⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4063,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1271,(R u34 Z2137 34),Z3222⟩,⟨⟨Z590,Z4166,Z590,Z590⟩,Z1427,Z2338,Z3587⟩,⟨Z787,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2628,Z3854⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z2947,(R Z3961 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3967 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),(R u98 Z1942 98),Z2962⟩,⟨⟨(R u88 Z387 88),Z4071,(R u88 Z387 88),(R u88 Z387 88)⟩,Z1282,(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z612,Z1433,Z2344,Z3595⟩,⟨Z792,(R u88 Z1646 88),(R Z2642 u119 119),Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3988,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1107 82),(R (R u103 Z2008 103) u119 119),Z2998⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1325 82),(R u43 Z2230 43),Z3341⟩,⟨Z631,Z1481,Z2370,Z3644⟩,⟨(R Z824 u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2696,Z3903⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4013,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u88 (R u87 Z1213 87) 88),(R u103 Z2047 103),(R u127 Z3062 127)⟩,⟨⟨Z497,Z4139,Z497,Z497⟩,Z1377,(R Z2274 u107 107),Z3463⟩,⟨(R Z670 u79 79),Z1510,Z2479,Z3739⟩,⟨(R u82 Z903 82),(R u34 Z1815 34),Z2794,Z3925⟩⟩,⟨⟨⟨Z249,Z4049,Z249,Z249⟩,Z1242,(R (R Z2111 u97 97) u107 107),(R Z3120 u128 128)⟩,⟨⟨Z533,Z4155,Z533,Z533⟩,Z1407,(R Z2325 u125 125),Z3559⟩,⟨(R (R Z750 u31 31) u47 47),Z1540,(R u98 (R u82 Z2577 82) 98),Z3817⟩,⟨(R u87 Z961 87),(R u103 Z1880 103),(R u88 Z2901 88),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3974 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1046 u23 23),(R u98 Z1950 98),Z2966⟩,⟨⟨(R u88 Z399 88),Z4075,(R u88 Z399 88),(R u88 Z399 88)⟩,Z1288,(R u98 Z2161 98),Z3317⟩,⟨Z616,Z1439,Z2356,Z3615⟩,⟨Z796,(R u34 (R u1 Z1668 1) 34),(R Z2646 u119 119),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3999,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 (R u82 Z1115 82) 88),Z2025,Z3007⟩,⟨⟨(R u65 Z446 65),Z4127,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),Z2242,Z3420⟩,⟨Z639,(R (R Z1496 u95 95) u125 125),Z2377,Z3670⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1778 103),(R u55 Z2703 55),Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 (R u87 Z1217 87) 88),Z2055,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z512,(R Z4143 u117 117),Z512,Z512⟩,(R Z1390 u95 95),Z2285,Z3489⟩,⟨Z695,Z1516,(R Z2486 u128 128),Z3758⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R Z2804 u117 117),Z3932⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4056,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1259,Z2117,Z3177⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z4159 u117 117),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,Z1414,Z2330,Z3574⟩,⟨Z780,Z1546,Z2594,Z3833⟩,⟨Z970,Z1905,Z2922,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3978 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u87 Z1063 87),(R u103 Z1991 103),Z2978⟩,⟨⟨(R u1 Z411 1),Z4083,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1302 18),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3323⟩,⟨Z620,Z1447,Z2361,Z3620⟩,⟨Z816,(R u34 Z1720 34),Z2678,Z3879⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,(R u88 (R u87 Z1156 87) 88),(R u103 Z2039 103),Z3015⟩,⟨⟨(R u65 Z452 65),Z4131,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1349,Z2266,Z3437⟩,⟨Z652,Z1501,Z2435,Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,(R u55 Z2713 55),Z3916⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4041,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 Z1224 88),(R u43 Z2067 43),Z3099⟩,⟨⟨(R u43 Z522 43),Z4147,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1395,(R (R Z2302 u47 47) u61 61),Z3496⟩,⟨Z719,Z1530,Z2511,Z3763⟩,⟨Z917,(R u98 Z1839 98),(R u63 (R u55 Z2817 55) 63),Z3936⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),(R Z4060 u117 117),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1265,(R u34 Z2131 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z569,Z4163,Z569,Z569⟩,Z1424,Z2335,Z3582⟩,⟨Z784,Z1552,(R u55 Z2613 55),Z3841⟩,⟨(R u18 Z986 18),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3984,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1082 18),(R u103 Z1999 103),Z2992⟩,⟨⟨(R u1 Z423 1),(R Z4093 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),(R u43 Z2224 43),Z3328⟩,⟨Z626,(R (R Z1471 u31 31) u61 61),Z2365,Z3637⟩,⟨Z820,(R u98 Z1737 98),Z2682,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4009,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u103 Z2043 103),(R u127 Z3049 127)⟩,⟨⟨Z486,Z4135,Z486,Z486⟩,(R (R Z1367 u31 31) u59 59),(R Z2270 u107 107),Z3456⟩,⟨Z664,Z1506,(R (R Z2459 u47 47) u64 64),Z3724⟩,⟨(R u18 Z894 18),(R u34 Z1810 34),Z2755,Z3920⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4045 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 Z1228 88),Z2089,Z3112⟩,⟨⟨Z529,Z4151,Z529,Z529⟩,Z1401,Z2311,Z3506⟩,⟨Z723,Z1535,(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨(R u87 Z950 87),Z1852,(R u55 Z2862 55),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u103 (R u87 Z336 87) 103),Z4064,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,Z1273,(R u98 Z2145 98),Z3223⟩,⟨⟨Z597,Z4167,Z597,Z597⟩,Z1428,Z2339,Z3589⟩,⟨Z788,(R (R Z1629 u31 31) u64 64),Z2630,Z3858⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u98 Z1932 98),Z2958,(R Z3962 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
