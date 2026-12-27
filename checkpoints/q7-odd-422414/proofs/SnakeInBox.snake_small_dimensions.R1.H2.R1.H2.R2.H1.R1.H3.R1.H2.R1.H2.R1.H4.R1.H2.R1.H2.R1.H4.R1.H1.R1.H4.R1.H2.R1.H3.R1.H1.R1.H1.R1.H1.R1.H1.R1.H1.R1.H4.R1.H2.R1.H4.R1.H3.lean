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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136349106503696) (lf 90119) (lf 90119)) (lf 3825541159) (lf 1794251) (lf 139104396091565)) (node (node (lf 1140973575) (lf 131953610063926) (lf 1140973575) (lf 1140973575)) (lf 92487031301390908245950482) (lf 133055538430163) (lf 1693419988130267224)) (node (node (lf 83573018345606) (lf 136355683172466) (lf 83573018345606) (lf 83573018345606)) (lf 66524816023593) (lf 999920078253867210) (lf 3473695)) (node (lf 2214830097) (lf 139101174472877) (lf 893029) (lf 3244381))) (node (node (node (lf 2617368583) (lf 136349643374616) (lf 2617368583) (lf 2617368583)) (lf 11611234443) (lf 13758980237) (lf 1666395641519816786)) (node (node (lf 14027071633) (lf 119859653066816) (lf 14027071633) (lf 14027071633)) (lf 3825639475) (lf 14832836821) (lf 2072701)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 68725987057693) (lf 3326251)) (node (lf 88521223381137) (lf 581699) (lf 135805190037703) (lf 3244397))) (node (node (node (lf 9740205152083657170950) (lf 138548935098396) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12684992683) (lf 122059750981774) (lf 68727597867123)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 12685058197) (lf 6510288921) (lf 2015454)) (node (lf 120407060603019) (lf 103916399648923) (lf 123709890863261) (lf 3522875)) (node (lf 417827) (lf 6912811079) (lf 136905372803303) (lf 3277173))) (node (node (node (lf 13624254603) (lf 16107044899) (lf 13624254603) (lf 13624254603)) (lf 1384593) (lf 15101206673) (lf 136905641074869)) (node (node (lf 117108525703317) (lf 15436914790) (lf 117108525703317) (lf 117108525703317)) (lf 1107986675685277846) (lf 1008925627771322520) (lf 3244303)) (node (lf 103914654638221) (lf 68723839311925) (lf 1585320401054597152) (lf 3293511)) (node (lf 1876149) (lf 7047028745) (lf 15839543466) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (lf 1384615) (lf 1679437) (lf 1974385)) (node (node (lf 9731956871) (lf 105565599039546) (lf 9731956871) (lf 9731956871)) (lf 133602945179827) (lf 1744981) (lf 136905775554793)) (node (lf 1253401) (lf 106115288719541) (lf 1810525) (lf 3195173)) (node (lf 4362346521) (lf 7084401006900703232156) (lf 1941733) (lf 3408225))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (lf 12550758539) (lf 15906611405) (lf 135806129692899)) (node (node (lf 1812111379) (lf 126456722931776) (lf 1812111379) (lf 1812111379)) (lf 4094107701) (lf 14832803989) (lf 1711436585663037500)) (node (lf 3959660571) (lf 7084382990303170461848) (lf 123709890978005) (lf 3309875)) (node (lf 123705863938193) (lf 598083) (lf 1108013067185963206) (lf 3244399))) (node (node (node (lf 900812294652502150) (lf 12483584058) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992653) (lf 62128917192781) (lf 68727597867061)) (node (node (lf 14161240211) (lf 126458467762266) (lf 14161240211) (lf 14161240211)) (lf 31339772796951) (lf 66526963769429) (lf 3227907)) (node (lf 837755303000948874) (lf 103366643826858) (lf 9298167940976811344076) (lf 3440961)) (node (lf 1466531) (lf 13490512007) (lf 136904835915945) (lf 3375481))) (node (node (node (lf 11476885643) (lf 16643981347) (lf 11476885643) (lf 11476885643)) (lf 1974417) (lf 132506252353737) (lf 9150688575524852891828)) (node (node (lf 1237015) (lf 16242221170) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 51133398212635) (lf 3277077)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 123709622460577) (lf 3260747)) (node (lf 56628540153895) (lf 13490512009) (lf 15168258218) (lf 85771570872336)))) (node (node (node (node (lf 1335435) (lf 10201096216) (lf 1335435) (lf 1335435)) (lf 1515689) (lf 6241787981) (lf 1657386792527921232)) (node (node (lf 1171591) (lf 12483076154) (lf 1171591) (lf 1171591)) (lf 102816619585683) (lf 6241853525) (lf 136905775456441)) (node (lf 84628054252200188107210760) (lf 106115288719513) (lf 53332555816989) (lf 3326245)) (node (lf 6510092321) (lf 1581121) (lf 57731273482311) (lf 3514795))) (node (node (node (lf 11208351879) (lf 119857237147676) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 14027415695) (lf 135805995344051)) (node (node (lf 5570224147) (lf 138551351017536) (lf 5570224147) (lf 5570224147)) (lf 7852171285) (lf 188022394601494) (lf 139104664527037)) (node (lf 6107127827) (lf 9150449853405299277976) (lf 139103053766869) (lf 3424567)) (node (lf 123708011454617) (lf 1679561) (lf 1108012517094375590) (lf 3457393))) (node (node (node (lf 5033271307) (lf 1335363) (lf 5033271307) (lf 5033271307)) (lf 1400975) (lf 62128917192721) (lf 139104933028083)) (node (node (lf 10182981059645284720658) (lf 138553095848026) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1396146124410372118) (lf 136904298930389) (lf 3326211)) (node (lf 981886983751221386) (lf 1548349) (lf 1843423) (lf 3178821)) (node (lf 1384611) (lf 5436416071) (lf 8855486620552901755048) (lf 3506553))) (node (node (node (lf 15944059559947) (lf 102266795671606) (lf 15944059559947) (lf 15944059559947)) (lf 16174817449) (lf 6107603027) (lf 16712130791)) (node (node (lf 3691192343) (lf 16913309820) (lf 3691192343) (lf 3691192343)) (lf 35737953558553) (lf 1558295504352788506) (lf 3522841)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 1013431976446263456) (lf 3424599)) (node (lf 15503532199) (lf 15638143177) (lf 13429734148748914294828) (lf 105562780467216)))) (node (node (node (node (lf 1006706695) (lf 15369175064) (lf 1006706695) (lf 1006706695)) (lf 15637749897) (lf 6241755149) (lf 16175145169)) (node (node (lf 10035389081661512728584) (lf 133053390143546) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 6863008549520194945170) (lf 14564368595) (lf 1121531563521933496)) (node (lf 119309428007061) (lf 136901614297241) (lf 51133398229021) (lf 3326247)) (node (lf 35736342700049) (lf 12953559225) (lf 6913024071) (lf 3228003))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 4094009357) (lf 14966939791) (lf 1108019665060905138)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 16443154611) (lf 6510288981) (lf 139104597278908)) (node (lf 85232590957988797898440714) (lf 1414163272303001626) (lf 139103053766813) (lf 3359035)) (node (lf 1008911880453062800) (lf 1876173) (lf 66527500754985) (lf 3424627))) (node (node (node (lf 5033385995) (lf 15033720928) (lf 5033385995) (lf 5033385995)) (lf 1581229) (lf 15101206729) (lf 139104664576181)) (node (node (lf 117108257235091) (lf 131956428636256) (lf 117108257235091) (lf 117108257235091)) (lf 101717107859607) (lf 123709622395033) (lf 3514795)) (node (lf 103914654638235) (lf 68723839311931) (lf 53332555800609) (lf 3293509)) (node (lf 1482921) (lf 7047094345) (lf 15906660523) (lf 3375485))) (node (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 133605361361107) (lf 16577781943)) (node (node (lf 188423) (lf 138553901154406) (lf 188423) (lf 188423)) (lf 66524279136281) (lf 121510733439131) (lf 3522845)) (node (lf 157232310435854) (lf 139100906021021) (lf 16309346531) (lf 3391835)) (node (lf 15503646887) (lf 1486229663507824650) (lf 16980484301) (lf 15369109520))))) (node (node (node (node (node (lf 548871) (lf 138548129792016) (lf 548871) (lf 548871)) (lf 3825541129) (lf 14698504331) (lf 9298240007367613317292)) (node (node (lf 1215980696489771014) (lf 133053121708086) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 92487031319405306755432466) (lf 119860996235410) (lf 1693419988130267192)) (node (node (lf 100065759912082) (lf 138554706460786) (lf 100065759912082) (lf 100065759912082)) (lf 66524816023577) (lf 999920078253867162) (lf 3490079)) (node (lf 4362346525) (lf 139101174472861) (lf 958565) (lf 3277149))) (node (node (node (lf 4764852231) (lf 138548666662936) (lf 4764852231) (lf 4764852231)) (lf 1417387) (lf 14832771277) (lf 1666395641519816754)) (node (node (lf 7674566190327676371080) (lf 123158187999296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074931) (lf 16443449557) (lf 68727329235005)) (node (lf 7969822190145161576584) (lf 136902151184553) (lf 105180088500219139439820828) (lf 3162419)) (node (lf 106113677893785) (lf 614467) (lf 135805190037671) (lf 3309933))) (node (node (node (lf 84122371432583) (lf 12214255651) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 122059750949006) (lf 66528306159701)) (node (node (lf 12013723795) (lf 123159932829786) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 8120901705) (lf 3162371)) (node (lf 120409073885339) (lf 103916399583387) (lf 139103322218653) (lf 3350935)) (node (lf 811043) (lf 6912794631) (lf 132506789404873) (lf 3309941))) (node (node (node (lf 10403045515) (lf 16107462768) (lf 10403045515) (lf 10403045515)) (lf 1974441) (lf 16174948497) (lf 139104664330421)) (node (node (lf 117110136316053) (lf 16107044965) (lf 117110136316053) (lf 117110136316053)) (lf 9076626847213796245654) (lf 1117012018828214424) (lf 3457297)) (node (lf 121508719763613) (lf 35738221912093) (lf 123709890961617) (lf 3342663)) (node (lf 1026919682631073954) (lf 14027399367) (lf 129757540335786) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 5436448843) (lf 7584194665)) (node (node (lf 9731956871) (lf 12482797626) (lf 9731956871) (lf 9731956871)) (lf 102816485367955) (lf 6241820755) (lf 136905775554777)) (node (lf 48929945346069) (lf 101717107974297) (lf 53332555817045) (lf 3227941)) (node (lf 6509830169) (lf 9298023808194401697964) (lf 2007269) (lf 3440993))) (node (node (node (lf 11208302727) (lf 102265050841116) (lf 11208302727) (lf 11208302727)) (lf 1532075) (lf 15906480269) (lf 135806129692851)) (node (node (lf 3422724115) (lf 131954281152576) (lf 3422724115) (lf 3422724115)) (lf 7852204085) (lf 16443416725) (lf 1711436585662906428)) (node (lf 6107144219) (lf 9150449853405433594008) (lf 123709890977997) (lf 3326259)) (node (lf 123708011454621) (lf 630851) (lf 1108013067185963174) (lf 3285391))) (node (node (node (lf 1138699) (lf 12885426211) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 53331750395921) (lf 112434528969722038816768052)) (node (node (lf 14161436819) (lf 131956025983066) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828646) (lf 66526426865689) (lf 3260675)) (node (lf 981870491076804746) (lf 103366643826842) (lf 8265136760400524181660) (lf 3506497)) (node (lf 1859747) (lf 15503777927) (lf 136905372803273) (lf 3408249))) (node (node (node (lf 13624369291) (lf 16644333688) (lf 13624369291) (lf 13624369291)) (lf 12953428113) (lf 123709085524113) (lf 9298262528114529304756)) (node (node (lf 1677910035) (lf 16643981413) (lf 1677910035) (lf 1677910035)) (lf 35737953558581) (lf 1558296054712647754) (lf 3375385)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 1013431976714764496) (lf 3342667)) (node (lf 56628540137479) (lf 14564335817) (lf 1941613) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 119856968712216) (lf 1335443) (lf 1335443)) (lf 1384585) (lf 7315529805) (lf 132507057856721)) (node (node (lf 44531361898509) (lf 15369453626) (lf 44531361898509) (lf 44531361898509)) (lf 133603213631667) (lf 7852466261) (lf 136905641238745)) (node (lf 88520954929301) (lf 136902151184567) (lf 68725718605909) (lf 3162407)) (node (lf 35736342732825) (lf 1441187618913452064) (lf 7047274567) (lf 3539297))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 14966988999) (lf 133605898215603)) (node (node (lf 3422773267) (lf 14630469699) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 188022394503190) (lf 139104127525053)) (node (lf 3959644171) (lf 1531963) (lf 121510733455517) (lf 3506487)) (node (lf 123708011454609) (lf 1745097) (lf 1908841) (lf 3482023))) (node (node (node (lf 1812062219) (lf 14630469667) (lf 1812062219) (lf 1812062219)) (lf 1368207) (lf 15101206733) (lf 136905641320661)) (node (node (lf 10182981059645553156114) (lf 15033213024) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101717107957927) (lf 123709622493337) (lf 3350935)) (node (lf 1286173) (lf 35738222026805) (lf 1827035) (lf 3195205)) (node (lf 1417379) (lf 5973286983) (lf 9150634525732254580904) (lf 3539321))) (node (node (node (lf 42333143965709) (lf 105565330604086) (lf 42333143965709) (lf 42333143965709)) (lf 16174620817) (lf 7718215763) (lf 16712130743)) (node (node (lf 3691175955) (lf 131956831289446) (lf 3691175955) (lf 3691175955)) (lf 66524816023607) (lf 122610379350227) (lf 3244315)) (node (lf 1812127759) (lf 139100906021045) (lf 1013430876934635680) (lf 3490135)) (node (lf 100616656707719) (lf 14564270217) (lf 16980517101) (lf 9664225296)))) (node (node (node (node (lf 2617319431) (lf 126454038577176) (lf 2617319431) (lf 2617319431)) (lf 1400875) (lf 14027432139) (lf 132506990739664)) (node (node (lf 10805715087) (lf 136351925076026) (lf 10805715087) (lf 10805715087)) (lf 8929043885775664726162) (lf 14832804051) (lf 1121531563521802424)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 68725718605853) (lf 3375401)) (node (lf 53328528744465) (lf 12953559201) (lf 6912794663) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 14966907023) (lf 1099011914909499570)) (node (node (lf 10403094675) (lf 16107044931) (lf 10403094675) (lf 10403094675)) (lf 12685090997) (lf 5973385241) (lf 139104060407996)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 139103322218709) (lf 3391803)) (node (lf 1008911880453030032) (lf 1876181) (lf 66528037642313) (lf 3506547))) (node (node (node (lf 5033517067) (lf 1876131) (lf 5033517067) (lf 5033517067)) (lf 1417361) (lf 16174948553) (lf 134706483601589)) (node (node (lf 99516339626131) (lf 133055940280416) (lf 99516339626131) (lf 99516339626131)) (lf 100617327796375) (lf 136904298930329) (lf 3547567)) (node (lf 121506840682651) (lf 33539064438813) (lf 1585320401323098192) (lf 3342661)) (node (lf 1876137) (lf 5436416009) (lf 15906463915) (lf 3391869))) (node (node (node (lf 918828891648401546) (lf 12214640694) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878470707) (lf 120410819158163) (lf 1117028513516142774)) (node (node (lf 450583) (lf 133057014022256) (lf 450583) (lf 450583)) (lf 35737953542169) (lf 121510733373595) (lf 3359007)) (node (lf 157231907782670) (lf 106115557138589) (lf 1089997568963535010) (lf 3440987)) (node (lf 15503515783) (lf 14698520779) (lf 16980484269) (lf 126453501706256))))) (node (node (node (node (node (lf 548875) (lf 85772107743256) (lf 548875) (lf 548875)) (lf 7046766601) (lf 1663115) (lf 925799)) (node (node (lf 9731956875) (lf 136351656640566) (lf 9731956875) (lf 9731956875)) (lf 102816619602099) (lf 133055135768722) (lf 1693419988130136120)) (node (node (lf 100065759912070) (lf 138555109113976) (lf 100065759912070) (lf 100065759912070)) (lf 66524279021593) (lf 999920078253801626) (lf 3522847)) (node (lf 6509830173) (lf 139100905971869) (lf 1876195) (lf 3318163))) (node (node (node (lf 4764917767) (lf 10469269532) (lf 4764917767) (lf 4764917767)) (lf 102815948431499) (lf 15906513101) (lf 1666395641519685682)) (node (node (lf 1204243) (lf 12885729344) (lf 1204243) (lf 1204243)) (lf 3557187605) (lf 14564368533) (lf 68726792364093)) (node (lf 7969822190145161560200) (lf 136902151184537) (lf 105181121517887267174711324) (lf 3227955)) (node (lf 123705863938201) (lf 680003) (lf 127008828350631) (lf 3342701))) (node (node (node (lf 110512261243017) (lf 12215148598) (lf 110512261243017) (lf 110512261243017)) (lf 1548461) (lf 122059348295822) (lf 68727329415221)) (node (node (lf 14161207443) (lf 14630559834) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424759956) (lf 5973286937) (lf 3187075)) (node (lf 120409073868947) (lf 102816351084699) (lf 139103053717661) (lf 3375425)) (node (lf 1368227) (lf 12027736542807803314182) (lf 132506789404841) (lf 3342709))) (node (node (node (lf 11476787339) (lf 16241279011) (lf 11476787339) (lf 11476787339)) (lf 1581201) (lf 132506252353741) (lf 9298276040563618513108)) (node (node (lf 954862087250813074) (lf 16108003440) (lf 954862087250813074) (lf 954862087250813074)) (lf 1107986675685179542) (lf 1794139) (lf 3178773)) (node (lf 121508719730837) (lf 68723839311917) (lf 123709890961569) (lf 3162443)) (node (lf 1368103) (lf 14564270279) (lf 15839346858) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 6241755211) (lf 7584194641)) (node (node (lf 1187983) (lf 119859250413626) (lf 1187983) (lf 1187983)) (lf 133603213615283) (lf 7852433491) (lf 136905775554745)) (node (lf 48932092846103) (lf 136901614297269) (lf 53332555817037) (lf 3260709)) (node (lf 4362346513) (lf 9298010295745849426076) (lf 1892455) (lf 3473761))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 1400971) (lf 14027415751) (lf 134706483716275)) (node (node (lf 1812127763) (lf 133053792796736) (lf 1812127763) (lf 1812127763)) (lf 4094074901) (lf 5973368855) (lf 1711436585126035516)) (node (lf 50031738724379) (lf 9150418326558640242840) (lf 139103322218715) (lf 3359031)) (node (lf 106113677861009) (lf 630857) (lf 1044962122311188646) (lf 3309935))) (node (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (lf 15906218125) (lf 62128917192777) (lf 112434676543674628493180980)) (node (node (lf 7748434236364146507923) (lf 133055537627226) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828630) (lf 66526963769417) (lf 3285391)) (node (lf 981886983818403986) (lf 103366643761306) (lf 9298154428528259072156) (lf 3522881)) (node (lf 434221) (lf 126457260597382) (lf 136905372803241) (lf 3424633))) (node (node (node (lf 13624500363) (lf 16912449571) (lf 13624500363) (lf 13624500363)) (lf 16174653585) (lf 8855446076609772716176) (lf 9298276040562678857908)) (node (node (lf 3691192343) (lf 16644874360) (lf 3691192343) (lf 3691192343)) (lf 66524279136309) (lf 1558296054712647706) (lf 3424537)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 1013431976714764448) (lf 3359063)) (node (lf 10847144904496058220550) (lf 15638077641) (lf 68727060930637) (lf 100065222246416)))) (node (node (node (node (lf 89070240874630) (lf 123155503644696) (lf 89070240874630) (lf 89070240874630)) (lf 1908905) (lf 5436448781) (lf 16175177961)) (node (node (lf 10035172900632860393480) (lf 126456320278586) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 133602945163411) (lf 6241820693) (lf 136905641238713)) (node (lf 101715631349911) (lf 101717107875993) (lf 51133398294557) (lf 3211559)) (node (lf 35736342732817) (lf 175926223011872) (lf 7047274535) (lf 3162467))) (node (node (node (lf 11208417415) (lf 10469810204) (lf 11208417415) (lf 11208417415)) (lf 3020251149) (lf 14966939847) (lf 1108019665061036242)) (node (node (lf 5570256915) (lf 15033172035) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 188021991850006) (lf 139104597410012)) (node (lf 6107127819) (lf 33539064487963) (lf 139103053766861) (lf 3522871)) (node (lf 864779649611399312) (lf 1876169) (lf 66528037642343) (lf 3359091))) (node (node (node (lf 2885804043) (lf 14631067738) (lf 2885804043) (lf 2885804043)) (lf 11476983951) (lf 16174948557) (lf 136905641320629)) (node (node (lf 86321931657363) (lf 15369764960) (lf 86321931657363) (lf 86321931657363)) (lf 101717107957911) (lf 136903762026649) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 1843297) (lf 3227973)) (node (lf 1482915) (lf 7047028807) (lf 9150666052578913616040) (lf 3187075))) (node (node (node (lf 86321394720907) (lf 12214362166) (lf 86321394720907) (lf 86321394720907)) (lf 16174817425) (lf 7718264915) (lf 16577880295)) (node (node (lf 188435) (lf 133056342933606) (lf 188435) (lf 188435)) (lf 31339772715033) (lf 122610379350219) (lf 3391773)) (node (lf 157232310468630) (lf 103916399599773) (lf 1859683) (lf 3539287)) (node (lf 127005875314855) (lf 15638012041) (lf 16175177933) (lf 119856431841296)))) (node (node (node (node (lf 4764803079) (lf 131951596797976) (lf 4764803079) (lf 4764803079)) (lf 1342096881098178570) (lf 14832738507) (lf 1990771)) (node (node (lf 14026940557) (lf 138550948364346) (lf 14026940557) (lf 14026940557)) (lf 8929061900174174208146) (lf 16443416787) (lf 1121531562716496056)) (node (lf 7969714099905612644488) (lf 136902151184565) (lf 68725987057749) (lf 3244331)) (node (lf 53330676293657) (lf 12953526433) (lf 128108608643271) (lf 3342691))) (node (node (node (lf 40133315338247) (lf 133051376877596) (lf 40133315338247) (lf 40133315338247)) (lf 7315234829) (lf 122059750981830) (lf 1108019114164240562)) (node (node (lf 12013707411) (lf 16241279043) (lf 12013707411) (lf 12013707411)) (lf 12416622741) (lf 6510288969) (lf 1139544861982818492)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 123709890928797) (lf 3440955)) (node (lf 319523) (lf 125358554317000) (lf 66528037642281) (lf 3539315))) (node (node (node (lf 10403029131) (lf 15435874339) (lf 10403029131) (lf 10403029131)) (lf 1974445) (lf 14027399313) (lf 139104933028053)) (node (node (lf 117108525670547) (lf 136354475212896) (lf 117108525670547) (lf 117108525670547)) (lf 828762948696850582) (lf 136903761928345) (lf 3383707)) (node (lf 121506572230797) (lf 68723570860077) (lf 1585320401323098144) (lf 3162439)) (node (lf 1482925) (lf 7047159881) (lf 15235375275) (lf 3416479))) (node (node (node (lf 1171471) (lf 15369420854) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 133604958691475) (lf 2039929)) (node (node (lf 100615582834835) (lf 136355548954736) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023605) (lf 122610245066955) (lf 3408159)) (node (lf 1318945) (lf 139101174472885) (lf 827491) (lf 3490139)) (node (lf 127005875298439) (lf 1679563) (lf 15906480301) (lf 131951059927056))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10200834072) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10920940896786378440712) (lf 14698504331) (lf 24562761830)) (node (node (lf 9731956875) (lf 138550679928886) (lf 9731956875) (lf 9731956875)) (lf 100617462112403) (lf 133055538421906) (lf 1693419987324829752)) (node (lf 100065692762246) (lf 94300641405253634983526424) (lf 999919527894007962) (lf 3178789)) (node (lf 2214797329) (lf 139100905906333) (lf 1908965) (lf 3375457))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (lf 12550774955) (lf 14027432077) (lf 1666395090623021106)) (node (node (lf 1543675923) (lf 15369502784) (lf 1543675923) (lf 1543675923)) (lf 7852171315) (lf 16443482325) (lf 1711436585663037532)) (node (lf 1269787) (lf 136901614182553) (lf 105181121531399715324264476) (lf 3277107)) (node (lf 106113677893777) (lf 811075) (lf 135805189808295) (lf 3162479))) (node (node (node (lf 900812294115631238) (lf 12482723875) (lf 900812294115631238) (lf 900812294115631238)) (lf 1941677) (lf 1712209) (lf 68727597867093)) (node (node (lf 12013756563) (lf 15369715802) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 8120901657) (lf 3195139)) (node (lf 120409073868939) (lf 846779546229620890) (lf 139103053652125) (lf 3408193)) (node (lf 1400995) (lf 15503794375) (lf 136904835915977) (lf 3252619))) (node (node (node (lf 13624270987) (lf 16241680498) (lf 13624270987) (lf 13624270987)) (lf 1974465) (lf 123709085556881) (lf 9298276040563618513076)) (node (node (lf 954862087519248530) (lf 16241279077) (lf 954862087519248530) (lf 954862087519248530)) (lf 1107986125593821334) (lf 51133398278171) (lf 3227925)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 123709890896033) (lf 3244363)) (node (lf 30239321546759) (lf 15638012103) (lf 129757540335786) (lf 83572547584016)))) (node (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 7315497035) (lf 7584161873)) (node (node (lf 1171595) (lf 123157785346106) (lf 1171595) (lf 1171595)) (lf 133602810945683) (lf 5704933397) (lf 136905775456473)) (node (lf 84628054252200188107210772) (lf 106115288719529) (lf 68725987057755) (lf 3309861)) (node (lf 6509830161) (lf 9298023808193998979228) (lf 7047274595) (lf 3490145))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (lf 12550758539) (lf 14966989003) (lf 135805995344083)) (node (node (lf 3422740499) (lf 136352327729216) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 188022394601542) (lf 139104664527069)) (node (lf 3959644179) (lf 9150449853405433495704) (lf 123709890977949) (lf 3408183)) (node (lf 123705863905425) (lf 11953940565911115726914) (lf 1108013067185733798) (lf 3342703))) (node (node (node (lf 2885787659) (lf 548899) (lf 2885787659) (lf 2885787659)) (lf 1400999) (lf 53331750363153) (lf 112434676557187076642734132)) (node (node (lf 1220629) (lf 136354072559706) (lf 1220629) (lf 1220629)) (lf 1396146674501730326) (lf 66526963769369) (lf 3293443)) (node (lf 981886983818403978) (lf 102816283967642) (lf 15101321435) (lf 3547567)) (node (lf 10773348927599370633250) (lf 1646665) (lf 136904835670185) (lf 3449251))) (node (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12953395345) (lf 1728595) (lf 16712130803)) (node (node (lf 204823) (lf 16912449637) (lf 204823) (lf 204823)) (lf 35737953558569) (lf 1558296054712582170) (lf 3490073)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 1013431976714698912) (lf 3408215)) (node (lf 12282306727) (lf 14027399305) (lf 68727060930605) (lf 102264245534736)))) (node (node (node (node (lf 1105927) (lf 10201374744) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 7315628109) (lf 16175177937)) (node (node (lf 10035389081661512728588) (lf 131953878499386) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 133603213598867) (lf 7852433429) (lf 1121531563521933528)) (node (lf 119307817394327) (lf 136901614297257) (lf 68725718605901) (lf 3309863)) (node (lf 53330676293661) (lf 175926222979104) (lf 57731273252903) (lf 3195235))) (node (node (node (lf 13355901063) (lf 15369207836) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 13624729743) (lf 1108019665061036210)) (node (node (lf 5570453523) (lf 827459) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 1777753) (lf 139104597409980)) (node (lf 6107389979) (lf 1414163272303001642) (lf 121510733389981) (lf 3277113)) (node (lf 1008894837687255184) (lf 1745101) (lf 66527500755017) (lf 3391859))) (node (node (node (lf 5033287691) (lf 15033172003) (lf 5033287691) (lf 5033287691)) (lf 11409866894) (lf 14027432081) (lf 139104664576213)) (node (node (lf 99516071190675) (lf 126458870415456) (lf 99516071190675) (lf 99516071190675)) (lf 135802102669491) (lf 136904298930377) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 53332555800657) (lf 3260741)) (node (lf 1417385) (lf 5973352521) (lf 15906660555) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 119858981978166) (lf 112710479126669) (lf 112710479126669)) (lf 1080969475229286544) (lf 6107586579) (lf 16577880247)) (node (node (lf 3691175943) (lf 136354877866086) (lf 3691175943) (lf 3691175943)) (lf 66524279136297) (lf 121510733439179) (lf 3490077)) (node (lf 157232310468622) (lf 139100906021037) (lf 13060754226330580041762) (lf 3359067)) (node (lf 12282290311) (lf 1663051) (lf 16175177901) (lf 123154966773776)))) (node (node (node (node (lf 1543626759) (lf 133051108442136) (lf 1543626759) (lf 1543626759)) (lf 12550774955) (lf 15906480331) (lf 64329148424243)) (node (node (lf 14026940553) (lf 12885450816) (lf 14026940553) (lf 14026940553)) (lf 1482805) (lf 14295916693) (lf 1121530463204868280)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 68725987057741) (lf 3309867)) (node (lf 53330676293649) (lf 106115490054304) (lf 128108608643239) (lf 3309929))) (node (node (node (lf 40133852274697) (lf 136349911810076) (lf 40133852274697) (lf 40133852274697)) (lf 1417387) (lf 114362766901390) (lf 2007157)) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (lf 16443187381) (lf 8120967257) (lf 2023647)) (node (lf 102814874558603) (lf 103916399648939) (lf 139103322218701) (lf 3506491)) (node (lf 352291) (lf 1630279) (lf 108807456308923179341512744) (lf 3178869))) (node (node (node (lf 11476770955) (lf 15436374118) (lf 11476770955) (lf 11476770955)) (lf 1581225) (lf 16175079633) (lf 139104933028021)) (node (node (lf 99516339658901) (lf 138553498501216) (lf 99516339658901) (lf 99516339658901)) (lf 1107986675685277862) (lf 1117015867454554312) (lf 3211529)) (node (lf 121506840682645) (lf 68723570860061) (lf 1585320401323032608) (lf 3211591)) (node (lf 1876141) (lf 5973286921) (lf 15839543498) (lf 3441021))) (node (node (node (lf 1140973579) (lf 126456051843126) (lf 1140973579) (lf 1140973579)) (lf 92484965266054652776169490) (lf 133605361344659) (lf 66528305946681)) (node (node (lf 100615582834823) (lf 138554572243056) (lf 100615582834823) (lf 100615582834823)) (lf 35737953443865) (lf 122610245066907) (lf 3440927)) (node (lf 2214830105) (lf 106115557073053) (lf 860261) (lf 3539291)) (node (lf 8486322021408760414342) (lf 14698520779) (lf 139104396091597) (lf 133050571571216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e302808d0ff5 0x1102484c3eb0779 0x1bea485c44507c6 0x24363a286fb8fca) (w 0x1f943a2490f82ea 0x244e48683949223 0x64448ac13702e9 0x110248bc8cf1136)) (q (w 0x1d3248cc08d08ae 0x246e1cb874d8db6 0x1c0c1cb86d90e95 0x247e093834a923b) (w 0x1d24490c7cf0f99 0xe5c492c6831247 0x24a609b888e924f 0x1e2a495c5790b51))) (q (q (w 0x1f363e6892d8f9e 0x1582497c6850ac2 0x16d434049318322 0x232409b88949267) (w 0x24de37d8786926b 0x1ce249cc7e50f91 0x24ee3c387398fca 0x24f647984510ff5)) (q (w 0x73c3ac87850e1d 0x24e4396493f875e 0x250620085009273 0x17524a1c2e905c1) (w 0x106c4844945841e 0xef24a3c4430837 0x1c124a4c45708ba 0x8ac12b47058db6)))) (q (q (q (w 0x3fc0fb82e49297 0x253e1498348929b 0x254646585111075 0x6444a9c0fb1229) (w 0x255e1ab883a92ab 0x15824acc0e905c1 0x5da4adc4510336 0x257e0c8895d826e)) (q (w 0x1fda4a3c9470889 0x524b0c191031a 0x110a4b1c1c9052e 0x1f54391496588c2) (w 0x73c14087070e47 0x25a617982ca92cf 0x247a4b5c2bf0cd9 0x3b40bc491f86a2))) (q (q (w 0xacc14c496d8316 0x90412186b692df 0x25ce39c874492e3 0x6441ac8393066e) (w 0x68c0d288a292eb 0x228c29688b092ef 0x17cc30d49799142 0x25f6200883092f7)) (q (w 0x1b9a4bfc45f0c35 0x1f1c3aa46e78f8e 0x16aa4c0c3af0f02 0x17cc2ef498383f2) (w 0xe544868178930b 0x22c41b6889c930f 0xe0c1bc88889313 0x1f743c449899312))))) (q (q (q (q (w 0x117c2b8498b8fb6 0x263e1bc834a931b 0x1f624c8c2e90249 0x1e443c749938dba) (w 0x157c4cbc74b132b 0xc9426d869e9333 0x266e2c3858b11da 0x1cc24cec4690ae1)) (q (w 0x24dc2af46d58daa 0x1f6c3ee87468e63 0x4f40a08014933f 0x268e3f287769343) (w 0x1b6439f49a58f0e 0x1cee3ee873a934f 0x269c3be49a98dfa 0x21244d0888c934f))) (q (q (w 0x215642a80149343 0x26840a1813b027e 0x26ae4d187d89343 0x524d6c53911bd) (w 0x213400a49af90de 0x216642c8014909b 0xe32424c8490029 0xef24d8c39f048a)) (q (w 0x14fc29d89b388b2 0x26ca4dac56d0ae2 0x114c2b749b38a56 0x136426983bd0a7e) (w 0xef24dbc551136a 0x1aea4dcc53f0a76 0xe524ddc381048e 0x3c0a649bd932e)))) (q (q (q (w 0x114c1de414d829e 0x524dfc8a7029f 0x1cb242dc3bd10b6 0x248c342472d8fca) (w 0x270e39687449383 0x9e419c49c5859e 0x272636c8732938f 0x1ad24e5c703059e)) (q (w 0x1dc24e6c5890b16 0x274637f89cf8f9e 0x1f943b649d38966 0x1bfa4eac7c90edb) (w 0x272416849d78daa 0x30408349d98e06 0x2116422801493b7 0xef24eec1f905cd))) (q (q (w 0x12fc44245358a6a 0x1db43c349df90f2 0x1f6e3ee87da93c3 0x237236cc6d90e05) (w 0x1c0e43c88a305e6 0x1c9a4f1c25903c5 0x1b3638682830d9a 0x1ada4f2c751075d)) (q (w 0x78a4f3c5890b16 0x1c42437c8f110de 0x1b02369c1cf0da6 0x18c12b47118cee) (w 0x31c169801513d3 0x27ae10f834d0692 0x278a4f6c6510d35 0x8fc1a449e384be)))))) (q (q (q (q (q (w 0x18da4f8c36b13df 0x27d62c289f38b16 0x17924fbc0690691 0x1cec39749f98456) (w 0x18da4fdc2d10672 0x15e42f049fd8ca2 0x28062a886c093ff 0x1dbc501c7dd0ef1)) (q (w 0x18f2503c4ed140b 0x11d42764a098af2 0x283613388fe9417 0x283e33786510d2d) (w 0x28460e281c905bd 0xb04254816501cd 0x10f420e83bc9427 0xad416f4a158ade))) (q (q (w 0x28562298a14942f 0x278a509c0b91425 0x278e50881f9142e 0x95a508c1f90b5d) (w 0xf340368a1783f2 0x1b604784430882 0x23d450cc4751191 0xd641ab88409437)) (q (w 0x22541ab8838943b 0x20f41ab8898943f 0x288e48e81789443 0x27a611489e90699) (w 0x2896419812b1185 0x289e2c2858b0c69 0x28a644a81291071 0xda4515c2850691)))) (q (q (q (w 0x161c2c58698945b 0x1b5e36b87b0945f 0x230a3d8c06b0bc9 0x28c641988df0a36) (w 0x28ce120824b0bc9 0x28d62c484250c05 0x28de1d983b708d9 0x1a3451cc2110659)) (q (w 0xf2c221468d857e 0xcbc0ec832a9477 0x75c0ee832c8657 0xcbe3e787b8865b) (w 0x1f943da47b98e7a 0x1aac4cf83928fcb 0x1edc3ee872e947b 0x1ed64c987b4947f))) (q (q (w 0xd2a4c9c4470885 0x1f2a520c2b30576 0x25cc19c4a438fb6 0x1f543614a458726) (w 0x29263218684948f 0x1eda525c4cf0d09 0x1f943e447b78fba 0x293e1f98046949b)) (q (w 0x1a528c7450729 0xf32361c6c50d86 0xdc22146c587c6 0x2956320862494a7) (w 0x295e16789390d0d 0x1b1622286c50881 0x29660e281c704ad 0x296e17882f31041))))) (q (q (q (q (w 0xef252ec9730675 0x1b6c3a04a5f88b6 0x1d0632086aa8db7 0x15ea525c2f91495) (w 0x1f62530c1cb0b0a 0x1ac2f44a638e72 0x10042224a6580d2 0x19403385e894cf)) (q (w 0x29a6179839680cb 0x1782535c7cd0d0d 0x86c12b4a6d8be6 0xd4435c4a6f83ca) (w 0x17cc35a4a718c7e 0x21e433988dc94e7 0x29de13d862694eb 0x29e6338866f0af5))) (q (q (w 0x15ee33b86790af5 0x140429ac5310a69 0x1aec16186b494f7 0x82401a81fe94fb) (w 0x1a412b4a7f84ae 0x2a0e13d83389503 0x110a542c4790a01 0x170c30d4a8788b6)) (q (w 0x2a2e2f5861a9513 0x1d92546c4a70d75 0x14a44d947658faa 0x1afc2b685711367) (w 0x2a4622f856a951f 0x1ae2549c5b30d0d 0x197435c4a9586de 0x2a6617c88ae952f)))) (q (q (q (w 0x26fa54dc3c70b51 0x14ac1de49bf88b2 0x2a7e1af882c953b 0x1402550c4a10779) (w 0x77413b4aa38a56 0x186c10a85d2954b 0x2aa625183bc954f 0xef2555c2450711)) (q (w 0xf941de4aad89ae 0x1a7415f866a955f 0x14a454e4ab18d2e 0x2ace2638684953b) (w 0x1a5c34d82170ba1 0x2ade10a869c956b 0x53a55cc22d04ad 0x91c51a414f88b2))) (q (q (w 0x2af622f843c9577 0x1ab2404c8090029 0x1d4236ec6dd0fb2 0x1d461d78007148e) (w 0xe7a0e8c1d10029 0x11a41de4a399472 0x1a5c2c58ab088d3 0x15c4211856c948f)) (q (w 0xec41db84e3157f 0x2b0e149834e9583 0x2b162b783eb0ad9 0x1402563c4a30d69) (w 0x26f42ae4ac98932 0x2b2e2288560937b 0x2b36149867705cd 0x27b2567c4a70c69))))))) (q (q (q (q (q (q (w 0x100421e49ed8cde 0x2b4e29686b895a3 0x2b5634b82170d35 0x1572366c6cd039d) (w 0x2b660ba8ad7926e 0x18f256dc0ef02e9 0x16945304add8526 0x2b8614382e095bf)) (q (w 0x5da571c7dd0df9 0x26a419d4ae59352 0x2ba60948adb15cf 0x2bae16689d702f1) (w 0xe4a576c3670725 0x1b743bb49c19382 0x154455e46dd89d6 0x2bbe4f08560957b))) (q (q (w 0x68c1cf4af18966 0x1de6571877895e7 0x2b8e09b84ef122a 0x2bd623b84710ea1) (w 0xef257bc6710d31 0xe5a57cc4d909a6 0x13445564afb8606 0x11962328468955b)) (q (w 0x11a615c82c30691 0x5dc57ec9370ac1 0x2c06094817495ff 0x2b6c07784c113a5) (w 0x1f9c0c088049607 0x2c1e28784ee960b 0x1102584c20904ad 0x1572585c06b00c6)))) (q (q (q (w 0x2c3e2768b0d934a 0x1df431087910f75 0x1b443a1876a9623 0x177a589c00707f2) (w 0x2c5e1fe8b158bf2 0x17a258cc2930c6d 0x27243b94b1b880a 0xd3258ec2cd1393)) (q (w 0x275c1664b1f86a2 0x1572590c17513af 0x10fa3b8c771125a 0x27440bc492d80fa) (w 0x5d2592c4b11647 0x274c0ba4afd95fa 0x2b0a593c0fb13a7 0x17142d54b29845e))) (q (q (w 0xc5417245c583ea 0xdb45794b2b83e6 0x1d6e3ad83ae965b 0x26da597c99f0d59) (w 0x19bc3604b318362 0x2cd630986969667 0x1dca59bc98b0d4d 0x6bc2b847738f22)) (q (w 0x1e4c3a68aec9673 0x1cd63a7873495db 0xefc59dc4470879 0x1104019843c967b) (w 0x2d0618c869a967f 0x2cfa5a1c35f0671 0x6c41cf4b4588be 0x1e443f086ac968f))))) (q (q (q (q (w 0x1cd4168478f8f1e 0x10f459f83cc9693 0x2d3649b81769697 0x2d3e01c803705c9) (w 0x15aa5a8c3cd087d 0x26942af4b53896e 0x2d5e07d817496ab 0x2d6621484250ad5)) (q (w 0x19343ac87850f85 0x8441724b5b875e 0x2d7e4e784b096bb 0x3141704b618f16) (w 0x2d960fa85aa96c7 0x2d9e32a82890c6d 0x16c23aac755075d 0x25142d84b698796))) (q (q (w 0xb0c1a549458b52 0x2db62e0869696d7 0x1ad25b7c3f71695 0xff45a54b718ca2) (w 0x2dd61de814f16e7 0x1742551c3ff1545 0x2de634e8b77841e 0x2dee32a82890c71)) (q (w 0xeba5bec13709dd 0xae433647598eb2 0x1b025bfc6350c7a 0x1e443be4b818aa6) (w 0x2e0e0a385068efb 0xb323bbc9110eed 0x1ec0b7491181f6 0x2e1e29886b4970b)))) (q (q (q (w 0xe4a576caed0ab9 0x14ec35a4b899246 0x12842b84b8b8cae 0x14a44a04b8d8ade) (w 0x2e464dc86b4971f 0x2a425c9c54f0d81 0x16cc3404a918aa2 0x2e5e33a86c0972b)) (q (w 0x1aaa5ccc4470ac1 0x170430d4a6394c6 0x2e76093834e9737 0x2e7e170803505bd) (w 0x1a6a5d0c17f15b5 0x72414e4ba38626 0x19962c58664853b 0x19aa334c58b0cd1))) (q (q (w 0x72414d466b8b16 0x7fe0e281fe8537 0xa62333c58b0ccd 0x162c4b542998392) (w 0x19b62c5866c92d7 0x17522e8c5870ba1 0x162430145d58b0e 0x174e2c385d28c07)) (q (w 0x28424b7c1c912dd 0x72c53c4a118cf2 0x15ee0e5857a94f3 0x2db256ec67715b9) (w 0x6fc10e4b6d8ce2 0x16fe2bf85be843b 0xfe2326c5830c99 0x160c32743f98746)))))) (q (q (q (q (q (w 0x192e2c1864a8c9f 0xa02141c1c10505 0x70413f42818382 0x17c62c085f084ff) (w 0xf120f6c1bd03d9 0x70c2bb43c58742 0x2d162a88b448aef 0x2502595c0ff1655)) (q (w 0x15444da49418aa6 0x296652c8a7e936b 0x278a4b3c1c112cd 0xe8c58949e38732) (w 0x2bd61d28af494ff 0x28524f5c1d313d5 0x61c48a4a158762 0x1b3e36780069627))) (q (q (w 0x1a368c6d1000d 0x1b2400346c78d8e 0x1e36580068d93 0x73a365c707039d) (w 0x1c2c0e747078e12 0x1c2e38681ce8e13 0x81a0e7c70f039d 0x1d4c1d742078e36)) (q (w 0xebe3ab83ae8e1b 0x181a387c7a90c0d 0x1ebc303471b8f5a 0x181e3d386068ea7) (w 0x1bb237ac7dd0de9 0x1ecc37146ed8f9e 0x1bbe3c886ee8dc7 0x1bc237bc7910ded)))) (q (q (q (w 0x1d3c37c46f18e9e 0x1d3e3ea87948df3 0x1c4a3abc7d50eb9 0x1f5430347138faa) (w 0x1d763eb87968c0f 0x1c1a363c7d70d8d 0x1f5c38647078fae 0x1e463e387988e1b)) (q (w 0x1b22392c7c70e49 0x1f1c38446c98f8e 0x1d563e387548e13 0x1a3b4c7ab0ed1) (w 0x1eac38540078f56 0xebe3d583ae8e17 0x1b3a3b0c7850ec1 0x1e143ac46cf8f0a))) (q (q (w 0x1c663a187188eb3 0x1caa390c7430e41 0x1d0c368472b8e86 0x7160e280148da3) (w 0x520eac1d50029 0x71c00a41cb8396 0x7260e48014838f 0x520e9c1d30029)) (q (w 0x217c00a474390a2 0x1e5643380148f0b 0x523cbc8630029 0x21ac00a4799904e) (w 0x563f580148f4f 0x78a006c00d03c5 0x4c0f140118022 0x15f41d385768027))))) (q (q (q (q (w 0x15de33c89e283c7 0x1ec2036c00900d9 0x5fc57447a980d2 0x1eb60c58b028f57) (w 0x10f23d7c3b91429 0x1afc5ba47b1877e 0x1cec19c47b39402 0x1f3e0968b428f8f)) (q (w 0x1f56008800d0391 0xe4a3ebc13715b5 0x32c31b47dd86ae 0x17fc55347eb8906) (w 0x16dc2dc893e904f 0x16e63a683948b6f 0x1ca2428c77902ed 0x2754258485f8d9e))) (q (q (w 0xfec5a548638d0a 0x1f1e3e386fc90cf 0x2d5a435c9210d0d 0x126c56749e38256) (w 0x18dc24e863c942b 0x2ba61b286d2959f 0xe4a581c65316d9 0xe525a1c3590606)) (q (w 0x3142414b75965e 0x2e9e0fe82e4974b 0x119c5d4c1a90add 0x248c3434bab8a82) (w 0x186c2d98bad872e 0x2ec62378638975f 0x4ac56d4bb384f2 0x250e13c8942976b)))) (q (q (q (w 0x2d7a4b3c2ff12cd 0x2c0a5afc6ff098e 0x1d341c94b0389a2 0x2ee64d584ec976f) (w 0x3bc2768a050961 0x1a0a5ddc475098e 0x3c44314bbd8c16 0x2efe33886c090c7)) (q (w 0x1aaa5e0c77909d9 0x2ee61af812d1772 0x1aac3e7861f09d9 0x2f0e03f8a7e8f9f) (w 0x1ae25e2c27b1641 0x90c3014bc786f2 0x177c5e5c5e91793 0x2d7e0778b5e979b))) (q (q (w 0x25625e7c0f10961 0xbe4431495984f2 0x3bc0c38b2490c7 0x29c43424bd1898e) (w 0x1db43a687c90726 0x19e43604bd38eea 0x17c43ac87a297ab 0x18825ecc23b17af)) (q (w 0x2f762578bdb8b32 0x2f7e166861f0d09 0x2b6a5f0c0470241 0x1d1457d4be3830e) (w 0x2ee25f3c6fb17cb 0xd441cf4bb98a36 0x1a1430582e90d52 0x2fa63e487d90d02)))))))) (q (q (q (q (q (q (q (w 0x1ad25f5c1270a09 0x10045e64bed8cba 0x2fbe0938b56979b 0xba45f8c63f0d35) (w 0x4b43e74bf38d56 0x146c27647cf8a36 0xb0c35d4bf58256 0x2fe6161866897ef)) (q (w 0x1aea5fdcb1109d5 0x177a5fcc6b517f2 0x65c4de4bfd883a 0x30062118aa697ff) (w 0x300e2a285470779 0x2fe4563c4a1158d 0x301e10485aa980b 0x2a2a3d0c7a10be1))) (q (q (w 0x302634086a70b66 0x13ba605c2b90695 0x186a606c12b10a2 0x2dfa607c3e707c6) (w 0x177a5bfc6750af2 0xaac3264c118af2 0x18da609c6810d0e 0x1e042924c158cb2)) (q (w 0xffc2ef4c178eaa 0x17cc6074c198bea 0x30764c5855c9837 0x265c2ae4c1f8d56) (w 0x101c2824c218726 0xf9c2d54c23828e 0xdbc1a64c258b62 0x2d865b0855c984f)))) (q (q (q (w 0xa6a5ffc35717fd 0x30a61a7834d056a 0x25ea615c73102e9 0x186a616c3eb07e2) (w 0x4fc1a64c2f87e2 0x3242424c31845e 0xffc5518c338a0a 0x30d62a783b70a56)) (q (w 0x24aa61bc4650add 0x89c301492b8cea 0x49261cc5e90bbe 0x284e1cf81231426) (w 0x30263ed89211811 0xb7a61dc5ff17f1 0x39a61ec6770526 0x39e09181250172))) (q (q (w 0x14ce29b85330779 0x177c2f484291791 0x1c2438e821c9793 0x31062ff86b4987f) (w 0xb9c17282b30539 0x31162fa85de9887 0xef2623c5c70b51 0x2422624c4dd09aa)) (q (w 0x2ac2484c4a10846 0x186a558c3b30b96 0x30cc2804c4b8bea 0x31361ac83929867) (w 0x1a62627c3590729 0x2c52628c65f061a 0xddc35d4b1587fe 0xdcc35c4c538bf6))))) (q (q (q (q (w 0x315e38a81ec98ab 0xd241a680c70535 0x62c0778af098b3 0x316e186869a95e3) (w 0x19aa62ec6bf0cc2 0xe1c35d4c5f8586 0x1a72631c5fb18c3 0x25ea632c5cd0422)) (q (w 0x29842ef4c678b66 0x31ae232897a98d3 0x1b2a636c3591379 0x11946254c6f86aa) (w 0x31c64d184ea9897 0x316e337865518b5 0x1ae24f7c29313dd 0x3b40ba4c738496))) (q (q (w 0x2e9e07f8ba698eb 0x2faa63bc4230779 0xa4c1a54beb8a12 0x1954146863898f3) (w 0x1a9c2238a8a98f7 0x143c3c387d90ab6 0x31f633786969517 0x18d263fc2450691)) (q (w 0xfdc3d847eb8fd6 0x1f3e1af87ce8f63 0x268c25787b109d5 0xedc61947b18eda) (w 0x1742640cbcd1792 0xf945a54c83842a 0x12644a04c85887a 0x1d8c1d683c4990f)))) (q (q (q (w 0x16405686d114fe 0x12bc27584ed004a 0x1d941fc40ad8962 0xa9c32743ad93ca) (w 0x1ada3b2c6210c4e 0x78c3b24c898bf6 0x1d643e0879b1917 0x12744a04c8d875e)) (q (w 0x13045e74c8f894e 0x2cd66478b34979f 0x2fb629a8bed0779 0x2daa640c4011901) (w 0x18fc34f4b6b8572 0xdc01681209923 0x14cc282402d879a 0x12bc01283c49927))) (q (q (w 0x182c3534c958962 0x2fe264bc6410d02 0x2b264cc3bd0bf2 0x2e5454540ad88ea) (w 0x1e24604878a9517 0x30b456384de972b 0x1f245454c098be6 0x1db43f28bdc9517)) (q (w 0x2f7623a86411516 0x326e1fb858d18d1 0x10f2643c4a1190d 0x137c4848c9d878e) (w 0x327e2008c871866 0x1e2c3ed8921192d 0x311264bc55b0f12 0x1f342ae4c4587fa)))))) (q (q (q (q (q (w 0x1c36386875e8f9b 0xd22650c3b30a95 0x290c3404ca386de 0x325c306860f0d4e) (w 0x187c1664a438c82 0x329607d8178992f 0x29ca3d8c4750f61 0x13aa653c535191e)) (q (w 0x1db423a80ad1936 0x69c1cf4c9b9346 0x1d643e1864a9953 0x32b620e8aa09957) (w 0x1a9c15784931955 0x51428344938d5a 0xff421e4cab88fe 0x297e22a8a5e995f))) (q (q (w 0x2dca658cad712b9 0x2b1c1de4b738762 0x1e4a659c5f3185a 0xedc26f4cb59236) (w 0xad414c4cb78762 0x2a6e2e18a9a9973 0xb8214bc297069d 0x1de40bd4cbb92d6)) (q (w 0x12ca65ec13709de 0x268c0564cbf877e 0x33062ae87870eda 0x9fa428c85109d9) (w 0x191400386270e4e 0x1a9c012859901f6 0x1f6c25784b10bd6 0x1e243b687e51936)))) (q (q (q (w 0x4c409a81370f0e 0x11d4587855d1982 0x330e3028cc08c8b 0x326e2ae8c9b0f0d) (w 0x1582662c7590f85 0xefc4c94cc7897e 0x33261e584449327 0x2da2665c553177d)) (q (w 0xf2c2d74ccd83fa 0x8242d74ccf83fa 0x27943ab8c9499a3 0x33563b987ba99a7) (w 0x30ea646cc8d19a6 0xc9c34e4c3b876e 0x311a66bc6710b92 0x10941de4c47878e))) (q (q (w 0x17fc5b88aa699b3 0xf242214cdb877a 0x337e23a84b099bb 0x2702670c475095d) (w 0x11d45924ce38c82 0x281425a4ce581de 0x269c19d4ce789d6 0x2ab42958c3299d3)) (q (w 0x32664dc8c9899d7 0x1a6a676c6751401 0x197c35c4cef8cbe 0x33ce0c38ce499e3) (w 0x15c42b784d71371 0x33de0768aea99eb 0x1ada67cc6590d71 0x10a430d4cfb8cb2))))) (q (q (q (q (w 0x114c5564cfd877a 0x3406191869c99ff 0x1a6c1cf84a718bd 0x340e34786c098bf) (w 0x1a64682c4a30cd5 0x342633986c09a0f 0x1a9a685c521183d 0x108403d4d0d983a)) (q (w 0x343e09684ec8843 0x2512688c6730d39 0x3140e249458af2 0xde44144d13806a) (w 0x34562878511110e 0x179268bc50f18d9 0x8a41a64d19845a 0x2bb62908aec9a37))) (q (q (w 0x34761b385211379 0xd3a68fc3031109 0x26646274d218456 0x15e42f44d238a1e) (w 0x349e1af86ac9a4b 0x3082597cb2f189d 0x1b42610c4cf0606 0xe4a694c12f0266)) (q (w 0x313a695c2fd06c2 0x1b3a696c35914ba 0x20a2697c131026a 0x6440c288730706) (w 0x150429e83bc9a63 0x2ffa69ac56b1a67 0xbec1c94bff8a22 0xff448c42fb86a6)))) (q (q (q (w 0xd3415a834e9233 0x34e630b84429a6f 0x21f400980111089 0x145c289870c9a77) (w 0x268c3b680ad192a 0x190431040ad88ea 0x34f62a98ad08e1b 0xfac1f2850f10ee)) (q (w 0x2b2c4f08cd29a7f 0x63c23a850b0a1a 0x327c04688770fda 0x21f435f8671128e) (w 0xecc25b887b10ea 0x24ac4418555079e 0x30b4440860510fe 0xfc41f28d3f110e))) (q (q (w 0x14343b68cd29a83 0x21dc3c384750a16 0x1b040c785531596 0x21ec43a808d0fda) (w 0x19f46464d438c0a 0x2fe423a850b0a1a 0x10fc2a985d710ee 0x21ec43a8d430886)) (q (w 0x220c44386050a12 0x21fc4958d410b52 0x221c61688810c0a 0xf3c1d984b71a7e) (w 0x2fe61f583e507e2 0x10f42a98cc110ed 0x1b02646c84310ea 0x1fb40c78c8d0872))))))) (q (q (q (q (q (q (w 0x21fc4958883011a 0x34fe1328872991b 0x35060c781910fda 0x154c2eb88771936) (w 0x220c6468443087e 0x12dc42188751256 0xfc42d48bf907d6 0x2202646c87f07ca)) (q (w 0x221c669897b0892 0x78c5fd86410c86 0x273c64a875f0eba 0x1e1c275855b0ef6) (w 0x327c43b87b108ea 0x10f4441888507ee 0x323435f86750ce2 0x21ec43a887d10fe))) (q (q (w 0xf941f883cf096e 0x190e5fc855507d6 0x34ec41483710699 0x98c093812b10e2) (w 0x5dc4ae824704a2 0x15743c987050c36 0x10043f68877031e 0x10f403e8091011a)) (q (w 0xecc25b887d128e 0x2fe41f583e507e2 0x1d7632186051102 0x2c1c0bb83f71259) (w 0x268c115834d024e 0x1e4c3c388710e0a 0x26f42ae835106b2 0x21dc13388730322)))) (q (q (q (w 0x25ec443875d0aa6 0x2fe432186051102 0xfac1f283f1096e 0x6341818a228c87) (w 0x99c3f6887301de 0x1fb23aec07d011a 0x24ac046888319e6 0x1d74440860510fe)) (q (w 0x154421e840110ee 0x2214405894700fa 0x21e455684d90aa2 0xfc41f283eb0c86) (w 0x12dc43e83b10766 0x1d762888b0e8c87 0x21ca496c00d1a75 0x63c0c887ed04ea))) (q (q (w 0x21e4287864517f3 0x210c43a85510c8b 0x21da646c883096e 0x3022646cc8d0aa6) (w 0x2b1c43e86431932 0x2ff45394c9b8be6 0x2ff62e0869314c2 0x25ec2f98cb31936)) (q (w 0x323643e8c8d110e 0x25ec2f98bfd1965 0x326e681861a97fb 0x1ec43c3818b0ab9) (w 0x312443c880b0a1e 0x221c64d85f5155a 0x220c25b887d17fa 0x2f740564c9f991a))))) (q (q (q (q (w 0x1a041ec86411516 0x1a9c2ad87df1242 0x210c43a850f172a 0x2b632084b710f6) (w 0x1ec635387b10fb1 0x5f4672807d0885 0x21e457c856f1016 0xef444384a1015a)) (q (w 0x21f42f585f50be6 0x32344418643096e 0x1b3c09a84f08fbf 0x2bc2ef879b07ee) (w 0x1894012857503c6 0x11d467084b10c42 0x268c3f2884310ea 0x190434087c90eda))) (q (q (w 0x186c2d98883096e 0x22143ef8aa70b1a 0x1f7e321887d193e 0x32cc61d89b91811) (w 0x21f464f87df110e 0x2b4443b47df8c86 0x18d23efcc8d0fbe 0x34ea545c4a30932)) (q (w 0x175c31d828f04c6 0x1b043378aa70bee 0xef442284a30932 0x110c1fe84050122) (w 0x1f7c321887d087a 0x2df4146887095a3 0x9740ff89a3001a 0x157458482570f0e)))) (q (q (q (w 0x18e431a850f0bba 0x32cc2518499110e 0xfdc21c83fd077a 0x1afc32184b710fa) (w 0x2e562a8887917f2 0x258c2878cb110e1 0x12646598639110e 0x12dc43e83b70946)) (q (w 0x17d412885e497bb 0x23c0488bdd077a 0x2fe45ca843f00fa 0x2b4435f855110f2) (w 0x34f443b864310fa 0x93c4ff4ad18fbe 0x16c454583bd0bea 0x1f7c56886750af2))) (q (q (w 0x120a3efc64310fa 0xff4065843d0aa6 0x1a4c1de86370c6a 0x19d42bc89451516) (w 0xde435d49459256 0x20a44ae85f910e2 0x143c2888705110e 0x158466187930a12)) (q (w 0x21e43f68451031e 0x154403e808d10ee 0xff421e843f0aa6 0x21c2568c84310ea) (w 0x221c4ae86b91a2a 0x2e563c9850f0e0a 0x1fb40c78acb1986 0x210c43a807d011a)))))) (q (q (q (q (q (w 0x24b25eec55110f2 0x318c2ed83851612 0x221c4148ac70d72 0x128443e850f0a22) (w 0x302664388770946 0x330a646c2650fd9 0x2f7421f8c091a82 0x210c43a855110f2)) (q (w 0x321c43b84a30942 0x25144418ad1077a 0x190c25b860510fe 0x2f763ef888110fa) (w 0x63c6608b951595 0x2f444058af910f2 0x1b04338888508ea 0x110c03e808d0fda))) (q (q (w 0x128c643887717ba 0x21d456883bd0942 0x251444184b71086 0x1f7c440860510fe) (w 0x33023efc87d0c86 0x8b403749458a1e 0x2e56115834c95a3 0x2c1c4388bdd824e)) (q (w 0xd4435e88871a46 0x1e1c3a689a3072a 0x21cc0cf85610f26 0x327e22382670c2e) (w 0x156c3c3847518e1 0x21dc1fb84b71812 0x30265cb8883190e 0x5ac0b4837500f5)))) (q (q (q (w 0x2c4c093882910e2 0x1c142028adb176a 0x12c403e8775088a 0x2e5c441847519ca) (w 0x202c43f818701de 0x1fb425284d30c0a 0x11840a784531102 0x12dc2a8845f0ad2)) (q (w 0x15a643e87df1212 0x302622384311811 0x63c5398945110d 0x210c43a84630fda) (w 0x2342364c718b1a 0x220c604844518e2 0x242432184b7172e 0x15a443c887d0fbe))) (q (q (w 0x17a2604c4a3076e 0x8ac14b8c7194c2 0x5dc4228871024e 0x10c4047809112ba) (w 0xfdc64f4cb180fa 0x1e4c3828cb1088a 0x118c3f6818f0ac2 0x302443f86051102)) (q (w 0x1f7c4848447096e 0x128c2b4887910fa 0x327e30b89f89813 0xd7413c821d0679) (w 0x220c38f86ad0c72 0x29fc23a86cf081e 0x13b403f808101ea 0x4dc4ae891516fa))))) (q (q (q (q (w 0x268c3ed8c9f10e2 0x1e1c3c487050db6 0x63c28785610f26 0x118c53987ed110e) (w 0x210c43a86051102 0x15e45454cb1888e 0x1e4c2dc88729987 0xd44698856104ca)) (q (w 0x242422384b70d72 0x13b22dcc4a310fa 0x11b2669c55b134a 0x143c4438cb30b72) (w 0x111c321813719a6 0x330c4418475076e 0x12642178cb110fe 0x24242b488790946))) (q (q (w 0x1afc25b87df10fa 0x16e43014cb19812 0x27e464f846d04b6 0x21e43218cb110e2) (w 0x302421783b70ad2 0x29fc27845b98fbe 0x220c07a8c0988ea 0x4dc03f80811822)) (q (w 0x268c438895d122a 0x1e4c3c389f90e0a 0x18140c78acb10fe 0x109422b88810fda) (w 0xef420d840908aa 0x190c25b884310fa 0x15a443c85b90fbe 0x32404888448837)))) (q (q (q (w 0x2504282894700c6 0x24242a98c870802 0x21da22bc87d0fbe 0x111220dc4570836) (w 0x15a62018457811e 0x95a2dcc4990905 0x8b42f4841b0b4a 0x95c2d386c08fbf)) (q (w 0x251e047841b045a 0x32c658481ff04ad 0x23c0048947045a 0x95c2d285e8928f) (w 0x10cc3ef8b5099a7 0x106c04780090c86 0x30ea3efc405128e 0x143c4438cb317fa))) (q (q (w 0x21f44418cc10a12 0x251e25b884310ea 0x156a5fec6751985 0x2d0c439455b8a1e) (w 0x5f45a1c8851016 0x15bc26884d30356 0x151c66d4cc38942 0x2ffc6968829110e)) (q (w 0x21e44b08877026e 0x1b0450088730aa6 0x21c410d826704d2 0x2a9c4fc85e514f2) (w 0x311422a85f514c2 0x21f443f86051102 0x186a2a3c3fd076e 0x311422a85f50b3a))))))))) (q (q (q (q (q (q (q (q (w 0x18fc35e88868b3b 0x18841a885090a1e 0x280c3db833b09da 0x11d43ba876f0db6) (w 0x21dc43c813719c2 0x21c436085530aa2 0x15d42d088830436 0x177c60885e513f2)) (q (w 0x10ec12b4cdb877e 0x16842ec85a50d82 0x338423a8a0699e7 0x16ac0f880129a07) (w 0x220c3f586930caa 0x32dc09b850f1a06 0x154c2a8887710f2 0xefc25b887d0d7e))) (q (q (w 0x106c1e58845076e 0x146c41446938fbe 0x15bc43b87b1034a 0x138c4418c810c82) (w 0x2efc5cb888509be 0x17a411588710d26 0x10a42fc888719e6 0xedc66d85eb0bfa)) (q (w 0x190c2a3859d07fa 0x24c226fc41b096e 0x2efc65b459d93c2 0x151c26f8433029e) (w 0x190c25b887d076e 0xfdc66d44df8836 0x2fa22a3c50f09d6 0x1e44439870f0356)))) (q (q (q (w 0x188434281e30606 0x2be4442880b0c82 0x11d42a38879155a 0x1f243b787b71406) (w 0x321c43b8ce10eda 0x221c20d83bf096e 0x190c26f83bd158e 0x326a2a3c58d10fa)) (q (w 0x22042168aa7086a 0x21fc53086050bbe 0x221c5fa88290a8e 0x1dbc5018475158e) (w 0xef4643887719c2 0x12dc43e864309be 0x151e20d83bf1106 0x1912349c5db04ad))) (q (q (w 0xcc01c8693168a 0x12dc4218875079a 0xef464388770836 0x220c43e864309be) (w 0x62c4a346458a8e 0x134426a88791016 0x330c395827e8f63 0x78c15085510f3a)) (q (w 0x1894310868510f2 0x1ec44428641015a 0x16341e58845014a 0x1dd43a687df0c8a) (w 0x17ac3b687c90f6e 0x11d45fa88290a8e 0x12dc670876f1406 0x21dc20d83bf1106))))) (q (q (q (q (w 0x190c26f83bd190e 0x156c43c40ad90fa 0x1e1c056844708be 0x321c43b8ce10eda) (w 0x21f432184df077a 0x106c1df8883096e 0x191602b8a7e815b 0x5dc052851701f2)) (q (w 0x211468184f102ea 0x5c41e5812702fa 0x934125887f02de 0x2b444086030c0a) (w 0x210c3508bf51052 0x11d425284a10fbe 0x1dbc50187750e0a 0xef4643887719c2))) (q (q (w 0x12dc43e864309be 0x151c20d83bf1106 0x24540c88526815b 0x29fc3b480f90f06) (w 0xcec206805b07f2 0x21cc09b8d0309e2 0x54c1bc838310e2 0x1b6c38284751086)) (q (w 0x33843b78a030eea 0x202a2a3c351110e 0x144443c8af91742 0x151c414812b1a06) (w 0x21fc1e58845014a 0x32cc35c88810c0a 0x1dd438280ad110e 0x106c1df84b719c2)))) (q (q (q (w 0x128c25084890fbe 0x137c1de8c8710ee 0x2b6441887d0c86 0x151e2878bf90ab9) (w 0xcc3b4c03904ad 0xd44115834912c6 0x21cc627839510e2 0x1d3420d8bf904ce)) (q (w 0x1f7c25b85470f26 0x18144408cb3110e 0x21dc0568bfd10fe 0x21f432183bd190e) (w 0xe4349403389be 0x2d2c55383cd086e 0x106c2a88aad08be 0x2ff443f86051102))) (q (q (w 0x190c26f83bd015a 0xcc43c40ad90fa 0x187456f4033815a 0x14140648500815b) (w 0x137e3a68afa8837 0x2ab22a3c3850d71 0x2e92321c4d11896 0x269427546938932)) (q (w 0x281425747b18aba 0xa341a447df89e2 0x251e6628c129263 0x15ba496c87d1259) (w 0xc6c1cf4ac788c2 0x2aba5d0c37b15f7 0x1afc2208443083a 0x2e965d58af8955f)))))) (q (q (q (q (q (w 0x24b25f4c37b073d 0x5c25fcc37f06f6 0x2f2a609c16d0176 0xef25e5cc110af2) (w 0x195431b4c1187e2 0x31c1a44c9b851a 0x10a45534cb7869a 0x5ac124807a9987)) (q (w 0xc844964cc582d2 0x4ac0bb4cdb8636 0x340e1e383bc99e7 0x10f2698c3510729) (w 0xae414d4d3b88b6 0x188451f82ce9a83 0x1a5c34e863f05d2 0x16cc0f28a569a87))) (q (q (w 0x18826a2c5a90b62 0x29741ca4a4d949a 0x351e15a838e94bb 0x7224e2c9c5072d) (w 0x126c63b4d498186 0x30a263bc5070a0a 0x7e41724d4b8452 0x71c0e282569a9b)) (q (w 0x271617889c49a9f 0x6561ab81950729 0x4726a8c4290c05 0xf8c63b4d5387d2) (w 0x17a26aac4450882 0x10a42a54d578802 0x18926acc6b90d6e 0x9ec3124d5b8f72)))) (q (q (q (w 0x357e2f585e49abb 0x11b26b0ca2f11d9 0x9ec1654d638846 0x90c126806e8597) (w 0x359e12586029acb 0x357a526ca4d0d01 0x126c2824d5f8436 0x12125c1cb83090a)) (q (w 0x18e446d44858936 0x2a1e1e48a869ad3 0x16aa6b5c3e70885 0x14f40a74d6d8b82) (w 0x33d26b8c5711adf 0xf9c1e64d7399fe 0x35de2e5861a9aeb 0x25bc0f08c110d31))) (q (q (w 0xcfc14c4c118532 0x1adc20e82b50bce 0x179a6bcc5f90d6a 0x1ad435b84f7067e) (w 0x35f627e86c09af7 0xcfc36084f30d71 0x1a644b78d7d0bd2 0x35e41de83f10fd6)) (q (w 0x194431b86350196 0x1faa6bcc66f1516 0x7842c482991af6 0x18d40658a8b1af2) (w 0x35e6328866f0c6e 0x1f542fd83770d6d 0x1a5c4b782b30b0e 0x32c6bc869b15aa))))) (q (q (q (q (w 0x19bc32886370c6a 0x178420f85e89af3 0x76411582989af7 0x18d406583f10ba2) (w 0x12c26bfc66f0c6e 0x63c3f84d8181f6 0x35fc6bd4d839146 0x2a2c2c383f1077a)) (q (w 0x19bc5c94d7f8cde 0x17f411385e69b0b 0xffc27083270faa 0xffe15983b10772) (w 0x36141ff8d7d1871 0x1a644b78a8b1af2 0x18dc31a80cb1afe 0x19bc54587eb0cde))) (q (q (w 0x225c094883a87ff 0x30e6290855c8bcf 0x2a2c5cb85530fd5 0x1a621ffc3ff0cde) (w 0x1f541de85cf0422 0x17a464d82270b12 0x306427e8c110bbe 0x2a2c1ff86c10fd6)) (q (w 0x19bc31b86350196 0x13f62fb85e087ff 0x89c2e7c2470bc1 0x2b5415987d51823) (w 0x18dc065869b12de 0x18d41ff86970b0e 0x3ec57543ff8cde 0x15c40ad854c9833)))) (q (q (q (w 0x359c1a64c9b8ad6 0x1c7a6b3cd7b0bc2 0x994456471f8d9e 0x343ca4d7d8ffe) (w 0x326bfc8e90022 0x1f526c2c25f04b2 0x21226c3c25f04b2 0x4c4498011001a)) (q (w 0x362e11481c69b13 0x363635b84a70cd1 0x4c4264d8f8d76 0x3646453800d0022) (w 0x25ae31b8acf12d5 0x11d45dcc6411771 0x1f363e686849b27 0x36561a782410695))) (q (q (w 0x16c201dc3cb0075 0x15e42d84d978cf2 0x366e2bc85aa9b33 0x314a6cec2bb0691) (w 0x314e1bb85fb1b1a 0x31626c6c3bf0b61 0x126c2414d9f86ee 0x19a654686689b43)) (q (w 0x95a546cc730d69 0x17ec2f04c738446 0xd326d2c2231b47 0x36726d3c21f048a) (w 0x19a43334d9d8566 0x143c28888408ccf 0x36a60fb82568cd3 0x36ae46784cf1025))))))) (q (q (q (q (q (q (w 0x36b644785111055 0x15042b7842702e1 0x36c628788869b5f 0x23426d9c50f161d) (w 0x36d633488310a42 0x15326dbc6411199 0x1ada6dcc56d157e 0x1dc466f4dbb8ca2)) (q (w 0x36f61b4839e8ee3 0xd226dfc22b1b39 0xa2c1a34dc1856e 0x96412f801306d2) (w 0x8ac2f44dc384a2 0x2ec631f8bb09b8b 0x15326e3c0cf0589 0x28c26e4c3b10766))) (q (q (w 0x37245624a319b6a 0x37361158cb69b97 0x373e1b48dbf073d 0x119e233846b0779) (w 0x108c4dc85350a95 0x13f26e8c4a71806 0xfc45bb4dd38446 0x2de26eac6990d36)) (q (w 0x375433584a30766 0x101c0a0850496f3 0x11a4034834a9baf 0x29ca6ecc2b90586) (w 0x1aea5fbc5f317ee 0x1ada6e8c6b71ba2 0x15726edc65f06e6 0x17cc6ed4ddd996a)))) (q (q (q (w 0x3786232856a9bbf 0x1a7a6f1c3171a21 0x17cc35b4de58422 0x37a621285de9bcf) (w 0x37ae1f883e51255 0x17a26f6c5c9180d 0x16aa6f7c405045a 0x37ce0f88df1842a)) (q (w 0x1aea431c4c710c5 0x10042204df58a12 0x118404684409bef 0xe1c35e4df98aa2) (w 0xc4c16f4dfb9806 0x37fe23a8ce69bfb 0x380644d84c71019 0x380e44284c71015))) (q (q (w 0x20521f6c3ed0ba9 0x2372702c4bf098e 0x381e70288210982 0x1aa2704c2b905bd) (w 0x130446d47b58f6a 0x30c14e4e0b903e 0x22ba706c2e505be 0x11a707c673097e)) (q (w 0x10ac03d4e1187de 0xec457c899c9c27 0x337c66a86269c2b 0x5fc63a4cd588ea) (w 0x12dc34e8e0698eb 0x161c27086969c2f 0x38661da858b0776 0xd2c1a682291a91))))) (q (q (q (q (w 0x1dae390876a9c37 0x11a270ec3e9008d 0x18fc1624e1f8456 0x1aac710c0cf04f2) (w 0x1cec3ed81550672 0xef2711c35f0dea 0xedc2704e258cc6 0x161453c4e278762)) (q (w 0x15ee2c2857a94f3 0x2dda210c0610841 0x19cc6284b778b0e 0x311e3388c4698a3) (w 0x360a66dc31119b5 0x68c5d0496192c2 0x27f633789fc9743 0x2e1a5bdc67316f5))) (q (q (w 0x4c3ea4b878cae 0x360e22d8d768fab 0x2ac25d1c6731745 0x5fc5da4ab1876a) (w 0x314e0ee8c52976b 0x2bc23d7c3b70f5d 0xe8c1d64af18982 0x2abe2508aae875b)) (q (w 0x34726eaca2f1ba9 0x77c6fd4d1d832e 0x219e1d888669bf7 0x16da6aac5531aa9) (w 0x134467545b78afe 0x40c005810499d7 0x4162a78aa28207 0x1eba551c551171d)))) (q (q (q (w 0x242455747af8aa2 0x2e3e0078d4a955f 0x3082433c55310cd 0x154c6404c21833a) (w 0x33ae2a78cea9903 0x20a6a5c1ad0205 0x2982041c6c90dc2 0x3622318c5a30c62)) (q (w 0x19b431b46e19126 0x7dc621466d959e 0x2400581489b13 0x38ae2008df89c53) (w 0x3552716c52d0835 0x7e46ea4e2f8802 0x38c633982e50ce6 0x11041df83f70fbd))) (q (q (w 0x16ac61285d49c67 0x38d650a87ea984b 0x1ae271bc2c30d31 0x2445294e398a86) (w 0x353633c8d4c94a7 0x242a71dc35f0e81 0x35ec3014e3d8802 0x4c6a74e3f8bc2)) (q (w 0x97c6c280111c83 0x4c3c24e4384b2 0x97c12c8d850022 0x238445483091b0b) (w 0x4400987a69c8b 0x1b12723c8ed001a 0x392e0048e49880a 0x236c726ccdf1185)))))) (q (q (q (q (q (w 0x39465fb88b09c9f 0x52a729c6170bbd 0x26ac3554e558182 0x153c28249ab97ea) (w 0x3966060834a9caf 0x18824b5c29312d5 0x146c5dd4e5b88ea 0xd241288e429cbb)) (q (w 0x19044784e5f8732 0x35fa730c8ed11d2 0x4c3d389af0c82 0x3986730800d0022) (w 0x72a731c22b0bc1 0x161400680110026 0x19e40fc8c249ccb 0x39a614287d49ccf))) (q (q (w 0x23ea735c0130389 0x233a736c8ff0c82 0x2332737c83f0a36 0xb12738c83d0a36) (w 0x2212739c49f093a 0x1ac0a54e758c82 0x337a73bccb7069a 0x2446644e7981de)) (q (w 0x28d42d2843e9993 0x39f62a985069cf7 0x1c602c807102ad 0x178273fc4510abd) (w 0x19dc31c4e8194c2 0x22604482569d07 0xa4c61e803505c1 0x7cc73482e09d0b)))) (q (q (q (w 0x131c66f4e87806a 0x3a2e27d8e769d13 0xc6018802f05c9 0x19aa746c3c9087d) (w 0xd3a747c293050a 0xa441708e918182 0x3a5614883489d27 0x30922e7c5cf1c7d)) (q (w 0x7e416f4e97842a 0x39a274dc6791d33 0x19e417082e503ea 0x13b45d886aa9d3b) (w 0x15744c587409763 0x154c2008b4a9317 0x2bdc682869c9d3f 0x341619186710b92))) (q (q (w 0x6c42b682131425 0x131c0788a569d43 0x9ec1664a5785f2 0x3a963da86229d47) (w 0x3a9e6ce82111cc9 0x3aa618683171cc9 0x1d02755c3730695 0x2022756c395133e)) (q (w 0x3440c80110026 0x356c19e4eaf9032 0x1414280812708de 0x80e101893e8a03) (w 0xc546adc1ef05c9 0x87c65b4eb18d7e 0x4c00681c69d67 0x3ade14382de9d6b))))) (q (q (q (q (w 0x1bfa75cc1291061 0x194434c4ebb865e 0x312434f4ebd8cde 0x3ae609b8eb89d7f) (w 0x2162760c36f0d6d 0x3b0e0088013001a 0x5c40b5805d00f5 0x3b16095882a80bb)) (q (w 0x202a763c0ef1019 0x1fda764c0fb01de 0x52765c1870316 0x23547614ecd8022) (w 0x4c00687849d87 0xe7a767c8e10022 0x4c6bf4ed186fa 0x19dc07d88709aff))) (q (q (w 0x3b5607d82ce9da7 0x305276bc12918e9 0x89c6d14ed9851a 0x3b6e4868b569b47) (w 0xe4a76ec2451d4d 0x180a76fc2f10312 0x1724680442b8856 0x3a6635f8e989a03)) (q (w 0xb0c6ec8e590389 0xafc16f82e1006a 0x2fd26ecc2b90d7e 0x128c3324ee18ef2) (w 0x59c03b85488ccb 0x11d46ae4ee382d6 0x192c39587c49abb 0x1a5a395c2a70502)))) (q (q (q (w 0x2be2772c58b0b0e 0x62440d4ee78a82 0xd9c28d89aa9dd3 0x3a0e1498e829357) (w 0x13ba251c4a309c5 0x154c6fb4ce999d2 0x3bae3a283969bef 0x2ba2776c7a30be1)) (q (w 0x14743ad4ae986c2 0x86c71f4eef8a3e 0x3bce07f82e49de3 0x2da277ac61d1c19) (w 0xa2c1a54b6983f6 0x3a5e74b85aa9def 0x3be617b82ed0da5 0x2df263fc22918fd))) (q (q (w 0x2ef43544efb87ee 0x7b25dec7db1242 0x143c2af47138e26 0x3bfe200841a9dfb) (w 0x34b2780c401167d 0x4cc3614f03826e 0x3c1e2008e569e0b 0x2bda784c4011689)) (q (w 0x136c34d4af78b82 0x3c362bc8dec9e17 0x17923d0c7090f41 0x3c462fa8f0f87fa) (w 0x3c4e2a884610ae1 0x3c562a88ba5974a 0x15c42b6853d08cd 0x18f456784829e2f)))))))) (q (q (q (q (q (q (q (w 0x3c6e0f282d09e33 0x119278ec13d0a0d 0x280c5d84b039606 0xaf402e4bb18fb6) (w 0x3c8622988669e3f 0x3c8e0d88af9151d 0x5aa792c07d1c5d 0x5ea793c39f057a)) (q (w 0x3cae19d8f299352 0x3cb632a831d0d35 0xb3277ec4511df9 0x1ce45284f2f85e2) (w 0x3cce07b86c29e63 0x1d4279ac45315f1 0x125c053801f07ae 0x157c3558415009a))) (q (q (w 0x5540bb81750aba 0x1b644ca87d902ae 0xce439f87390dee 0x1361af81290a42) (w 0x105609b850f1855 0x293a79bcaf90ad9 0xb0408f811b0056 0x109457c4a4f8576)) (q (w 0x3ce60a7856a884b 0x193a79dc5111a1d 0x312434e464f891a 0xad415c86b89e7b) (w 0x140e2a785029e7f 0x119a7a0c63f14e5 0x3d0e2b6856f09a6 0x2a0a7a2c6510d71)))) (q (q (q (w 0x11027a3c7450e72 0x2d1a6b1c90b1ac6 0x1c144ae4b478636 0x3c160978f049e93) (w 0x2632799c0f31e65 0xc741cf498d8aa2 0x3d3655685709e97 0x3d3e29e8541029e)) (q (w 0x15bc2b885411559 0x3d4e3a781e29ea3 0x189a7aac65d14bd 0x1f140f186230c9e) (w 0x193e36586d30e9e 0xa623e2c5791af1 0x195c35c4f578196 0x3d6e0d98ac69eb3))) (q (q (w 0x15bc2b684251809 0x26e42b644258a5a 0x143c09b8bb0980b 0x1940348d549763) (w 0x143c7564f5d8bd2 0x17ac7524ead86b2 0x4dc4e38bb09d4b 0x2ec611185e4938f)) (q (w 0x17925b3c67316cd 0x2de27afc23f048e 0xce27b0cdd50572 0x1bec39c891512b2) (w 0x256609b83950e8a 0x3d8e15f82bb0d6d 0x27b475e83f11905 0x3d141f88c029907))))) (q (q (q (q (w 0x2d927b2c9ed1d7a 0x30525b2c679042e 0x3d9e33c85790512 0xb7a2e2c6790b89) (w 0x2ea27b4c2b50576 0x7bc7064ba98a5e 0x3d0e0d78f429ed7 0x4727b6c0671ebd)) (q (w 0x293c16e4f6f87de 0x21027b8c2b503b2 0xe4a7b9c83d0c82 0xbcc4144f7585e6) (w 0x217e42f82829eef 0x3de6482850f119d 0x1f241c986a30d09 0xdc41ba892c9ef7))) (q (q (w 0x384e709816e9efb 0x25327bfc4750c49 0x1f44c3494d8d7e 0x440e282e69f03) (w 0x1afc7348013001a 0x1b2437981389f07 0x1bce302883a8273 0xf6c0204f859072)) (q (w 0x12d2020c095012e 0x217a04ac3a1074a 0x10fa059c1c10166 0xe5a42fc76d197e) (w 0x3ec5904cbf85de 0x3e260478b089f0f 0x17927c5c50f0d55 0x3242dc45fd8bfa)))) (q (q (q (w 0xd346a3834e9f1b 0x8ac0444d478456 0x3e3e0f2894a8113 0x95a7c8cad71949) (w 0x11d44804f938122 0x3e5e25f855c9f2b 0x2b627ccc3f5008d 0x17242d74ad98256)) (q (w 0x12841f884e09f37 0x1dc27cec69b0d32 0x347c4054f9f8a1e 0x2a644074d1f94b6) (w 0x7bc5ae4a5b94b6 0x2d7635f8b9e9533 0x1a6a5cfc0111d69 0x1afc32f8eb5863e))) (q (q (w 0x3e8e32887ea9f43 0x2b5a787c5f91e1d 0x52a7d2c9e30a22 0x3b0a7d3c0130022) (w 0xf127d4c37706e6 0x17cc47e4fab8ebe 0x3ebe20285e49f5b 0x3e0a7d8c3bf19c1)) (q (w 0x3eba7d9c3150616 0x3ecc1704faf845e 0x144456c4fb38d7e 0x289e51388e895b3) (w 0x17826bfc8e91afd 0x1fb27dace65173e 0xb7a7dbc80105e6 0x340088fb9838a)))))) (q (q (q (q (q (w 0xeec2a589cc9f77 0x143c3fa4fbd8772 0xd9c47f4fbf9006 0x18c0a54fc19076) (w 0x20ec09588ca9f87 0x302e1b88c0a9f8b 0x3e9e5cf8fa7069d 0xca7d9ce691f65)) (q (w 0x1a727c8c4b71f22 0x7d47064fc785d2 0x160c2bf86809f93 0x319e63388aa9f97) (w 0x21da7e6c5c10d39 0x104c5ec4fcf81f6 0x3b525ecc6a70d56 0x2d243ba4fd19386))) (q (q (w 0x3f4e605869a9693 0x3f460c88fd1072d 0xea7eac2250699 0x10c07f808b03fa) (w 0x24005814a8077 0x447348eaa9faf 0x3e9e3ea8fa69d57 0x3bba7eac3751fa9)) (q (w 0x4c7664fd995d2 0xae43ea4ecd801a 0x2400581509fb7 0x3f7e09b88709fbb) (w 0x38327f0c5cd0d39 0x1afc68889ed041e 0x1afc3ea8fba9fc7 0x3ee60e48fb89f77)))) (q (q (q (w 0x3f962fd83871b75 0x3f9e09f813b10b1 0x1a6a7f4c0750145 0x176471a4e8f9d1e) (w 0x38d635f86b70d72 0x3f8635f83271fc1 0x3fae18f86550d35 0x3ad27f6c50f11f1)) (q (w 0x3ddc41f4eb58cc2 0x24b41798e469eef 0x3400987989fdf 0xe143704ff18022) (w 0x17d45cd4ff3870e 0x3400987969feb 0x11d43134ff78022 0x22cc49f4ff984f6))) (q (q (w 0x5a249fc8c510a6 0x25ba124c38b0492 0x25be31a86370196 0x3d5c31b4ffb8d7e) (w 0x20b27fec6bf0c6a 0x195434c49899312 0x36360f28d8c9fff 0x20b2800c4f50d75)) (q (w 0x14444165003830a 0x401e09f884ca00b 0x2e7a804c23f173d 0x402e1a5834f06d6) (w 0x40361c0837d1cc9 0x1fa2807c6bf1be5 0x3c62808c185031e 0xb0c31b50138faa))))) (q (q (q (q (w 0x227280ac6bf056a 0xdf457d501792ba 0x3eee0098fba95f7 0x20ca80cc1851601) (w 0x3f40e2501b8302 0x1afc17082df16ba 0x3e960c28fa4a03b 0x203a80fcf9d0d71)) (q (w 0x404a810c1910316 0x2152809c0131cca 0x408e0098011001a 0x7d42e48ebd1c19) (w 0x61440250258d7e 0x23947fb50278316 0x408e46390229fef 0x328a814c30d19dd))) (q (q (w 0x1fe4766502b973e 0x208c26789049d9b 0x40be2608822a05b 0x40c613582751fed) (w 0x40ce0c7818b0fcd 0x39281ac4c11035 0x3960b3816d0952 0x40de1bf837b2045)) (q (w 0x27f2654c3831951 0x274448a50398faa 0x392a81eccdf2077 0x251447a503f80ca) (w 0x232447c885d1172 0x232c7cf88fa928b 0xfdc571504191fe 0x405e80b88d0a087)))) (q (q (q (w 0x411644e813711a1 0x23ac482804d107d 0x411e44d88bf10d2 0x3f260ec86791f91) (w 0x39aa824c22f0bd1 0x3222735c011001a 0x2c3c465504b8702 0x3752826c5e712a2)) (q (w 0x199c825504f8ca2 0x2232333c3810bf6 0xdfc7fb50519b5a 0x4ac44650539742) (w 0x3f457050559056 0x28bc5bc8e0c95c3 0xa247574b798ce6 0x20fc0c29046a0af))) (q (q (w 0x2c0448a8830a0b3 0x417609d8808a0b7 0x37c633c81f51be1 0x3fc282fc1c70bd1) (w 0x10147dc4ff1906e 0x418e260881ca0c3 0x2012832c4c11019 0x171c27050678982)) (q (w 0x936126842aa0d3 0x3402215c6731bf9 0x4fc7ea4d018ce2 0x3f5613790309bfb) (w 0x299a7f9c3791fe5 0x23846c24a678aa6 0x3d6e2a88f5a9b0b 0x199a786c6711e19))))))) (q (q (q (q (q (q (w 0xee4625466783ba 0x39660618e589897 0x3a82682c1d91a09 0x7645274ea18642) (w 0x2f5e2c08bd6949f 0x3c523d0c5810f41 0xaec7b84f158342 0x2e960d08ba49ee3)) (q (w 0x40927f1c3171fc5 0x19bc8275025862e 0x1360c2804ca063 0xd327a7c5511e9d) (w 0x153c2124e8b9d16 0x3d865178f60884b 0x18d24a3cfcb128d 0x3a12827c5790cea))) (q (q (w 0x19dc58c4e858cee 0x260e33c89829633 0x385263dc66f18f5 0x19dc4b54e15876a) (w 0x3f8e0ec8fe292d7 0x2b62812c1d92049 0x65c5764ad9830a 0xd242c487d495db)) (q (w 0x22f2516ca2d0bc2 0xd3a835c3a119c2 0x14443f4506d8392 0x90c5cf506f8fea) (w 0x40ae3ea902a8487 0x30023aec12d0eb9 0x1adc253854b0762 0x3b42600c1e10d76)))) (q (q (q (w 0x1b6c19c4ed18612 0x20e472e881aa0e3 0x397651488c911f2 0xd22839c0ef1601) (w 0x2e3427142d785ae 0x1f3c46544e38ae2 0x1fd40c38812a0eb 0x41e60c387e8a0ef)) (q (w 0x391a83dc17f1075 0x35fa83ec36b06d2 0x15c283fc36b06d2 0x14ac233908195f2) (w 0x41e2233cf430a52 0x30da295cb0502fe 0x38fa582c56d09a6 0x181447b4c378496))) (q (q (w 0x722841c8fd20f3 0x181446b50858522 0x28b2844c8d9210f 0x18144a24a2d8456) (w 0x20ec71d8896a117 0x1f6c84588fb11fe 0x38ee518855d0f12 0x422c40e80ef2081)) (q (w 0x4224820ce0702fa 0x423625f888ea117 0x20ca71dc4bf1c75 0x236c461888f1b26) (w 0x2bcc6c9ce3b11be 0x2984640817d2116 0x298412c8a2d2106 0x2984640904095e7))))) (q (q (q (q (w 0x97c57983112112 0x131c40e4af397aa 0x4106263881a9c77 0x2232845c2591459) (w 0x1f243b68cdf1902 0x3b1c26386411266 0x227444c8897112a 0x24ce530889b101a)) (q (w 0x181447a8c811cb9 0x320483a4e5d94c2 0x1bf439d8a030fb6 0x20742f3883b17c6) (w 0x397447d88ff0ffa 0x4102499c93314c2 0x24cc8414e5d8c0a 0x97c530908b1267))) (q (q (w 0x2bcc0d981b10356 0x3b1e061810095e7 0x38fa579cbd515e5 0x364a83ac36b0456) (w 0x41cc41d4d939902 0x41d4499508b903a 0xe6c579493394c2 0x14847b94af384ce)) (q (w 0x3dca847c6ad0d52 0x36dc35686a90a36 0x106c3ca4db78d52 0x1aa428486412123) (w 0x298451650938d5a 0x298483a825904be 0x18147fb507597aa 0x97c1c883091c8a)))) (q (q (q (w 0xe7a84ac2591c8b 0x161473285770612 0x425e12c825f1cce 0x406e808901b0fed) (w 0x420c80d8a611b25 0x36126c9c265212e 0x42667fb8d858c0a 0x42541cf909b86f6)) (q (w 0x425c12c825f1b26 0x2e846c290529b27 0x2bcc83a8d929b0b 0x414e12f90989b27) (w 0x42541cf82651265 0xe7c84d8af3212e 0x425c12c825f212a 0x23c725493395e6))) (q (q (w 0x15c470881249c97 0x134c26c87b29c23 0xb047b880ff1c22 0x99412f838d03c2) (w 0x3614188839f04b2 0x41d484b825f1b26 0x2bcc4998311073e 0x20e21c6c71104ce)) (q (w 0x24ce44a881b20e6 0x237a579d08b112d 0x12fc46b4d85897e 0x3dc683d881c9b27) (w 0x3efa83ac17f1065 0x86c19d4fbf88a2 0x411e82388dca0f7 0x1794845c2510881)))))) (q (q (q (q (q (w 0xce45d98d0ea12b 0x3daa5d9c7391346 0x1f44ae4f6b83b2 0x42660948338a12f) (w 0xc245f4509b86be 0x199c12f8a2ca13b 0x1c441c68a6106de 0x16243ea8636945b)) (q (w 0x18de82586b71cca 0x225c84fc6051129 0x428e3ae88c8a143 0x429672384bf1d85) (w 0x299a853c265036d 0x1c14464817900fa 0x2bc43c98137077e 0x24f4077895b15fa))) (q (q (w 0x181440d88d70ff6 0x49c79288caa153 0x239456d8b1302f2 0x14244a04b1381de) (w 0x232c856c46f2157 0x1e1c74484b10aba 0x2c4c37f86fb139e 0x236440e87fd01de)) (q (w 0x32a485488fd11f6 0x5f451690a1214e 0x3b3a589ce07071a 0x42a67fb90a78c0a) (w 0xe343338e451625 0x391650d90a29627 0x10046fb890b08d9 0x1f47228b152147)))) (q (q (q (w 0x2b2c3c9870502ee 0x235c41c8a290ff6 0x28a68508a610c0a 0x391646584752099) (w 0x10042f482512145 0x23ec46c8e45162a 0x6b40d18a611452 0xe34516817d1626)) (q (w 0x23f425f88d89627 0x18146c988f69c8b 0x2502589cb131c8a 0x23246c9c46f0a5a) (w 0x206c0778e890962 0x23d449986ff139e 0x6ac0be860511ee 0x364c46549338362))) (q (q (w 0x3bc4e78e890962 0x23ec579881d0dfe 0x6ac0be893311fa 0x2c4c1c68a2d0362) (w 0x28b672e90789267 0x24cc5168e3b11f9 0x226a499cb130362 0x1c444994a2da11a)) (q (w 0x2bce12c90529267 0x99c1c689331da2 0x63c565438d97aa 0x4040608e1a9267) (w 0xb7c12783489627 0x21aa70dce691b27 0x38ee37f886b8b26 0x1fc272ec1c71c7d))))) (q (q (q (q (w 0x1814455419b8336 0x92c65b504d9152 0x42be302881aa147 0x23c2f28abb0881) (w 0x1e12858c22d080a 0x42ce3cb87858c0a 0x25126b3ca651acd 0x181411585e90802)) (q (w 0xe34826819114c2 0x359e1148d66928b 0x178471f90a30f2d 0x29844a28d670456) (w 0x23224a2c711097e 0x290c284850f1dfe 0x42c447c88f50f0a 0x30747c547858c0a))) (q (q (w 0x2f2420d4d678a1e 0x6446b350a38802 0x42c43cb90a31196 0x1e1447f8e6d06b2) (w 0x251453090a1209a 0x32c6214785871a 0x12fc3c2494585ce 0x50464947858e22)) (q (w 0xd341bb8eaaa16b 0x42e62888770a16f 0x89685b82251d55 0x614416813b200d) (w 0xd2c14881c69d57 0x14245b05007869a 0x2d86283850508de 0x142429c8a1f1379)))) (q (q (q (w 0x66e0cd880ea16f 0x13bc276848d0759 0x17e404e846ca177 0x23c220890b00de) (w 0x155411684050bca 0x392285ec78500df 0x42f685e8e4980c6 0x42fe1158291069d)) (q (w 0x268c22187871731 0x2e663ef84f1077e 0x2e62860c7111435 0x24ca5ccc6c507ee) (w 0x1f4483895f126e 0x232409b90c11732 0x11fc51449078c0a 0x355473e8539011a))) (q (q (w 0x155448384010836 0x428430288e11152 0x183c5d6495fa17e 0x257a514ccb50ac2) (w 0x1e141c690b3097e 0x4014450495fa17a 0x12fc8608b0e975b 0x232441c85111192)) (q (w 0x49c0a2813b0c0a 0x40164af90bd2166 0x225445484bf120d 0x241e1c690050c0a) (w 0x12fc48390b71281 0x22a44af90b30192 0xe343c290bd0c0a 0xba45144907a00a)))))))))) (q (q (q (q (q (q (w 0x400e0c8900292bf 0x401a802c1911151 0x181480250b786f2 0x3aaa483c907071a) (w 0x42fc3cb4eab8322 0x1c4447d50bd920e 0xfdc59e50c188ea 0x1e1c27884af0ac2)) (q (w 0x1bfc37d8a03139e 0x2e6403e895d0dfa 0x225c46581372182 0x179c5a650c3920e) (w 0x142429c807d0aba 0x430c20085051aaa 0x241c03790bd11ca 0x241c2aa8e450f0a))) (q (q (w 0x42f65308b1a80df 0x2c3a862ce4900dd 0x51446589512182 0x391486181270276) (w 0x1bc86287970aaa 0x1f45a650c1920e 0x29ec284890b0aba 0x391486084011282)) (q (w 0x155486287970192 0x49c48388e50f0a 0x241c455819100de 0xadc0b7406f871a) (w 0x1be03790828f0b 0x70e0e081c30c4d 0x241e5948a61207d 0x2ca685f822b20d9)))) (q (q (q (w 0x3f416e4907920e 0x40fe1808396969b 0x5aa836cbe71229 0x185c2f150c18376) (w 0x8b4202808f0882 0x430e0378a610bc7 0x430a413c8270779 0xd646b350c38e22)) (q (w 0x21243ca89af0c82 0x164c34050c5909a 0x1e2c3b6892119c2 0x1904287855d0f0e) (w 0x12fc44a8899113a 0x15841fb8b3aa18f 0x1bec501878709e2 0x2e6403e895d0dfa))) (q (q (w 0x2cee23a83bf026e 0x405c09b807d1731 0x1c143c3855d0a1e 0x2cec67087750eda) (w 0x241c23a90c7097e 0x1ab42078644a02f 0x245407c895d16fa 0x1e2438289a30fb6)) (q (w 0xd642ae87930f0e 0x22b443289030a1e 0x431405290c7202e 0xe3448390c3097e) (w 0x405e13186e08c8b 0x11d43d8850917ee 0x17cc2ef83f71132 0x98c00950c994c2))))) (q (q (q (q (w 0x2df2865cbf7139a 0x14242ae87871346 0xfdc0e390c92196 0x9742f98a6d0bbe) (w 0x430c48384bf0c8a 0x209a322ca6100de 0x1912861c3b708aa 0x178c42a46458e22)) (q (w 0x1f52864c06f14c2 0x11a866c28704c6 0x126408f81210342 0x3340f784810766) (w 0x28c406a90cd05ba 0xc0c40980fd183e 0x19041ac8ce305d2 0x231c450855511a2))) (q (q (w 0x433625f88cd111a 0xa1c19b83511b1d 0xc2c5a650cf84f2 0x93c1cb83031026) (w 0x1b6c86782630026 0x86c2ae87930e9a 0x432c2f98a6d0a12 0x12fc864825d219a)) (q (w 0x231c1c688a100de 0x29844838645111a 0x346c80346458e22 0x2ca42038b82920f) (w 0x383c3604407a17e 0x101e2038644969b 0xd4468dc5091379 0x17ac2848d0c9c1f)))) (q (q (q (w 0x190420085df0a0a 0x22b45a688b11a1b 0x68408f4b4d94c2 0x142460e9092a17f) (w 0x178c2ef85050bd6 0x343444c83590802 0x17a22f1cb4d14c2 0x10046aa8b4d84a2)) (q (w 0x178e53085e311e2 0x178a5b1c0cb16c5 0xe340378645080e 0x3cfc14e4407897e) (w 0x30762f58c0e8bc7 0x34361f283e90241 0x101c2f984010bbd 0x1c44322806f14c2))) (q (q (w 0x191652f843c880f 0x20b2849d0c510a9 0x36ca862c8b10a42 0x1e544d78db388ea) (w 0x423c46850c990aa 0xfdc2f5835109de 0x8ac2f485e1196e 0x1e1c3c489a30fb6)) (q (w 0x432409d8db50aba 0x12fc5308a65024e 0x12fc4c54db5880e 0x21341b38521211f) (w 0x5143cc8795135e 0xe345328db50286 0x101a6daca61080e 0x22c2864ca6114ca)))))) (q (q (q (q (w 0x1dd26d9c8ad1b66 0x2e64257807d1e92 0x345c48184751676 0x2cee09390c71b66) (w 0x1f8c5ccc74d189d 0x17846d9c5eb0d52 0x270417482dd049e 0x2344446864106b2)) (q (w 0x298459d88a1119a 0x432484980c1018e 0x12fc203838d1b6a 0x3d26200905e9677) (w 0xd7c4c5509394c2 0x22c441690c5218f 0x342a864c889115a 0x42ac60f4d0b86ce))) (q (q (w 0x342e685882b143a 0x342e6858d1d1ee5 0x157449dc93b0675 0x25042f485090436) (w 0x342c44e8a1d0802 0x424c064813d2192 0x12fc5308a65024e 0x101c1c68db51676)) (q (w 0x29b453281c69677 0x2984203806f1a17 0x30046c74db59676 0x29842f98a6d0686) (w 0x1bc2aa8db50276 0xb72600cb3b080e 0x5146854d8f85d2 0x2cec53084071802)))) (q (q (q (w 0x363c1cb4c0180de 0x36d60dd805c9a17 0x93c8118f6305b9 0x1e1c13189a309de) (w 0x432c25f85090aba 0xfdc0e380c70182 0x29b453285df04ba 0x298420381270be6)) (q (w 0xe227b9c06f1676 0x71c5fb86bb027a 0x29942ef825d09f6 0x30047b985f314da) (w 0x1bc1c68a611676 0x18f2203c711080e 0x1f9a27dc0c70192 0x36420cec19f033a))) (q (q (w 0x9a44b04b3b8322 0x101c03785551803 0x6444534407871a 0xe4c4a183389ee7) (w 0x2b4a4a1c74b0e7e 0x51c5c1509382b2 0x107c6194b83801e 0x162430d441f876e)) (w 0x2d947e450ab8b0e 0x1ee63dc8a8296cb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(22,69521204522110359302250644),(24,1107986675684991111),(25,14564114486),(29,1040432129505370247),(32,5517469056624435931961546091102214),(38,309515236545801054768156917789),(46,544755279439118145865691332752),(50,15167774859),(54,999913479908810891),(55,74962256289212361784475745),(56,703177750375228977241928114187),(65,19948530483311984024567814),(68,102815478456455),(74,22951780374),(86,124807925784691),(89,282270278373146871828672757766),(114,465519862336850895076083253388),(115,534854176828936409132123234440),(129,12215058583),(130,123709756686541),(156,1825580289944514897476308764278790),(166,119859250954395),(167,125359426797777),(202,1441187618846122001),(205,7084234350619175419937),(206,684626314707607585),(225,203417369329699),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,23757373539),(246,1324114368224616454),(255,1035927981128999046),(257,16617053857906804222971016431100248073),(259,15200585521886994415624),(270,163830185680906),(274,76472970648196653763477643),(289,1067478468093370536),(292,41875144472763757057525538908229812372),(294,138554573168781),(319,11289668611578937106450),(320,11289920813158069854226),(321,11289920815357093109778),(331,1094477525197996179),(332,837769598330101906),(333,1089971177462849682),(334,1089973376486105234),(357,11437499272096421175334),(363,9113538351959217987754),(381,11806208973589042167833),(405,1116998273120780440),(406,1116994424628682904),(407,3449203),(454,136354341593271),(470,3689727158897085054986),(471,14794739153262386675778),(482,1468229558448218118),(502,1117024664621293736),(508,181424519471114),(511,1121530463943147702),(515,74961887318280646809296993),(522,37782510941179011878092822),(525,999920078253801619),(527,8929291606847666217165),(528,111611974123661),(530,626472622208469602208008372377),(533,1121502422369714342),(555,122059348295819),(562,1085492869623087313),(563,68917073752786556794642577),(564,134702725243050),(578,133055739748498),(585,517249969341432039186687935647780430217282),(593,1117027412326547608),(623,1950125163467243545),(625,74961702850853658038632600),(637,1108019114163789971),(638,132506319167658),(640,4503239691824098032424754027577386),(641,1013430877135978650),(661,85772108693537),(665,1026942225773822109),(666,1139536064883155144),(675,1139544860908757149),(685,12987070831177367224400),(692,122060489146507),(699,1040456871201710263),(701,16577749175),(718,1544788004408262721),(731,2454431560583041301546289728946210),(732,119861331779730),(735,13282160193960348811304),(738,1085494518957400233),(743,138554573078698),(744,1080992019110232232),(745,1117020816129196200),(746,1117024664621220008),(753,9335142493365619548306),(755,1080966175620202523),(760,1639371844329504812),(766,112713499254954),(769,1135039063399170220),(771,26106265702),(792,135804921208999),(795,626472017819414307588403527848),(801,9187564043776204480729),(802,8892357586303063769286),(805,13724918087124272185396),(806,13724936101522781667380),(807,503638508511097501600358499547805483597858),(818,1135043461982863577),(819,1139547061408506029),(820,1134992874514653275),(821,1135041812513849524),(822,76171477328801312108085426),(838,1112523810551546008),(841,119861331779735),(865,14351864145614343323654),(866,1035949973643051142),(867,14499438098204019736582),(868,14647012050793696149510),(869,14315123789751604543522),(870,2312442300355490579888528234397714),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,3449143),(875,3481969),(876,3514655),(877,3547451),(878,37782916774058281973399612),(880,837768498281513018),(881,3481873),(883,3252501),(886,3449113),(887,3514649),(888,3547417),(889,131951865159708),(890,3416349),(891,3514653),(892,3547421),(893,3383583),(897,9150593972441799458873),(898,3547423),(899,14499591230488700059682),(900,14647165183078376472610),(901,14794739135668052885538),(902,13651153631026661310546),(903,26576027750),(904,16309272759),(905,1751956332824813574),(908,3350823),(909,27112898662),(911,11031450212346624032774),(912,3350827),(913,3186995),(914,3252531),(917,36272091640008663909163026),(918,3383607),(920,1292586425543950368),(922,3547447),(924,3383611),(925,3416379),(928,14020088512500852293692),(929,80273610948675),(934,3547457),(935,3187043),(936,2028448957264014187361744988487686),(937,27381334118),(938,14647165200672710262850),(939,3187015),(940,14942313105852063088706),(941,15052993570294320398402),(942,29319808829438023770046493),(944,3318087),(946,921139219441970303187357958226),(948,109412816633991),(949,2711851),(950,3383639),(952,34760196396652087828807702),(953,3514711),(955,2842945),(956,2842911),(958,3514715),(962,66497856869826268782346380),(967,1589839395187032124),(968,3252579),(970,1089951383434608754),(971,1080944184179867760),(972,702641815480746012),(976,33853944681719847509622818),(979,1116972981198831736),(980,15838961803),(981,270248416054059033),(982,53331011780633),(983,123708817064096),(984,29319845736440270149992480),(985,1035953273722011848),(986,1670904189016703036),(987,3416435),(988,13688002049638943612954),(994,1139547611231740086),(995,1292566082363998234),(998,36574286124867380446691360),(999,940939013525403965817992208413),(1002,1026919683100868776),(1003,1288079525166710809),(1005,3416445),(1006,11806208973589243494429),(1007,3357703783267290365978),(1010,3383667),(1013,9076897096180008960212),(1028,684627416971264024),(1043,626472622171585122908642083016),(1058,819735405792378934),(1060,837749804301860922),(1062,864771402066083904),(1064,3394610782210772647950),(1066,981864992377716826),(1068,1008886590141939808),(1069,7822338331537795268742),(1071,15237947464666787282966),(1073,544999332089618457),(1075,126458535739597),(1077,15532703502249109282872),(1079,1135006073687965820),(1155,846779546565034118),(1156,125359158403281),(1157,122059348320398),(1158,2629919),(1159,176473763954710),(1160,170428060852274),(1161,157784281153568),(1162,1288079525166710806),(1163,708176663915671775896394014742),(1164,14899847313),(1165,238048629948448),(1166,157784281120800),(1167,102816283074587),(1168,3449209),(1169,3088705),(1170,1445722008624889912),(1171,4464634540573453647904),(1172,1008908577555570715),(1173,133606233923782),(1174,819754099772031030),(1175,36574286124865180886564896),(1176,1094478076094881962),(1177,1585329197751664657),(1178,1035947773545725979),(1179,2892063),(1180,3088695),(1181,1589803657770385434),(1182,8855473062466563088465),(1183,539769061058762446553242501160),(1184,14765744338),(1185,8681480432176133911903036615426074),(1186,74357867080793157906251926),(1187,62476231120297846563851675032787419202),(1188,125358554357905),(1189,12550717582),(1190,1004403884255551623),(1191,1094478076094898346),(1192,8855419025868775497821),(1193,1288079525166899232),(1194,10551974509357860085815),(1195,8855139778499468304443),(1196,609122116668027562474347126816),(1197,12987016787981636935697),(1198,1288079525166710798),(1199,55917283778202527154577440),(1200,123158188392481),(1201,1094477525801844870),(1202,1013431975237787790),(1203,18943527341844850648433164718503567378),(1204,11437526296992653131814),(1205,76171477315281164759933111),(1206,1288082823433101326),(1207,74357941011906631254352054),(1208,139104596893867),(1209,2629947),(1210,37782510824073876493189162),(1211,725165861937872960),(1212,8154325639884241059904),(1213,139104396050640),(1214,111610899939356),(1215,132506990739681),(1216,12876277769596593307714),(1217,127558852821175),(1218,139104396001482),(1219,292766963275579406),(1220,7084400972808057208860),(1221,309521584070576447957808676896),(1222,132506252411040),(1223,1139513522008596634),(1224,7969714099905478328377),(1225,122055320805447),(1226,3514721),(1227,2892097),(1228,1445708812874547232),(1229,1031448022679232632),(1230,8892344075504450085024),(1231,3121473),(1232,707150362641645626),(1233,3383643),(1234,2892123),(1235,2842939),(1236,2580767),(1237,4612208486017445404701),(1238,8265136760946588352608),(1239,1134987379708313724),(1240,76169447916704787734986908),(1241,1026944424931451089),(1242,1139536065151565984),(1243,1139536065151107225),(1244,1139536065151606984),(1245,139102986444973),(1246,3579082729848245288992),(1247,1013426478418231360),(1248,36574286084320138514333728),(1249,2629943),(1250,2398324448454615703574),(1251,8458542305425321372521443365453883),(1252,2810167),(1253,1292563883072208918),(1254,16980418780),(1255,3449175),(1256,2810143),(1257,396355252263272470),(1258,3088727),(1259,1292563883072307222),(1260,1292563332980850710),(1261,100065961238662),(1262,1108012514208530582),(1263,1117015865104736310),(1264,2892119),(1265,1288079524898275357),(1266,14315123807345938333762),(1267,16980418748),(1268,103366643728523),(1269,6936818046562217599110),(1270,1139547611231617208),(1271,1094478076094898349),(1272,106115422896301),(1273,1108019114365698226),(1274,135256239546546),(1275,846779546229497995),(1276,15839346875),(1277,18136064257745605194104854),(1278,1139547611231699122),(1279,133606502359210),(1280,2015457),(1281,3416411),(1282,2842967),(1283,1544785255830536218),(1284,1108019114499784882),(1285,1558308699163549722),(1286,138551418126448),(1287,1139547611231748312),(1288,127558852591799),(1289,66801121396443998319747208),(1290,1108019114164330709),(1291,127005875323022),(1292,1035947768780996691),(1293,1089997568291422291),(1294,1134992872366907451),(1295,8486340029205837258813),(1296,8929061886975671803965),(1297,292764764252323854),(1298,1008926173768187931),(1299,135255299866738),(1300,36574175444400737622622240),(1301,846779546565255338),(1302,1117015865373171770),(1303,136905708314808),(1304,1135030266030686301),(1305,13557538989),(1306,1135039063399211180),(1307,1080987070167130256),(1308,74960522106096258303393944),(1309,1040453573673074823),(1310,37783211921949166198521888),(1311,3039543),(1312,102816753819802),(1313,37783396492999085485949016),(1314,19647258443769736931311642),(1315,76171514222288910174322900),(1316,13872496542212319518776),(1317,13872496542762679066649),(1318,36574286205938771480477778),(1319,57128423450335020332531856),(1320,226503757889568),(1321,122059750563975),(1322,13651153631026661179442),(1323,544992733207773209),(1324,1035927981263085710),(1325,1116998270905163831),(1326,2398346977998295793690),(1327,132506453704913),(1328,16242229475),(1329,1418702609883824188),(1330,15167873163),(1331,14698463374),(1332,1441218405574565920),(1333,1589837195895308344),(1334,139104396001450),(1335,9529810983),(1336,139102985822269),(1337,139104597450972),(1338,1112512261316673590),(1339,13651108582383788974135),(1340,16712130787),(1341,76472970805842434749710536),(1342,139104060407989),(1343,2804242887868810346502),(1344,91269868142731),(1345,11585073225236054728730),(1346,8966117539901095977162),(1347,1085489569477017735),(1348,1085497268072218825),(1349,1108019114164297941),(1350,139104597278893),(1351,9113718516837315707040),(1352,132506252443864),(1353,1693481561116835896),(1354,1139544860908855483),(1355,1139547609688088764),(1356,135252212523158),(1357,1108018014988288201),(1358,1026944424931451080),(1359,7084252354570109820987),(1360,1026942225639637192),(1361,123709756711122),(1362,1080969475833266320),(1363,74962293209726508034818248),(1364,1103507267595632840),(1365,864795044787683484),(1366,1121521666642092236),(1367,1112514467118915726),(1368,76171514222288910778302665),(1369,1693419988129873945),(1370,616568497505117774933978185928),(1371,1121531561642492073),(1372,11141234827),(1373,138554573168849),(1374,132506252296390),(1375,1013431976446238880),(1376,9150598492535645274264),(1377,1094477526070542490),(1378,1013431976714641568),(1379,1013431976714305681),(1380,8191345281056150036682),(1381,12987016787981636993041),(1382,1094477526070509718),(1383,1108019114164265138),(1384,909811796654784651),(1385,1139544861244612796),(1386,1121531563521802409),(1387,1292586425544015904),(1388,436899197539819542),(1389,157232310468633),(1390,1094498968359362743),(1391,133056142303399),(1392,9076626847213997465747),(1393,3394610777814538125334),(1394,173175229071374),(1395,1292566082363932698),(1396,123617277192009961460531234),(1397,2066283061724913516558),(1398,4612122915974116999197),(1399,1544788004408262688),(1400,53331683229721),(1401,131956831953076),(1402,247615513981974117185715519494),(1403,1121530463808970936),(1404,1026944424662892697),(1405,1139516820744831129),(1406,3579064711049474424854),(1407,3579064711049474424846),(1408,1288061931168702486),(1409,75264598474125008059506897),(1410,72846193360510996045889689),(1411,12765709902292852490266),(1412,11409891470),(1413,122059750596747),(1414,1562802403186245664),(1415,29319845736440270149648410),(1416,1562812850090295378),(1417,846779544484634758),(1418,139103389311181),(1419,16980394189),(1420,1099011914909311159),(1421,15167996043),(1422,1544765462205054998),(1423,102815746965565),(1424,2066283061724913549334),(1425,188568391827470),(1426,396361849333006350),(1427,396355253806825498),(1428,842273745968119942),(1429,1107986124989735047),(1430,869297544769020057),(1431,37782916774043986845720608),(1432,1139536065151377561),(1433,16712098014),(1434,616568497394423793644719481041),(1435,1589839395724034140),(1436,8302034751047790174353),(1437,7084360466806669582369),(1438,122059347337287),(1439,122059750981767),(1440,9187586568370605449369),(1441,6490985149463174725240367836741664),(1442,132506252296327),(1443,1013416031648391321),(1444,1544764912113598486),(1445,1035949974046195912),(1446,15168258191),(1447,1107994922089635975),(1448,8486439133692984148102),(1449,1013431976714698841),(1450,1562802403186180128),(1451,157233854021658),(1452,1067476821644869837),(1453,2515308503280075497729613917339700),(1454,1004403884255756423),(1455,157788039430169),(1456,549711573584510956456020017174),(1457,1108001519159402643),(1458,8929264587446643253417),(1459,1121529913046130869),(1460,135255434215559),(1461,134702725243034),(1462,1121530463808970968),(1463,1035949974046179403),(1464,1139547611231781084),(1465,126458737066189),(1466,4612172457769041362976),(1467,1080992019110232231),(1468,5111783787408652625982233968566452),(1469,1121529911972389045),(1470,1558296054712582203),(1471,76171477315283916290687186),(1472,2015451),(1473,8929224051202779996299),(1474,4462635249165255837419295248351370),(1475,1139544312226996437),(1476,1697892797673570336),(1477,1139544312227045589),(1478,1013431976244936864),(1479,1089973926375932043),(1480,9335151509363786260680),(1481,16510623963),(1482,12617998490),(1483,16309346526),(1484,1950127362490720288),(1485,1121528814205984976),(1486,102816283967515),(1487,1026919682631098536),(1488,106115020071065),(1489,1121530462130938039),(1490,8412728729584041926801),(1491,9076838516946373910663),(1492,8302034752697057648785),(1493,1013431975707648145),(1494,8043645193034236928064),(1495,596758433233301074223644999712),(1496,15839346861),(1497,68626385359346965059001263501881876506),(1498,157236269916185),(1499,1950094376806318112),(1500,37783396492986989851140125),(1501,4464630030378501095449),(1502,1042471548207216034318083653688),(1503,16711999710),(1504,1292583676697788442),(1505,22972357737421294828380166),(1506,34758794281953104350101526),(1507,1139544860908806301),(1508,1135039062661112010),(1509,9298253519815964197066),(1510,1135039062661095628),(1511,1540284404378034201),(1512,544980636566429710),(1513,849303339624973870246088081440),(1514,15503966391),(1515,33853944717761840547381292),(1516,63140865388219903148654454255768895554),(1517,13651113095330674655303),(1518,12617998363),(1519,7626953570371634206016490371997718),(1520,4381495706021261461097490666356870),(1521,157231907807249),(1522,1855549571292463129),(1523,1292599617871151129),(1524,869295895300276381),(1525,999919527356243995),(1526,76473745632148873740386504),(1527,157240565096480),(1528,1121531561642492021),(1529,940909694565930950099722534969),(1530,1558314196654506013),(1531,139104395952309),(1532,7121294492848293650486),(1533,35063091961364546388115530),(1534,133606166700245),(1535,3579078226248617910301),(1536,132506185105441),(1537,1139536064882999453),(1538,76472970819354883301900448),(1539,1108013067185963177),(1540,7017998476578380058617675509743622),(1541,1103484725190959258),(1542,3394610777812726161422),(1543,132506990485703),(1544,15168135341),(1545,8117414157133615882380),(1546,9335160520411197120690),(1547,2515266406971510306941989988876316),(1548,252231819058216974),(1549,139104395796679),(1550,132504641658989),(1551,37783211944482009621430304),(1552,4464548965583463874585),(1553,999920078253678731),(1554,74962477695182193261084838),(1555,1139516821147566234),(1556,8929066404872709161106),(1557,3579082725447983906838),(1558,139104395927753),(1559,1085497267132694729),(1560,103366643654795),(1561,8929224051753676865738),(1562,133056008249549),(1563,9298240007367478976682),(1564,12987070831177165439005),(1565,9335169527061703000269),(1566,1094477526137757862),(1567,30225064149931420949954570),(1568,1139544862318362829),(1569,74357866968201516813566098),(1570,16175087821),(1571,136904701657289),(1572,1121521666105114777),(1573,1085495068646342861),(1574,11806479192865622130720),(1575,1441220604597854240),(1576,1139547610493149365),(1577,1139547061408456877),(1578,1139544860908806325),(1579,1765467131706925062),(1580,8929070911221921120426),(1581,1121529912375042229),(1582,9187482970185811812533),(1583,5111783788617652192057254613549216),(1584,1139540462862180509),(1585,139102986281117),(1586,1121531563320475817),(1587,9334989355580159500352),(1588,133056746537162),(1589,9335137996365880893652),(1590,37782510945687009954848800),(1591,960671696029296940649682370594),(1592,133056343654570),(1593,11611193486),(1594,1288059731944095769),(1595,68916963058805820916039834),(1596,1094478076094898330),(1597,1121529911972421813),(1598,1121530463943196888),(1599,102816283992203),(1600,1135040163112304859),(1601,9335174031211019157688),(1602,1035949974650224842),(1603,14698619093),(1604,139104597016749),(1605,7545972555182002948031948809470034),(1606,106115086336016),(1607,16443465941),(1608,1121523865061097589),(1609,68916963058801972490772634),(1610,12619041175976855355464),(1611,93696068076206599713513494),(1612,76473708765682324488224968),(1613,5111724360241326109880550195560603),(1614,1040453573673566409),(1615,132505178554555),(1616,8265136760399987286172),(1617,1139516821147631786),(1618,157233854021646),(1619,9335137994166253560008),(1620,1139516820946133137),(1621,8966117539350199099539),(1622,1026942225639629000),(1623,122059751006406),(1624,1035927981263011974),(1625,1139543212178481356),(1626,194068164837408),(1627,103366643761299),(1628,851282596369686674),(1629,623996742277549348292310483094),(1630,3394610777814538043406),(1631,1441187618577784864),(1632,2332729673507802052770282395156512),(1633,614091105752709613889171071176),(1634,544755278406032920444406988938),(1635,1585333595798110240),(1636,127008492830855),(1637,16711999707),(1638,1108012517094252679),(1639,1108013067185610887),(1640,1108013067185733801),(1641,1040442577953046670),(1642,4243192539750364233750),(1643,1121523315305160857),(1644,1067478470241165512),(1645,869296444452053046),(1646,999913479975583879),(1647,1540294300586934294),(1648,1540294300586934342),(1649,309521584070535900715876286496),(1650,4243161012899946897422),(1651,3394610782213591580694),(1652,27808651491857247890653210),(1653,75264561522086766345658570),(1654,16309346529),(1655,9335174032858675609781),(1656,1139547609687883957),(1657,1288079523354746894),(1658,76473745596118427655340192),(1659,2066283061724913541134),(1660,1139544311153000629),(1661,1139544312226742453),(1662,72846340947973834312122568),(1663,1121521666642092241),(1664,1121523315305357481),(1665,1040456872476901575),(1666,9298280542513239957673),(1667,623997044508990752148120076468),(1668,16711925943),(1669,96720817879233314876301344),(1670,7416487435122425118868),(1671,12765561280206010277917),(1672,1121523865061097655),(1673,116009685147786),(1674,57128644878783260614418486),(1675,37782510941183410327478304),(1676,15839346827),(1677,8153897778126350942240),(1678,563003285641371677),(1679,1116992773347090489),(1680,12550815898),(1681,37782510941179012280967200),(1682,133606166577322),(1683,14020088505352482938909),(1684,15089733922307694616582),(1685,11806479223652350337056),(1686,4611978784841578840090),(1687,14942272563556993163270),(1688,175934544551968),(1689,1026944424931295389),(1690,68917073752784910748811421),(1691,102816485294234),(1692,1085497817223970958),(1693,1085489569544609990),(1694,14698545350),(1695,100065289437238),(1696,1103514961828012178),(1697,41377211416037469320923458104017076246),(1698,4990044759108075033841701747089430),(1699,9298023807093950349466),(1700,98416425255046),(1701,869294794446397585),(1702,127005942538390),(1703,80273879416966),(1704,1135039063399309484),(1705,65289410746611903719719060),(1706,1026941125120966798),(1707,15168397482),(1708,76473561110659443088392348),(1709,1107986675685204118),(1710,13651113095329869160503),(1711,13556883499),(1712,135255299653752),(1713,72543814318143399229784206),(1714,8744666513181148037259),(1715,37783211944481459865616416),(1716,74357940926329441703837792),(1717,1049460772928299150),(1718,9187586566722344992934),(1719,1026944424931369117),(1720,68917073752787660064424093),(1721,76473745596118427655413920),(1722,128108541304966),(1723,1121528814205796553),(1724,1139547611231699126),(1725,15168282794),(1726,133048557895696),(1727,1089970077414260850),(1728,188022394601527),(1729,136905372827849),(1730,1135030259722166361),(1731,1026926829993615506),(1732,74357866968201515739791495),(1733,102815814008966),(1734,1108012517093335079),(1735,824256599484973113),(1736,864790096045736000),(1737,9076644863811731775666),(1738,102816283992218),(1739,1040455772025577638),(1740,1108019114499686566),(1741,1108019114567065766),(1742,102816753819818),(1743,76473487157030168680571050),(1744,121510666330258),(1745,139103389049005),(1746,16980394157),(1747,12550774938),(1748,100616723611783),(1749,9150566928848098377817),(1750,8264979100320718872634),(1751,68010268631032906560807060),(1752,9297978721614351261750),(1753,71633467020638500919140384),(1754,37222846517228019213326997614924824720),(1755,7707939644315490162489976549113916),(1756,623989790068521253647527706780),(1757,1139547611231781052),(1758,869297544769216672),(1759,12550873269),(1760,846779546430947477),(1761,8412584595154311209103),(1762,15168258235),(1763,9002857885867424759829),(1764,1135028616763613340),(1765,76170628670473784838586524),(1766,12617998483),(1767,106115422920864),(1768,9335115476167445512380),(1769,16175087789),(1770,75264709168105197135134887),(1771,999920078253432971),(1772,1103504516803125429),(1773,1139547610761617589),(1774,3579082729848245256224),(1775,1139547611097161909),(1776,72846193360510996046348500),(1777,1121523865061089449),(1778,1121530463204868265),(1779,139104597450940),(1780,124258841370826),(1781,133606166700233),(1782,1121531562649469097),(1783,1851531),(1784,127008761110697),(1785,135255434215593),(1786,139104060145757),(1787,14698545294),(1788,15101149329),(1789,9335151509361906786461),(1790,102815948316811),(1791,4243165518151660650518),(1792,1116994972370542650),(1793,1116992773347287094),(1794,123155503849561),(1795,136354475475033),(1796,9076901567341157327014),(1797,1089994265327452249),(1798,74357866968202067710476454),(1799,8154312114241414897696),(1800,37389040611228483354066910387989774470),(1801,4807475826508591366795195292188810),(1802,8892344075503443116185),(1803,9076843042536300937305),(1804,1121531562515234968),(1805,609135415036943175125789147304),(1806,896308694488260742),(1807,16443203765),(1808,6936804533559882047509),(1809,69289822828910869351608530264234631194),(1810,9335156008563756302517),(1811,123159866613912),(1812,102265051635847),(1813,15101288593),(1814,9335065933273680658579),(1815,125359023669390),(1816,9187577558970179969174),(1817,549708248927772505289469345818),(1818,76473561196230585190154411),(1819,9187586561771723751605),(1820,1139544861244358813),(1821,10588976090494949449784),(1822,122060489171086),(1823,1135039062660710570),(1824,68915413320611902811881606),(1825,125357279051918),(1826,1117024664016519257),(1827,1116991675178483832),(1828,1035949970488909958),(1829,15436857483),(1830,103371422700243763445039126),(1831,103372086810108639601950742),(1832,8892321541011289374784),(1833,132506319462602),(1834,981870491076845706),(1835,1013430877135913114),(1836,103366643605651),(1837,1666395641519816795),(1838,76171182090785102176010374),(1839,8412584595156391854258),(1840,76171477310752275358351477),(1841,15839543483),(1842,124806650757288),(1843,9150666051479267631272),(1844,8412557571359201657000),(1845,1026919682631073959),(1846,9298249016208954138736),(1847,9150566931049000927325),(1848,8929206002164486258781),(1849,7859263338288086687922),(1850,9150404784419448447030),(1851,8043694750228364476572),(1852,1540294300586934297),(1853,5111761502976456159723668949491854),(1854,120410617757850),(1855,12987016787981905428497),(1856,133056746537130),(1857,1099011913835569335),(1858,1094477526137757831),(1859,609135415000036175628993880199),(1860,12618117945200270843926),(1861,8154375214670621786268),(1862,936859786657513607),(1863,5111783788616692920817081547940019),(1864,842270998262898835),(1865,9076640358562769748115),(1866,846779546565165203),(1867,9150693078025170075814),(1868,1040454121818611890),(1869,127005942538418),(1870,69823878640316744065187990),(1871,126458535739592),(1872,8302034751046783672473),(1873,11437499272096421175318),(1874,71633467020665991259979826),(1875,1022419932166848682),(1876,1121521114201645228),(1877,7084391982655930638369),(1878,309521584070576447406509350944),(1879,810742502202212376),(1880,1004403333560213654),(1881,103366643785875),(1882,9187586552977241317529),(1883,9076626847213997572243),(1884,119857236893723),(1885,3039519),(1886,1139547611231748280),(1887,75264635327079107953885337),(1888,1139544861982597307),(1889,1008905284121591904),(1890,837755298705260571),(1891,98416492470406),(1892,12215058455),(1893,123154966257689),(1894,810742502202146832),(1895,1035926881885814886),(1896,1139516820879220896),(1897,1112522711106011159),(1898,170428060852262),(1899,1288061932712206361),(1900,9335160520411197169845),(1901,176475307507738),(1902,1022421031812800682),(1903,1441187618913443865),(1904,1292601818639646749),(1905,41875225666782005104206695762565955729),(1906,136905708314840),(1907,8412728729038312677529),(1908,1035911484024561697),(1909,226503757856800),(1910,1819515829424324652),(1911,123315045737123898500644930),(1912,1135039062660710443),(1913,9076626847212990832775),(1914,74355800923858063028699251),(1915,846779546430816403),(1916,123617129618052973334986786),(1917,1558357077675171899),(1918,106390084321065885076029457),(1919,122060556427411),(1920,122060489228423),(1921,4612095881731566288928),(1922,14351864159359312551942),(1923,123709823869082),(1924,132506252435591),(1925,9187586568371209437337),(1926,136905507004585),(1927,16980222122),(1928,16174915754),(1929,123709554950289),(1930,1026944420635943057),(1931,68917073752784907527233681),(1932,9076892583233995554962),(1933,1396207697397170198),(1934,8191340772507713249427),(1935,4462635249165735560861499163648144),(1936,126458938482893),(1937,74659582089931289467035801),(1938,125359023669263),(1939,66498041368793302982434970),(1940,173174826385422),(1941,2213875024314650247182),(1942,9187586567820849717429),(1943,11437274089915626496022),(1944,173177443942432),(1945,14351864157160289263626),(1946,1026944424662933657),(1947,68917073752787109503303833),(1948,8412728729588270301396),(1949,12765583798204147130397),(1950,75264709114055402792091801),(1951,139102986346675),(1952,139104395952245),(1953,8412728729588269785233),(1954,1139547611231649980),(1955,11843327642267988451354),(1956,1017933922107998342),(1957,1121502422705283232),(1958,75264044999740253590356128),(1959,9187505493132287672477),(1960,75264044999740253589995677),(1961,26106183779),(1962,9335174032310597877969),(1963,950361788171845811),(1964,1139544311153205436),(1965,123709823656081),(1966,1026944974552907915),(1967,1654957),(1968,5111783788617652277633343510962343),(1969,139104060121269),(1970,76473745663674069051441309),(1971,1139544311891157173),(1972,1107989424464371878),(1973,9076888057641853968553),(1974,11611005067),(1975,65289705903524282327285908),(1976,1080949682677350433),(1977,125906967076897),(1978,11806461178467179749408),(1979,9150404801458388541468),(1980,9298276025712023183453),(1981,8357145076113027251948350610014240),(1982,6973711533059362496566),(1983,1666395641519759410),(1984,644050484868677654),(1985,564568062428483462197262221462),(1986,131956831649820),(1987,252231819058216986),(1988,11409891467),(1989,14020088509750865256508),(1990,119861331779739),(1991,12550520871),(1992,8006706636454615056398),(1993,11409866887),(1994,1117025756548653139),(1995,1585333595798208544),(1996,1049431081818857606),(1997,9187586561222571794598),(1998,75264709168096400438132888),(1999,37783175050993312446283798),(2000,9335174020214291865753),(2001,76473745677193116821176532),(2002,436899197540032541),(2003,68916815340722098231640220),(2004,9335061411529963667552),(2005,1765467133854670854),(2006,1139547061072363632),(2007,15839223947),(2008,1540340481685938264),(2009,564568062428483457798947152022),(2010,1062974868466008232),(2011,9150404794861318774800),(2012,9076626847211648532614),(2013,68916999794653686249390248),(2014,1139536614840287388),(2015,76170370064718250629636177),(2016,9298239962829606625341),(2017,981870491076804751),(2018,1080983767806246939),(2019,1121531562716495929),(2021,206716307021912),(2022,9187586566722344911032),(2023,119858981978135),(2024,436884901741387814),(2025,616568496471861390734070620314),(2026,106114952863856),(2027,119857237680263),(2028,20771215915288153484462613428554760226),(2029,1103507265045233832),(2030,119859250946183),(2031,837769592356388891),(2032,9187564038827596390553),(2033,76473745573595479300038825),(2034,1139547611231264925),(2035,8264983604474263158880),(2036,62870046285209169762017416),(2037,9187586567820849619097),(2038,9298194897145512566875),(2039,74960116241692341310070841),(2040,810742502202245148),(2041,1139514620849135674),(2042,1121528813870252237),(2043,1080962878159519856),(2044,13651108582384392953911),(2045,73753441132048326315155638),(2046,73753441132048326315131060),(2047,9187586567821923385525),(2048,9335115473419337556156),(2049,105563586043937),(2050,1035933474257379361),(2051,6936818045460759527558),(2052,125356406562984),(2053,68915893003518413156712602),(2054,1139535513248047272),(2055,127008761438377),(2056,85771571437601),(2057,74357904050860090975420584),(2058,1094498969231794357),(2059,1085469776858677306),(2060,1288082823701569558),(2061,123155772473377),(2062,8228076619823156764810),(2063,626472924587570515497180397720),(2064,105563317608481),(2065,981883686357368922),(2066,76473745609628124609700009),(2067,85772108308513),(2068,9335174032858675601589),(2069,76472970675220451356410024),(2070,9298275989428407902297),(2071,1134990677303369817),(2072,76473745663680668939780263),(2073,83572548182049),(2074,1035911484024823897),(2075,8043649714780571410522),(2076,626472924476817994559859818664),(2077,1544784703926829078),(2078,4243161012901758894102),(2079,1441218405574451232),(2080,1035911485299933273),(2081,7489792475123534790678),(2082,1135026965348057115),(2083,623996741465626865880520867872),(2084,124258371461259),(2085,139104597057709),(2086,131956831944768),(2087,134156727935186),(2088,8265123232005697019962),(2089,1080990367359598764),(2090,981886983817609243),(2091,73448995856158602634133528),(2092,76171477058537498595827762),(2093,10552519480646496944150),(2094,56523075042764573104979992),(2095,1017924576259162246),(2096,9076712416156807479430),(2097,1080947480969617497),(2098,837753100084912186),(2099,702645111263797276),(2100,75264229494203688565768344),(2101,1540364119575298115),(2102,36573363643530361193046038),(2103,8043483056850581823504),(2104,1950091627960090650),(2105,1288061931168702489),(2106,1008892084880678937),(2107,981868291314892833),(2108,136354877866097),(2109,1414224295265525786),(2110,9150454359204419666040),(2111,8929093430319905046642),(2112,68917073752780512433537177),(2113,136355549855864),(2114,842273747645841542),(2115,126458870505568),(2116,131956832206944),(2117,122059750981803),(2118,1008908579233275962),(2119,37783396492990289057120288),(2120,599230082514666456780905693298),(2121,76473561115163589048770715),(2122,129757271949514),(2123,1288108114616737824),(2124,1414163272303001629),(2125,1414199006430904349),(2126,869295345544462493),(2127,126456320368698),(2128,131956831895610),(2129,9298240001319896834195),(2130,9150593965844059193433),(2131,1035926881885814897),(2132,1080990366487117992),(2133,16175112400),(2134,14697603155),(2135,126454038667288),(2136,138554573045899),(2137,1080990364205138054),(2138,68916963058801972490772619),(2139,76471457997153916479946886),(2140,34760196392146835175874582),(2141,7018003431059210846814719629803530),(2142,133056343392395),(2143,65288783368158364753363089),(2144,4543804502870635766708869174296720),(2145,76473708761179824573751496),(2146,9298023790046486437952),(2147,2535600816706162261670368614023197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a25c1c4031705 0x74c72e4fc99cee 0x8a46584e5d8396 0x432e3378c58a193) (w 0x21ca866c8e50779 0x60c3f44a5b94b6 0x4dc27650cf831a 0x434e48a877921a3)) (q (w 0x3b2e8198ecb1029 0x3d2a819c1911141 0x5fc40750d586f6 0x62440250d7905a) (w 0x4b41af8ce8a1b3 0x3b7c076890ea1b7 0xec41d98548a1bb 0x437e32a8b6c8a93))) (q (q (w 0x67440a81990fed 0x67681988c28333 0x3d7a661c4231985 0x43547615033883a) (w 0x438e2e69022a1c3 0x15c2872c5cd1bc5 0x7a416750e788d6 0x3b9455a42f785ee)) (q (w 0x271e39d89c6956b 0x2ada7a8c1ab1ea1 0x60c86c50e98646 0x43ae12f8e64a1b3) (w 0x2df2876cba104b2 0x11ac59c50ef9406 0x228c0c188329673 0x272c0ba50f1a006)))) (q (q (q (w 0x32861d88ca09397 0x228a838d0710f25 0x439a0ccc1990336 0x994765419b8366) (w 0x439e09b83388367 0x22aa879c2f3175d 0x347c1cb495792ae 0x435e86c90d6a1eb)) (q (w 0x1f5287bc12b18e9 0xd341a5828d043e 0x1a409d81c6a1f3 0x72a87dc94f18f2) (w 0x3aac7f350fd8276 0x3e6e0f88f9a9d57 0x4287ec13f21f9 0x64446e4dfd9bfa))) (q (q (w 0x44060c88878a1ff 0x279c2f98dd1154d 0x320e1088c82a207 0x253a81cce652071) (w 0x27ba882cc7900d2 0x9e4522510786ee 0x7e46a682e705d2 0x39a46ce82e0948b)) (q (w 0x442e54c91099f06 0xb6c0e4802f04ad 0xbc6d4510d8522 0x443e12289e89b53) (w 0x436a888c77909dd 0x4b467450db8a36 0x44564e884b4a227 0x445e41c835f1129))))) (q (q (q (q (w 0x20e2796c66f1e59 0x446640d88950f56 0x3b1288dc6430d3d 0x3f22762c175122a) (w 0x1d40b44fc98456 0x25744868c4c80eb 0x447e17f86d2a23b 0x44861868e090d35)) (q (w 0x4a40ca890d02ed 0x44960948176a247 0x2bda893c2111ed5 0x16c2704c30d1c12) (w 0x402894c43f0bba 0x1d42895c009001e 0x1d4205ac48b016a 0x2db224ac4950152))) (q (q (w 0x91c5cd47518cba 0x44be2a988cca25b 0x3ac08780a902e9 0xc8418d8d7e8153) (w 0x63c13287fe81d7 0x28a898c191115a 0x2740b8415d82ba 0x9940c387fea267)) (q (w 0x4dc4665135903e 0x20f40c08d7ca26f 0x91412f8d7f06f6 0x44e61c8817d073e) (w 0x44d489c825901d5 0x44d40c688aca26b 0x21c7f451398ffe 0x60c5d2883c9fd3)))) (q (q (q (w 0x22b489888db11d2 0x207a89cd139226a 0x44d445691390312 0x44e61858d7ea26b) (w 0x34f289dc22b1611 0x13ba89ec3eb07ca 0x93c89449a5934a 0x3e84480512984a2)) (q (w 0x236c25b8e0b097e 0x3d7c1229000a27f 0x143c27550018bf6 0x450e0fb894aa283) (w 0x22828a2c76d0961 0x11bc741514799be 0x3e4c04781c8a293 0x3a461488e90a297))) (q (q (w 0x3a4a8a6c187101d 0x36a40804e938d7e 0x39a47b68256a29f 0x22ba7b6c22905b6) (w 0xa440e25151880e 0x454e17282e103ee 0x3a2432089d51565 0x455e1158cb0a2ab)) (q (w 0x45228acc9e10965 0xc5c17051498c7e 0x7e46cb515b8ce6 0x457e3208ab2a2bb) (w 0x1afc8b0c30b05c1 0xb446c684b4a2c7 0x363635f86d5139e 0x1afc23784751ad1)))))) (q (q (q (q (q (w 0x45960948f869ad3 0x12ca8b3c27b1f0d 0x31247f051699392 0x4dc0958988a2d7) (w 0x45b623a84f09313 0x1a6c8b7c2bb0d71 0x35728b8c6bf0cbe 0x1de427847b98f72)) (q (w 0x10045a68df6a2e7 0x2d063398b40969b 0x3906008800d1c81 0x3ec869517584ba) (w 0x1a7c3098dd0a2ef 0x185434a86b6a2f3 0x19443378638a2f7 0x13144c08526a2fb))) (q (q (w 0x45fe4d48b569303 0xcf28c0c31f0d3d 0x2744258518384f2 0x303c04d8442a30b) (w 0x8ec11b833a8137 0x296e68f8a5aa30f 0x3e8a61dc53f1875 0x6a42b64fa38cde)) (q (w 0x30442651898a86 0x26764ce8c04a317 0x15ac3578a891371 0x31863008c60980b) (w 0x463681081891145 0x2572632c67118c9 0x216a8c7c13722e6 0x4400685ff188e)))) (q (q (q (w 0x44b45cd8e650026 0x31942c5865f14be 0x29b23a8cb6d0ea2 0x17348558e65173e) (w 0x1ae242dc25d12f6 0xaec8bd4b9b8a6a 0x25ec42d865f0d36 0x22646ff888c90b7)) (q (w 0x3ae4573905a98cb 0xb476490d718ca 0x376c1288443077e 0x29b4254821b173e) (w 0x300c1a88245077a 0x1adc1fb841d0a12 0x1a4430a8b4b0d6a 0x42ac2e585cd0d12))) (q (q (w 0x1afc53c86730cde 0x10763a8897b10b6 0x219c2f98d8317d9 0x10768558751083a) (w 0x1e1c5d98a611ba5 0xddc4c4855f1112 0x3644450882d1146 0x1a261a889610d42)) (q (w 0x1fc03980a714fd 0x55c0aa8b7d003e 0x28944478ec519e6 0x3ea446188330fee) (w 0x1bd44ca855f10ae 0x1d1c3a586fb1346 0x258434483930e8a 0x297c5f6865d06a2))))) (q (q (q (q (w 0x115422d84471dca 0x1d4420e846308be 0x22844c48c2a814f 0x228c4398bed01f6) (w 0x2a0a344c6a1114e 0x223c46d8bed1d72 0x157c7d48a7511aa 0x1d143a58739132a)) (q (w 0x19bc33986890726 0x116c223867d014e 0x118c22f896108aa 0xe4a053c351083a) (w 0xe1c6c88ec31332 0x17cc1a88447014e 0x107422f846312c2 0x25841ca8d90814f))) (q (q (w 0x9141a8846308be 0x111c2af87930e9a 0x1a2622f846312c2 0x1a24761824114d9) (w 0x29c17489ed14c2 0x29e3a8841d08be 0x228c44787dd1065 0x77c3008dd08d13)) (q (w 0x86c536469188b6 0x1b841ab81290676 0x2e7c1a447519cca 0x1b6c3a889e70faa) (w 0x3b0c7f8855f0f26 0x258422386911b22 0x2a5a348c46308be 0x1d4622d8a5f1806)))) (q (q (q (w 0x1074053869113ce 0x297c32e8de4814f 0x107405381db0b9a 0x1a46762888c814f) (w 0x197c15d86190d3d 0x1a4682d869090b7 0x1c1461581271482 0x219e223855f0f26)) (q (w 0x43741ab8ddf111d 0x20cc43c8815144a 0xc3476488671146 0x1d445cd9179063e) (w 0x29c0f0865f10b6 0x118c22f896108b6 0x162c7aa40a7883a 0x205451290dc8ea3))) (q (q (w 0x29ca42dc8a310f2 0x107405387510a12 0x10762f98dd0814f 0x1aea3a8c6732051) (w 0x180453690330482 0x3b40c489c48c03 0x26266ce869a90cf 0x32524ccc18921b9)) (q (w 0x3bc2584a7588e2 0x9e47c34a97898e 0xfe43b5821c9737 0x8cc02d840d0ed7) (w 0xcf419c90d109e2 0x1ef43dd86db0efa 0x2b6a5d9c1370c4e 0xe4c48f8bed8312))))))) (q (q (q (q (q (q (w 0x247e0c4874d0e0a 0x1afc16182b50c71 0x1afc12f8e1a98cb 0x7841b48dd184b2) (w 0x37962008e7c9bbf 0x2c1670a8d331609 0x3a470ac91302e9 0x3d56287855c9c37)) (q (w 0xe5a596c3211659 0x243c1cb4ff185d2 0x40a64ca8f54921f 0x38da819c91d02ed) (w 0xc747ff4e378576 0x32427f84829fff 0x40541a5863d159e 0x31244f644ff851a))) (q (q (w 0x31c630e8c70a0b7 0x110422183fb1a05 0xf1c69e43fb9292 0xa6a86ec3bd1a07) (w 0x136459c51798196 0x45ee7a189b91673 0x1b328c8c1271481 0x7ec7c951938546)) (q (w 0xdcc23486b6a32b 0x46661158a6ca32f 0x249a582c1a51609 0x120a493c61b0b66) (w 0x466e24d84f90192 0x35728cec22b0691 0x3ec6c08ea30cfe 0xcbc4e7877f0e6a)))) (q (q (q (w 0x38b2197c4750ef6 0x86c2f24e2d8d7e 0x349c6af833aa33f 0x175c5a54d5f86be) (w 0x29e42c286bf154e 0x12e425e875aa343 0xe7c1089008a347 0x15844f08cdea34b)) (q (w 0x8541f651a78982 0x1afc5df85ad0c32 0x46ae5fb8886a353 0x27e28cfc3f7233d) (w 0x2bd425751ad8be6 0x112c22789e495eb 0x110c1f28caca35f 0x3f1427751b18882))) (q (q (w 0x46ce284852d1196 0x22aa8dac6fd1406 0x27728dbc7fd04ca 0x60c3ee49dd8cf2) (w 0x32542c88626a373 0x1b1c394875f04fe 0x360409b81351a5e 0x11d425880f501f2)) (q (w 0x1e5a13fcce107aa 0x7e465b894f217a 0x3fda2c8c22b03ee 0x7bc2c8837306ee) (w 0x34841a18e3e8b23 0x3fdc15d82e10af6 0x16440f788e51cd2 0x60c41d4343848a))))) (q (q (q (q (w 0xd0c0fb89068b23 0x31c58d87968e53 0x7e453081f70e52 0x1e5a3afc343129e) (w 0x1d7a697c13b027e 0xd0c10f8349043e 0x1e5c1158e948ebf 0x23943af8e6913ee)) (q (w 0x7dc394834303de 0x2b346a690bc8687 0x3fda394c2290686 0x1d7e15d8211048a) (w 0x18c48347298e52 0x8a4394800904ae 0xb5c17347298686 0x2444a542d785ba))) (q (q (w 0x1ca414887970686 0xb743af82d68e53 0x3fda16bc3430e52 0xb5a1a1c30b062a) (w 0x21413b42d78456 0x18c3cb472984ae 0x1d7e16b82571b52 0xda445581831c29)) (q (w 0xd4447282451c82 0x34bc031883b024e 0x1d7c0f781f70f2e 0xb5c74880e9069e) (w 0x22ac0c689868ebf 0x1f40428d870ffa 0xa1416d8257221a 0x3a447283510ebe)))) (q (q (q (w 0x4432042c2d71d22 0x1d7e16d825700c6 0xb5c0428349069a 0x341c68840858456) (w 0x241e23a8b5e85af 0x118404691b11e25 0x1544230856f0aa2 0x33847e784b293ef)) (q (w 0x226c179888896bf 0x344659388829a0f 0x34be7d38369168d 0x361e44191351949) (w 0x3a564658137112d 0x6da7e6c6711f99 0x1acc357853915a6 0x3b8677090f695a7))) (q (q (w 0x3b5c886c9a92135 0xc246ef4ed784f6 0x366e33a8d9a9bbf 0x46ee25989c91d45) (w 0x3ca684d81291e51 0x31328deccb3014d 0x17428dfcea31386 0xd4c0e751c187e2)) (q (w 0x116c6538a5e839f 0x3d762008f5c994f 0x29843028a6d11f5 0xafc6bf51c391ea) (w 0x25ea8e2c39f0422 0x3b451151c7842a 0x2c2413b51c985e2 0x47362d08456a397)))))) (q (q (q (q (q (w 0x473e35c846918b1 0x44ea8e8ca790bc1 0x10dc2d651d3811a 0x3f0a8eac22b0bd2) (w 0xfcc5504fc3818e 0x32621f9c11b023e 0x408a550c4d309b2 0x5728ebc3150616)) (q (w 0x284899415d82b6 0x197c2fc8ebea267 0x32926edc31f1bb6 0x23e275fc0fb222a) (w 0x19cc16b51d98c0a 0xa14149821505af 0xfc474751db85aa 0x19cc16b85d10766))) (q (q (w 0x1f52747c2850526 0x1f528eec26304ba 0x19cc5178285221e 0x443e8ed82db05aa) (w 0x421401882db1295 0x20528edc2d50ce6 0x3e2a810d021231a 0x469a4cfc395133e)) (q (w 0x35cc4da51df888e 0x47868a388ac9ae7 0x23628f1d02f11bd 0xb6c4f451e5a0c6) (w 0x443c8ed42dba3b6 0x22ac7e0839493d3 0x3dce7b988d4a21f 0x28026b9c5511ae5)))) (q (q (q (w 0x109c21f51e78ce6 0x28bc7c48224884f 0xb6c19f83410ce6 0x8964f482d523b6) (w 0x285c12b82d31d1d 0xb56114808f1f12 0x9741698a2f1c81 0x8a4047826304ae)) (q (w 0xb5a169c2850ce6 0xb5216dc3170b9a 0x3a747b042d385a6 0x1f5418b82db05ca) (w 0x89414282930ce6 0x28bc18c8e1885ab 0x97c3ea42db8ce6 0x964142836f13ce))) (q (q (w 0x3a3e30288e093d3 0x97c04285851cce 0x38fa6e8c2671ba2 0xa147b0c25f1cca) (w 0x9646e8833f04ce 0x1624731433f93d2 0xcfc18787d51cca 0xb52187c259050a)) (q (w 0xc3c33e83131ac2 0xb5635f825913d2 0x27c46ef81ef1f75 0x1afc33e8d61061f) (w 0xcfe18982d50856 0xb5435f830f05bd 0x10ae1278e92861f 0x6144728efd1d99))))) (q (q (q (q (w 0x51c1338265118e 0x10ac0e28229069e 0x14843a087e1132a 0xb7c1a8836d106e) (w 0x2c646bf8b5d0d7e 0x76c4f881e10b0a 0x162c2c48ec111e2 0xc3c46a8d9311da)) (q (w 0xc3e19f82d50d7e 0x99c19fc60511c9 0x161c4c1842b91c2 0xc2472f47418b0a) (w 0xb5616a830f0e82 0xb7c74c824f1d01 0x1afc32c8f630572 0x9647dd430f8d6e))) (q (q (w 0xba431f87cc8e83 0xc4470381b30e82 0x1aec284830f0e82 0xc3e4f3825f0d6e) (w 0x285431a84f30fd5 0xe647dd46358d7e 0xe642a98fbc8733 0xe041c1837d04be)) (q (w 0x97c1cc430f861e 0xe062c4838106fa 0x99c0e28c252165 0x3400980111cca) (w 0x9fc46441c58d7e 0x184419e88f510ba 0x1b5c04a90a10c0a 0x111c36d876d0fca)))) (q (q (q (w 0x3a343c987870f1a 0x1764601855d184a 0x2b4c703821b0bb6 0x3fc6d48031036e) (w 0xa7c12f85eb0b12 0xb94074826502fa 0x99c14482791da2 0x3cfc28482d5061e)) (q (w 0xe6618486bf05be 0x3ee4308c08f1571 0xc2435f8eb70732 0x2b4c3b888ca8733) (w 0x18447dc80ff1c8a 0x9940be839911f6 0x3b4417280e91d6e 0x142418782670512))) (q (q (w 0xc2435f82df1e7e 0xb143578e128733 0xb840db80c10172 0x1afc7dc828715c2) (w 0x19645308dee8c23 0x44c0db46d78d72 0x1b5c35782c502be 0x42f2089c6bf05c2)) (q (w 0x18440fc81130512 0x9941cc81f7049e 0x97c0e28ed10612 0x91c18783810b12) (w 0x1f5c4674113861e 0x3a40ba415f8aa6 0x353483c41c582fa 0x39fc3c98705038a)))))))) (q (q (q (q (q (q (q (w 0x99c13288fd1002 0x391c768830902fa 0x71612c811304be 0x142479f8e9920f1) (w 0xc2413388fd038a 0x44c12c825f1c8e 0x44c16a889b026e 0xc3e2a988ce838b)) (q (w 0x391a089c113038a 0x71684e825f04b2 0x20847038ad702bd 0x143c0e2817d0346) (w 0x241416a889b061e 0x11c41d6415f8226 0x434c56c83d70896 0x12c0748c2b15c6))) (q (q (w 0x9e4188901d05c2 0x23ac35f9059036e 0x57c41f812d0a1e 0x226c0898905061e) (w 0x716400817d05aa 0x2dc246861f0e55 0xd7c287875d183e 0x6b48238e070703)) (q (w 0x20fc163817d038a 0x44c482830f02be 0x20820e2c2d51136 0xb840aa83110216) (w 0x434c3bf80e90df2 0x42e09686bf1e76 0xe7c4d88c651f29 0x42c703846f0622)))) (q (q (q (w 0xd7c287904704f2 0xb5444d883f120a 0x30e41c090708217 0x24141af82c70216) (w 0xb5444d883f025a 0x57c41f81c5030a 0x4042085c113061e 0x399c853415f84ca)) (q (w 0x9641338e651fee 0x97c0af81c5a13a 0x97c0e2415f82fa 0x1e4c38287d6838b) (w 0xc3e75784cf0aba 0x99c4728983214d 0xc3c1888fbb0b0e 0x1b844378e650a1e))) (q (q (w 0xa248b1430f84be 0x86c58d90b28623 0xa240fb833d14c2 0x353413c8267050e) (w 0x245407482e105ca 0x1c1418486bf026e 0xe062ae87930db6 0xe021ccc6411efd)) (q (w 0x42c0af830f097e 0x2bf21c0c2d50226 0x283409b8fbf01de 0x2e840d38823205a) (w 0xe042878a31038a 0x42c0af830f09ca 0x427a0e2c2d50226 0x11d444c82891d32))))) (q (q (q (q (w 0x99c4068897152e 0x1db418783091742 0x2274287855d0f0e 0x44c085815f038a) (w 0x3a4348438185aa 0xb5435f828905c2 0x11d444c46af8612 0xe044158bf50d5e)) (q (w 0x1e4c382830f09ca 0x143c2ae87871346 0x42c0af81c5113a 0x71451682d50226) (w 0x232a085c25905aa 0x974465415f8c0a 0x21020e2c8c90c0a 0x5e2187c89d224a))) (q (q (w 0xe062a9881301de 0x436a357c60511b1 0x17842ef821b07ee 0x230c41988df14c2) (w 0x344c8308d188daf 0x154c36b8c65018a 0x3da474c8b5d05c2 0x1afc1be837b056a)) (q (w 0x97c7618309111e 0x230a36bc25905aa 0x453a37cc9150aa6 0x230c09b833d0436) (w 0x426c4198ba10aa6 0x237c37c86fd0e76 0x9e415c80e90d6e 0x7e474c8d4d1d6e)))) (q (q (q (w 0x99c1cf817d2112 0x97c76183090dae 0xb5444782590d7e 0x1d060fc8ab88daf) (w 0x2b8442c808f210e 0x3b0c18486bf129a 0x1e3646c825904be 0x180c126842902dd)) (q (w 0x40430880db0182 0x460a06dd12b036e 0x7dc7c98b5d0436 0xe6c3c680da836f) (w 0x230c09b81b70dae 0x3a437c86fd0e76 0x97c761830902fa 0x99c16a888f04b2))) (q (q (w 0x421a06dc2650aa6 0x99c1cf88d90aee 0x97c761830911aa 0x99c84441b784b2) (w 0x6dc06d8d4d049b 0x96412f8ec30612 0x44c1278e3e81b7 0xae41448e3114c2)) (q (w 0xb941708d4d04ce 0xc2406d82590d7e 0x18142a988ca8227 0x18462a988c8836f) (w 0x99c06d810b036e 0x2e845fa882a836f 0x469c3c3880d1346 0x1fbc23a84511dfa)))))) (q (q (q (q (q (w 0x225c44c889d111a 0x11d428790d28daf 0x283446588fb0df3 0x316a36bc6d70c0a) (w 0xb5436b8b7b0d26 0x99413380e901b6 0x6dc2a9817d0226 0x197c08b901e8d27)) (q (w 0x184208bc6bf0ea2 0x225447c893d082a 0x9940db81170d26 0x36c16a839b04ce) (w 0x5f408980e90612 0x7540478740822f 0x7e435f8eb7129a 0x3a3216ac309022e))) (q (q (w 0x44a21f6c5d507da 0x2e8c2e384e1146e 0x28446cb85dd07da 0x4048a78031006e) (w 0xae41338eb703b2 0x99408982d51d32 0xc2408b81f90d7e 0x15dc6ea81b68063)) (q (w 0x99c1cf8f690586 0x1afc0f083090062 0xc4c16d8fba8063 0x408a089c03104b2) (w 0x964085825f0aa6 0x44a018c03101b6 0x439a018c03104be 0x20cc46190731352)))) (q (q (q (w 0x44b206dc88f102a 0x2e7a085c1df1606 0x2bda089c20b1482 0x12ca08bc30d0caa) (w 0xb5626081b781e2 0x115432285a12341 0xec41db8c4507fa 0x53c66e87b28613)) (q (w 0xfb60048e488627 0x15de0348a171c91 0x1b0435f86730719 0x3cfc0ad8e8a871b) (w 0x18461b78ca3184e 0x434a349d10d1601 0x30b44dc46d788ea 0x117c85589b50ade))) (q (q (w 0x128e25186b88e83 0x1e36868861f1f15 0x1cec50187db0672 0x143c4ae81370dfa) (w 0x1f8604684428faf 0xc61c685510061 0x42aa112c22505c9 0x11bc257438d88be)) (q (w 0x3a441208e5890bb 0x44c73289f29363 0xa4c33b8ac30482 0x71a089c2bb0416) (w 0x31e2120c94f1cb2 0x19dc17082e70226 0x7746cf41138526 0x5140a3879493d3))))) (q (q (q (q (w 0x27ce1bb8d7e93e3 0x896339822505bd 0x45ea506c6711bd9 0xc5416e4a118a9e) (w 0x89250ac0ff03e6 0x90a0f9c1f3062e 0x45143a242438b12 0x195c23c863895a7)) (q (w 0x1dd4382817a8caf 0x20b40c087f095af 0xedc6254af7a19e 0x2c663388f9a9607) (w 0x4632053c267014d 0x89c27e4b1b8212 0x2d760bf907289fb 0x902570c30b15c1))) (q (q (w 0x10a420f4241a20a 0x10a62a98b82883f 0x44825c1c1db22d5 0x19cc7044ba38ce6) (w 0x13fe35f84fe984f 0x47224fbc1af13ed 0x19cc8654c2d8312 0x1d062a887409897)) (q (w 0x330a63cd0ab154d 0x1afc8844ca38762 0x358635f910a9987 0x448a0dfc1bf187d) (w 0xd143af4c3f8306 0x1d7e13391bc868b 0x2a826c9c1e11bb5 0xee41844aa189b6)))) (q (q (q (w 0x15de03185768613 0x2d204dc4630135 0x47544a540b5874a 0x30162c58c049b2f) (w 0x3ffa6cfc5832175 0x19f42034dd18cde 0x376e2a990a2880f 0xc22651c3b91945)) (q (w 0x242bb43098d7e 0xc4e2a883128aef 0x32522c6791489 0x12d26efc3210636) (w 0x2f4c2584ded877e 0x382625f87cc97a7 0x384e1bb83731cc9 0x1ae2718c9971f2d))) (q (q (w 0x165c1e24e499c26 0x3966179891c8b2f 0x33664858cd90881 0x33e272fc1ab0ad9) (w 0x279c8154cf986fa 0x2f8c40f4e9186de 0x6044184e938ffe 0x3b4630288fe9d33)) (q (w 0x6ec6624f8b91f2 0x409c83a88149f2b 0x3ef679f87d49f37 0x25a44e1c9c3072d) (w 0x29ac7aa4fbf85e6 0x5f40b590d694d7 0x926124816a9fff 0x40ae40683031135))))))) (q (q (q (q (q (q (w 0x21c2816d0ff115d 0xbcc47e4d079a0e 0x258282cc8811156 0x92c5b8507184b6) (w 0xbcc62650739e8a 0x42761ac8998a0eb 0x427e0f782111879 0x2272851d09d1145)) (q (w 0x287650e882b06ce 0x208a2a3c6590a8d 0x452c12b50a797ca 0x14142428506a177) (w 0x3b2c5d0901a890b 0x2cbe1ac8b2ea17b 0x174e1f382150ba5 0x29fa11dc23b0f41))) (q (q (w 0x9601280af00b2 0x3f46a4822d2175 0x1666a68e9b03f2 0x10040a789b31509) (w 0x90c2f447a19a7a 0x100c85a42438bbe 0x24ee49d855e950b 0x9ec27889a70679)) (q (w 0x272425a50b588ea 0x29cc45849c985a2 0x3ee2865c5090a1e 0x1afc1858ae1129a) (w 0xd6413d8902a1b7 0x46a287fc33b067a 0x394a882c5dd049e 0x39c4481442d885a)))) (q (q (q (w 0x442607d887e9ce3 0x33f2022c04501cd 0x36ea073c4a11212 0x2582519c5fb1466) (w 0x2d9c1ff4cfd84be 0x19bc7f543ff8caa 0x12c44e886909fd7 0x1ca6116872893a3)) (q (w 0x109282bd057103d 0x2ce465644258362 0x15446fc8f131e86 0x46245628aa8a217) (w 0x11d44314aa98a86 0x19cc18c8f0aa21b 0x2ad63378ab49e17 0x42841ab86f3143d))) (q (q (w 0x26e474790cc8de7 0x4442890c53f0a76 0x20e440d8bb50256 0x1de45da51119192) (w 0x20ec465881d2366 0x2ce41fb91110c0a 0x14b42a185091bf2 0xe525dad1210aa2)) (q (w 0x6c4042904d0de6 0x2b6c5ab881d1102 0x46cc3bf874d0e0a 0x5f429685431f8a) (w 0x44841da83e5136a 0x206460d89b8a247 0xf9c4bd4c1b903a 0x448c22f90ab1372))))) (q (q (q (q (w 0x44a6304912387ee 0xe541a88dcd0de5 0x4ac277877f0e9a 0x20e440d8b31209a) (w 0x142489186051192 0x42cc1fb852d0a86 0x26d40be83c9080a 0x44a489083b507ca)) (q (w 0x42430291108793 0x14241fb83c92246 0x41321e4c52d0a86 0x131c60d8b311cb2) (w 0x1c4447e8881164e 0x214423a88fb141e 0x20ec4658fc519e6 0xefc29685430a12))) (q (q (w 0x1544485807d07ce 0xf944da817d0792 0x288a379d121076a 0x4104598904d05e6) (w 0x23dc43f9109164e 0x214450d8a0f0e22 0x181446488390256 0x1f44da817d0de6)) (q (w 0x242c1da83e707ca 0x150c28491210aa2 0xf9e1e483bf0a5a 0x117c5a28d7512f5) (w 0x20e21e4c3e70792 0x25e21f3c8c9181a 0x14244c3888915c6 0xe543bb84ee8de7)))) (q (q (q (w 0x3a43794851825a 0x35c35b812106a2 0x72c3148f63232e 0x280473281b514c2) (w 0x94412e826714da 0xfd40be809b0122 0x1f44dc8cb30e82 0x471c2f983f7080a)) (q (w 0x2af422190ab12f6 0x1554350855108be 0x26e1e4853f0a86 0x20ec46591b519e5) (w 0x150c28483e70c0a 0x1f421e83f70a5a 0xf2489084590886 0x14aa1e4c09b0aa2))) (q (q (w 0xed41e4817d136e 0x150c04d9121176a 0xf261be8b468137 0xc8457c80451371) (w 0x14ec2a181d903b6 0xbcc49340458a7e 0xd347e1834887cf 0x18a60c183968a77)) (q (w 0x1bce41591771051 0x26e2493c8a71371 0x415250dc543106e 0x2f040ba4bb59d72) (w 0x30363288ad49783 0x1cec5418a711ab9 0xbc44504a718f6e 0x7bc16f4c1b9026)))))) (q (q (q (q (q (w 0x21cc0c687ec9b9b 0x22840c687f49f87 0x3f7e7ef8876a0ab 0x30a20fac1f50449) (w 0x1b92855c00b1fae 0xfc06983c50eae 0x43c088848f054a 0x2f4437f80b70dda)) (q (w 0x44201fc4c702f2 0xfc37f801d0dda 0x131c0768cf702f2 0x260c414403f85f2) (w 0x188452a857504f6 0x20a4018882c854b 0x2e9a247c2f90606 0x2e9e18c8a558cf2))) (q (q (w 0x244a888c2bf22dd 0x7c041491386ae 0x157c02880930162 0x26540ab84ed16fa) (w 0x3a44a186f70efa 0x1afc489869119e6 0x1461ab812d09ca 0x142049c6bf1401)) (q (w 0x233c04988dd0a22 0xc44578869117e 0x1462a9883f1136 0x4a40288b571109) (w 0x343a028c83f1136 0x24e23a8cdf140a 0x2ac2247c48f1009 0xc746de4ab18c3a)))) (q (q (q (w 0x135c33887b29a1f 0x325c25844d189a2 0x40e226bc76d0e5a 0x27b46068ee50576) (w 0x15e427d4c979e8a 0x36f62a28f5889f7 0x25be337896f0d35 0x72a772cf8710f1)) (q (w 0x1b0459f862f1e3a 0x17942f4861714c2 0x3c762a984011c96 0x321e643913d0779) (w 0x3d6603e8f8f1111 0x1cd44b68915059e 0x183c3434f8f8e0a 0x3e3c3c987d30ac2))) (q (q (w 0x203c457887314b6 0x111c63388b0a073 0x15847aa86872072 0x133c7c787930fa6) (w 0x155458d8a5b115e 0x319e407887301da 0x3a8c01080530271 0x25b40ba80a9059e)) (q (w 0x1f4c38286f10e6a 0x22c43208c390d0a 0x227c2b0844712f6 0x155458d84cf1096) (w 0x3a8c7ac4c3981da 0x1c1439a896d059e 0x2343f84f5981da 0x30e4455895b1bee))))) (q (q (q (q (w 0x158434384470b66 0x22847ac87930fa6 0x21cc45784cf18ce 0x203c2aa8b1b14b6) (w 0x30e61ed84949637 0x3662531ca630675 0x4f44264c678cea 0x258c6904d9980c6)) (q (w 0x2446cc8de49eb3 0x11fc047884c9b33 0x2a726ccc0911b32 0x11fc6f24f8f9672) (w 0x40e6048808f109a 0x41457c8d531539 0x5f487890d70f42 0x22c2082c941114e))) (q (q (w 0x12dc45780a71abe 0x349a6a9c55d1f2e 0x25e43d08a9d183a 0x1e1c8268d531146) (w 0x1bf437d873b0fb6 0x25042848105224a 0x2ec06088890802 0x18c426847f028a)) (q (w 0x36644169039024e 0x139404888a700fa 0x3792082c5530b1a 0x194426847f09f6) (w 0x41445486750af2 0x41cc64b40658122 0x1e861b48930820b 0x416c4f68aad1f39)))) (q (q (q (w 0x3e62498c6510cde 0x6343fe42198432 0xc6477949799156 0x1fc4582914c983b) (w 0x1fe45824c97914e 0x325c0c4818d0fce 0x11d419790d0992f 0x354e20284569a4f)) (q (w 0x49c6afce2f1141 0x5d448a807d1b33 0x3bce07d88a7194a 0xef27ccc6411ab9) (w 0x22225fecbfd1bd6 0x477c21f4deb9de6 0x16c463385dd115a 0x4084077904d0796))) (q (q (w 0x9a480490db101e 0x22840fb8f9304c2 0x1afc2a885531146 0x3bce0458031114e) (w 0x13048d38d9915f9 0x3a407f880f2042 0x366601888a3114e 0x19e40fe80891885)) (q (w 0x118c2308d99209a 0x3bcc0458443088e 0x22e01888ad109a 0x22c1e582692099) (w 0x178a045c031109a 0x178e11282df1f3a 0x1c426ccc0312041 0x14cc4a04ef39de6))))))))) (q (q (q (q (q (q (q (q (w 0xc4779884ca073 0x40e4714408b8116 0x11e61d98e2f08f2 0x3bce23081a91719) (w 0x11d481cc13709e1 0x4022891c3f72243 0x285416e91298616 0xcf4407827901fe)) (q (w 0x229c38286db17c6 0x413250ac21b0062 0xa2472091dd1be2 0x11d445686770c7a) (w 0x28543bf84f108de 0x10042ee88a1026e 0x22243f888a707ee 0x7dc7c982230122))) (q (q (w 0x413231ec031109a 0x854131829d1b36 0x29842164df183b2 0xa242228b3f1a9a) (w 0x402413b90db0616 0x2f8c40780ff1be2 0x9e419e873f0db2 0x24444487f1114e)) (q (w 0x7dc7c9821b0446 0x394259fc031109a 0x22b26f8c5090a1e 0x11d445784b718b6) (w 0x37c48688f970aba 0x9dc5a288a312c2 0x2d1601888a72012 0x8441318e9b2099)))) (q (q (q (w 0x28543c98b3f168a 0x3e4c11188890fe2 0x18f4018884d03ee 0x1fc44508a150efe) (w 0x21340fb8f931112 0x15ec2164a158062 0xdc59f904d05ce 0x28546fb8a670796)) (q (w 0xc4426809103ee 0x4dc6af442d8c7a 0x10b401888a7024e 0xc4444884d0122) (w 0x15ee0489142885b 0xc4045842d109a 0x10b633c8ccc8117 0x207a08ec4990239))) (q (q (w 0x27347de463d97da 0x231472d88e6942b 0x12ba59fc5830afa 0xe644014b45897e) (w 0x235a1ccc7f51002 0x236a666c8f7198e 0x39e44104d5f95fa 0x6244104df1919e)) (q (w 0x333e33c8cce9ca3 0x7dc63982db0019 0x26f406d42db8122 0x479273cca31143a) (w 0x287473c91190c0a 0x1084213807a9f7b 0xe2c7ee8fbd01ca 0x3af40dd827914ce))))) (q (q (q (q (w 0x98466782df169e 0x8541088263224e 0x2c045803105b6 0x242bd8c730ce6) (w 0x2440fb8f930436 0xae434c40e59b32 0x19cc072830d05be 0x2740b342db83ee)) (q (w 0x10b48e041678142 0x59c21f85dd1746 0x2447c9803104ee 0xadc5a78f6903b2) (w 0x19cc0fb830d05be 0x9a47ce90c082cf 0x3da4639803102ce 0x3f7416f82b70572))) (q (q (w 0x2440fb8b4f14ce 0x15ec33980e5061a 0x419c349906482cf 0x287473c80db205e) (w 0x366404582db02ce 0x9e417280e90016 0xc345a78a6705be 0x7dc2bd867301ca)) (q (w 0xae42f180910012 0x39418682df0512 0x30740fb86730016 0x207206dc67303ee) (w 0x288a072ce9517da 0x243448a416781de 0x2c6c442db989a 0x208c8228ada8717)))) (q (q (q (w 0x36e8f380da8843 0x472213c6770539 0x109c16e411d893e 0x154c780442785ca) (w 0x3240628112885b 0xa4c33b8add1e32 0x2b762bb85048bc7 0x37925a7c4051a31)) (q (w 0x432260ec0c50182 0x20da667c009011e 0x2bda68cc8a70306 0x346486b90f113ee) (w 0x1e626ccc0311b13 0x45ea73cc84d0306 0x5f48854f018aa2 0x43c486c90cf106e))) (q (q (w 0x7645524fbd8722 0xefc03e8ebe954b 0x16ac10b8c24a183 0x83420381fe842f) (w 0x18fc70450c98056 0x1db43a68f7aa19f 0xd445de4f7b8eea 0xe5c65b87470e92)) (q (w 0x3fc1c54bbd8456 0xc477c8828a1b3 0x179483d882aa287 0x1a962f586a513f2) (w 0x28741ae91431059 0x1a8441288351056 0x8ac8ca8798a0f7 0x29323ccc5531846)))))) (q (q (q (q (q (w 0x3bbc0f184cd0b76 0x1aa22ddc6410f3a 0x1f2c36d87db0d4a 0x1ed415246a58fa6) (w 0x20e432085b30c16 0x1a9434082a58c0a 0x20ac2dd84bf20f6 0x141420d81270f32)) (q (w 0x20e42a9894108de 0x20bc41a860512fa 0x1a8433485090c82 0x18842ba8c808b77) (w 0x1f243f2894108de 0x187435086090d0a 0x16ec25f883f0c82 0x20fc35085091462))) (q (q (w 0x12fc41f45bb9066 0x20cc2dd8a431066 0x53c86e45bb907e 0x15d4310846f1546) (w 0x19a630e8c351902 0x11d4150827f09d9 0x1f9433488311efe 0x1a9c3ec876d1346)) (q (w 0x20dc34286810c16 0x1a84304882f104a 0x94276427f8c82 0x11d42758cdf19c2) (w 0x20dc33488311efe 0x1f6c35385ed104a 0x1f2c3b689a30fca 0x18247c2827f0f92)))) (q (q (q (w 0x20fc32085bb0d42 0x277469086f2804b 0x121c06280cb0192 0x313c415427f89ca) (w 0x11ec3de87990e9a 0x20b413f88310cd2 0x126c2b6817d0362 0x53c30e86a10c12)) (q (w 0x2874416427f906e 0x20a43ec80310d56 0x20ac868832f1346 0x30a2150c6410d42) (w 0x3ddc5e08bbd024e 0x3ec115861d1f7a 0x15441508bd51052 0x20fc32086051072))) (q (q (w 0x96469746a58b76 0xa84352882d1d42 0x131c4028551106e 0x9441f85bb096e) (w 0x9fc55182a19062 0x20e42a88837029e 0x12dc26388050c0a 0x9441f85bb0c82)) (q (w 0x34f41e38a9c84ff 0x20dc13f856b0542 0x12dc30288390aa2 0x340a012c0250b76) (w 0x20c44a08a9d1366 0x20e4012846f08ea 0x962dd88370c0a 0x9fe247915f1009))))) (q (q (q (q (w 0x6c441682f31221 0x1f9439a87c904fe 0x19a441842a18f7a 0x190435088371f32) (w 0x15bc79a827e891f 0x1f9415087c90ada 0x9fe41b827b091e 0x3dfc3de86db21cd)) (q (w 0x3ef44928c4c891f 0x123c13c8e9b05d2 0x20e43208475054a 0xa96018882d0c0a) (w 0xa9433c8b811061 0x20a4018882d143a 0x1544350882b04fe 0x9fe30288390c12))) (q (q (w 0x32dc2e786312175 0x3602152c22b0692 0xa843b9856d096e 0x9e4150cf7f0f76) (w 0x123e23a88290c82 0xa8623a86410541 0x5ec8b680811785 0x1eec382877d0cd3)) (q (w 0x30dc2f046a58f7a 0x9f435286208de7 0x348409380fb0542 0x20147a187e9091e) (w 0x20dc28b910d08ea 0x20a42848641104a 0x25f420d87988543 0x1bcc2ba82a11062)))) (q (q (q (w 0x2f5411586c1054a 0x18142a8883904fe 0x18242dd80250a12 0x38fa012c6a1107e) (w 0x173a13fc22b1822 0x3cd42b642a18af2 0x265c62642a58ade 0x39ac7328d6c891f)) (q (w 0x1a9610d833c8b77 0x11541fe85f52129 0x1ed607689148f33 0xa6614c8cb90f09) (w 0x1ec23c2d03511ad 0xa2478c47cb8982 0x173c3d08a608fd3 0x209611582671c86))) (q (q (w 0x3c1241ac4cf14d5 0x24960bc81750102 0x25f62848bf71ef1 0x1e9a4cbc379129d) (w 0x8ac8ca4a4d811e 0x17ac0c18b7494d7 0x20f473887a906ce 0x29ac87e81cb13e2)) (q (w 0xd3465b8a611206 0x2b7c21f4aa38456 0x1ac3d48ab9146a 0xd348ca81cb00c6) (w 0x96412f907f196e 0x1ea613f8a610456 0x207c6c98fbf1201 0x167c735888310ce))))))) (q (q (q (q (q (q (w 0x285c7af8aa303ca 0x39dc13c82572276 0x8ac47483490a76 0x219e41e88ad0306) (w 0x277455cc0fb1105 0x1d1437d817501d2 0xd441a088ad072a 0x49c456818310ce)) (q (w 0xd064f890fd107a 0x3b463a82f913ad 0x275e7a591a490cf 0x2dd62a191c50d71) (w 0x42425dec03f1a21 0x2f0e2a98401085a 0x308e00c83350165 0x23ec3028bd511e9))) (q (q (w 0x11142ee91a8986f 0x7ec8ca8a3b0d82 0x233251dc0910796 0x2e546f28899122a) (w 0x36045ab846f024e 0x32e63b68c7581f6 0x15843c987870e0a 0xd4461b8883097e)) (q (w 0x23d45df8901226a 0x220a681c8fb0c0a 0x1c143b68c75186e 0x12fc4a387d30f92) (w 0x110c1e383bd0912 0x183c3ff808d1232 0x111c228844d0892 0xd4447488bd1a06)))) (q (q (q (w 0x2efc48091350d42 0x30de47d860511ea 0xb3402982ad1845 0x361c5ab810f0222) (w 0x22f438286f10e6a 0xab644180fb226a 0xb3c3df801d0e25 0x1bb436a864d0222)) (q (w 0x1bfc2de82af091a 0x360425986870d0a 0xab43ba87d318ea 0x44d41a884c705f2) (w 0x472a00ec88301f6 0x2e544f889e90a76 0x6944568a210456 0x207c4db8f011662))) (q (q (w 0x30dc46d8bd5003a 0x23d45df89011476 0x1a841a888e90c0a 0x18446e7401d91f6) (w 0xc41158dc518b2 0x44ec7c088ac855b 0xd447b68031055f 0x23a45ca8d211852)) (q (w 0x8a6114800f01d2 0x252a246c3951159 0x34822dec035005e 0x16f43ca8d490182) (w 0x1b02114c2290c9b 0x29944a58a610b46 0x44d4326822900c6 0x1c4e17c82ce8453))))) (q (q (q (q (w 0x1efe35f831f1e79 0x8ac6ce84690d31 0x9e460c49f18d7e 0x8ac12b807d1a42) (w 0x23347388efa9847 0x1d146fb84411346 0x6e41ca855108be 0x23ec1338269115a)) (q (w 0x5f41af88f50c0a 0x2c0261bc903107a 0x86c37d8a171572 0xd7c1ca8d2d0e8a) (w 0x39cc0a74ab98252 0x14844a08df711b6 0x9e471185091ce2 0x3ec58086930dfa))) (q (q (w 0x390c1ce839b1106 0x30dc55c88ad0062 0x4a4481817d11d2 0x424255cc899107a) (w 0x154c2008091011e 0x35fc71185091ce2 0x97c12c839d0736 0xd7c0be8395115a)) (q (w 0x31da1cdc903107a 0x100446d80c908b2 0x14844a08bc30aa6 0x240c47485091ce2) (w 0x1c843d2439d907a 0x1cc3d2c21d0be2 0x55c3568235009e 0x1bec3a2839a986f)))) (q (q (q (w 0x2ae403e91250dfa 0x226441e817d0252 0x1bd43ed8c368737 0x1236133848c9573) (w 0x8d402780730ed5 0x280c0ab833b09de 0x6da039c6f50e76 0x26f446d41b7898e)) (q (w 0xc0c33f881f034a 0x3dc140423582fa 0x24944ba812f1e0a 0x1ffc8c382370e46) (w 0x104c0d08bd713ca 0x157c40f83d70c1a 0x22f44328c210aba 0x1d1439c86fb11ce))) (q (q (w 0x5f4626874b132a 0x5e479288cc8827 0x266407687b5024e 0x14bc783476b91d2) (w 0x22640938137119a 0xa04392871c924b 0x5d402a821d015e 0xcec19c918702ee)) (q (w 0x69440f876b124a 0x1bec39c841311b6 0x192411a8c4d0e8a 0x240c0be88990c8e) (w 0x2bc38f42358736 0xcec19c9187043a 0x1fc0408f310827 0x3a44a186d902ee)))))) (q (q (q (q (q (w 0x1ab444c88bd10ca 0x191e4418e151206 0x1d1437d8f2502f1 0x2512324c8e9072a) (w 0x10046f285e504aa 0x233432480e91c5e 0x23a43238127026e 0x240c35685eb1132)) (q (w 0x24040be88830ce6 0x240c35586ad046a 0x10041e58c68846b 0x9560488fdd14ce) (w 0x27ca323c31f0589 0x181447d464986e6 0xa92392c8f50e3f 0xe6a3b5c5510362))) (q (q (w 0x1dac74949258356 0x81a4f9c8e91eb6 0x1c2406882f503ce 0x1d9c53f803d0dce) (w 0xfe423b82b11b3e 0x13bc276815500e2 0x23343ff8489107a 0x26cc230814f1a66)) (q (w 0x23a4473886508b2 0x1f40bb403d8a12 0x15448d8857080e3 0x17b4305803c81a3) (w 0x34422f88fb0bde 0x14243568a6300e2 0xc444188e913e6 0x1bdc3508333124a)))) (q (q (q (w 0x1f6439f877d0db2 0x2ef201ec33b0e72 0x34425b807d0c0a 0x17469984590ae2) (w 0xaf448085511b5e 0x23ec6bf881f063a 0x99c12f8d7d01d6 0xe7c132883d04b2)) (q (w 0x249401e835106be 0x23a41c880311106 0x22b201ec6a10666 0xf601e80eb9a5a) (w 0x2f0c3ca8a3504a9 0x154c6eb841b0a0a 0x142428788cd0802 0x1c145ab41e78d42))) (q (q (w 0x79c2af82078f26 0x24ea0f3c0311106 0x79c41e835f0a42 0x99c6be88fb08a2) (w 0xf446d833304b2 0x1232075c0eb0722 0x79e19d87390e8a 0x9560188b571105)) (q (w 0x297c60186630d79 0x35fc474861708b6 0x220a158c26304ba 0xae435f82df07ce) (w 0x379c2218f630c7e 0x470c4808251049e 0x300c5448c0f1b06 0x99c45688e917ee))))) (q (q (q (q (w 0xae6131825d1afe 0x22b451082b10be6 0xccc0f3835104ce 0x220a0f3c0eb1206) (w 0x37c32343e79d36 0xbc4480881f0cbe 0xc2c02c43f985e6 0x207c441803b0913)) (q (w 0xf9a2f6c0ef01f6 0xe5c13c82e907f2 0x1bec39d8745067a 0x23d42f681750dfa) (w 0x29741a88a210c0a 0x23ec07589030666 0x9dc6bf88ad03ce 0x269473f43e783ce))) (q (q (w 0x318c46688db0a12 0x288400e90010aa2 0x79c47d833314ba 0xfdc12d87ff115a) (w 0x3ac481823f0bca 0x1aea1f3c3e7048e 0x10ec60182570bb2 0x23d460385af078e)) (q (w 0x288400e86bf0c0a 0xccc4748a5d06a2 0x79c47d80eb1206 0xf9c1048215115a) (w 0xdf40d58b7487cf 0xfe612f82591afe 0x240425f82071595 0xc444186b90cbe)))) (q (q (q (w 0x97c12c8d7f06fa 0x79c47d80eb1206 0x81e1f383911afa 0x39fc3c9870504a9) (w 0x23ec46d82070a12 0xf9c1c88d7d03ce 0xf243d5881e840f 0x35fc2a881e7003a)) (q (w 0xfe441e825f04b2 0x3ac48183e7040e 0xc6433982e081d7 0x95618a9138840f) (w 0x226469082b51729 0x226409b912e8793 0x49c11f8245069a 0x220c12a8d4c87cf))) (q (q (w 0x3a407780fb103e 0x22641b88b9487f3 0x17b60958137107a 0x10ec2d745ef824e) (w 0x35fc89d8209042a 0x233409b85ef1132 0x8261f386bf0aa6 0x154c6bf85ed1199)) (q (w 0x23d430288fb04c6 0x82609383e70412 0x79448082f31fa1 0x330c4a589f11106) (w 0x398c32684390c2a 0x37bc474822b1b8a 0x99c456855111b6 0x23ec6e982631afe)))))))) (q (q (q (q (q (q (w 0xf9e53088f50c0a 0x17ac481850f165d 0x79c10d85e12386 0x99c45683e71132) (w 0x181447d8a610412 0x236c8988553119a 0x3f321f3c8f50aa2 0x382c25f8901063e)) (q (w 0x22622f6c555096e 0xf610d822b007a 0xf448d789cf14e9 0x5d44e98afd0dfe) (w 0x1d8446683f90bda 0x236c38d86070aa6 0x82447388bd0aa2 0x35fc30483e70b1a))) (q (q (w 0x22b40c6825d04c6 0x17b613487ff04ce 0x2b2c77e913f1205 0x1bec3c38553119a) (w 0xf9c0ee83f902ea 0x23ec2a888db2262 0x22622f7c2090bda 0x240c34d8c4f1c3e)) (q (w 0x12dc25f913f1202 0x35f41cb82e90d7e 0x5d437d87450bde 0x8241f381dd07f2) (w 0x191e2a888db2262 0x251c2848cf11201 0x183c22484711206 0x12c47aa855d07a2)))) (q (q (q (w 0xd4432389d315fa 0x1e1c2f78d7d072a 0x1bec49089cf0e8a 0x7741fc81750dfe) (w 0x23341f38209117a 0x154446d91310aa6 0x35fa2f7c5ed11f6 0x285a323c25b04c2)) (q (w 0xfe403e88830446 0x236c6af8aff01f6 0x3ec7e389ca8c9b 0x95c44181e50b3e) (w 0x91c21c85e1142e 0x335c6bf90091ebe 0x12dc25f8e0b1202 0x191c3ff84510c9a))) (q (q (w 0x154446d91310bde 0x8241f385ed11f6 0x2772104c6bf11d2 0xd6448143e78566) (w 0x17be10486c08bdb 0xe5a323c07d1b0d 0xbcc373c209226a 0x240433991528def)) (q (w 0xba417783011106 0x2402384c2090452 0x1f843ff47619a12 0x1d9e223820908a2) (w 0x1eae0fb81f9080d 0x28d249dc2090c8d 0x1ddc58349a58c2e 0xac415c4a75989e))))) (q (q (q (q (w 0x82489a85f3070a 0xac6131825d1afe 0x23a4717913716ad 0x240215cc209226a) (w 0x80a5bac4bf177e 0x124420c823907be 0x2bfc04b80990abe 0x1bec3c387010dc6)) (q (w 0x30c4384409782ee 0x313c7ec883d1132 0x155c5fb89031a3a 0x239c45e88650a12) (w 0xe5c12e82631afe 0x12341a88267115a 0x1ffc2278209226a 0x1d84441409984d2))) (q (q (w 0xe5c101c2ef0602 0x82489a8267115a 0x124c33f86a68473 0x28821efc8e7117a) (w 0xac42f986b71c3e 0x8ec1ef89030833 0x112c04c855d0472 0xe5c1a88097089e)) (q (w 0x1f6c3a28787091a 0x21940bb86fd0df6 0x82489a88e7117a 0x1ffc13388ad0c12) (w 0x98c6bf829f04d2 0x1064456409784ba 0x9741318d7f04ce 0xe469c409986a2)))) (q (q (q (w 0x16343ca8a610bc2 0x2e54618813b1296 0x226441e87530456 0x240c627836715d2) (w 0x219424683510132 0x1824104913511ce 0xc1a11cc267115a 0x252c2c681212192)) (q (w 0x1d4c06f87371e66 0x20f438586cb1132 0xd9c1b2835915d2 0x82447388bd10ca) (w 0x207c07482e9053e 0x48401587948477 0xdc406f8c31196e 0x554067811e860f))) (q (q (w 0x20f40dc852102ab 0x99c2aa8209226a 0xc1c4a543df84d2 0x19fc39543078456) (w 0x1aa416480af0922 0x226420983390d5a 0x219411d83df060e 0x99c4568609117a)) (q (w 0x20412e82631afe 0x1ce417484b700fe 0x3a43a387db0dea 0x1bec0ba810d103e) (w 0x9a43ff82390e8a 0x82489a809700fa 0x6e428481548477 0xac45fb8099107a)))))) (q (q (q (q (q (w 0x43440f823b1206 0x1bec37a817501d2 0x44d411c87450e8e 0x35fc13385550412) (w 0x25c03e825d04c6 0x80c17484b704d2 0x55613388ad0412 0x163419c91c30bd9)) (q (w 0x1c843648753015e 0x3ac10d821d0e3a 0x5d439c88bd10ca 0x80e10491350df6) (w 0x6e408f8a4f1b81 0x1554115894b060e 0xf7c06f8120843b 0x470c65889030056))) (q (q (w 0x1d4c140858d058e 0x2bc00386d10e4e 0x86c1aa82570672 0x87444c80eb0406) (w 0xa7c30488bd10ca 0x1f412e82631afe 0x1ffc04b807f0102 0x1bd439c84b704d2)) (q (w 0x1bec0ba80e90e8e 0x22b40aa83970e8a 0x18f4104913504ce 0x5541cb87450df6) (w 0x82489a8267115a 0x220c1868900800f 0x157a057c0ed099e 0x13248d786d11dde)))) (q (q (q (w 0x240479980f3099a 0x207c12a831f1106 0xafc6f38903015e 0x26540ba80070576) (w 0xe5c3a2874b0df6 0x239c45e886502aa 0x99c4568209226a 0x20412e82631afe)) (q (w 0x9a43ff809700fe 0x111c6fb88cc800f 0x82489a85611eaa 0x1c241a88c30815f) (w 0xe5c11c8c4f1132 0x2bc3c9874d091a 0x82489a8d1d107a 0x346a057c267115a))) (q (q (w 0x2bc4818bf70132 0x35fc04b807d000e 0x99c131825d115a 0x1932003c209226a) (w 0x23d42aa8209226a 0x25e00388fb0c0a 0x1ffc12d83f913a5 0x25c3b38451077e)) (q (w 0x181447a8209226a 0x8245ba800711f6 0x1c47d860511ea 0x25e2008f5e800f) (w 0x2e5444c8137119a 0x2660038127048a 0x26430283f911e9 0x34ec1e38f1c815f))))) (q (q (q (q (w 0x10047178c9304a2 0x30fc09b883d119a 0x5cc093820911d2 0x1ffc13388ad000e) (w 0xf2405788fb04d2 0x2bc47d82631afe 0x2be04c8007024e 0xad46bf825f055d)) (q (w 0x8ac5ca834f06a2 0x1c0938209226a 0x34ea057c0af0132 0x180c53080eb878e) (w 0x14dc29c85e50bd2 0x38bc2828c9304a2 0x4dc41e88cd0802 0x26405788990252))) (q (q (w 0x1c093820911d2 0x12cc4c98560800f 0x1bfc37d89cf0f0e 0x14748d785608133) (w 0xd643a589bd132a 0x85466840af989e 0x2260fd808881e7 0x4dc0748a451a21)) (q (w 0x11041df807d130e 0xd640a783fd195e 0x233444c8209226a 0xedc64c8903186a) (w 0x23a41d8800711b6 0xefc09b8d1082ab 0x44d4474814f195e 0x30d446683b70412)))) (w 0x22b4018800711b6 0x2efc25b889902aa 0xe6c55f41558412 0x1739a6a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,16241279073),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,9335142504363151212605),(18,9150287690829002579996),(22,69521204522110359302250644),(24,1581239),(25,14564114486),(29,1040432129505370247),(30,73148313891702497775714330),(31,2454424123270328923012055645167630),(32,5517469056624435931961546091102214),(34,76472860120860096462061721),(38,309515236545801054768156917789),(40,86447346691911527884062752),(44,1040432681274515590),(46,544755279439118145865691332752),(50,1094495118860345408),(54,999913479908810891),(55,74962256289212361784475745),(56,157239759601690),(57,8457992613195251348008216243159057),(58,66496823744058005491163275),(65,19948530483311984024567814),(66,131953946189936),(68,127006143553671),(69,100615112966208),(73,34760011924706099892297750),(74,22951780374),(75,1794221),(76,86748618551282849632485398),(77,139103657795805),(83,139104932995288),(84,86448526675474819022266387),(86,124807925784691),(87,64470093344386203849763575853694058513),(89,282270278373146871828672757766),(90,2028471242300489109506482273075206),(104,8412728729037708722318),(109,16711606407),(114,86447051521488350125883457),(115,8892375604000712237256),(117,1085494518689120457),(121,135255433986217),(129,12215058583),(130,9335174032860487844056),(133,9187573055923462873261),(137,1094477526070411414),(139,9187573055923462529205),(142,7859263322892843270280),(156,1825580289944514897476308764278790),(166,119859250954395),(167,125359426797777),(170,8929264582500116021362),(174,66800826086393288456257672),(175,131956025909338),(179,292764764252348430),(185,343044839628124994629849141151671317381234),(202,1441187618846122001),(204,1008911879848984609),(205,8302034751047320739985),(206,1008926176184057889),(217,123158255566881),(219,1540297597712261145),(223,3689583026114675408906),(225,203417369329699),(226,126458468343898),(227,94018043199622),(228,98416089710726),(229,124804368777350),(231,1000285777286429109445917474850),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,23757373539),(243,73148903930771389005692954),(246,1324114368224616454),(249,1121499123834757255),(250,9187518983037966016681),(255,1035927981128999046),(259,1121496924475826326),(260,16242172018),(267,74962477695182193261224102),(268,128102769434758),(274,1121499123901980838),(276,1089993168164937842),(282,517271073310497375756114788780717730349073),(288,8965964399369407094918),(289,124258371403944),(292,5111711971772808855189187672096916),(294,126458871160928),(319,138554573078715),(320,11289920813158069854226),(321,11289920815357093109778),(331,1094477525197996179),(332,544749839051600474697813344396),(333,1089971177462849682),(334,1089973376486105234),(336,1135040712868159658),(338,8412728729588269842585),(342,9335142496664624267451),(348,86447125020210077005996087),(357,11437499272096421175334),(361,9298280512273448853643),(362,1540284403572727833),(363,76171514204269010885206196),(365,37782289463144991978422294),(379,11437526317883373985814),(381,11806208973589042167833),(388,16577863885),(391,86447494099214436525146126),(392,8966122023157207605398),(393,8486529218330720583815),(405,1116998273120780440),(406,1116994424628682904),(407,12802585385937366638647),(415,16108003431),(416,599232802855893401293347143794),(417,8855270421928506237040),(418,842273747645980823),(448,10552541996447690915854),(453,9076888057641786589319),(454,16175112417),(460,916151800548384049514617913360),(461,9298248986524824862834),(462,76171255562495678665867357),(470,3689727158897085054986),(471,14794739153262386675778),(482,1468229558448218118),(499,1040433231030558870),(502,126458736631947),(505,564567458592767445992035500180),(509,69823878797961974422577294),(511,136905506963637),(515,8486502173637977514081),(522,37782510941179011878092822),(525,999920078253801619),(526,9335137994165582364860),(527,1090001416851513549),(528,86447494243346119155220512),(530,626472622208469602208008642713),(531,56221839838157080735432850),(532,133055605334155),(533,15436914881),(534,14698545287),(555,122059348295819),(562,1085492869623087313),(563,68917073752786556794642577),(564,134702725243050),(572,73450656243291762784845959),(578,8929224051202779725970),(580,1040432131384483974),(582,11807006210782738743328),(583,13023964301730452537376),(585,517249969341432039186687935647780430217282),(586,16617236399593237087901235419493253126),(593,76473708666597083694203032),(616,1121532112203948249),(619,124825907931286049741266966),(623,1950125163467243545),(625,74961702850853658038632600),(637,1108019114499334291),(638,132506319282349),(639,1094498969231777973),(640,4503239691824098032424754027577386),(641,1013430877135978650),(661,85772108693537),(665,1026942225773822109),(666,1139536064883155144),(669,8043627195683057139855),(675,1139544311152943261),(676,1135030266232520905),(685,12987070831177367224400),(692,122060489146507),(699,122058072875147),(701,12550856839),(712,1080949679992610849),(715,12027750053606685204486),(718,1544788004408262721),(731,2454431560583041301546289728946210),(732,119861331779730),(733,616568497394396776992341328040),(734,12550594695),(735,13282160193960348811304),(738,1085494518957400233),(743,138554573078698),(744,1080992019110232232),(745,136355080093895),(746,1117024664621220008),(753,1094498968896233655),(755,1080966175620202523),(759,16510763122),(760,1639371844329504812),(766,112713499254954),(768,1139543212044165293),(769,1135039063399170220),(771,26106265702),(776,76472048338016765945921697),(788,175926222979101),(792,135804921208999),(794,1099011914909606109),(795,626472017819414307588403527848),(801,9187564043776204480729),(802,8892357586303063769286),(803,10552627603329692852338),(804,9335142476323256336498),(805,13724918087124272185396),(807,503638508511097501600358499547805483597858),(811,9335160520410727620786),(818,1135043461982863577),(819,1139547061408506029),(820,57494911871597970782922836197825986577),(821,1135041812513849524),(822,76171477328801312108085426),(836,792349332072929274772731658272),(838,1112523810551546008),(840,10552519497145680920598),(841,4611951758295341178902),(850,1414224295198343194),(855,131956428562528),(865,14351864145614343323654),(866,1035949973643051142),(867,14499438098204019736582),(869,14315123789751604543522),(870,2312442300355490579888528234397714),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,3449143),(875,4243165518150653706262),(876,3514655),(877,3547451),(878,37782916774058281973399612),(880,837768498281513018),(881,3481873),(883,1441284929316462648),(886,3449113),(887,3514649),(888,3547417),(889,1135039062660849834),(890,3416349),(891,11807006144812041117751),(892,37783175050993310500126742),(893,3383583),(897,9150593972441799458873),(898,3547423),(899,14499591230488700059682),(902,13651153631026661310546),(903,26576027750),(904,16309272759),(905,11437526291493953937430),(908,3350823),(909,27112898662),(911,133057014022247),(913,3186995),(914,133057014972530),(916,8855301941078315548811),(918,3383607),(920,1292586425543950368),(922,3547447),(924,3383611),(925,3416379),(928,139104395993248),(929,80273610948675),(934,3547457),(935,3187043),(936,1139547609419407541),(938,14647165200672710262850),(939,3187015),(940,14942313105852063088706),(941,15052993570294320398402),(942,29319808829438023770046493),(943,1139547611097497804),(946,921139219441970303187357958226),(948,109412816633991),(949,1026944424864129177),(950,3383639),(952,34760196396652087828807702),(953,3514711),(955,2842945),(956,2842911),(958,3514715),(962,1035951069798907993),(966,63145347823026137458639241922992365619),(967,1589839395187032124),(968,3252579),(970,1089951383434608754),(971,1080944184179867760),(972,16175055053),(976,1094480824873951402),(978,4132561606654717943818),(979,1116972981198831736),(980,9298249016213786550386),(981,999899733798363233),(982,53331011780633),(983,123708817064096),(984,29319845736440270149992480),(985,1035953273722011848),(986,10551947470167238508569),(987,3416435),(988,35063091929821754662772762),(991,75264192587204191636070553),(994,1139547611231740086),(995,1292566082363998234),(997,29319845736436971077894169),(998,36574286124867380446691360),(999,940939013525403965817992208413),(1002,1026919683100868776),(1003,309519770017737200168606105614),(1005,3416445),(1006,11806208973589243494429),(1007,3357703783267290365978),(1008,122059750949009),(1010,3383667),(1012,74357904041852891922079890),(1013,9076897096180008960212),(1028,684627416971264024),(1042,9298194966421188337806),(1043,626472622171585122908642083016),(1050,309521583664748077784295014425),(1058,819735405792378934),(1060,837749804301860922),(1062,864771402066083904),(1064,227808473021317093269264662557),(1066,981864992377716826),(1068,1008886590141939808),(1069,4543799551110257259754182165364768),(1070,188030649040966),(1071,15237947464666787282966),(1073,544999332089618457),(1075,4464359791306953932825),(1077,15532703502249109282872),(1079,1135006073687965820),(1155,1292599621227077657),(1156,125359158403281),(1157,122059348320398),(1158,2629919),(1159,292764764252356630),(1160,170428060852274),(1161,1292568831142920221),(1162,1288079525166710806),(1163,708176663915671775896394014742),(1164,14899847313),(1165,238048629948448),(1166,157784281120800),(1167,15975722638823687389209),(1168,3449209),(1169,3088705),(1170,76171255873269344943480946),(1171,9335065932722649694272),(1172,1008908577555570715),(1173,133606233923782),(1174,819754099772031030),(1175,36574286124865180886564896),(1176,76473745663674071266197688),(1177,1585329197751664657),(1178,1035947773545725979),(1179,2892063),(1180,3088695),(1181,1288162546549907570),(1182,8855473062466563088465),(1183,539769061058762446553242501160),(1184,14765744338),(1185,8681480432176133911903036615426074),(1186,74357867080793157906251926),(1187,62476231120297846563851675032787419202),(1188,125358554357905),(1189,12550717582),(1190,1004403884255551623),(1191,1094478076094898346),(1192,8855419025868775497821),(1193,1288079525166899232),(1194,10551974509357860085815),(1195,8855301932278463569979),(1196,609122116668027562474347126816),(1197,12987016787981636935697),(1198,1288079525166710798),(1199,55917283778202527154577440),(1200,123158188392481),(1201,1094477525801844870),(1202,1013431975237787790),(1203,18943527341844850648433164718503567378),(1204,11437526296992653131814),(1205,76171477315281164759933111),(1206,1288082823433101326),(1207,75264635376617605148655798),(1208,139104596893867),(1209,2629947),(1210,37782510824073876493189162),(1211,725165861937872960),(1212,1080969473349779489),(1213,139104396050640),(1214,74962293128634769458602077),(1215,132506990739681),(1216,20605062413339159549049246343288291353),(1217,127558852821175),(1218,139104396001482),(1219,292766963275579406),(1220,75264709168092000109895850),(1221,309521584070576447957808676896),(1222,132506252411040),(1223,1139513522008596634),(1224,7969714099905478328377),(1226,3514721),(1227,9335146978823103660189),(1228,292766964819116057),(1229,1031448022679232632),(1230,76473450448213248302579872),(1231,37783211944481458322112544),(1232,707150362641645626),(1233,3383643),(1234,138554371612844),(1235,2842939),(1236,2580767),(1237,4612208486017445404701),(1238,8265136760946588352608),(1239,1134987379708313724),(1240,842273747243294867),(1241,1026944424931451089),(1242,1139536065151565984),(1243,1139536065151107225),(1244,1139536065151606984),(1245,139102986444973),(1246,3579082729848245288992),(1247,1013426478418231360),(1248,36574286084320138514333728),(1249,170978420654112),(1250,2398324448454615703574),(1251,1032516350667594072068798775355),(1252,3025581310302207918102),(1253,2066283055127843782678),(1254,16980418780),(1255,3449175),(1256,65893320060402635859296278),(1257,396355252263272470),(1258,3088727),(1259,9187505475537887125664),(1260,1292563332980850710),(1261,100065961238662),(1262,127005875388566),(1263,1117015865104736310),(1264,2892119),(1265,1288079524898275357),(1266,14315123807345938333762),(1267,16980418748),(1268,9335142475223409205418),(1269,6936818046562217599110),(1270,1139547611231617208),(1271,1094478076094898349),(1272,1121523865530884277),(1273,86447125340008536804835354),(1274,135256239546546),(1275,125359426314385),(1276,15839346875),(1277,18136064257745605194104854),(1278,1139547611231699122),(1279,133606502359210),(1280,2015457),(1281,3416411),(1282,2842967),(1283,1544785255830536218),(1284,1108019114499784882),(1285,1558308699163549722),(1286,136904701657257),(1287,1139547611231748312),(1288,9335079445721829810321),(1289,66801121396443998319747208),(1290,1139531664017686696),(1291,127005875323022),(1292,1035947768780996691),(1293,1139534415615557660),(1294,1135009371148263485),(1295,8486340029205837258813),(1296,8929061886975671803965),(1297,292764764252323854),(1298,1008926173768187931),(1299,135255299866738),(1300,36574175444400737622622240),(1301,846779546565255338),(1302,1117015865373171770),(1303,136905708314808),(1304,1135030266030686301),(1305,1139547611231502509),(1306,1135039063399211180),(1307,1080987070167130256),(1308,74960522106096258303393944),(1309,15503966343),(1310,37783211921949166198521888),(1311,3039543),(1312,102816753819802),(1313,37783396492999085485949016),(1314,571983612040409045366091284506),(1315,76171514222288910174322900),(1316,13872496542212319518776),(1317,13872496542762679066649),(1318,1116972981534376056),(1320,226503757889568),(1321,122059750563975),(1322,1040432681274515591),(1323,544992733207773209),(1324,1035927981263085710),(1325,1116998272919207993),(1326,2398346977998295793690),(1327,132506453704913),(1328,16242229475),(1329,37783211921946417352228890),(1330,15167873163),(1331,14698463374),(1332,1441218405574565920),(1333,15503679623),(1334,139104396001450),(1335,9529810983),(1336,1032518465439183130982259023898),(1337,139104597450972),(1338,309514329630111447007919079450),(1339,13651108582383788974135),(1340,16712130787),(1341,76472970805842434749710536),(1342,139104060407989),(1343,2804242887868810346502),(1344,91269868142731),(1345,11585073225236054728730),(1346,8412715217138778087563),(1347,1085489569477017735),(1348,1085497268072218825),(1349,1108019114164297941),(1350,139104597278893),(1351,9113718516837315707040),(1352,132506252443864),(1353,1693481561116835896),(1354,1139544860908855483),(1355,188024609194009),(1356,135252212523158),(1357,1108018014988288201),(1358,1026944424931451080),(1359,7084252354570109820987),(1360,9335142497766283616409),(1361,76171255882273795485876289),(1362,131954281717904),(1363,74962293209726508034818248),(1364,5132056289260196206371665603698833),(1365,864795044787683484),(1366,1121521666642092236),(1367,1112514467118915726),(1368,76171514222288359344644211),(1369,1693419988129873945),(1370,75264635376625302669820104),(1371,1121531561642492073),(1372,69288544858815572641493215695201320977),(1373,138554573168849),(1374,132506252296390),(1376,9150598492535645274264),(1377,1094477526070542490),(1378,1013431976714641568),(1379,1013431976714305681),(1380,8191345281056150036682),(1381,12987016787981636993041),(1382,1094477526070509718),(1383,1108019114164265138),(1384,909811796654784651),(1385,176477522509846),(1386,1121531563521802409),(1387,188567989174286),(1388,436899197539819542),(1389,157232310468633),(1390,8191345281055143157899),(1391,133056142303399),(1392,1107986125795041427),(1393,3394610777814538125334),(1394,173175229071374),(1395,1292566082363932698),(1397,2066283061724913516558),(1398,4612122915974116999197),(1399,1544788004408262688),(1400,53331683229721),(1401,131956831953076),(1402,56826525286097205055880275287808753670),(1403,105563586428961),(1404,1026944424662892697),(1405,1139516820744831129),(1406,3579064711049474424854),(1407,3579064711049474424846),(1408,1288061931168702486),(1409,132506722246861),(1410,8892357587953001930905),(1411,12765709902292852490266),(1412,11409891470),(1413,122059750596747),(1414,1562802403186245664),(1415,29319845736440270149648410),(1416,1562812850090295378),(1417,846779544484634758),(1418,139103389311181),(1419,16980394189),(1420,136904701427881),(1421,74960485185570016083058752),(1422,1544765462205054998),(1423,102815746965565),(1424,2066283061724913549334),(1425,188568391827470),(1426,396361849333006350),(1427,396355253806825498),(1428,842273745968119942),(1429,1107986124989735047),(1430,869297543762387097),(1431,4612172457769041354784),(1432,1139536065151377561),(1433,16712098014),(1434,616568497394423793644719481041),(1435,1589839395724034140),(1436,1013431975439179921),(1437,7084360466806669582369),(1438,122059347337287),(1439,203425893269605),(1440,1121530462130856089),(1441,6490985149463174725240367836741664),(1442,1540297599524421702),(1443,1013416031648391321),(1444,1544764912113598486),(1445,1035949974046195912),(1446,15168397520),(1447,1933451),(1448,8486439133692984148102),(1449,1013431976714698841),(1450,1562802403186180128),(1451,157233854021658),(1452,1067476821644869837),(1453,2515308503280075497729613917339700),(1454,157234122432537),(1455,12618554831199376441414),(1456,549711573584510956456020017174),(1457,1108001519159402643),(1458,8929264587446643253417),(1459,1121529913046130869),(1460,135255434215559),(1461,134702725243034),(1462,1121530463808970968),(1463,1035949974046179403),(1464,1139547611231781084),(1465,126458737066189),(1467,1080992019110232231),(1468,5111783787408652625982233968566452),(1469,1121529911972389045),(1470,1558296054712582203),(1471,76171477315283916290687186),(1472,2015451),(1473,9187564038826791084185),(1474,4462635249165255837419295248351370),(1475,1139544312226996437),(1476,1697892797673570336),(1477,1139544312227045589),(1478,1013431976244936864),(1479,1089973926375932043),(1480,9335151509363786260680),(1481,16510623963),(1482,12617998490),(1483,16309346526),(1484,1950127362490720288),(1485,806175123316146202),(1486,102816283967515),(1487,1026919682631098536),(1488,106115020071065),(1489,1121515066753458342),(1490,8412728729584041926801),(1491,1121523313090437255),(1492,8302034752697057648785),(1493,1013431975707648145),(1494,8043645193034236928064),(1495,596758433233301074223644999712),(1496,15839346861),(1497,4243192539749961654322),(1498,119859250954267),(1499,1950094376806318112),(1500,37783396492986989851140125),(1501,4464630030378501095449),(1503,16711999710),(1504,3394610782210772647958),(1506,34758794281953104350101526),(1507,1139544860908806301),(1508,1135039062661112010),(1509,9298253519815964197066),(1510,1135039062661095628),(1511,1540284404378034201),(1512,544980636566429710),(1513,5131994359914411224210022936608790),(1514,15503966391),(1515,33853944717761840547381292),(1516,63140865388219903148654454255768895554),(1517,13651113095330674655303),(1518,12617998363),(1519,7626953570371634206016490371997718),(1520,4381495706021261461097490666356870),(1521,157231907807249),(1522,1855549571292463129),(1523,1292599617871151129),(1524,869295895300276381),(1525,999919527356243995),(1526,157234525061145),(1527,157240565096480),(1528,1121531561642492021),(1529,940909694565930950099722534969),(1530,1558314196654506013),(1531,139104395952309),(1532,7121294492848293650486),(1533,35063091961364546388115530),(1534,1094501718346637516),(1535,3579078226248617910301),(1536,132506185105441),(1537,1139536064882999453),(1538,626471715477224913887792136400),(1540,7017998476578380058617675509743622),(1541,1103484725190959258),(1542,9335174032860487811241),(1543,132506990485703),(1544,15168135341),(1545,8117414157133615882380),(1546,9335160520411197120690),(1547,2515266406971510306941989988876316),(1548,252231819058216974),(1549,8043645190834743615543),(1550,14698078355),(1551,37783211944482009621430304),(1552,4464548965583463874585),(1553,6899829965771669692448),(1554,74962477695182193261084838),(1555,9187564043223428407462),(1556,8929066404872709161106),(1557,3579082725447983906838),(1558,35737819095054),(1559,1085497267132694729),(1560,103366643654795),(1561,8929224051753676865738),(1562,133056008249549),(1564,136128400686889749762659555718424179056646),(1565,9335169527061703041229),(1566,1094477526137757862),(1567,292766413318397966),(1568,1139544862318362829),(1569,74357866968201516813566098),(1570,16175087821),(1571,136904701657289),(1572,1121521666105114777),(1573,9187591041181961060522),(1574,11806479192865622130720),(1575,1441220604597854240),(1576,1139547610493149365),(1577,1139547061408456877),(1578,1139544860908806325),(1579,1765467131706925062),(1580,8929070911221921120426),(1581,1121529912375042229),(1582,9187482970185811812533),(1583,5111783788617652192057254613549216),(1584,1139543211641249949),(1585,139102986281117),(1586,1094497319091937461),(1587,133606166544550),(1589,9335137996365880893652),(1590,37782510945687009954848800),(1591,960671696029296940649682370594),(1592,126457394577523),(1593,11611193486),(1595,68916963058805820916039834),(1596,9150670557827942711496),(1597,1121529911972421813),(1598,1121530463943196888),(1599,102816283992203),(1600,1135040163112304859),(1601,9335174031211019157673),(1602,1035949974650224842),(1603,125359024185548),(1604,139104597016749),(1605,7545972555182002948031948809470034),(1606,106115086336016),(1607,16443465941),(1608,1121523865061097589),(1609,68916963058801972490772634),(1610,12619041175976855355464),(1611,72846082666519258004062241),(1612,76473708765682324488224968),(1613,5111724360241326109880550195560603),(1614,1040453573673566409),(1615,132505178554555),(1616,1008927827197239452),(1617,1117025214175879373),(1618,157233854021646),(1619,1139543212178497745),(1620,1139516820946133137),(1621,8966117539350199099539),(1622,1026942225639629000),(1624,1035927981263011974),(1625,1139543212178481356),(1626,194068164837408),(1627,103366643761299),(1628,1022624919574897424136105549856),(1629,623996742277549348292310483094),(1630,3394610777814538043406),(1631,1441187618577784864),(1632,2332729673507802052770282395156512),(1633,564568062428483457799081492630),(1634,544755278406032920444406988938),(1635,1585333595798110240),(1636,127008492830855),(1637,16711999707),(1638,106394622747098993755029536),(1639,126456388042891),(1641,1040442577953046670),(1642,4243192539750364233750),(1643,1121523315305160857),(1644,8744783633713387356302),(1645,869296444452053046),(1646,999913479975583879),(1647,1540294300586934294),(1648,1540294300586934342),(1649,309521584070535900715876286496),(1650,4243161012899946897422),(1651,3394610782213591580694),(1652,27808651491857247890653210),(1653,75264561522086766345658570),(1654,16309346529),(1655,9335174032858675609781),(1656,1139547609687883957),(1657,1288079523354746894),(1658,76473745596118427655340192),(1659,2066283061724913541134),(1660,1139544311153041589),(1661,1139544312226742453),(1662,123156644888609),(1663,1121521666642092241),(1664,1121523315305357481),(1666,9298280542513239957673),(1667,9150449853955188408377),(1668,16711925943),(1669,96720817879233314876301344),(1670,7416487435122425118868),(1671,1121502422638174368),(1672,73146727214986636076253210),(1673,116009685147786),(1674,57128644878783260614418486),(1675,37782510941183410327478304),(1676,125906967560225),(1678,563003285641371677),(1679,1116992773347090489),(1680,12550815898),(1681,37782510941179012280967200),(1682,133606166577322),(1683,4464630030378501365815),(1684,15089733922307694616582),(1685,11806479223652350337056),(1686,4611978784841578840090),(1688,175934544551968),(1689,1026944424931295389),(1690,68917073752784910748811421),(1691,102816485294234),(1693,1085489569544609990),(1694,14698545350),(1695,100065289437238),(1696,1103514961828012178),(1697,41377211416037469320923458104017076246),(1698,4990044759108075033841701747089430),(1699,9298023807093950349466),(1700,98416425255046),(1701,869294794446397585),(1702,127005942538390),(1703,80273879416966),(1704,1135039063399309484),(1705,14899789963),(1706,1026941125120966798),(1707,15168397482),(1708,76473561110659443088392348),(1709,1107986675685204118),(1710,13651113095329869160503),(1712,68916999808164484594614422),(1713,72543814318143399229784206),(1714,8744666513181148037259),(1715,37783211944481459865616416),(1716,73752740142237981417889875),(1717,1049460772928299150),(1719,1026944424931369117),(1720,68917073752787660064424093),(1721,1139547610225057952),(1722,128108541304966),(1723,1121528814205796553),(1724,1139547611231699126),(1725,15168282794),(1726,133048557895696),(1727,1089970077414260850),(1728,188022394601527),(1729,136905372827849),(1730,1135030259722166361),(1732,12886179873),(1733,102815814008966),(1734,1042415336883305605417190965270),(1735,824256599484973113),(1736,864790096045736000),(1738,102816283992218),(1739,1044962122311098534),(1740,12282200097),(1741,133606233923750),(1742,102816753819818),(1744,121510666330258),(1745,139103389049005),(1746,16980394157),(1747,12550774938),(1748,100616723685511),(1749,9150566928848098377817),(1750,8264979100320718872634),(1751,68010268631032906560807060),(1752,9297978721614351261750),(1753,71633467020638500919140384),(1754,37222846517228019213326997614924824720),(1755,7707939644315490162489976549113916),(1756,623989790068521253647527706780),(1757,1139547611231781052),(1758,1139544310683238557),(1759,12550873269),(1761,8412584595154311209103),(1762,15168258235),(1763,9002857885867424759829),(1764,1135028616763613340),(1765,76170628670473784838586524),(1766,1107986675685277865),(1767,106115422920864),(1768,1121529913448865973),(1769,16175087789),(1770,75264709168105197135134887),(1772,1103504516803125429),(1773,1135039062661095571),(1774,3579082729848245256224),(1775,8412584594056007590023),(1776,72846193360510996046348500),(1777,1121523865061089449),(1778,14698561690),(1779,139104597450940),(1780,124258841370826),(1781,10552402403549195460640),(1782,188029843685398),(1783,1851531),(1784,103372308143979644079464536),(1785,135255434215593),(1786,139104060145757),(1787,14698545294),(1788,15101149329),(1789,9335151509361906786461),(1790,8412557569709195894923),(1791,4243165518151660650518),(1792,1116994972370542650),(1793,1116992773347287094),(1794,123155503849561),(1795,136354475475033),(1796,4464634536726974890016),(1798,74357866968202067710476454),(1799,8154312114241414897696),(1800,37389040611228483354066910387989774470),(1801,1139535512979595432),(1803,9076843042536300937305),(1804,1121531562515234968),(1805,680079281887641626),(1806,896308694488260742),(1807,16443203765),(1808,6936804533559882047509),(1810,9335156008563756302517),(1811,123159866613912),(1812,102265051635847),(1813,15101288593),(1814,9335165014114750251155),(1815,125359023669390),(1816,1445722007349723168),(1817,549708248927772505289469345818),(1818,76473561196230585190154411),(1819,1121531562716274869),(1820,1139544861244358813),(1821,10588976090494949449784),(1822,122060489171086),(1823,1135039062660710570),(1824,1026919682631073934),(1826,1117024664016519257),(1827,1116991675178483832),(1828,9335151504415446753448),(1829,15436857483),(1830,103371422700243763445039126),(1831,103372086810108639601950742),(1832,1116976278525190177),(1833,132506319462602),(1834,981870491076845706),(1835,1013430877135913114),(1836,1292599617871339552),(1837,1666395641519816795),(1838,1135039057291722886),(1839,8302034753247350628509),(1840,76171477310752275358351477),(1841,15839543483),(1842,124806650757288),(1843,9150666051479267631272),(1844,8412557571359201657000),(1845,1026919682631073959),(1846,9298249016208954138736),(1847,9150566931049000927325),(1848,9298249004116675018845),(1850,9150404784419448447030),(1851,8043694750228364476572),(1852,7084252366119948566561),(1853,5111761502976456159723668949491854),(1854,120410617757850),(1855,12987016787981905428497),(1856,133056746537130),(1857,1099011913835569335),(1858,1094477526137757831),(1859,609135415000036175628993880199),(1860,12618117945200270843926),(1861,8154375214670621786268),(1862,936859786657513607),(1863,15436914801),(1864,9334921798841533825192),(1866,1080983769819512859),(1867,9150693078025170075814),(1868,981870486713802769),(1869,127005942538418),(1870,69823878640316744065187990),(1871,126458535739592),(1872,8302034751046783672473),(1873,11437499272096421175318),(1874,71633467020665991259979826),(1875,1022419932166848682),(1876,1121521114201645228),(1877,67706930290402990635401249),(1878,309521584070576447406509350944),(1879,810742502202212376),(1880,1004403333560213654),(1881,103366643785875),(1882,9187586552977241317529),(1883,9076626847213997572243),(1884,119857236893723),(1885,3039519),(1886,1139547611231748280),(1887,369333656042602510),(1888,1139544861982597307),(1889,1008905284121591904),(1890,10552375365460568571926),(1891,98416492470406),(1892,12215058455),(1893,123155504037921),(1894,810742502202146832),(1895,1035926881885814886),(1896,138554572243047),(1897,1112522711106011159),(1898,170428060852262),(1899,4612203964823819755545),(1900,9335160520411197169845),(1901,176475307507738),(1902,1022421031812800682),(1903,1441187618913443865),(1904,4612095891077146583065),(1905,41875225666782005104206695762565955729),(1906,67706560945638417969184794),(1907,8412728729038312677529),(1908,1035911484024561697),(1909,226503757856800),(1910,1819515829424324652),(1911,123315045737123898500644930),(1912,1135039062660710443),(1913,1013431976244519057),(1914,74355800923858063028699251),(1915,846779546430816403),(1916,123617129618052973334986786),(1917,1558357077675171899),(1919,122060556427411),(1920,1139536065151049873),(1921,4612095881731566288928),(1922,14351864159359312551942),(1924,132506252435591),(1925,1121530462734835865),(1926,136905507004585),(1927,16980222122),(1928,16174915754),(1929,123709554950289),(1930,1026944420635943057),(1931,68917073752784907527233681),(1932,9076892583233995554962),(1933,1396207697397170198),(1935,4462635249165735560861499163648144),(1936,126458938482893),(1937,74659582089931289467035801),(1939,66498041368793302982434970),(1940,4611951758295139794958),(1941,2213875024314650247182),(1942,1121529912375124149),(1943,11437274089915626496022),(1945,14351864157160289263626),(1947,68917073752787109503303833),(1948,8412728729588270301396),(1949,12765583798204147130397),(1951,139102986346675),(1952,139104395952245),(1953,8412728729588269785233),(1954,1139547611231649980),(1955,11843327642267988451354),(1956,1017933922107998342),(1958,75264044999740253590356128),(1959,9187505493132287672477),(1960,75264044999740253590266013),(1961,26106183779),(1962,12987070831177367224352),(1963,950361788171845811),(1964,1094477524124123270),(1965,123709823656081),(1966,125359493963915),(1967,1654957),(1968,9298239983175136018602),(1969,139104060121269),(1970,76473745663674069051441309),(1971,1139544311891157173),(1972,1107989424464371878),(1973,9076888057641853968553),(1975,65289705903524282327285908),(1976,1080949682677350433),(1977,125909115338785),(1978,11806461178467179749408),(1979,9150404801458388541468),(1980,9298276025712023183453),(1981,849264650346164774728439889952),(1982,6973711533059362496566),(1983,1666395641519759410),(1985,564568062428483462197262221462),(1986,131956831649820),(1987,252231819058216986),(1988,11409891467),(1989,138554573111420),(1990,119861331779739),(1991,68917073752787660265693329),(1992,8006706636454615056398),(1993,11409866887),(1994,37222846517228018069547797502592417930),(1995,1585333595798208544),(1996,111830250545370408986042423),(1997,123155772538913),(1998,75264709168096400438132888),(1999,37783175050993312446283798),(2000,9335174020214291865753),(2001,9335174031210079535316),(2002,436899197540032541),(2003,68916815340722098231640220),(2004,9335061411529963667552),(2005,1765467133854670854),(2006,1139547061072363632),(2007,15839223947),(2008,1540340481685938264),(2009,564568062428483457798947152022),(2010,1062974868466008232),(2011,9150404794861318774800),(2012,9076626847211648532614),(2013,68916999794653686249390248),(2014,85766269313052),(2016,9298239962829606625341),(2017,864791193677381665),(2018,1080983767806246939),(2020,1017933375171158172),(2021,206716307021912),(2022,1121528813870317752),(2023,119858981978135),(2025,616568496471861390734070620314),(2026,106114952863856),(2027,119857237680263),(2029,1103507265045233832),(2030,119859250946183),(2031,981886985562406939),(2032,9187564038827596390553),(2033,76473745573595479300038825),(2034,1139547611231264925),(2035,8264983604474263158880),(2036,7674566196924947456136),(2037,1121529912375025817),(2038,9298194897145512566875),(2039,74960116241692341310070841),(2040,175934276116512),(2041,1139514620849135674),(2042,1121528813870252237),(2043,1080962878159519856),(2044,13651108582384392953911),(2045,73753441132048326315155638),(2046,73753441132048326315131060),(2047,66498004475290311619412001),(2049,105563586043937),(2050,1035933474257379361),(2051,6936818045460759527558),(2052,125356406562984),(2053,68915893003518413156712602),(2054,1139535513248047272),(2055,127008761438377),(2056,85771571437601),(2057,74357904050860090975420584),(2058,1094498969231794357),(2059,1085469776858677306),(2060,1288082823701569558),(2061,123155772473377),(2062,8228076619823156764810),(2063,626472924587570515497180397720),(2064,123158188458017),(2065,981883686357368922),(2066,76473745609628124609700009),(2067,85772108308513),(2068,15827869418528638173216),(2069,9150422813657874776121),(2070,1117015865776078881),(2071,1134990677303369817),(2072,76473745663680668939780263),(2073,292764764252356622),(2075,8043649714780571410522),(2076,1558295504352788539),(2077,1544784703926829078),(2078,4243161012901758894102),(2079,1441218405574451232),(2080,1035911485299933273),(2081,7489792475123534790678),(2082,1135026965348057115),(2083,623996741465626865880520867872),(2084,124258371461259),(2085,139104597057709),(2086,131956831944768),(2087,134156727935186),(2088,8265123232005697019962),(2089,1080990367359598764),(2090,981890281547448353),(2091,55314960956459177848225816),(2092,9150666030035837517881),(2093,76473745663674070125183129),(2094,56523075042764573104979992),(2095,1017924576259162246),(2096,9076712416156807479430),(2097,1080947480969617497),(2098,837753100084912186),(2099,702645111263797276),(2100,75264229494203688565768344),(2101,1540364119575298115),(2102,36573363643530361193046038),(2103,8043483056850581823504),(2104,123158188630049),(2105,1139547611231649965),(2106,96718677800160054364004384),(2107,981868291314892833),(2108,136354877866097),(2110,9150454359204419666040),(2111,8929093430319905046642),(2112,68917073752780512433537177),(2113,136355549855864),(2114,842273747645841542),(2115,126458870505568),(2116,131956832206944),(2117,122059750981803),(2118,1008908579233275962),(2119,37783396492990289057120288),(2121,76473561115163589048770715),(2122,129757271949514),(2123,1288108114616737824),(2124,1414163272303001629),(2125,1414199006430904349),(2126,4611978784842451206169),(2127,133603213631657),(2128,131956831895610),(2129,554655170651310261786093240345),(2130,9150593965844059193433),(2131,124528657263935275810693152),(2132,1080990366487117992),(2133,73148055709374399720423559),(2134,14697603155),(2135,126454038667288),(2136,138554573045899),(2137,1080990364205138054),(2138,34759974954640815620964378),(2139,76471457997153916479946886),(2140,34760196392146835175874582),(2141,98417700552850),(2142,1008912431550955553),(2143,65288783368158364753363089),(2144,896294946431492128),(2145,76473708761179824573751496),(2146,9298023790046486437952),(2147,2535600816706162261670368614023197),(2149,73753367191880368671907904),(2150,1080980472493310064),(2151,9039449585005080543264),(2152,1558296054712647739),(2153,3394610782212584636438),(2154,1121502422235349149),(2155,105563586494497),(2156,9076888057641786613895),(2157,1004403334365520010),(2159,9187573055923462799541),(2160,616561846531235720091057496160),(2161,75264524651112766155096154),(2162,1121528812863414441),(2164,1121531561642565801),(2165,124807523238060),(2166,124807523049625),(2167,1878051628255887419),(2168,123158188490785),(2169,596758433233301074223644991520),(2170,11807033199947460124704),(2171,1288079524898250777),(2172,8966144543904526303386),(2173,8965964399369407144070),(2174,1022419930287661190),(2175,777502515926371432365142917146),(2176,1008906376451637281),(2177,9335169526511208825020),(2178,9113732018839030907051),(2179,1139544308938367149),(2180,126456051843095),(2181,1026944420837269649),(2182,4464634546622512422937),(2183,96723363809152957745594400),(2184,139102986379445),(2185,27808651491857247890653213),(2186,157785422086166),(2187,8486340029207381065789),(2188,69520097519281709097910314),(2189,75264635367613705234423992),(2190,37782289463144991978422286),(2191,1012665177679264893948108488729),(2192,1558308699096301627),(2193,1558357079218675771),(2194,1288061931168702478),(2195,1108018561723850921),(2196,8412548564159410012313),(2197,10201784459),(2198,1121528813870252205),(2201,8117508748118953459857),(2202,133055806062625),(2205,12550742158),(2206,14698619081),(2208,12765709902292852555850),(2211,103371201222221288081719318),(2212,1094477526070108243),(2216,614087780911395617997314596928),(2218,37783396492986988106031126),(2219,1035930730847387782),(2220,194069708455958),(2221,1121496924475957398),(2222,127008761233591),(2223,13872514559911175585817),(2224,9076622342514657140886),(2226,2176968032516785307677),(2227,4243016880121228558362),(2228,170979964272662),(2230,1558308699096301594),(2232,9335174020214560587957),(2233,1292583126337929242),(2234,1085492866602827918),(2236,1089987120515678387),(2238,1139547611231568050),(2239,173176772624410),(2240,9187577554574280925337),(2242,157785824837654),(2243,1414190210337841178),(2245,7084247865269100265536),(2247,3357676757270472687630),(2248,102816753819675),(2249,2312442301262406305528384630046738),(2250,15503540359),(2251,1139540460647653546),(2252,139104396001467),(2253,14832787611),(2254,12617998514),(2255,15838306347),(2257,15052993577442018426946),(2261,8892321535513731235894),(2262,139104395804859),(2263,117269494288329120636485649),(2264,8412715218239430983822),(2267,131948912050192),(2268,1441187618846343197),(2269,34759864256161974921388054),(2271,309519768837001462063827255318),(2275,139104395853993),(2278,9113732028735910658187),(2279,76473487305652255388516522),(2280,136905775481002),(2281,12550742161),(2283,8043613682685285965914),(2284,138553901154417),(2286,132506453442739),(2288,103372086783072747649499158),(2289,1135030261601239129),(2290,1080987066072694873),(2291,16711950519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ca0fdc209177d 0x1c46d820911d2 0x53c0fd8c990762 0x236c1db83b111d2) (w 0x95a0aac155000e 0x96401e8e3f0b46 0x240c1049135026e 0xf20b9c00711b6)) (q (w 0x5cc21885e5026e 0x240c44c91350bde 0x249410485711576 0x27ca0b9c00711b6) (w 0xef425080730dfa 0x39c46e5812d0407 0xd446bf837b107a 0xe7c6be825904be))) (q (q (w 0x13941c88209226a 0x4b600388db11d2 0x39c46e5835f0405 0x82489a88e9107a) (w 0x139400388db1206 0x1bf41fb90ee8407 0x3441f28071087a 0x17428489091a66)) (q (w 0x82489a88e90406 0x35f4132800711b6 0x8446bf82bb057a 0x2494096832d0722) (w 0x5cc57c81fb1132 0x1c46d815511d2 0x17644c81370062 0x2a3c46688e9190d)))) (q (q (q (w 0x249402e88cd0d82 0x1c46d820911d2 0xf412b405d82aa 0x299c7178adf024e) (w 0x236c104913511d2 0x30744a2412d800e 0x1e5433c81f90a0e 0x1c4047893b024e)) (q (w 0x313c3a286fb025a 0x22642008c811476 0x44d402e88ad1206 0x1c412b412d8412) (w 0x7e41ca87450df6 0x254a0aac209226a 0x1bdc0b9c7450df6 0x4dc01e81551106))) (q (q (w 0x22b41ac812d119a 0x82489a890300ba 0x240444c800711b6 0x5cc1c9403d83f6) (w 0x176104913505e6 0x1114221910504ad 0x34444e583bf03ca 0x207c07886c1226a)) (q (w 0x2f5444188e91662 0x4b6104800711b6 0x11bc0a680cf0199 0x2f440a9810f04f2) (w 0x1e5401f86ed1f0e 0x1ffc37f81031a22 0x1f40468071011e 0x131c07882f9025a))))) (q (q (q (q (w 0x1744568b31103e 0x22642c6913511d2 0x1c46d8bd51106 0x28ec09b84e50412) (w 0x740fd89011132 0x3d7202ec209007a 0x10047168795239a 0x1b0402e88cd1476)) (q (w 0x236c10488e9007a 0xdbc456403d800e 0x1e5407d8cb7130e 0x16844a5845700fa) (w 0x8ac89a8dc50b46 0x8245ea88830d82 0xbcc1a08c2280bb 0x7c445682151b2e))) (q (q (w 0x1e5465b864906de 0x44d451d805d080a 0x2f54441801d0456 0x8245df8901007a) (w 0x1d1437d893a803b 0x24042d186f71296 0x9fc1048bbf0d82 0xf400e87a9115a)) (q (w 0x3b746a6405d9106 0x8ac104822900ba 0x2a8c01e801d04fe 0x743d4827f115a) (w 0xbcc7c3401d807a 0x49c13c88ad007b 0x44d45ca834904ce 0x2fba02ec22b0412)))) (q (q (q (w 0x4772038c209226a 0x1bec0388d211a6e 0x41fc45686f70e8a 0x98c480888300ba) (w 0x23a41158bbf17aa 0x3b5202ec01d0412 0x191c12b407183ca 0x1d1439686fb00e2)) (q (w 0x2efc48082f30726 0x22b41a891351106 0x32cc4ce40718412 0x1bec15c40cf9876) (w 0x240417983930e8a 0x22b41a88883177e 0x1c410d81e7024e 0x22641049135003a))) (q (q (w 0x1d1437d864700ba 0x2efc48082f30726 0x22b41a88209226a 0x99c1048bd51106) (w 0x4a40f34071803a 0x226410491350436 0x379c2b38c04825b 0x2efc5fb8c3b1966)) (q (w 0x17410488e90736 0x1c412e82631afe 0x55600388db003a 0x236a067cbbf019d) (w 0x371a0b9c007131a 0x3c4166810f04f2 0x2c0c57c881f0656 0x12dc33286870b66)))))) (q (q (q (q (q (w 0x220c48082f302e6 0x1d143968bd5177e 0xe543a486ed1242 0x99c4568a21226a) (w 0x1c412e82631afe 0x236c00e8155019e 0x1744748209000e 0x16c20787a482ab)) (q (w 0x268c59784ef046e 0xb320b9cc4f0e8a 0x1bb408789c11c42 0x1d2407884c70e5a) (w 0xcac52d89010e8a 0x2efc1ac8c4f1106 0x9744568d7f17aa 0x33c481826704c6))) (q (q (w 0x1c402e8899226a 0x23a40aa8b05103e 0x1c46d8209003a 0x1d1437d8cb880bb) (w 0x220c48090f5098e 0x1c489a8bd5177e 0x744748b05103e 0x1740d588ad0412)) (q (w 0x7600388db02aa 0xab202ec1b12101 0x9446b5407186de 0x2e52067ca6d12f6) (w 0x99c47d415582b6 0x79e00e88f50c0a 0x23ec22f85db2115 0x236c10488f50c0a)))) (q (q (q (w 0x34d20f8c01d000e 0x1b0460785d30d1e 0x9440968443107a 0x82447481f10c36) (w 0x23ec00388db08be 0x4b600e88f50c0a 0x207a0f8c01d1d01 0x1e54616839d160a)) (q (w 0x23a403e808f0122 0x23ec00388db165e 0x17ac00e88f50c0a 0x22b4481812d03e2) (w 0x82489a889903ce 0x110c01c8cb083cf 0x82409681e704ae 0x1c46d845f058e))) (q (q (w 0x7447a860511f6 0x367488d867a825b 0x18541318d7f1c3e 0x8ac73184fd0d82) (w 0x298410488e9025a 0x23d430288fb058e 0x4b600388db003a 0x36945fb91c71afd)) (q (w 0x23ec22f812d0136 0x23d400388db0c0a 0x31e2096c01d14c2 0x1b042f980cf0ce6) (w 0x2f9440f40cf94c2 0x82489a88e915f2 0xc4456800711b6 0x33a0f3c12d1106))))) (q (q (q (q (w 0x236c00e820908be 0x1c7c0968883000e 0x220a0f8c01d11ea 0x7ee104812d1a12) (w 0x80e1d885ff18f1 0x2dca10ec01d0e49 0x36da114c01d0412 0x17ac41e8367083e)) (q (w 0xec440f8c79034a 0x44d43ec81e717ca 0x220c01888ad003a 0x8740f88903025a) (w 0x82400388db0ade 0x12ca0f3c1fb1202 0x2484343859301de 0x207c18186e70e92))) (q (q (w 0x79c3b6822915f2 0x236c47481fb1202 0x22b400e88f5000e 0x12dc09688830062) (w 0x1f4181816683cf 0x328c57c80d1103e 0x74104913511d2 0x4b44418031115a)) (q (w 0x79c00388db0aca 0x8a47a641679202 0x159410488e902ce 0x1c7c00388db03ce) (w 0x8720b3c01d11ea 0x1c46d816708be 0x20f40aa889882cf 0x22b41a8836706b2)))) (q (q (q (w 0x240c09688830062 0x59c4c68a9103e2 0x12320aac00711b6 0x79e0aa8209226a) (w 0x398c13482350ffd 0x1d1c3ed86ad0bd6 0x2634284815503ce 0x298400388db1522)) (q (w 0x220c01888ad003a 0x59c0f88903025a 0x1e00e88f50e3e 0x7674d8edd0691) (w 0x8ac0fc82912175 0x36a4532884c825b 0x2774690801d0182 0x4b6018822b025a))) (q (q (w 0x44aa0aac0632315 0xc47af8d910616 0x19c74d821113ba 0x19e018884d142e) (w 0x1c4508475231d 0x1fc44ff8187183a 0x3d7c12d824707ee 0x4dc56b416780fa)) (q (w 0x37940f3c8a123c2 0xafc4578639098e 0x203c0b38d91061a 0x55403380c501fa) (w 0x19e450b821100fa 0x3a6c018812d1112 0x2132033c9dd01d2 0x2774033822d183a))))))) (q (q (q (q (q (q (w 0x280445141558062 0xc433c81678982 0x7c450481e683e3 0x4b4444867902aa) (w 0x3f440780c501d2 0x2774033822d109a 0x24520aac07d0062 0x2eec38285091ffe)) (q (w 0x22848f081370eea 0x38bc003880f098e 0xafc7b488af209e 0x5541088b9f061a) (w 0x31406080fd0172 0x19c111822d109a 0x22240fc8679114e 0x27740748031025a))) (q (q (w 0x2c04540679d36 0x19e03381558012 0x30c7068a990661 0x7e433c8031050e) (w 0x7c60848067025a 0x7c4621912b0115 0x42409681f90cf2 0x3bc0f341f18cfa)) (q (w 0x3644639807d1bca 0x31c0658e0d062e 0x22240fc8679050e 0x7c4457812d00ce) (w 0x1ca404541e78062 0xa740ec81dd184e 0x7e40f888af03ce 0x59c018812d00ce)))) (q (q (q (w 0x2eca0b3c0310cf2 0x379445081e788ea 0x477418c82170aea 0xa1c06380cb1c1a) (w 0x9e444481f9114e 0x19e4096800700ce 0x122414e41f18062 0x203c86c806703e2)) (q (w 0x19e4018812d02ce 0x364412389fe825b 0x366c14482152012 0x19c0fc8031114e) (w 0x12fc4e94067825a 0x3a6c14491dc825b 0x1824033904c82cf 0x7ee676800683e3))) (q (q (w 0x8261ac851b10a1 0x876253849b0c71 0x435c114c5430ad9 0x2fcc626423582fa) (w 0x42bc40e423986b2 0x95663380068477 0xa76285850d13c9 0x3aba156c1911029)) (q (w 0xabe137826b21aa 0x1e82158c9c7000d 0x97c12c8e910456 0x2804650846c8573) (w 0x18c42d28429087e 0x465485d81c904a6 0x1c42eb8a610456 0x8ac0ad8349196e))))) (q (q (q (q (w 0x3b0454a85f9172a 0x373c13282b906de 0x387c133825f1d22 0x27a2038c25f1d22) (w 0xc415c8071043e 0x2074078888080e3 0x2b2c837855c8573 0x20540788e4e857b)) (q (w 0x31c3158d408593 0xcb65cb8006860f 0x11021a0c58b1fb5 0x29c437e439b88be) (w 0x29c428490d2873b 0xf7e2848a708793 0x4dc7fc8ebb02f5 0xa470843f981f6))) (q (q (w 0x10668be80068827 0x355c20082511215 0x2b3c003441f8d7e 0x113e59980068897) (w 0x42ea244c96f000d 0xd2465b82791e36 0xc4442825f20fa 0x123611586ff0daa)) (q (w 0x32da24dc60511f9 0x99c264c8af1a62 0x1bec3a2860511fa 0x133612b807d02ee) (w 0x24141fb8e6f09dd 0x1ddc4678a6d1b8a 0x1c444578a61072a 0x126c1298cb10062)))) (q (q (q (w 0x16340058cb706a2 0x51409d8127099a 0x237488588008937 0x5fc0c281811042) (w 0x13f641f88ed02fa 0x358224dc13b0936 0x14de65b88ed048a 0x83425b81211c0d)) (q (w 0x22140ff8fa50422 0x2c2c684cd0a6e 0x22ba0ffc55111ba 0x12343a2820d872a) (w 0x221407d8b570df6 0x49c0ff88f713ba 0x13f405d80c70182 0x4ec41f8cb706a2))) (q (q (w 0x27e20ffc145119e 0x1d1426444cd8872 0x3ec5ab86fb091a 0x126c47b89dd110a) (w 0x31c09d84fd03fe 0x1b320ffc1270182 0xbac23a80b706c6 0xb4425a839505de)) (q (w 0x1b544e78745115e 0x272c37f86fb091a 0x7941df80fb16ae 0x20fc12b8445110a) (w 0x1ac2bb84fd119e 0x1e9c0a3813f011e 0x49c43488eb232a 0x25f446e40b78666)))))) (q (q (q (q (q (w 0x13bc47e917508be 0x1bf41fb86051406 0xe45ab84450886 0x2447c988851612) (w 0x23b41f687a70af6 0x233c05b88f7024e 0x1c445308dc487db 0xfb2246c06b199e)) (q (w 0x3e4c01c809114ce 0xe605b848d0f4e 0xd241a8907d0419 0x1b543a282d104f2) (w 0x5d205bc6ff0df6 0x1d1437d834f024e 0x9147238395056a 0x83683e88af06a2))) (q (q (w 0x181447e8a2b22e9 0xfb650b88f711da 0xa441a3448d841a 0x23c04887a703fe) (w 0xd321a3c20d091a 0x2dc0ba420d841a 0x49c1a3888503ca 0x293412b40b7841a)) (q (w 0x8340ff80b71f26 0x261c1a88cb6816f 0x370c457818d00fa 0x2443d388ed03fe) (w 0x2c2404688011f12 0xd1e1319082841b 0x3534246c0fb1109 0x84410680e9068e)))) (q (q (q (w 0xd1e07d80b6841b 0x391c442837509fa 0x32dc1a78d370522 0x391a0ffc20d03fe) (w 0x83469b834d048a 0x3a4661848c8937 0xdc427e80b70072 0x83447682451c8e)) (q (w 0x8341a3403983fe 0xd1e1328800816f 0x20847288187115e 0x1e9c01a802b0236) (w 0x2dc0be84fd1862 0x39a415982b7110a 0x42ec10688ed1c8e 0x7fc24d80390692))) (q (q (w 0x2dc1f68884856f 0x96c4578801031a 0x42ec12982b704b2 0x126c10680390692) (w 0x2de115803983fe 0x119a0ffc297000d 0x2bdc68c817d0a9e 0x437c2dd420da1ae)) (q (w 0x374c1504297a25a 0x335c6bc8d910446 0x1304457880f07fe 0x2282150c579097e) (w 0xade4168fa50aa6 0x36441f6c4391ebd 0xa848268fe122ea 0x22bc40784b71fd6))))) (q (q (q (q (w 0x21cc15b84bf0982 0x45d2150c8a3114e 0xc647f08fbb07da 0x1304457880f18b6) (w 0xade45384b7097e 0x3ac4679807d22e9 0x1e4c40787050622 0x2b642ae80e901de)) (q (w 0x2e044508bad056e 0x1afc15081f11156 0x154445188a7105a 0x384c64441f19b12) (w 0x96483842a19cca 0x119e156880e856f 0x409c765818b055d 0x2cea157c55502fa))) (q (q (w 0x3902246c25b04c2 0x22a224dc26104b6 0x22aa264c7fb031a 0x6243f340e581ca) (w 0x15d46c64537831a 0x2a5c8a48ab28acb 0xa4c48f87750fa6 0x9441d4567800e)) (q (w 0x4dc1ac8338804b 0x16961b88e648aef 0x174e5bf865b209d 0xffa2f6c9ff000d) (w 0x19dc00343ff8af2 0x18ae33780068bdf 0x1a144c289000d 0xa3c003428d851a)))) (q (q (q (w 0x18c632a8006851f 0x1a31ec659000d 0x18ec00346398c72 0x15e62bc80068c77) (w 0x1a323c61d0cd5 0x18b4003464992c6 0x18ce31980068c5b 0xa6a317c62f000d)) (q (w 0x1944003429b8c3a 0x11f623e80068c9b 0x121a240c61d0901 0x11fc00344878c3a) (w 0x194633a800688ff 0x1a32ac61d0cf5 0x194c00342938526 0xa5614a80068ca7))) (q (q (w 0x291a32cc61d14c1 0x1c44003465b8c3a 0x19ae5b880068ccb 0x1a337cacd000d) (w 0x2e2c003467596f6 0x19ee49580068cef 0x30ca364cb87000d 0x1fac00346e78c3a)) (q (w 0x1c2662d80068def 0x30d2385ccab000d 0x2a2c00347118c3a 0x1c7e30e8cea8e3b) (w 0x317a390c61d1901 0x187462147258c3a 0x1ca65e580068e4f 0x314a395c61d171d)))))))) (q (q (q (q (q (q (q (w 0x27f400347378c3a 0x1d864b580068ea7 0x39b2336c66d000d 0x3a1400347678c3a) (w 0x1e5630e8e608eef 0x1a3d2c94f000d 0x36ec00347a9987a 0x1fee60a80068fd7)) (q (w 0x1a3ffc61d1a09 0x3af4003481f9d06 0x213663d8006907b 0x1a428ced3000d) (w 0x3b64003486593de 0x22667a280069107 0x1a456c9ed000d 0x3d9c00348bd9eca))) (q (q (w 0x236e5b38006919b 0x1a473cf19000d 0x349400347c58f8a 0x23d6786800691d3) (w 0x1a47dc61d18b1 0x3ff400349019ff6 0x247e80a80069207 0x2de2492ce35000d)) (q (w 0x1874333492b8c3a 0x24ee82780068ccf 0x1a4a2c61d20d5 0x18747b5494fa062) (w 0x18de31b800692c7 0x10a24b5c61d16c9 0x43ec00344298c3a 0x25f687c800692df)))) (q (q (q (w 0x1a4c9cfe5000d 0x320c003499da20e 0x271e30e8c3a9383 0x449a4f6cac3000d) (w 0x404c00349ef8c3a 0x27f67d1800693e7 0x1a4ffca0f000d 0x416c0034a099e5a)) (q (w 0x13fe27f8006941f 0x1a510c61d239d 0x31940034a2b9ba2 0x45e08b80069477) (w 0xb5a31ac635000d 0x42c00342d78c3a 0x44e08980068217 0x30a2120c241000d))) (q (q (w 0x18745504a478c3a 0x195e32b8006949b 0x27a24fac9f5000d 0x187424249e98c3a) (w 0x293e8398006890b 0x42aa212c61d0849 0x28cc0034a618c3a 0x299667c80069467)) (q (w 0x43fa2a3c547000d 0x30340034a718c3a 0x2a3e55a80069517 0x1a54ad09f000d) (w 0x265c0034a999b7a 0x24c64988006932f 0x1a3d0c7a1000d 0x13ec00347e98fd2))))) (q (q (q (q (w 0x2a865fe800689f7 0x2cfa032c065000d 0x18741c54aa38c3a 0x2ad630e90d88717) (w 0x1a082c105000d 0x18748bc4abb9eb2 0x178e2f18006957f 0x33a23cc479000d)) (q (w 0x31f400340cf8c3a 0x59e0b380069587 0xb2210ec21d000d 0x33ec00342c98c3a) (w 0xa5e14b80068c3b 0x1a566cfeb000d 0x7c400343118622 0x174e2e9800683e3))) (q (q (w 0x1fc2003c3ff000d 0x3e3c7a143ff9f6e 0x2b5e2a8856c959f 0x1f5473285870b55) (w 0x255c44b4adf8d7e 0x433474783bc95d3 0x42581c24307fa 0x3892599c26104b6)) (q (w 0x78435d86b90bfe 0x230c25f88ce9677 0x304c0a8816c967f 0x241e4838ada82db) (w 0x1fb2564cac90dcd 0x1c44434b659e02 0x2dc60bf882896cf 0x202c0c588790a86)))) (q (q (q (w 0x6045b2887896eb 0x2d965ba887d030a 0x150c5bcc18f10f1 0x336a5bdcb651052) (w 0x21cc1c1839f04d6 0x150c5bd87ed2202 0x5f45ba8b651052 0x2dd68808d3e96cb)) (q (w 0x202a5bdc87d1e02 0x1ae25b8cb7b16e2 0x15445d583831552 0x62c0c4887910e6) (w 0x21f45bd880b16e2 0x36ba554cb6502fa 0xe7c2a88af90232 0xe0c405887915ae))) (q (q (w 0x21f47e18187031e 0x2aa43f68b6502fa 0x2d940c0882896cb 0x3232554caa90fda) (w 0xfca5b2c8290302 0x21ca5b8c3b70952 0x2d964148b650306 0x2dd65ba887d174a)) (q (w 0x2dee1cf825f17f1 0x21e25bfcb6502fa 0x5c403c818f1e6e 0x21f45bf8cdb06fe) (w 0x2dd43f68b6502fa 0x3f0a03ccb751f86 0x96466d417196ea 0x35bc5bc87ec96ff)))))) (q (q (q (q (q (w 0x1e45ba8b6510fa 0x2de42a0805c970f 0x21f403c8171170e 0x1e65ba87ed16ca) (w 0x2b5c0b28b7f073d 0x63c43c8fc302fa 0x2d9403c8b750fda 0x59408c8b7a82cb)) (q (w 0x1e45ba817d1f86 0x97c496407996ca 0x44044398ba104b2 0x1e603c8b650aa2) (w 0x1fb208cc4db1599 0x15c4699846b030e 0x2d940be887d0ada 0x18d20b2c0791016))) (q (q (w 0x15440b241718af2 0x62c43c41658066 0x59603c880b02ca 0x2e525b2c1a91e2d) (w 0x2d0a5bad13b1efa 0x3bec4854b4382ca 0x44743a2807d1346 0x58c5ca88711686)) (q (w 0x116464d88770ae2 0x1504297853d110e 0x21f428485431a66 0x21cc019855102ca) (w 0x38bc7ef490b94b6 0x288c093807d16ea 0x1d1437d8ec902ea 0x397c4398a5b21ea)))) (q (q (q (w 0xcc2a8816510fa 0x11640d585709687 0xcc5a18d331216 0x2b5a485c55110fa) (w 0x18144404b439ae2 0x2a425bcc87f16eb 0x17ac5974b7b8a86 0x2e546c1887116ff)) (q (w 0x34cc0ad81631216 0x2dec4438a910a12 0x21f40d581a510e6 0x26345bc803302ca) (w 0x242a0adc03316f2 0x21f45a181a5177e 0x56e2a8815b0066 0x58e3a387db0d51))) (q (q (w 0x6ac7a88cff1685 0x3b9c5a14b7b8aa2 0x21f448581a5054a 0x17e457c490b8aa2) (w 0xe0c72f8a390d76 0x2e1e2a185510356 0x21fa5c5c62b1401 0x2204302827f0af2)) (q (w 0x2e5e2bc827e971f 0x226c4478d071c11 0x1af650d86bc975b 0x2234447908d1f49) (w 0x18043af4bbb9056 0x2e24341460183be 0x401446b4b8985e6 0x2f0e1c28cf0977b))))) (q (q (q (q (w 0x4a5e5d0bd12c1 0xfce1f9831b0642 0x2f466ef80430249 0x2fce42c818f0029) (w 0x23540c782650ff1 0x20ac693883e97f3 0x24c4094bfd9062 0x12dc5fe817f101a)) (q (w 0x5f4235819b19ea 0x2aa407d85510a56 0x435c0388f9b0062 0x3e6c29685091372) (w 0x20640bf88368127 0x6cc81040938126 0x24e049854302ff 0x393466f895b0fe9))) (q (q (w 0x2bda0cdc773132a 0x349c370446b84b2 0xc6c72390231033 0xfbc0388a13064a) (w 0x5f4022852d0a12 0x2bdc0188aa90126 0x11ae80d856308d6 0x286c4dc81810ff1)) (q (w 0xed4235805c8ff3 0x154429f8af70ff2 0x2062235c0932036 0x77c4cd88c71d22) (w 0x14240228f0103c2 0xc4554817d0a5a 0x2ce450d8183124e 0x11623585510126)))) (q (q (q (w 0x14fe23a8a0719bd 0x11ac022826521e1 0x190c4bd8548808b 0x2112321c90901ce) (w 0x12020a0c13d0282 0xdf480f44818932 0x190443147f98cbe 0x223c0788ea29033)) (q (w 0xd54327484590f2 0xe5462784bf10c7 0x1edc3a28561197e 0x1ccc397872d132a) (w 0x2fc46ae472f84f6 0x337c13d8b48924f 0x21124adc4b70066 0xafc2dd48458e6a))) (q (q (w 0x98c12e8fcd16da 0x221c0b28d2c9337 0x15741644a0790e6 0x228a164c773132a) (w 0x306c1788475179e 0x2ce67bc88dc9553 0x2d261d985c70cb5 0x2a7e50e8a9f1161)) (q (w 0x8e25b6c51b1415 0x2c0a11cc74d0fb2 0xeec1da858512fe 0x7840ed85890b0e) (w 0x2fc629689cc979f 0x224c5fec1372169 0x398c463821b07ee 0x21f45e685e10486))))))) (q (q (q (q (q (q (w 0x16145e786510cf2 0x7840ed85890772 0xe344724c058c12 0x398c449438d980a) (w 0x17841fb821b2226 0x76c2c281e10486 0x1adc1a883b51436 0x273428485890b16)) (q (w 0xe361c68bf1118e 0x19442154a1b97f2 0x1b6c0948a8297e3 0x19c44768f970f26) (w 0x20dc50d8bf10856 0x2354018838310fa 0x162c35b8351071a 0x224c4e685090b12))) (q (q (w 0x86c09b8ce89437 0x78412185e107ee 0x1adc1a881db0b0a 0x273428485890b16) (w 0xe2429c88c71126 0x1adc0ef81e11436 0x286e4e685890b16 0x286a5f8ce311ee9)) (q (w 0x286e2c485851cc6 0x398c4638d231125 0x186c1218401088e 0xeec1da85851606) (w 0xe3446a85890b0e 0x76c0ef8a1b10de 0x30163388bf983c2 0x19c4602842b114d)))) (q (q (q (w 0x290c28788c6980b 0x2c0c32890a50e42 0xeec1da858511ca 0x76c437838d11aa) (w 0x301e47681e103be 0x24bc7f78267114d 0x429432886790f2a 0x111c0ed81df03c2)) (q (w 0x16242c38c070c36 0x1e561c688d511da 0x7842158bf91b21 0x30143ca81df03b6) (w 0x99c7b947959436 0x1e5450d838d180e 0x67c2318ecc914f 0x10ac5818d910c36))) (q (q (w 0x76c1da858503c2 0x16242c383bb03be 0x67e3ca838d11aa 0x67e0cf8671114d) (w 0xd641ab86bd11e1 0x16242c583b506a2 0x10ae0cf86c0871b 0x161c302897f11c9)) (q (w 0x260c5e746bd8b12 0x1bda3cac5870b0a 0xe3409b89fb04f6 0x162c2c28e631126) (w 0x231c0cf85890776 0x7840ed8d9101f6 0x7943ca887d03be 0x16142c3819f0b56))))) (q (q (q (q (w 0xb2a1c6c6bd11c2 0x260c58142cb8e5a 0x67c5c9838c8b17 0xee42c28bcc871b) (w 0xe2629c83888d7b 0x7844fa8f57144d 0x10bc1214795833e 0x76c2c281e10d82)) (q (w 0x16242c3861b033e 0x11d407d89c8914f 0x16140f0858a91c3 0x161c1dd81db076a) (w 0xeee3ca83b5914e 0x162e17984bf1451 0x7844f383891399 0xed443e438983be))) (q (q (w 0x14247b990d301f6 0xe244638475139a 0xe261dd8893071a 0x76c76788a7067d) (w 0x231a19fc1e103be 0x21f413d86bd11c2 0x16a40f283bf1306 0x67c2c385850b56)) (q (w 0xcfc1c48893114e 0x1614731433f8776 0xcfe19f83898b12 0x20dc80c81290f8d) (w 0x279c13d83510706 0xc443e80fb0f2a 0x77c19f8e911126 0x28ba1c6c1db03c2)))) (q (q (q (w 0x386419f819f064a 0x290a0cfc555033e 0x2f34463850f214a 0x21bc2aa83b90b0a) (w 0x76c0f081df11ca 0x1e541c6819f11da 0x99c19f80310712 0x1544215419f867e)) (q (w 0x3c040cfc19f11aa 0x77e2a78ba883b7 0x7863328429090d 0xcfe25889d50d0d) (w 0xe260be816915ed 0xe3648a813722e5 0x314080802f14cd 0x3fc0e58f48876b))) (q (q (w 0x27421dac0c5076a 0x28040dd8e0702d2 0x381c56941bb80f6 0x17741748df9072e) (w 0x3414487e905be 0x36a463981bb04c2 0x36c2bd802f1fba 0xc423780e90202)) (q (w 0xedc6d0808b1a26 0x121c2f78483093e 0x6ee0cf83b5018a 0x3fc0e58d4911cd) (w 0xed424385ef0376 0x77c2dc41bb818a 0x14dc2a88b6508c2 0x67c062902121ae)))))) (q (q (q (q (q (w 0x216478a801483bf 0x6340ef80ff1cf2 0x31404581bb0322 0x5a200ac19f0062) (w 0x492030c06100d6 0x67c599809f0616 0xc2c8ba406ba256 0x28dc1318047024a)) (q (w 0xecc2dc800900d6 0x23c0628483093e 0x67c00a85512256 0x5840ac8ad080d7) (w 0x9740088289058a 0xc451b81b904c6 0x1ac08a80a1033e 0x120c24e849f087e))) (q (q (w 0x44ac04780c5090e 0x5420280150aa2 0x230c1c6888e80d7 0x115c2028014813f) (w 0x15a2035c01500d6 0x5600a806b0aa6 0x355425a807d1645 0x13e420183bf08de)) (q (w 0x3fa44b0406b833e 0x2a1429783e307d2 0xc4035817d1b32 0x154c56e819f0aa6) (w 0x1ae00a80e90806 0x27b203ac1a100e9 0x49c03a86911b16 0x6bc2b9411582ea)))) (q (q (q (w 0x1a450b415988c2 0x1c1408a8d8900ea 0x21c01884b50eea 0xf3423783bf093e) (w 0x368424384830766 0x1844db872880d3 0x67c018817d1b12 0x5a402f8a1680c3)) (q (w 0x1a44093807d034a 0x18488a817502f2 0x11bc2a88a9103c2 0xedc2438da10b72) (w 0x3a6a02fc483093e 0x3a5c13b86330422 0x10ec50b81f90442 0x28dc03685ef0062))) (q (q (w 0x44a40b340618766 0x1840478a1704c6 0x1a402f8b41033e 0x121c1d9849d079a) (w 0x3a403585b90906 0x31401b8101077e 0x17bc4f9405f802a 0x7540e981d1090e)) (q (w 0x31400a803700be 0x71c0e58d57033e 0x31400a803700be 0xbc01b8a66802b) (w 0x17e00a80c5020e 0x2222030cd851209 0x12c2034ca9f143a 0x28da035c4bf15de))))) (q (q (q (q (w 0x1b621f84450aa2 0xe2409281a50d21 0x9dc0a8807b0422 0x3a47c985bd047e) (w 0x1d601480350012 0xe24627838d11a1 0x176c03d87451722 0x1d47c98c730df6)) (q (w 0xecc1fb849f08de 0x42840a8876b209a 0x127403682550b7a 0x3a408185b91b42) (w 0x2424183b7005e 0xdc02f8487006a 0x67c00a80c5020e 0x21e30288c880eb))) (q (q (w 0x12fc8c241159196 0xa648238691013e 0x112c35a8bcb04f2 0x176c481815100f6) (w 0x3e4c2de823f0bba 0x11b452986bf151e 0x1b41fb825500ea 0xd4004846f01d2)) (q (w 0x54083802f006e 0xecc2438da10b72 0x17c241849d076e 0x12245534075818a) (w 0xbc21f85dd0bb6 0x67c01b803504aa 0x157c25f8f78813f 0x1bec4e787870962)))) (q (q (q (w 0x245c45741618dfe 0x1ae0b0806b035f 0x228c46f8f03111d 0x1864561806b1186) (w 0x86c4b0809f088e 0xd40748f9304ce 0x2a441d9846f0b7a 0x127403a8a730b72)) (q (w 0x17c2438da10906 0x1d600a80c5020e 0x12c204fc62b0209 0x58625f81058b3a) (w 0x28b20ddc2652099 0x16f40c88105071a 0xd412a80e90376 0xbc01b844507ee))) (q (q (w 0x5641348a53088e 0x54083810300ea 0x3684243809f08de 0x6ee062805f0b72) (w 0x67c6a5904b17a1 0x230c0b088a083bf 0x6ec8444161919e 0x3a404f81df02c2)) (q (w 0xd412a849d093e 0x294c22380370906 0x40c03a815904d2 0x17c2dc8da1090e) (w 0x11bc00a80c5020e 0x12c44f0855a8377 0x23dc47c84bf03bf 0x264419f41e18c0a))))))))) (q (q (q (q (q (q (q (q (w 0x58425f85b51a96 0x3a40f088c9119e 0x39140ef88fe82c3 0x3a484481611196) (w 0x111c12a81bb151e 0xdc01a846f14a6 0x127c1d984870052 0x5641348483093a)) (q (w 0x17c03a85b91b42 0x5406281070206 0x411c25f89bc82c3 0x68451881f100d2) (w 0x9e479f812502fa 0x2b3435f844b1202 0x1ac0b48d88824b 0x1ad4223809d0142))) (q (q (w 0x4942ee85d9087e 0x56424d8acd04ca 0x16f40a89089033e 0x126c56685d50b5e) (w 0x58435f82611f26 0x127403a815904d2 0x120c24383b3093e 0xbc02f85b91b42)) (q (w 0x2401a80370052 0x11bc07481070206 0x560cf8015018a 0x17a2014c07d1979) (w 0x21c2017c1c70396 0x280201ac877071a 0x67c1de405f8bde 0x1d60cf89b680d7)))) (q (q (q (w 0x26e204ec19f1369 0x67c29a40a1833e 0x4960cf814e820f 0x11920a7c19f0f65) (w 0x67c5564151833e 0x5860cf8af882b3 0x42009c19f0025 0x67c0064011833e)) (q (w 0x5a60cf8cb2801b 0x24220ddc19f18d5 0x67c29941df833e 0x8860cf8c4883c3) (w 0x1c7a14cc19f1a69 0x67c67f42c5833e 0xed60cf8c028713 0x31da1dcc19f155d))) (q (q (w 0x67c6aa43bb833e 0xf8e0cf87d4877b 0x2cc21f4c19f14f5 0x67c6f04429833e) (w 0x11960cf89b28857 0x32b2241c19f14bd 0x67c7434487833e 0x12760cf8e9c8913)) (q (w 0x3d3a27cc19f1179 0x67c7914533833e 0x156e0cf8f428a6b 0x3e0a2b4c19f1749) (w 0x67c7da4585833e 0x16260cf8fb28b0f 0x2e7a2cec19f1f4d 0x67c7dd45a9833e))))) (q (q (q (q (w 0x16d60cf900a8b57 0x209a2eac19f1925 0x67c3224619833e 0x19160cf90c28c67) (w 0x37f235ec19f12f9 0x67c54e471f833e 0x1e560cf8d328e53 0x39023d9c19f22e9)) (q (w 0x67c4f947c7833e 0x10760cf841c8fab 0x283a413c19f1609 0x67c8d84837833e) (w 0x224e0cf89f690fb 0x2522453c19f2011 0x67c65348bd833e 0x1d7e0cf875e918f))) (q (q (w 0x35ca46ac19f1cd5 0x67c18948e1833e 0x23960cf8a108627 0x3362476c19f1499) (w 0x67c21248f1833e 0x39e0cf80e6884b 0x4772268c19f09a1 0x67c1fd4901833e)) (q (w 0x240e0cf910a87f7 0x24c2484c19f1c5d 0x67c0684917833e 0x24c60cf8aa081a3) (w 0x3ce22ddc19f0b75 0x67c1524949833e 0x1dae0cf876a854b 0x20923dfc19f0f7d)))) (q (q (q (w 0x67c23c4825833e 0x25f60cf8c8688f3 0x2b3a4bfc19f13ad 0x67c24d4983833e) (w 0x26460cf8f4c8937 0x59a2e9c19f0ba5 0x67c14b4167833e 0x1760cf805c852f)) (q (w 0x2d924d9c19f16e1 0x67c5a149b5833e 0x26e60cf8b7a936f 0xfca4e4c19f170d) (w 0x67c32143f3833e 0x67e0cf899a8c87 0x2c02389c0f10e25 0x60c07d91b9121a))) (q (q (w 0x273623784189337 0x10440878c390221 0x3ae41af807293a3 0x167c85d49d58a36) (w 0x11a46ce869e93af 0x279e07d809493c3 0x1c361d283a70e19 0x1eec4f9c77313cd)) (q (w 0x20424fac27b0c4e 0x188441386a31dbe 0x1d343db882f116a 0x1dd43b7851b0a1e) (w 0xe8407d809519ce 0x1a8e1d283a70746 0x27d61d283a713e9 0x235219ac3351221)))))) (q (q (q (q (q (w 0x252c89d8da706e2 0x222c4178127172a 0x254c4f18b5700fa 0x22cc1d283a11d7e) (w 0x2543ba87050aa6 0x9d43f949f781f6 0x27dc0c8818f113e 0x29da4fbc551116a)) (q (w 0x24c24fdc3a5074e 0x1dd2507c579188a 0xbcc04a8a119236 0x27dc5df88bf01f6) (w 0x227c13487f3031a 0xe8c81c49f784ce 0xe8c8a04a1b874a 0xe5c44f4a27874a))) (q (q (w 0x12bc3ba874d04ce 0x28be1d283a1097e 0x242444589531165 0x5d403e81271296) (w 0x3ec1d283a11d7e 0x1b1423c8482946f 0x22cc2a984011bee 0x29364a5888b1436)) (q (w 0x634529c267113d 0x28dc526808d0fe6 0x1cd45018ed503ca 0x2543ba876f0e0a) (w 0x3a8a51bc9f701f6 0x27ec3de873501f6 0x230252fca37149b 0x99c44f91990d46)))) (q (q (q (w 0x222c4fb8a370cb2 0x10044594a7394be 0x297c4458dc514e6 0x297e4fb8a370cb2) (w 0x10e445f89f10f65 0xe5c3a287e50e1a 0x9a444f87f3031a 0x1854460826704c6)) (q (w 0x19646e28e632332 0x29cc526888a94e7 0x28de51b89f714be 0x1a962f481270d49) (w 0x26821ddc4010776 0xe3c0068d210d46 0xd0435f862b11f6 0xb1c34f869d13c2))) (q (q (w 0x3c44110889f0666 0x1a6a351c8c10456 0x1ac32c89e18ca6 0x18542e58e6323a2) (w 0x1d7c3514a4d8456 0x22fc4088221149a 0x98c44f82f305e2 0x8ac788825d04ce)) (q (w 0x1a8e51b82e913ee 0x293634e89f50c55 0x178252fc61523a1 0x194c32c827b1d4a) (w 0x297e52f869b0c7e 0x88c2d489f51599 0x29342e5806b14be 0xba44fb83a706b2))))) (q (q (q (q (w 0x884351888b146e 0x1d7c4608267113e 0xbcc52949f584c6 0x27d651b89f5117e) (w 0x27d440882f114a5 0x3ec1c649f5946e 0x227c3f9818d1166 0x425413382690aa6)) (q (w 0x27d422a85f507fa 0x1a8c44583a50746 0xe941d08b448beb 0x1fce3c389328d47) (w 0x17d445d86051171 0x37cc46a8c2493eb 0x2e5c3e288831b46 0x286a3e2c5790ca2))) (q (q (w 0x279c459876f1406 0x220a4fbc47f1107 0x1d0c27d89f71bca 0x19442bc8b691bde) (w 0x220e3dd89fb13ea 0x22cc4f38a0522d9 0x348409383a3028a 0x27d43e2862704f2)) (q (w 0xe941d387bb058e 0x279e441888b0bea 0x3e244a58e131cf5 0x31fc5a78def080a) (w 0xd244f38743011e 0x1f148ca862704f2 0x1eec441888b0456 0x17d416383a5074e)))) (q (q (q (w 0x20422fac9f313ea 0x3a410347438606 0x21d42a986649107 0x199443a49e78bea) (w 0x17dc5d849f38bea 0x17a41318e648bef 0x98c2d449f58bee 0x2d524fbc5f713ea)) (q (w 0x22d40cc8a270a1e 0xa5c085826d088e 0x439446083190b76 0x170408b89ff1f9a) (w 0x17d443a85ef0062 0x27ca085c9e71166 0x66645a81178aa2 0x9b65138a050d45))) (q (q (w 0xa5e136805f1169 0x171446688a714d9 0x280445a45c18af2 0x22fc2e088c104da) (w 0x17d443a85ef0216 0x42e50789e71166 0x20422e0cea70ec1 0x21d425b84c11682)) (q (w 0x8742a545c58bea 0x1ad435b8289070a 0x17cc13185870c7a 0x15444f385ef04ba) (w 0x152e2fa88750cca 0x222c2e281970eb9 0x98c7098203105e 0x1bdc35b8423076a))))))) (q (q (q (q (q (q (w 0xc444f83a51882 0x42c4f388b30bde 0x21d43328551116a 0x17fc1db83b10bea) (w 0x193432241978a96 0x42c2a583b1032e 0xff46bb806a8217 0x1a9c4fb84830bd6)) (q (w 0x22fc3ec86310ca6 0x289c287826d1346 0x279c4598117116a 0x171457a41978c7e) (w 0x9b43bd88bf139e 0x65c08b88b5144e 0xeac1d0810b1182 0x14001884f116e))) (q (q (w 0xe4f388b30752 0x3922002d0fd071d 0x543d8915b0a12 0xe8c32684190b8a) (w 0x178c14988b3074a 0xc444f819113ce 0x154445a85f510ea 0x220c408410b93e6)) (q (w 0x230428787cb19ce 0x154445a81910216 0xe941d183a113e6 0x279c4598031113e) (w 0x42e2fa88750526 0x22fc2fa829710e9 0x23044f388b30216 0x2b641bc882e822f)))) (q (q (q (w 0x22d42bd84bf0482 0x22cc2fa887500be 0x45c08588bf13ce 0x12fc3ef411781d2) (w 0x44c093805f116a 0xe8408588bf022e 0x17d443a83a50746 0x1f7a085c9e71166)) (q (w 0xe8c1d084bf026e 0x22cc085888b074a 0x31ca085c19913ce 0x236c12187d5086e) (w 0x23d40fc8117a2ba 0x17bc30288b90af2 0x22ec4f385f510ea 0x23d408b40038006))) (q (q (w 0x45e0fc85ef0af2 0xe0858003117d 0x22fc40883191a99 0x12bc35180e90982) (w 0x21d41d283a1012a 0xd5c84c410b8bea 0x19cc35188be832f 0x81a0ccc5f510ea)) (q (w 0x20442e290e50682 0x1a8c07784b7117e 0x374c4598095128a 0x22d40cc86c10aa6) (w 0x181445d80030cb2 0x2562fa88751172 0x64435f8ff105c1 0x21d445a8031113e))))) (q (q (q (q (w 0x363c51741998bea 0x1b0433988bf0f56 0x1edc31382790332 0x2543ba876f0e9a) (w 0x227c0c883a5074e 0x22ec00188b50062 0x17d443a88b90c0a 0x28bc07f8742812b)) (q (w 0x64433988bf080e 0x17d443a8031113e 0x22e430288bb116a 0x23020ccc6c1012a) (w 0x37fc287888b2332 0x6642a988b3071a 0x181445d809501d2 0x6441d283a30742))) (q (q (w 0x17d443a8031113e 0xc32c88b9116a 0x5d40938de4812b 0x401a0ccc0e9002a) (w 0x1dcc08542039862 0xe9c13c86270f76 0x25445a8003074a 0x246c3ba810a84db)) (q (w 0x6441368e9b05d2 0x21d445a8031113e 0x21d204ac0950bea 0x154400185f5019e) (w 0x22e430288bb08be 0xd9c41740cf812a 0x204428488270d56 0x12bc25b84c71522)))) (q (q (q (w 0x1eec3f287730fb2 0x33c46086410e1a 0xe8430288bb0aa2 0x21d4018889f074a) (w 0xc45f80950bea 0x2f5443a40039172 0x2542a880030bea 0x1b042a880948007)) (q (w 0x17d443a80030ce6 0x237c03888a28007 0xcdc1ca8888812b 0x1bf437d873b0e8a) (w 0x251c32688ae819f 0x11c428690cb1162 0x15747aa83d10b26 0x274c8a38afd0962))) (q (q (w 0x24844e787870982 0x245482686ff0df6 0xc45488a1026e 0x9b61b88ef68217) (w 0xb5a14bc5a50d79 0x3216bc5c9062e 0x7ce3bb85c103e6 0xd9e0ba890d0725)) (q (w 0x50c09d90fd11cd 0xdd40f985ef0526 0x50e3d2899706e2 0x2c7a0f9c085112d) (w 0xb7c1728395068a 0x40cc37d82e90e8a 0x8ac4a5807d02ee 0xd1633c81f900ce)))))) (q (q (q (q (q (w 0x10b21d0c66100d5 0xe8e5e684011bd2 0x8bc1138489038d 0x141420d8148845f) (w 0x369c69b87c6874b 0x5d21d3c22b2276 0x11f403543a995ce 0x1a6c2e585b90757)) (q (w 0x18c415d8e371476 0x23d446444378d7e 0x98c46544898c0a 0x61c3f844898912) (w 0x4082257c537101e 0x2ada29bc25f0aa2 0x152e29b83270d7e 0x152c26d826119f9))) (q (q (w 0x345c7c545378a6e 0x152e844904d2142 0x18b455d80050691 0x8ac13f8091011e) (w 0x1a6425b854b2276 0x97c10a89c10d3a 0x76435f88f504c6 0xc9c29b848903ae)) (q (w 0xb9476440058aa2 0xea2193c6bf01d2 0x1c744fe45a5826e 0x24c44e045c18d7e) (w 0x1afc5458e2702d2 0xca2e2c551000a 0x17d637d90a112a6 0x44ea2ffcf55110d)))) (q (q (q (w 0x35dc49885f5099a 0x1a9c27085eb07d6 0xfae713863f0ca6 0x1f6c1f582150d31) (w 0x143c7aa87870f12 0x154410884b70d7e 0x8562448537000a 0x235c302826311b1)) (q (w 0x13841f28b1887d7 0xf962e486990ca6 0x84435f821507d6 0xf9210ac0050aa2) (w 0x142a882110d7e 0x181413188fe87cb 0x171410a83e511f2 0xa540808d5a842b))) (q (q (w 0x36c00283170d7e 0xc5c35f8dcd042a 0xd644cf4005842a 0x143c59b8f54842b) (w 0x18145cb881a87cb 0x84455b43eb903a 0x421a002c0050d7e 0x391481444898b16)) (q (w 0x12243a588ff11b2 0x122682682f3072e 0xc286850b16b5 0x14de2bc866c899b) (w 0x30443ea84392275 0x171627f86bf1b8a 0x153c232809119b9 0x64c3ee45f58e52))))) (q (q (q (q (w 0x12e43258bd88327 0x1e1c2af8f5507ae 0x143c37e86fb0fb6 0x13e447f46458006) (w 0x1adc1c38ff689f3 0x121c2fe43879ec6 0x22b44b8891707e2 0x121e3268a4f107a)) (q (w 0x174e2e9863d1275 0x17b611182470bd9 0x25bc1b883750fa9 0x97483145fd8d7e) (w 0x143ea87850c0a 0x1afc25b8e070e12 0x1eca272c55509ca 0x194e2fb864b8872))) (q (q (w 0x1a8e0eb81dd209a 0x431a35ac4c10ac1 0x83c11246f78a42 0xe9a107c3171bc6) (w 0x32945ab807d024e 0xae48f28b608e1b 0x89c47d42b991b2 0x1d14887422786ea)) (q (w 0x1c761c881770df6 0x15c11e86cf1dd9 0x1ab4058801f081e 0x5d45fa84ef02ae) (w 0x1bec4d186f50fb6 0xc28d87450e8e 0x3f0438e910f003f 0x20ec1c8886111fe)))) (q (q (q (w 0x194427d40b19196 0x236447287fc82af 0x20ec7b881850302 0x219c66588fc847b) (w 0x13ee44b827b1076 0x2bf41df84471a79 0x236472280fb13a6 0x207411e8ccb084a)) (q (w 0x2d5a212c12709f6 0x1b644c187fd0302 0x426c46c873f0a9e 0x218421288ff009a) (w 0x225c13d883b11c6 0x51409e84fb103a 0x65a026c003024e 0x134455859122fe))) (q (q (w 0x9ec09e883b024e 0x1364408145112e 0xafc105809711a9 0x17bc31c82e105ce) (w 0x25e06480c70182 0x1f4105c91302ed 0x250429885df11e2 0x19642a98ddb0802)) (q (w 0xc44558591012e 0x51444b80c9024e 0x2b9204bc13d1076 0x86c478833d00fa) (w 0x8f429885e90bbe 0x154c6ed84011282 0x9ec09e80c9024e 0x25c4408145112e)))))))) (q (q (q (q (q (q (w 0x153c4c1423d8cb2 0x6140c088d90ffa 0x1bf20c2c83b1ee2 0x3ec5ab83a91572) (w 0x38ac47f87fd06be 0x51444b81270a5a 0x142404b88811076 0x4f40c280c91282)) (q (w 0x15742278e4485cf 0x2d5c46c86fb0f0e 0x154c4a0850905ce 0x25c440823d030a) (w 0x25e09e80c9024e 0x2774026423d865a 0x13604b80c70182 0x13602685530479))) (q (q (w 0x3e5a04bc47f1bca 0x24e4342423d926e 0x32c4046827685cf 0x4942af88d886bf) (w 0xfbc21e4425888e 0x3e441748d0d0242 0x1ff40c78c190572 0x14bc1de88d9011a)) (q (w 0x154c28484f703c2 0x16b447942b9858e 0x8642ba859903ca 0x1b54090862705a2) (w 0x1bfc1df84b70f6e 0x329475f8b250dfa 0x1dac46c421981f6 0x8641f7c979031e)))) (q (q (q (w 0x2fc23780970016 0x479210cc7fd018a 0x61c59284b71292 0xfbc60c44fb903a) (w 0x1ff427d821905d2 0x3ec23d846f0aa6 0xfbe04689088433 0xefc3c384250879)) (q (w 0x6146528ebf0df6 0x86428484f70572 0x31405f846f0aa6 0x616026847b07de) (w 0x242210cc5530a09 0x1340c282b980fa 0xfbe02682b8830b 0x82a212c04d1211))) (q (q (w 0x2f2429c883b0bce 0x25e432c8eff0802 0x277404281f31156 0x32c2a980970062) (w 0x109404683ef018a 0x225c13d81848417 0x34841058881012e 0x34f204bc0cb009a)) (q (w 0x3792065c9092182 0x46fa026c04d012e 0x25e17880ed0312 0x61680c89a9032d) (w 0x65e190831b1fed 0x1be4ee820700dd 0x1e52105c6bf1691 0x26544a1432189b2))))) (q (q (q (q (w 0x243465243ef8aba 0x24743da44259eea 0x207417888cb112e 0x1366196915688f7) (w 0x11bc1cf868d0c75 0xcf41c6835104f2 0x86c1fb85dd0b4a 0x7ec65886c50d82)) (q (w 0x1ed445586fd0e76 0x3a5444b88cb08f6 0x13400582c709b2 0x3d6a23dc0fb103a) (w 0x1ff44da846110fa 0x11ec0c481871156 0x77c068447b903a 0x77e23d82a5136e))) (q (q (w 0xfa152c3210549 0x23f40db87130b36 0x61c0a98533007f 0x15bc1c4803e8643) (w 0x1bfc36a89cf0642 0x207407d818702f2 0x2343fe89b7054a 0xfe0a981df00fa)) (q (w 0xfe01f86651101 0x42720efc2a5136d 0xcaa152c8971d2a 0x6ac0d28b8b0cca) (w 0xd6427c4321807e 0x4ec55d432b86a2 0x25221c4c00f0016 0x1ae431f8685096e)))) (q (q (q (w 0x150c54c892111fa 0x23fc37f83510656 0x3a5415287b51332 0x22041788389112e) (w 0x207445583210cca 0xfc0be81a50356 0xfe2a8804d1196 0xd441ac896f112d)) (q (w 0xa9601888ab0016 0xf0447e84c319c1 0x1b0c06389e5040e 0x144c28b80570492) (w 0x3540d28ae10a12 0x2574505916d01f2 0x1dcc3be891501ca 0x218405289430db2))) (q (q (w 0x291447986a111c6 0x13401f88cb1d2a 0xc4455889706b2 0x6940ef40c78006) (w 0x23f4483881d03bf 0x3a5401f80c70ce6 0xd6470d804d1196 0xc445588971d2a)) (q (w 0x31e0428551009a 0x3c005813b216d 0x12c425d89808493 0x434c1c689cf081a) (w 0x11d407280ef0dfe 0x207444b88cb11c6 0x155402683218006 0x924018803f02a6)))))) (q (q (q (q (q (w 0x1d2195c0c711fe 0x31c47f832b034a 0x20742b48978818f 0xc445580c70312) (w 0x1edc6ae40c78aa2 0xe262a885688657 0x232c4308e950cd1 0x416434243c181f6)) (q (w 0x1d40b5876706da 0x280c3e483c10276 0x1dd43b7876d0e0a 0x10242a084751b02) (w 0x12dc26d816111fa 0x220402688cb014a 0x69406a803f018e 0x26da0b5c3890ffa))) (q (q (w 0x5ae0d2816b0aa2 0x23fc40c853311f9 0x207406388810a86 0x232c01f847502d6) (w 0x3746624389809a 0x2f8c2298125024e 0x1dd42a887050ade 0xe2456b84b719be)) (q (w 0x134465800f0ffa 0x5ac07d881d007e 0x2b1a06ec0c71102 0x118443e83898aa2) (w 0x232c672807d0aa2 0x29047ea43c1896e 0x49c74a836d073e 0x14241c44453809a)))) (q (q (q (w 0x62445584530a7e 0x37407d84b70782 0x5ac40e80c71102 0x3c4c02688cb007e) (w 0x3a545e240dd81ba 0x247438643c1912e 0x22ac17883c108a7 0x3ec06e817d0356)) (q (w 0x13401f80c71102 0x1c6a01fc16b103a 0xe5c45540c78b32 0x225c33f807101bb) (w 0x31c1fc87650c42 0x1d643e1844500fa 0xfdc1df83d30aa2 0x12d447f85150a32))) (q (q (w 0x2db4505916d19be 0x20ec46588e308ea 0x273c37e87b71406 0x5d437d87450dfe) (w 0xc026803f1f8a 0x16440c091b6818f 0x3ec01f883b018e 0x207478588fc818f)) (q (w 0x26ac077863f0ece 0x23fc28d84751782 0x1347e2883b1196 0x220401888ab0b22) (w 0x7ca0b5c03f018e 0x76c1fcc7fd032a 0x1dfc077874d103a 0x164441d8a0b1782))))) (w 0x11ee23a80311156 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,1121518917392867442),(3,136904701288562),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,1728663),(14,8523418181985845526698),(15,53337808909396279935152094917897175055),(18,9150666010240803037212),(20,5276183186279395450902),(22,69521204522110359302250644),(23,111060473430150),(24,1581239),(25,14564114486),(26,539798078894022058797917536278),(28,136351992594552),(29,1040432129505370247),(30,4464404830053416042522),(31,1080987616164339824),(32,5517469056624435931961546091102214),(34,1139532212229529633),(38,131956093378672),(40,86447346691911527884062752),(44,1040432681274515590),(46,8302034746649475555481),(47,15100993650),(48,1135043460572610649),(50,986393881107906624),(51,15503646784),(52,1135012671697158205),(53,14228750536),(54,8855396533165177831566),(55,594278320992281199704850612321),(56,16980123835),(57,8457992613195251348008216243159057),(58,139103321718937),(60,100065826226209),(65,19948530483311984024567814),(66,131953946189936),(67,126458467852378),(68,127006143553671),(69,100615112966208),(73,1139532211961094177),(74,1008909129190473792),(75,4612203968122623287321),(76,86748618551282849632485398),(77,139103657795805),(78,139103322177696),(79,1139547609688113266),(80,139103322218696),(83,139104932995288),(84,86448526675474819022266387),(86,124807925784691),(87,64470093344386203849763575853694058513),(88,623994323392491575555888775194),(89,282270278373146871828672757766),(90,2028471242300489109506482273075206),(91,16644530296),(99,8855450546118566215735),(101,8080610737675175387168),(103,86747511944776467148521504),(104,1013431426153185422),(109,16711606407),(110,11806997176645314871328),(114,86447051521491650942795888),(115,1085495068377948360),(117,1085494518689120457),(121,135255433986217),(129,12215058583),(130,3579064712152207597590),(131,139103053766856),(133,4665494008729030921423037745274902),(137,842273745968218226),(138,131956832157786),(139,1121523315439493234),(140,1121520014421336178),(142,7859263322892843270280),(146,15101231313),(150,4464548953486621098006),(156,1825580289944514897476308764278790),(160,8080493645739030790198),(161,6899906535768206827634),(166,119859250954395),(167,126458938425544),(168,132506252378321),(170,12282028096),(171,127003996086386),(172,136904298930380),(173,123707273224246),(174,66800826086393288456257672),(175,131956025909338),(176,123709622419609),(177,1445724207648178236),(178,12214255649),(179,1085494516138827890),(180,139104395927756),(181,9298240000765107003504),(182,544759510679549847462585925770),(184,1099005317638496370),(185,2535578526833910179499284229259290),(191,15033630753),(194,3578961116714380795926),(201,11806208973589243469849),(202,1441187618846122001),(203,8855306451825036828784),(204,157244860850208),(205,8701708382995936811503129442066454),(206,1008926176184057889),(207,1121531563320598744),(215,708176663915698833779585720342),(217,123158255566881),(219,1540297597712261145),(221,1139543212446982356),(223,3689583026114675408906),(225,203417369329699),(226,126458468343898),(227,94018043199622),(228,98416089710726),(229,124804368777350),(231,1000285777286429109445917474850),(232,92918531571846),(233,95117554827398),(234,99515601338502),(237,139103321661585),(239,123709957578905),(240,121510733349021),(241,23757373539),(243,517967839324758066),(246,1324114368224616454),(248,1004408280489803840),(249,131953677172794),(250,9187518983037966016681),(253,15503990898),(255,842266599142613106),(257,6936818045460960985222),(259,1121496924475826326),(260,37782289503680687360966685),(261,76171514154724469329436787),(262,1013430325567782945),(263,1121515067021910185),(266,37783211944481458322104352),(267,74962477695182193261224102),(268,120960977551514),(270,1108007018663657586),(272,136903761952921),(274,1121499123901980838),(275,6899902037667211354227),(276,9335065933273478987933),(279,74355837817346209843830930),(282,76472860125376342016589857),(284,71952822241183772580715340377056829472),(285,131956831617048),(286,1292599620019126304),(288,6936818045460558168178),(289,124258371403944),(292,1139513522344140947),(294,126458871160928),(298,127006881923186),(310,842272646657949843),(319,138554573078715),(320,11289920813158069854226),(321,11289920815357093109778),(324,100617462112370),(326,102816485367922),(327,99517816004722),(329,102816619585650),(330,100617327632498),(331,68613440120125278458691698),(332,8302034751047790559389),(333,819754100241612915),(334,117269494288334069109948482),(336,9335151504413232103592),(338,594266533006169638253473169469),(342,1008889883777048600),(343,1121502420288675873),(344,1032516346314112931077443518523),(347,15033802785),(348,14698102799),(350,871575679870109442291643645984),(354,9187491979034602586227),(356,8701708382996231959396763923046432),(357,15237528551280588808230),(361,9298280512273448853643),(362,1540284403572727833),(363,76171514154702476680700019),(365,37782289463144991978422294),(371,1400686012351053880),(379,11437526317883373985814),(381,11806208973589042167833),(387,1112523810350194843),(388,16577863885),(391,86447494099214436525146126),(392,8228072115122340020338),(393,1035951623581581447),(400,326707297601669267421867590598749692624924),(403,1004403883114692631),(405,15385107038258567012407),(406,15503966322),(407,12802585385937366638647),(410,11437256077716543168539),(415,4464580488582973030422),(416,134702188298408),(417,8855270421928506237040),(418,1040434330540965914),(419,136352394838032),(431,594280739175979847135184355462),(435,2398346976348357214230),(448,10552541996447690915854),(451,626471413208899018087359291504),(452,123709823385745),(453,9076635854411171684467),(454,3357676757270472687638),(460,916151800548384049514617913360),(461,1085491220154237070),(462,710654055224984259508486725658),(464,1121531011081502901),(465,1135039062661095559),(466,67103500542403732950974602),(467,12550619278),(468,2213875024315052933142),(469,950371684984184946),(470,3689727158897085054986),(471,14794739153262386675778),(474,139103053611165),(476,135804518867086),(477,777494657171367811142843326514),(478,120410080493710),(480,4868318102952823195198354429837334),(482,1468229558448218118),(484,69291141014672178871293668417310244886),(495,1032518461565267796311451033626),(497,98968060395688),(498,37783211994024354503131168),(499,1040433231030558870),(500,9335052420824927125704),(501,9298239979874721611800),(502,14966694031),(503,334868258183208656722465986525190942883866),(505,4482917660280064795871778228568211),(508,96722920830563618723995677),(509,8523395681581840605326),(511,9150449851753615007760),(515,8486502173637977514081),(521,306291020687183735636516129900061768417417),(522,37782510941179011878092822),(524,1139547609016713330),(525,999920078253801619),(526,1139543210903273660),(527,135804854427849),(528,86447494243346119155220512),(530,4464404832802530656270),(531,56221839838157080735432850),(532,139103321989273),(533,8892344075504718643412),(534,14698545287),(539,616566985572980912063637790834),(549,1108009767442727026),(551,16711925874),(553,842208868204732448),(555,122059348295819),(562,123709890978001),(563,1008911879848075288),(564,134702725243050),(565,9335047882586253582369),(572,8080633273269525471346),(573,42041703702131172672055265144376877082),(574,117112149532786),(575,120410684416114),(576,119861331779699),(577,16174973137),(578,8191340768106445422707),(579,1139547607271841906),(580,41875712499087295967351537123170115616),(582,864790094233215009),(583,13023964301730452537376),(585,517249969341432039186687935647780430217282),(586,16617236399593237087901235419493253126),(589,12080783502),(590,8523238036351483216022),(593,76473708666597083694203032),(599,105563317993505),(612,1035933477075992609),(614,2515308503280075556285756197109812),(616,136905775390937),(619,124825907931286049741266966),(623,1950125163467243545),(625,74961702850853658038632600),(626,569519822437911382829816307801),(638,136349911810081),(639,1017936123883069554),(640,4503239691824098032424754027577386),(641,1013430877135978650),(661,85772108693537),(665,1121520017105748125),(666,9113705002738891890841),(667,76171477328794711951294578),(669,8043627195683057139855),(671,4243165518152599814166),(675,1139531664151781490),(676,1135030266232520905),(677,5111761500860577563346247472578592),(685,1013431976714248337),(690,1042415336772066694621139714070),(691,56524034120313123050553369),(699,11585118278275161350194),(700,15504007282),(701,12550856839),(706,67404514350056843261575318),(707,129754453082280),(708,67404514350052444946505878),(709,4464621025926280831008),(712,1080949679992610849),(715,12027750053606685204486),(718,8043622688235273388188),(722,3357577669831192477718),(724,98967590625448),(725,8228076619823291138216),(730,7121285484550198460570),(731,2454431560583041301546289728946210),(732,119861331779730),(733,75264709154589447095156904),(734,12550594695),(735,13282160193960348811304),(736,76473745587110128620609650),(738,1017936125963493490),(743,138554573078698),(744,1080992019110232232),(745,1117019715275235442),(746,8191340768109532520602),(753,1017933375104016498),(758,15503564914),(759,16577388658),(760,1639371844329504812),(762,123709890977927),(763,16174891181),(766,552187150878355134563725918322),(767,871585956698595177194806755360),(768,1139547611097481389),(769,1135039063399170220),(771,26106265702),(776,76472048338016765945921697),(780,76473708761179823500034248),(782,1139540460714762354),(788,175926222979101),(789,16712130674),(790,134705409581170),(791,135804921471090),(792,136905640812658),(793,1085489570215706822),(794,1099002568859426930),(795,626472017819189124857718964338),(796,1108019662846050418),(798,139104664068210),(801,9187564043775734661337),(802,506387850568303558014847514298878433591328),(803,1135041810500321395),(804,842271545871089778),(805,1085490119367360680),(806,139104933027954),(807,503638508511097501600358499547805483597858),(808,16577781874),(809,1085490117823799464),(810,1117028512710443123),(811,9335160507216185147506),(812,15436898419),(813,76171514222283411542409331),(818,14899667058),(819,1139547058120007795),(821,1139547610761887858),(822,76171477328791963172225138),(823,842273746773524594),(826,1121511768218574962),(827,1139540463198052466),(829,127558852591730),(836,792349332072929274772731658272),(840,10552519497145680920598),(841,4611951758295341178902),(849,1035950522728030272),(850,11585573202866460909618),(855,131956428562528),(858,1585320400517333017),(862,846779545558401138),(865,14351864145614343323654),(866,1035949973643051142),(867,14499438098204019736582),(868,1139540462795399282),(869,14315123789751604543522),(870,2312442300355490579888528234397714),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,3449143),(875,4243165518150653706262),(876,3514655),(877,3547451),(878,37782916774058281973399612),(880,837768498281513018),(881,3481873),(883,8191345281055814402163),(886,3449113),(887,3514649),(888,3547417),(889,1135039062660849834),(891,309521584070576445756839034909),(892,37783175050993310500126742),(893,3383583),(897,9150593972441799458873),(898,3547423),(899,14499591230488700059682),(900,1121515066753458290),(901,8191340768108660023410),(902,157242712580128),(903,26576027750),(904,123709756645491),(905,1396182408629633049),(908,3350823),(911,842272097640358027),(912,1135039062661095539),(913,3186995),(914,5111783788616877406275515687633011),(915,74355800919345115539062899),(916,123709890977992),(917,842273196212314227),(918,3383607),(919,3467922425209980957604588426380711685500715040),(920,1292586425543950368),(922,3547447),(923,1139547057717354611),(924,3383611),(925,3416379),(928,139104395993248),(934,3547457),(935,3187043),(936,1139547609419407541),(937,1139547610090455154),(938,14647165200672710262850),(939,3187015),(940,14942313105852063088706),(941,15052993570294320398402),(942,29319808829438023770046493),(943,139104932995276),(948,109412816633991),(949,123709823656089),(950,3383639),(952,34760196396652087828807702),(953,3514711),(955,842274297670066290),(956,2842911),(958,3514715),(962,1035951069798907993),(966,63145347823026137458639241922992365619),(967,1589839395187032124),(968,3252579),(970,123709890822301),(971,1080944184179867760),(972,16175055053),(976,869297544567799922),(978,846779546565165170),(979,1116972981198831736),(980,842274297670320242),(981,999899733798363233),(982,53331011780633),(983,123708817064096),(984,29319845736440270149992480),(985,132503232118926),(987,3416435),(988,35063091929821754662772762),(991,9187523506430144848025),(994,1080990916712775794),(995,98967590600846),(998,36574286124867380446691360),(999,940939013525403965817992208413),(1002,9076779967951456764018),(1003,309519770017737200168606105614),(1005,3416445),(1008,122059750949009),(1010,3383667),(1012,74357276816506347190370418),(1013,1139547610761625714),(1017,1855545175393894417),(1020,626472924587480426461934297240),(1021,9335160511062328361074),(1023,9298280536463375671411),(1028,684627416971264024),(1036,4612231017209721708569),(1039,1098993770350174322),(1042,1135033562888102030),(1043,1085491220153868441),(1050,309521583664748077784295014425),(1051,9335174009766783688818),(1054,1139547610493157490),(1058,1072123780730046251076921262105),(1060,837749804301860922),(1062,1121511768487010418),(1064,1112491370192781335),(1066,981864992377716826),(1068,1008886590141939808),(1069,4543799551110257259754182165364768),(1070,188030649040966),(1071,15237947464666787282966),(1073,33798608172834084725638244826812549374981865537570),(1074,846779546565189746),(1077,15532703502249109282872),(1079,1135006073687965820),(1097,15100747921),(1100,1139547609687883890),(1107,12080996520),(1110,1139547609419415666),(1118,14228791441),(1123,139104395944145),(1130,98967590600871),(1136,139104932864160),(1140,127007150391410),(1142,1139534415346737267),(1144,1067475171706224782),(1149,6936818044912748806259),(1152,16174710963),(1153,123705796796561),(1155,4464630029824785858585),(1156,14698102926),(1157,1117016414861107254),(1159,292764764252356630),(1160,170428060852274),(1161,1292568831142920221),(1162,1288079525166710806),(1164,14899847313),(1165,238048629948448),(1167,1017936124017287282),(1168,3449209),(1169,3088705),(1170,76473561106155841850269810),(1171,7505108121847589904702478972575799),(1172,1008908577555570715),(1173,5111783786803820583133962007117939),(1174,819754099772031030),(1175,36574286124865180886564896),(1177,1585329197751664657),(1178,1035947773545725979),(1179,2892063),(1182,8855473062466563088465),(1183,539769061058762446553242501160),(1184,14765744338),(1185,8681480432176133911903036615426074),(1187,62476231120297846563851675032787419202),(1188,1013431976714764500),(1189,12550717582),(1190,1004403884255551623),(1191,76473745650164369412382834),(1192,8855419025868775497821),(1193,1288079525166899232),(1194,10551974509357860085815),(1195,8855301932278463569979),(1196,609122116668027562474347126816),(1197,65590940846900451891003414),(1198,1288079525166710798),(1199,55917283778202527154577440),(1200,123158188392481),(1201,9076635854963142369395),(1202,1013431975237787790),(1203,18943527341844850648433164718503567378),(1204,11437526296992653131814),(1205,8523413677836462268531),(1206,1288082823433101326),(1207,6936818045460960821362),(1209,2629947),(1210,37782510824073876493189162),(1211,725165861937872960),(1212,1080969473349779489),(1213,139104396050640),(1214,14698619084),(1215,1121502422705201312),(1218,139104396001482),(1219,292766963275579406),(1220,75264709168092000109895850),(1221,309521584070576447957808676896),(1222,132506252411040),(1223,1139513522008596634),(1224,9187491980683266064544),(1225,1139547606533513330),(1226,3514721),(1228,292766964819116057),(1229,292766415130648605),(1230,1139513522344271986),(1232,707150362641645626),(1233,3383643),(1234,138554371612844),(1235,2842939),(1236,2580767),(1237,4612208486017445404701),(1238,8265136760946588352608),(1239,1134987379708313724),(1240,842273747243294867),(1241,8154420248466060157078),(1243,1013431976445870237),(1244,136904298733725),(1245,139102986444973),(1246,3579082729848245288992),(1247,1013426478418231360),(1249,170978420654112),(1250,2398324448454615703574),(1251,9335169526510873321587),(1252,76473708689101886483497117),(1253,2066283055127843782678),(1254,1139547606868705363),(1255,3449175),(1256,209530010150096005081521412084636491548285924710367238),(1257,396355252263272470),(1258,8458304593732594053434828837330961),(1259,8597223194669157269650),(1260,1292563332980850710),(1261,100065961238662),(1262,127005875388566),(1263,1117015865104736310),(1264,9187586552977241342066),(1265,1288079524898275357),(1266,14315123807345938333762),(1268,9334894774494520754291),(1269,6936818046562217599110),(1270,842273747041992818),(1271,1107987775196831859),(1272,1121523865530884277),(1274,132504708612266),(1276,15839346875),(1280,2015457),(1281,3416411),(1283,76169411005133513872982042),(1284,1121515067424546930),(1285,1558308699163549722),(1286,136904701657257),(1288,188570606698528),(1289,66801121396443998319747208),(1290,1139531664017686696),(1291,127005875323022),(1292,1035947768780996691),(1294,1135009371148263485),(1295,8486340029205837258813),(1296,76472675504797274000932979),(1297,292764764252323854),(1298,1008926173768187931),(1300,36574175444400737622622240),(1301,1121523863517569138),(1302,1117015865373171770),(1304,1135030266030686301),(1305,1139547608479801458),(1306,1135039063399211180),(1308,74960522106096258303393944),(1310,37783211921949166198521888),(1311,3039543),(1312,102816753819802),(1313,37783396492999085485949016),(1314,571983612040409045366091284506),(1315,6899902032168378056819),(1316,13872496542212319518776),(1317,13872496542762679066649),(1319,1139547609687761010),(1320,226503757889568),(1322,1040432681274515591),(1323,544992733207773209),(1324,1035927981263085710),(1325,1116998272919207993),(1326,2398346977998295793690),(1328,65893357071029458533671027),(1329,37783211921946417352228890),(1330,1139531664957284466),(1331,14698463374),(1332,1441218405574565920),(1333,15503679623),(1334,139104396001450),(1335,9529810983),(1336,777502511240898437642916806682),(1338,309514329630111447007919079450),(1340,16712130787),(1342,139104060407989),(1343,2804242887868810346502),(1344,91269868142731),(1345,11585073225236054728730),(1347,1085489569477017735),(1348,1085497268072218825),(1350,139104597278893),(1352,132506252443864),(1353,1693481561116835896),(1354,102816619503730),(1355,188024609194009),(1356,1139527816330846322),(1357,1108018014988288201),(1361,203424281813093),(1362,131954281717904),(1364,6937138747480012538685078341345305),(1365,864795044787683484),(1368,76171514222288359344644211),(1369,1693419988129873945),(1370,9076635854411373011059),(1373,842257801975742578),(1374,132506252296390),(1375,950359589014364275),(1376,9150598492535645274264),(1378,1013431976714641568),(1380,8191345281056149946483),(1381,12987016787981636993041),(1382,1121515066619011186),(1386,1121531563521802409),(1387,123709823844512),(1388,436899197539819542),(1389,157232310468633),(1391,69823694141348060060778662),(1392,1107986125795041427),(1393,3394610777814538125334),(1396,8855301948774091194429),(1397,2066283061724913516558),(1398,4612122915974116999197),(1400,53331683229721),(1401,131956831953076),(1403,105563586428961),(1405,1139516820744831129),(1406,3579064711049474424854),(1407,3579064711049474424846),(1408,1288061931168702486),(1411,12765709902292852490266),(1412,11409891470),(1413,122059750596747),(1414,1562802403186245664),(1415,29319845736440270149648410),(1416,1562812850090295378),(1417,846779544484634758),(1418,139103389311181),(1419,16980394189),(1420,136904701427881),(1421,74960485185570016083058752),(1422,1544765462205054998),(1424,2066283061724913549334),(1426,396361849333006350),(1427,396355253806825498),(1428,842273745968119942),(1429,1107986124989735047),(1430,869297543762387097),(1431,4612172457769041354784),(1434,616568497394423793644719481041),(1436,9298276029017134923869),(1437,9335137989766931775669),(1438,122059347337287),(1439,1117015867520663641),(1443,1013416031648391321),(1445,1035949974046195912),(1446,15168397520),(1447,1933451),(1448,8486439133692984148102),(1449,1013431976714698841),(1451,157233854021658),(1452,1067476821644869837),(1454,157234122432537),(1455,12618554831199376441414),(1456,549711573584510956456020017174),(1457,1108001519159402643),(1459,869297544634531894),(1460,135255434215559),(1461,134702725243034),(1463,1035949974046179403),(1465,126458737066189),(1466,131953609990198),(1467,1080992019110232231),(1468,131956831862838),(1470,1558296054712582203),(1471,8744319691473646215200),(1472,2015451),(1473,9187564038826791084185),(1474,4462635249165255837419295248351370),(1476,36574286156377732552253472),(1478,1013431976244936864),(1479,9298239979876734877750),(1481,16510623963),(1482,12617998490),(1484,1950127362490720288),(1485,806175123316146202),(1486,102816283967515),(1488,106115020071065),(1489,1121515066753458342),(1491,1121523313090437255),(1493,1013431975707648145),(1494,5030592236878516465518603496013856),(1495,596758433233301074223644999712),(1497,4243192539749961654322),(1498,119859250954267),(1499,1950094376806318112),(1500,37783396492986989851140125),(1501,67707889516590671866576951),(1502,1035951072483262497),(1503,16711999710),(1504,3394610782210772647958),(1505,1139547609687826589),(1507,1139544860908806301),(1508,1135039062661112010),(1509,123157450194977),(1510,1135039062661095628),(1513,5131994359914411224210022936608790),(1514,15503966391),(1515,33853944717761840547381292),(1517,13651113095330674655303),(1518,12617998363),(1519,7626953570371634206016490371997718),(1520,4381495706021261461097490666356870),(1522,1855549571292463129),(1523,1292599617871151129),(1524,869295895300276381),(1525,999919527356243995),(1526,157234525061145),(1527,157240565096480),(1528,36573585126059736060846112),(1529,8264798949741574537249),(1531,139104395952309),(1533,35063091961364546388115530),(1534,4243161005205177688106),(1535,3579078226248617910301),(1536,132506185105441),(1540,7017998476578380058617675509743622),(1541,1103484725190959258),(1543,132506990485703),(1544,15168135341),(1547,2515266406971510306941989988876316),(1548,252231819058216974),(1549,8043645190834743615543),(1550,14698078355),(1551,37783211944482009621430304),(1552,4464548965583463874585),(1554,74962477695182193261084838),(1557,3579082725447983906838),(1559,1085497267132694729),(1567,292766413318397966),(1568,1139544862318362829),(1570,16175087821),(1571,136904701657289),(1573,9187591041181961060522),(1574,11806479192865622130720),(1575,1441220604597854240),(1576,1139547610493149365),(1578,1139544860908806325),(1579,1765467131706925062),(1582,9187482970185811812533),(1584,1139543211641249949),(1585,139102986281117),(1590,37782510945687009954848800),(1591,960671696029296940649682370594),(1592,126457394577523),(1593,11611193486),(1596,9150670557827942711496),(1602,1035949974650224842),(1604,139104597016749),(1605,7545972555182002948031948809470034),(1607,16443465941),(1608,1121523865061097589),(1610,12619041175976855355464),(1611,72846082666519258004062241),(1613,5111724360241326109880550195560603),(1614,1040453573673566409),(1615,132505178554555),(1616,1008927827197239452),(1617,1117025214175879373),(1618,157233854021646),(1620,1139516820946133137),(1624,1035927981263011974),(1626,194068164837408),(1627,103366643761299),(1629,623996742277549348292310483094),(1630,3394610777814538043406),(1631,1441187618577784864),(1632,2332729673507802052770282395156512),(1635,1585333595798110240),(1636,127008492830855),(1638,106394622747098993755029536),(1639,126456388042891),(1641,1040442577953046670),(1642,4243192539750364233750),(1643,1121523315305160857),(1645,869296444452053046),(1647,1540294300586934294),(1648,1540294300586934342),(1649,309521584070535900715876286496),(1655,9335174032858675609781),(1656,1139547609687883957),(1657,1288079523354746894),(1659,2066283061724913541134),(1664,1121523315305357481),(1667,9150449853955188408377),(1668,16711925943),(1669,96720817879233314876301344),(1671,1121502422638174368),(1674,57128644878783260614418486),(1675,37782510941183410327478304),(1678,563003285641371677),(1679,1116992773347090489),(1680,12550815898),(1683,4464630030378501365815),(1684,15089733922307694616582),(1685,11806479223652350337056),(1686,4611978784841578840090),(1691,102816485294234),(1693,1085489569544609990),(1694,14698545350),(1697,41377211416037469320923458104017076246),(1698,4990044759108075033841701747089430),(1699,9298023807093950349466),(1702,127005942538390),(1703,80273879416966),(1704,1135039063399309484),(1705,14899789963),(1707,15168397482),(1708,76473561110659443088392348),(1710,13651113095329869160503),(1713,72543814318143399229784206),(1714,8744666513181148037259),(1715,37783211944481459865616416),(1716,73752740142237981417889875),(1722,128108541304966),(1725,15168282794),(1728,188022394601527),(1729,136905372827849),(1732,12886179873),(1734,1042415336883305605417190965270),(1736,864790096045736000),(1738,102816283992218),(1740,12282200097),(1742,102816753819818),(1746,16980394157),(1747,12550774938),(1748,100616723685511),(1749,9150566928848098377817),(1750,8264979100320718872634),(1752,9297978721614351261750),(1753,71633467020638500919140384),(1754,37222846517228019213326997614924824720),(1756,623989790068521253647527706780),(1759,12550873269),(1762,15168258235),(1764,1135028616763613340),(1765,76170628670473784838586524),(1767,106115422920864),(1769,16175087789),(1770,75264709168105197135134887),(1772,1103504516803125429),(1773,1135039062661095571),(1774,3579082729848245256224),(1777,1121523865061089449),(1778,14698561690),(1779,139104597450940),(1781,10552402403549195460640),(1782,188029843685398),(1783,1851531),(1784,103372308143979644079464536),(1785,135255434215593),(1786,139104060145757),(1787,14698545294),(1788,15101149329),(1789,9335151509361906786461),(1791,4243165518151660650518),(1792,1116994972370542650),(1793,1116992773347287094),(1794,123155503849561),(1795,136354475475033),(1799,8154312114241414897696),(1800,37389040611228483354066910387989774470),(1803,9076843042536300937305),(1806,896308694488260742),(1807,16443203765),(1812,102265051635847),(1813,15101288593),(1817,549708248927772505289469345818),(1819,1121531562716274869),(1820,1139544861244358813),(1821,10588976090494949449784),(1822,122060489171086),(1823,1135039062660710570),(1826,1117024664016519257),(1827,1116991675178483832),(1829,15436857483),(1830,103371422700243763445039126),(1833,132506319462602),(1834,981870491076845706),(1835,1013430877135913114),(1836,1292599617871339552),(1837,1666395641519816795),(1838,1135039057291722886),(1839,8302034753247350628509),(1841,15839543483),(1842,124806650757288),(1843,9150666051479267631272),(1847,9150566931049000927325),(1850,9150404784419448447030),(1851,8043694750228364476572),(1854,120410617757850),(1855,12987016787981905428497),(1860,12618117945200270843926),(1861,8154375214670621786268),(1862,936859786657513607),(1866,1080983769819512859),(1868,981870486713802769),(1869,127005942538418),(1871,126458535739592),(1872,8302034751046783672473),(1873,11437499272096421175318),(1875,1022419932166848682),(1876,1121521114201645228),(1877,67706930290402990635401249),(1878,309521584070576447406509350944),(1879,810742502202212376),(1880,1004403333560213654),(1881,103366643785875),(1882,9187586552977241317529),(1883,9076626847213997572243),(1884,119857236893723),(1885,3039519),(1887,369333656042602510),(1889,1008905284121591904),(1890,10552375365460568571926),(1891,98416492470406),(1892,12215058455),(1893,123155504037921),(1894,810742502202146832),(1896,138554572243047),(1898,170428060852262),(1899,4612203964823819755545),(1901,176475307507738),(1904,4612095891077146583065),(1905,41875225666782005104206695762565955729),(1906,67706560945638417969184794),(1908,1035911484024561697),(1909,226503757856800),(1911,123315045737123898500644930),(1912,1135039062660710443),(1913,1013431976244519057),(1914,74355800923858063028699251),(1916,123617129618052973334986786),(1919,122060556427411),(1922,14351864159359312551942),(1924,132506252435591),(1927,16980222122),(1928,16174915754),(1935,4462635249165735560861499163648144),(1936,126458938482893),(1939,66498041368793302982434970),(1940,4611951758295139794958),(1941,2213875024314650247182),(1943,11437274089915626496022),(1945,14351864157160289263626),(1949,12765583798204147130397),(1951,139102986346675),(1952,139104395952245),(1955,11843327642267988451354),(1961,26106183779),(1962,12987070831177367224352),(1965,123709823656081),(1967,1654957),(1968,9298239983175136018602),(1969,139104060121269),(1972,1107989424464371878),(1975,65289705903524282327285908),(1976,1080949682677350433),(1978,11806461178467179749408),(1979,9150404801458388541468),(1980,9298276025712023183453),(1981,849264650346164774728439889952),(1983,1666395641519759410),(1986,131956831649820),(1987,252231819058216986),(1989,138554573111420),(1990,119861331779739),(1993,11409866887),(1994,37222846517228018069547797502592417930),(1995,1585333595798208544),(1996,111830250545370408986042423),(1997,123155772538913),(1998,75264709168096400438132888),(1999,37783175050993312446283798),(2000,9335174020214291865753),(2002,436899197540032541),(2004,9335061411529963667552),(2005,1765467133854670854),(2006,1139547061072363632),(2007,15839223947),(2008,1540340481685938264),(2012,9076626847211648532614),(2014,85766269313052),(2016,9298239962829606625341),(2018,1080983767806246939),(2020,1017933375171158172),(2021,206716307021912),(2023,119858981978135),(2025,616568496471861390734070620314),(2027,119857237680263),(2030,119859250946183),(2031,981886985562406939),(2033,76473745573595479300038825),(2035,8264983604474263158880),(2038,9298194897145512566875),(2039,74960116241692341310070841),(2041,1139514620849135674),(2042,1121528813870252237),(2049,105563586043937),(2050,1035933474257379361),(2054,1139535513248047272),(2055,127008761438377),(2056,85771571437601),(2059,1085469776858677306),(2061,123155772473377),(2062,8228076619823156764810),(2063,626472924587570515497180397720),(2064,123158188458017),(2065,981883686357368922),(2066,76473745609628124609700009),(2069,9150422813657874776121),(2070,1117015865776078881),(2071,1134990677303369817),(2073,292764764252356622),(2075,8043649714780571410522),(2077,1544784703926829078),(2078,4243161012901758894102),(2079,1441218405574451232),(2080,1035911485299933273),(2081,7489792475123534790678),(2082,1135026965348057115),(2084,124258371461259),(2086,131956831944768),(2088,8265123232005697019962),(2089,1080990367359598764),(2090,981890281547448353),(2091,55314960956459177848225816),(2092,9150666030035837517881),(2094,56523075042764573104979992),(2095,1017924576259162246),(2096,9076712416156807479430),(2098,837753100084912186),(2099,702645111263797276),(2100,75264229494203688565768344),(2102,36573363643530361193046038),(2106,96718677800160054364004384),(2107,981868291314892833),(2108,136354877866097),(2113,136355549855864),(2114,842273747645841542),(2116,131956832206944),(2119,37783396492990289057120288),(2121,76473561115163589048770715),(2122,129757271949514),(2123,1288108114616737824),(2125,1414199006430904349),(2128,131956831895610),(2129,554655170651310261786093240345),(2131,124528657263935275810693152),(2132,1080990366487117992),(2134,14697603155),(2136,138554573045899),(2137,1080990364205138054),(2140,34760196392146835175874582),(2141,98417700552850),(2143,65288783368158364753363089),(2146,9298023790046486437952),(2151,9039449585005080543264),(2152,1558296054712647739),(2153,3394610782212584636438),(2155,105563586494497),(2157,1004403334365520010),(2160,616561846531235720091057496160),(2161,75264524651112766155096154),(2162,1121528812863414441),(2164,1121531561642565801),(2165,124807523238060),(2166,124807523049625),(2168,123158188490785),(2169,596758433233301074223644991520),(2170,11807033199947460124704),(2171,1288079524898250777),(2174,1022419930287661190),(2177,9335169526511208825020),(2180,126456051843095),(2182,4464634546622512422937),(2184,139102986379445),(2186,157785422086166),(2187,8486340029207381065789),(2188,69520097519281709097910314),(2191,1012665177679264893948108488729),(2192,1558308699096301627),(2193,1558357079218675771),(2194,1288061931168702478),(2197,10201784459),(2201,8117508748118953459857),(2205,12550742158),(2206,14698619081),(2211,103371201222221288081719318),(2216,614087780911395617997314596928),(2218,37783396492986988106031126),(2219,1035930730847387782),(2220,194069708455958),(2223,13872514559911175585817),(2224,9076622342514657140886),(2226,2176968032516785307677),(2227,4243016880121228558362),(2228,170979964272662),(2230,1558308699096301594),(2232,9335174020214560587957),(2239,173176772624410),(2240,9187577554574280925337),(2243,1414190210337841178),(2247,3357676757270472687630),(2248,102816753819675),(2249,2312442301262406305528384630046738),(2250,15503540359),(2251,1139540460647653546),(2252,139104396001467),(2253,14832787611),(2254,12617998514),(2255,15838306347),(2257,15052993577442018426946),(2261,8892321535513731235894),(2262,139104395804859),(2263,117269494288329120636485649),(2269,34759864256161974921388054),(2271,309519768837001462063827255318),(2275,139104395853993),(2280,136905775481002),(2281,12550742161),(2283,8043613682685285965914),(2284,138553901154417),(2289,1135030261601239129),(2290,1080987066072694873),(2291,16711950519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3640908213008d 0x15ac4a4834308b2 0x291432c88ed1b4a 0x1644005889715d2) (w 0x14242a880311156 0x3f14063888108f6 0x3a402688cb007e 0x5ac077881d03b6)) (q (w 0x3660638881010a 0x12dc2b5846107f1 0x1bec4e7874519be 0x142406c81750dfe) (w 0x3f1441d88cb08f6 0xc44558591009a 0x154401f80c71102 0x36633280c782d6))) (q (q (w 0xd8c3a28cbf0d99 0x2c841b386fb0546 0x416407d89e31336 0x27c06c816b9102) (w 0x232c4718861014a 0x13401f8fc51076 0x22ac2b6817d018e 0x18ac4f0894881b3)) (q (w 0x3ec1b382e920b2 0x22ac2b6817d1102 0x22ac06c8fc10cca 0xfc7e2856d0362) (w 0x3662a880c7009a 0x604471886102d5 0x1ff43b586651156 0x36426d85510ab6)))) (q (q (q (w 0x3f1441d88cb014a 0x296063804d007e 0x36244558fc50161 0x2c40fd809a8163) (w 0xfc06380a5009a 0x36609285708163 0x11847088259032d 0x15c406c84a91d42)) (q (w 0x2c40d880a50016 0x2c9c1df87ae814b 0x60448187fc81b3 0x29425b816101b2) (w 0x2c401881b11102 0x13401f8fc51076 0x166c38940a58aa2 0x23f406cc1b70163))) (q (q (w 0x15440fd88f3089e 0x43dc37f89cf0daa 0x207446580311102 0x5ae1788396824b) (w 0x65e45586651102 0x65a151c0c700bd 0x220487b86fb0e8a 0x154440e88cb0546)) (q (w 0x20ec0528f71024a 0xfe01f80c7009a 0x143428582a70b6d 0xce47cb86850d0e) (w 0x218447981f31c8a 0x1d1439c88fd1196 0x1d2c4ca87491242 0x17bc17082e90726))))) (q (q (q (q (w 0x236401888ab0322 0xd0c11889dd0006 0x17bc14a804d05c2 0x20f2052c0fd007e) (w 0x31e4a787530b3e 0x49607e8295040d 0x22ac47f82a51f81 0x407403741978062)) (q (w 0xfc46c8295001e 0x433a037c00b01fa 0xba435d83870a12 0xc445581910bf6) (w 0x65c47e803f11b2 0xc5409280a506a2 0x2ba2037c06f0686 0x494052806f010a))) (q (q (w 0x3bc56c406f8062 0x20ec40e88d923ca 0x1bc01f804d1196 0x1a1c1ea84cc810b) (w 0x23f41818ab30f5a 0x157437f892111c6 0x2fb437d87871eaa 0x31c17140a58322)) (q (w 0x293c3a980c51d52 0x225c17d80a50832 0x3d5428488ff0492 0x1bec3a287870aba) (w 0x207404291e517da 0x17bc455819100de 0x1344658031052a 0x2732037c03f11b2)))) (q (q (q (w 0x225c19c8d8104f2 0x27c5e38351096e 0x143c47f864d1132 0x1cec465850912a2) (w 0x21637f89cf0dfa 0x22b4174832501b9 0x2965ab86fb0e8a 0x1f0c2f881cd0c89)) (q (w 0x102c24987590f46 0x12e405288ff160e 0x30ac25b91e5097a 0x1f6c3c380850aba) (w 0x2d5c37e86fb1406 0x3ec46c88cb11c6 0x1332052c0030cfa 0x1a142ae8f55054e))) (q (q (w 0x1bec1e889210f0e 0x2c9c57e8f870dfe 0x31e07d80c596ae 0x238c45590590322) (w 0x1b3a06ec8fd1102 0xc36841258006 0x7360018c16832f 0xeba103c0030ea9)) (q (w 0xc3ac42498006 0xa9600189e48547 0x1b0a171c0030eb5 0xc36343438006) (w 0xebe0018492870f 0x34a21eac0031981 0xc4a343f98006 0x11ee00185b688b3)))))) (q (q (q (q (q (w 0x3bba249c00317ad 0xc79944d98006 0x13e60018f0489ef 0x2ca09cc0030271) (w 0xc24a40b38006 0x13ee00191a2892b 0x20a28ac003235d 0xc05740838006)) (q (w 0xa76001829c815f 0x27b2001c00313a1 0x1bec0bb41438286 0x14c60c888aa8a37) (w 0x2b122a0c08f0f2d 0x154c71e454f8aa2 0x15a633885ba8ab7 0x2b7a2c8c5511de5))) (q (q (w 0x19c40cf45ad91aa 0x16de0188a38833f 0x89a2ddc5511291 0x17bc3f4422783ba) (w 0x8d62a882348bcf 0x128a2f8cf9b10b5 0x154c1dd44a38ce6 0x19e40fe87268777)) (q (w 0x258464b8af683fb 0x169c54083bc8c4f 0x2404786c508ae 0xef65c085530806) (w 0x100e07d911516ad 0x220443c8e7f0fd9 0x3294223873088af 0x3bfc82f40cb8196)))) (q (q (q (w 0xef40e583bd0aa6 0xa20dc5530836 0xd0c15245a785f2 0xb34524827d0c77) (w 0xc345b185b884fb 0x21bc322c7090cea 0x19942a9825d000a 0x478c66f46698ce6)) (q (w 0x108437f89cf0aa2 0x3a406081891652 0xa1c57082e11046 0xc4458800b001e) (w 0x1962007c5ab11a2 0x8b46f7808f142e 0x3ee233cc6690ceb 0x19cc007867901b6))) (q (q (w 0x98c12e86690aa6 0xc3418b886e8cd3 0xb82334c25d0cd2 0xa4c2f787770482) (w 0x15b423285708483 0xbcc5ef46798aa2 0xb8c38c81ec8d1b 0x1a6c10583a08d87)) (q (w 0x82e3388221063e 0x7ea363cd3b1695 0x1f1a0fdc00b03fa 0x2a92366c4270422) (w 0x252c63986cd1c56 0x7dc04880310016 0x446430280e48d9f 0x164486b8069019e))))) (q (q (q (q (w 0x95c10d83131126 0x2c63986cd154a 0xb7413c81fb0062 0x1b3c0fb80911296) (w 0x33c04d8a14819f 0x31cc36681d905ba 0x2444a581fb0016 0x26c88840cf83ee)) (q (w 0x3ae40be8a5c81cb 0x42845c68591143a 0x39423083130116 0x2a9436781fb019e) (w 0x95c10d85510062 0x252c0048c730d9a 0x33e00581f70122 0xe6c54385db18f1))) (q (q (w 0x19cc0fe825708be 0x154406786650e4e 0x7dc048894b0016 0x176c6178c78819f) (w 0x457a072c56b1592 0x40ac44d891b0fa6 0x7ee406889d23ce 0x140a0fec199119d)) (q (w 0x1084420846f0a5e 0x204a281d15f152e 0x7f428185918332 0x24540ba8b01024e) (w 0x1db44908d0901d2 0xe5c3a287490df6 0x33c07f81fb0aa2 0x140e0fb80911296)))) (q (q (q (w 0x1bec0fe83030b21 0xd6462785a50e8a 0x24120fec0e90436 0x479c0fe88230606) (w 0x3fc12b81fb0a06 0x7dc048894b019e 0x7ee00580090116 0xc40fd8965095d)) (q (w 0x33c07f80370aa2 0xe1425141fb8122 0x8d4130854f0f8e 0x5f4257809321ae) (w 0x2aac35d41fd8062 0x259422f85db154a 0x232211ac443088a 0xd443028a5d026e))) (q (q (w 0x54c85086bb0642 0x299c11a845f0bb6 0x26c0aa8443088a 0x1a843608bd503fa) (w 0x15442aa803103f6 0xdc12b821b18e6 0x2444a580cf01fe 0xde2a8866503ee)) (q (w 0x48c06a80430f2d 0xe52067c1a1023e 0x3b41e040d59e8e 0x459c44b412385e2) (w 0x296406741559d2a 0x23410d8f0f0442 0x2a0a067c6591bde 0x7ee74a889722fe))))))) (q (q (q (q (q (q (w 0x1ff20fec07f09ed 0x402a804f0082 0x1b7c40e81bf019e 0x163443088e30e0e) (w 0x1edc371833d0c9e 0x2d5c37e87010e76 0xba4177905905e6 0x9ec163886111c6)) (q (w 0xd541a981231d2a 0xd6447f839115d2 0x1ab2000c89703f6 0x4e2020c35d230e) (w 0x14c08880a90032 0x642868494809f 0x43c2ae856107b6 0x1ccc37789950222))) (q (q (w 0x33dc1668b2100a6 0xa02ac0ed0316 0x15742b08019026a 0x2654088817512da) (w 0x3b40c586ef0db2 0x143430f8b0e8033 0xd0c1248283026a 0x34c37286e90e46)) (q (w 0xf8400d80ab092e 0xa9c0c58111021e 0xf6413e80b28153 0x158409a80210a1a) (w 0x1e4c0ba896d0aba 0x2a437586f10df6 0x292c34382cf054e 0x15400c87d10e66)))) (q (q (q (w 0x2a6267818b01da 0x62c487813703e5 0x106a055c0311156 0x4e621680cf8802) (w 0x426084855502fd 0x2e8412c825f1d99 0x5fe2aa8ecb031e 0x62e1bf837b1d99)) (q (w 0x25840bfc17f2021 0x9ec0f3418f8aaa 0x64444441e78aea 0x9f60c888b0846b) (w 0x400c24683852265 0xa9e73282428507 0xc8619d89a71415 0xfc1de85f50f2d))) (q (q (w 0x3b60768b2086ff 0x3b21ecc6fb02e9 0xf9c6a640ed85f2 0x25a4537833c87b7) (w 0x125613d80ec87cf 0x125e54189731ee9 0x14242878bf71139 0xe141da8b3a8947)) (q (w 0x1adc1bb8aaa899f 0x140e12380311bf6 0x7d22a7c0570105 0x7d616b9025062e) (w 0x222216bc20f1fc5 0x25822c8c8a1026e 0xacc31c448d891a 0x97c0c542bf857e))))) (q (q (q (q (w 0x9601288408317 0x2fca2edc4b70d09 0x223a006c00d0022 0x8444534011846a) (w 0x9f446f423584ae 0x17d645e844084fb 0x12605182130091 0x28e5de86050a61)) (q (w 0x19aa30fc18d07fd 0xefc8dd46738bf2 0x155e22385570886 0x15841e880230169) (w 0x14c07d91bb1b02 0x26543b98f871832 0x14e13d89110e66 0x13ec25983d10ac1))) (q (q (w 0xb42342c51f09b2 0x1bec3968ca50042 0xefc0db46cf81f6 0x1b7e04d8a908da3) (w 0x1afc34b86610cb5 0x1b8e13d82d08cb7 0x22844688d1d1185 0x96c3f346e59062)) (q (w 0x90a375c81508a2 0x13ac31083f70aea 0x1f944d1881308ea 0x1bbe40a855f0f0e) (w 0x197c28480930aa6 0x381c32686eb03ae 0x26ec23340938c7e 0x144463188048deb)))) (q (q (q (w 0x197c40a88130dde 0x381c32686eb03ae 0x154c04986f50c7e 0x381a049c815205e) (w 0x24c8f284b7014e 0x254a049c815205e 0x1bae6ae87bd0e0a 0x41947648bdd1781)) (q (w 0x205440984750dd6 0x9bc0c746ef9016 0x204c40a86eb08ce 0x2f0409590668deb) (w 0x119c3778ec906f2 0x205437a906500e2 0x12dc70382d71016 0x23ea377c81308ea))) (q (q (w 0x1bac83283790456 0x1bbc2888559100a 0xb5c40588151026 0x3abc2a984b71c0e) (w 0x18fc326865f0126 0x24e40a902f1c0e 0x434416bc91b0efd 0x1afc049869b05d2)) (q (w 0x119c40984b71c0e 0x3b245e04559901e 0x156409b8031055e 0x1bae40988151c0e) (w 0x367419485031d5d 0x18143c2822b0b8e 0x29c83291e500e2 0x1a5c40a902f0dd6)))))) (q (q (q (q (q (w 0x381c0498ad50d36 0x204c23a84b70d7e 0x45c45468eae8a07 0x140a377c6bf15aa) (w 0x24c37785090aa6 0x12dc7038815205e 0x282480686368a07 0x18d435f8ad508ce)) (q (w 0x466c42646378dde 0x1bd631a82a11482 0x12b41b383511911 0x14241748559026e) (w 0x18dc56a86f5101a 0x140c31a8ea91026 0x1a6c40a902f0dde 0x12dc70386bf0126))) (q (q (w 0x1062256c031101e 0x4dc2378b2104f2 0x14241748ec90dd6 0x2b5437786f5101a) (w 0x140c31b86bf0d36 0x381c40a902f0126 0x12b44058813096e 0xafc51983e2895b)) (q (w 0x12b427984f50832 0x1a6c56a86ef0a06 0x12dc35f902f0126 0x250a049c8151c0e) (w 0xd64869877d01d2 0x12b635f813721a2 0x13b2169c2d32109 0x3abc6ca812705ae)))) (q (q (q (w 0x1a6c56a82e9061a 0x203c23388130d7e 0xb5e06d82d30062 0x3abc38f905d1b29) (w 0xc5c5bb822489db 0x13b40fa90e51bc6 0x20146ec86470766 0xb4c16b863f1356)) (q (w 0x119c40784ad20ca 0x381c25b803101b6 0x24c40a850f0d42 0xca216bc81308ea) (w 0x2b545208eaf04b2 0x381c25b86bf0d36 0x302c6d38eae89db 0x434c832812709da))) (q (q (w 0x11d45e0812b100a 0x3b2404988150a1e 0x28f2279c81305ae 0x36d470b835105d2) (w 0x381c35f82730b9a 0x474c7ca427383ae 0x203c13986031f5e 0x129c25583b70c7e)) (q (w 0x20142768c0b0c8e 0x1a845e081270256 0x143c76490d320ca 0x205440984750126) (w 0x97c27981d705ae 0xabc233412b89e6 0x2054703812b04e7 0x1afc5208fd28257))))) (q (q (q (q (w 0xede2f687d485af 0x12dc35f870909ca 0x4ac00288151026 0x183424944ab9c0e) (w 0x1cec3ed83af0082 0x2b8c20a86fd0816 0x205c764813712a6 0x202c28784bd0972)) (q (w 0x204c40a8e050956 0x13921d7c12b0126 0x2f0220ac5e30af2 0x18c4237869b2322) (w 0xfaa255c6bf109a 0x3b2425587d504ba 0x143c1d79065082a 0x204c04986a1102a))) (q (q (w 0x381c00286bf096e 0x205470382730256 0x4ae13988148127 0x1bd2049c5530125) (w 0x24a139c8ad0c9a 0x9cc04f43af8982 0x43a412c8ec284e7 0x2ac4622806a87d7)) (q (w 0x1e1432c860523ca 0x1d4462e8ba303f2 0x105670384b70d7e 0xbfc62681930a4d) (w 0x81c17d86d30f02 0x1bec206874505c6 0x3bc1c6891521a6 0x1bec1aa8a508327)))) (q (q (q (w 0x228c81089150326 0x64e07788d310ae 0x1bf417487b7124d 0x4dc35f89151dca) (w 0xc40d9887904f6 0x131470384b70326 0x3bc46184750976 0x353217fc3af0126)) (q (w 0x18143c289eb1626 0x83c7d480a711b2 0x2f02255c4b71c0e 0x36540938fe71462) (w 0x408476184ab05a6 0xc4107841501b6 0x230c23a8e07096e 0xbfc447809301de))) (q (q (w 0x36fc677420f875e 0x185473142d38d7e 0x1634302865923ca 0xa943ab865b078a) (w 0x2f0420180170a2e 0x20cc16b81271fce 0x12dc16988df1dc2 0x12ec26288d31c0e)) (q (w 0x24c07788c308ea 0x83c43c82ff111e 0xdac2f842d3875e 0x87c47d835106ea) (w 0x24c178845285af 0xbfc447820f10f2 0x196413f436b875e 0x228c03887ff04e2)))))))) (q (q (q (q (q (q (q (w 0xb4c16b8ec306d6 0xebc17f888f1c0e 0x343c1f5420f841e 0x223c107817d2042) (w 0x12dc35f83af05fe 0xacc6b4420f9c0e 0x282431881930d36 0xba434442718d7e)) (q (w 0x15da159c8ad1326 0xacc46f8c4d12ce 0x228c0c982fb08ee 0x8c446982c70062) (w 0x1435f82710faa 0x1bec3a286fd0e76 0x223c46180ef122a 0xacc85188de8327))) (q (q (w 0x245437d8745026e 0x96444788c301de 0x9c43ea819310f2 0x230c26284bb111e) (w 0x1afc25b8093075e 0x154c1078e07000a 0x64c12c90208327 0x1afc44782710faa)) (q (w 0x230c7038005096e 0x83c1d784bb098a 0x1a6a049c0930aa6 0x24c35f86311b7e) (w 0x154c10784b71c0e 0x18142f687848127 0x47920c9c553041e 0x24c3ea819304ba)))) (q (q (q (w 0x83c70380050d7e 0x9643ea40938aa6 0x254c75d8f988327 0x29045b5869a841f) (w 0x16645d942718d7e 0x387c4c442b38806 0x24a169c6bf0456 0xa8c3cd40938aa2)) (q (w 0x73620881cc85af 0x228a17fccdf119d 0x18fc7bf436b9636 0x20fc4c78bc704f2) (w 0x6bc09385091672 0x2b6c3db87712172 0x1dd43b780ef0e0a 0xc446e88cf1be2))) (q (q (w 0x14245e943af8126 0x1ad21e2c4750ee2 0x17cc5d743eb996a 0x232c20ac3eb088e) (w 0x12ae1818a29078a 0x42c44444bb80ce 0xc425d84ab0217 0x45543b690a68957)) (q (w 0x12ee181809319be 0x2344262c35919c5 0x24c18184bb111a 0x1394033810a89cb) (w 0x3bc01880930956 0x10bc64f44ab875e 0x24c276c5f3175e 0xc0c51483c51196))))) (q (q (q (q (w 0x466482644f38126 0xc427980670cb2 0x2b6a279c4ab075e 0x1c143788381009e) (w 0x23448af8aed0fa6 0x24c18184bb10a6 0x22847cf88b08977 0x24c01884f30976)) (q (w 0x3bc2558333075e 0xc0c50884b08957 0x230c451847501de 0x24c01883af0956) (w 0x296c02a43af8aa6 0x226c4c7807104f2 0x2ce45ab8915024e 0x3e943b88705107e))) (q (q (w 0x22146f880f10eea 0x24c46788eb10d2 0x1cb45f24055875e 0x13b444644ab9d46) (w 0xf1443b88cb0956 0xccc25d44ab9452 0x24c68f84ab09ca 0x2d9c43844ab9d92)) (q (w 0x241c3b881370a1e 0x3b2417c8a5b10ee 0x22842c889068977 0xd442380a889cb) (w 0xcfc27481370afe 0x11d43b890b9120e 0x1ad42088052806b 0x3a8c39989950592)))) (q (q (q (w 0x214c4628877111a 0x42e40544035806a 0x22844258873114a 0x21b447780a880a7) (w 0xb2685c9155110e 0x14845ab804f1949 0x1f4c3e687050de2 0x21dc468915f0c82)) (q (w 0x14c03882c910a6 0x12ac25d80350666 0x1541d780931d92 0x1d141cb8094806b) (w 0x206409b84d7111e 0x241c8868ec905f2 0x230c46e887908ea 0x154c1d78093006a))) (q (q (w 0x1dd404a8844806b 0x154c4618e4d22aa 0x3bc018816505f2 0x42446e90210312) (w 0x25ba01ac093006a 0x123c7aa404f86f2 0xd5488f810e80a7 0xa04374833901a6)) (q (w 0x1044391824905c6 0x157414e847108ee 0x1e1c1e884b105f6 0x1cec37689cf0e8a) (w 0x1bfc37d87ad15fa 0x226c0d781370dfa 0x22bc43488eb058e 0x233c0778ad90062)))))) (q (q (q (q (q (w 0x5431f881e80ab 0x3de40898351183e 0x13c87e896f120a 0x20fc02a85e30af6) (w 0x15646780ef15b2 0xc403380ef0215 0xf6c00a82be812b 0x1afc0b382110662)) (q (w 0x3bc05540d38062 0x43e18184148157 0x2aa0d7c44715f9 0xa061818a29021e) (w 0x28a4140810f1195 0x1e4a140c3030126 0x4562163cf5509be 0x227441a8f550b26))) (q (q (w 0x34c181906d112a 0x3bc1818a290156 0xd402a80950502 0x8c00140ab8126) (w 0x1bb409983810966 0x30841b38be70eda 0x31341ac87450e92 0x231444688d107d6)) (q (w 0xa0407780ab10a6 0x24c02a80950606 0xc0c2b34003806a 0x7c41158142812b) (w 0x1540188003012a 0xe2a98093006a 0xefc4908a930cf5 0x4dc48a89d30dfe)))) (q (q (q (w 0x2374181805581de 0x2ae46180311146 0x4dc48a8e3b13a5 0x2ac069c8d701de) (w 0xc0c01a8093111e 0x230c01888a311ba 0x237401a80950006 0x154c01880031146)) (q (w 0x3512001c0312042 0x95447b40958af2 0x272c1df81e50b36 0x43d2055c137164e) (w 0x21a444280190e96 0x347c04988cf11d6 0x54c05441438006 0x211c4488bbb0153))) (q (q (w 0x3a5406e425590e2 0xb2683682548503 0xb5437680270b4d 0x1d246108133059e) (w 0xd645ab872d0eda 0x23445f38be5189a 0x223446583eb021e 0xb2442988c510ee)) (q (w 0x24c0a18a291d92 0x3eb20a1c0031a3e 0xe0c40086bb1266 0x15742848b391952) (w 0x1bec41f82e90f0e 0x233c48a8ad90156 0x2214457889b01e2 0x183c2c985be8157))))) (q (q (q (q (w 0x143415184590f3e 0x12c42ae8f5508e2 0x24844e7878707a2 0x1bfc37d87ad15fa) (w 0x21dc4388915026e 0xa8e17c830510f6 0x1bfc3d6886b10fd 0x21c448a813700aa)) (q (w 0x3f2a164c2a310ee 0x4dc37f80c51242 0x166c52b42e3922a 0xb8c12a42fb8b26) (w 0x169a12ac2c90546 0x444167855d0036 0x4cc37887350f0e 0x2c9c57887750eda))) (q (q (w 0x1afc04a401b85aa 0x25417d88c8812b 0x2314446801b077e 0xa8c164825510a6) (w 0x24c05580931d92 0x6e0a18003006a 0x221400c874b072d 0x347c46788eb10d2)) (q (w 0x43c16388868033 0x114c51488771102 0x347c00d80930032 0x412432440198006) (w 0x13fc1e584350a6e 0x2ae35f8579012a 0xb52087cb6710e5 0x19b41df8279163a)))) (q (q (q (w 0x1afc2bc809509fe 0x1c320a1c2f901e2 0x24147aa87930e0a 0x95644288af00e2) (w 0x20a456d836d17b9 0x3b243c98ad90e0a 0x24c439810f1eaa 0x43e00c801b0006)) (q (w 0x212c45280a903e1 0x97c3ea40a985f2 0x2a412c87a10547 0x43c19986bf0456) (w 0xc01a809304aa 0x232a054c0190036 0x50c464860504ce 0x21dc46780350126))) (q (q (w 0x2a445080710006 0x34a00cc01b0032 0xbe4461888f00aa 0x114c43c401b90f2) (w 0x181413388d880ab 0x1c4055824c8153 0x237443c80551146 0xbe4078801b0126)) (q (w 0x24c00c88dd10f2 0x1af200cc003006a 0x15614b801b86ea 0x42400cc5530031) (w 0xb3413c844a8157 0x1dd403b873500d6 0x10ec21981b70092 0x2541df83cb078e))))))) (q (q (q (q (q (q (w 0x3b2c05488d70af2 0x5f435f90211f36 0x2ac46e82f901e2 0xd4001801902ca) (w 0x3ae448340038126 0xc40ad887710e2 0x457c468401989ca 0xd63ba87d319be)) (q (w 0x80a001c5510005 0x49c40683790af6 0x1dd43828175122a 0x20841e28cdf1a3e) (w 0xc0498ad9100a 0x183c4bd881c8093 0x11c428684590b66 0xf4422384b10aba))) (q (q (w 0x2bf449089cf0f0e 0x4dc37f86fb13a6 0x13a03bc6a1122a 0x18fc173404f8af6) (w 0xd3413c8925059a 0x296c0628127131e 0x20341bc804f1016 0x208440b804900ee)) (q (w 0x204c56c8805101e 0x347a024c0030126 0xe5c1a882e90482 0x1c1448a880d072a) (w 0x3d543b887930e9a 0x24c02488230a1e 0x1260018813101e 0x142463189631429)))) (q (q (q (w 0x4dc3ae8b0f100a 0x11d404986bf101a 0x8bc638404f8006 0x15ec148849d20c2) (w 0xc9c170804f0e6e 0x3b2407486bf05d2 0x24bc2a28f40809f 0x1d742238483100a)) (q (w 0x13b42f9880d175e 0x11d40278a29103a 0xc40788210126 0x14441ab83ee809f) (w 0x7bc82b40958d7e 0x201c40b86cb0462 0x12c0fb88088153 0xb8414a80a90686))) (q (q (w 0xba418082fd064e 0x3a441088070d7e 0xc07c80f51d92 0x1e4c1a88bb68097) (w 0x111c22d8561083a 0x28a440e85f3175e 0x2084049804f0096 0x3382027c003101e)) (q (w 0x11d432083d517b6 0x1e1c3f2876d0a1e 0x15ec87e40a99eaa 0x203440281130bc6) (w 0x2a4025805315da 0x3a4764804f1046 0x24c40a82ad0092 0x204c4078821100e))))) (q (q (q (q (w 0x12c2024c5510006 0x248436a89cf0d1a 0x122027c6ff0097 0xf7c37e40498aa6) (w 0x254c09b80771a4e 0x24c2a988131d92 0x2054018880b1042 0x124038880d0aa2)) (q (w 0x1242a881b30006 0x49c1d3880c80ef 0x5e40ba891500fa 0x2ae7aa87930e0a) (w 0x20544098ec90366 0x1dc41185510aa6 0xc04980490062 0x12635f86448007))) (q (q (w 0x3b1c74d40778006 0x40411f8da881a7 0x3c66a68e9b0186 0x1afc3268377203d) (w 0x7e42e841098006 0x407c1f88bf71ed2 0x33bc32f8c511f3a 0x43e00186bf0b56)) (q (w 0x235400981010e4d 0x3e7c44e41138d7e 0x34c1ed4143911a 0x34e001830d01b6) (w 0x6ce30a824f0bc1 0x9a43218db50dc9 0x6cc05c865b1c6e 0x215475b828705c2)))) (q (q (q (w 0x1afc3348c450df2 0x50c001830d01b6 0x19d432c809301de 0x3c37c81148173) (w 0x1afc33a80b91cba 0x43c049814301a6 0xc06d8113061a 0xc5c4b1400f81de)) (q (w 0x40ec44740b98d7e 0x24c0078e4d1186 0x154400180b901de 0x3c432c8da4801f) (w 0x43e078800e8173 0x43c32c8dd31255 0x3c0ee80030172 0x8d403e8a228173))) (q (q (w 0x19c17481dd03f2 0x50a089c0ef021f 0x6ce32c90a10c02 0x57e4648dd302bd) (w 0x57a0d9c1b3111d 0x44c32c81b3207a 0x3bc00180930172 0x18e2007c551001e)) (q (w 0x16bc23782950d2a 0x23c21d8b2503a6 0x3c40fc823500fa 0xc06d80930d7e) (w 0x1435f80490faa 0x97485040b98006 0x23e412e8ed08227 0x3d542ae8509149e)))))) (q (q (q (q (q (w 0x1aba0afc0030126 0x57a0d9c8d704ba 0x7140778915126e 0x1243ea81130366) (w 0x2e400180050d7e 0x3e007855101de 0x222405cc74d02d5 0x337c81e877510e2)) (q (w 0x270c751415f81de 0x228443b888d05e2 0x1c0afc0ef02be 0x5ae0018093001e) (w 0x428425182f11bb9 0x74e438888f1112 0xca085c10b1145 0x18e434d82791e5e))) (q (q (w 0x273c258846f057e 0x18c404986bf0daa 0x24540e942038006 0x306c1cb41d381de) (w 0x1d2437f81d310ee 0x3bc0b5810b0406 0x1544049800f02be 0x1435f83b68217)) (q (w 0x9742a5416b8006 0x5ac2438093038a 0x42c19486bf0faa 0x24c007815f000a) (w 0x1612007c5510006 0x7d4085c0130202 0x34e00180db01a6 0x3c20afc9b10201)))) (q (q (q (w 0x34e06980ef021e 0x44ac08080c11651 0x1afc186828505c2 0x16aa078c00301b6) (w 0x42a080c22503de 0x36c0788101062e 0x3fb43b840f18006 0x3c432c8c108203)) (q (w 0xe5a069c00f01a6 0x273c3a291471552 0xcc38686ff0df6 0x3c001809305a6) (w 0x332078c0d31d92 0x120427084a50516 0x34dc138872b038e 0x98c2b440cd8006))) (q (q (w 0x16741bc827e8217 0x10ec584410f9cca 0x23ec085810f1632 0xc078810b8456) (w 0x1f1a087c0d3001e 0x5ae6e284392276 0x43c32c800f01e2 0x87c12288fa81e3)) (q (w 0x34c00780f103ba 0x57c3ea40d38aa2 0xa4c02480db13ba 0x3c600180050d7e) (w 0x290424c90690d31 0x1c1456d812704e2 0x213423784b10eea 0xc04986bf0c62))))) (q (q (q (q (w 0x1afc07883b71d92 0xc0698005001e 0x28c41a889bc81e3 0x21944ce86a30366) (w 0x12406d87d50bfa 0xc00280930d7e 0x34847c682d281b7 0x2e6a087c28d109a)) (q (w 0x2e3c093834905e2 0x9746d38245209a 0x1f54194821f0212 0x3c35f80db021e) (w 0x3c400180d3000a 0x8c041400f8aa2 0x3e2a9800e81a7 0x33c43188c41086d))) (q (q (w 0x379c15d8f9c81b7 0xc31886bf01b6 0x1544810800e81b7 0x3c681e8870801f) (w 0xe0c18e865f203d 0x1afc81e86910dc2 0x1dd438280710006 0xc4764809319be)) (q (w 0x13842ba8c468213 0x1a6431f865d0c42 0x42468083230b92 0x11d466f876f0f6e) (w 0x3b2400180930d7e 0xc743fc41098062 0x1fba087c0030d7e 0x223c44b826b1266)))) (q (q (q (w 0x337c3b68787207a 0xc476480930212 0x408a084c07104ce 0x42412f815f84b2) (w 0x9c44384109821e 0x50c44741d38066 0x16c41e580cc8287 0x1a642ba81e50b8e)) (q (w 0x9e41a08cd505a2 0xc740e983690696 0x1cd408180030d7e 0x3b240498cdf0eea) (w 0x16b42da40cd8062 0x2b6c0938143019a 0xc08487ff207a 0x24c66f87750e0a))) (q (q (w 0x33600780311d92 0x3340a181271b4d 0x1dd4382903d15b6 0xc4764809319be) (w 0x315a066c00f0212 0x4cc097838705ea 0x2bf43678ea305a2 0x66c22887870e66)) (q (w 0xe7c0d387f51266 0x9ec76b8831206e 0xc443b88c310a6 0xd2465b89d68207) (w 0x8ac4f8827f06d2 0x99c4658103111a 0x3b242c68093063a 0x234400187ff0062))))))))) (q (q (q (q (q (q (q (q (w 0x57c0078109019a 0xc08487ff019a 0x43c0c940cd801e 0x40e00180050d7e) (w 0x334084c0070005 0x1400786bf0326 0x3362a98003019a 0x40646b81011191)) (q (w 0x23fc46586f9112d 0x99c302827f11b2 0xc40498ec90202 0x334007810f0cb2) (w 0x96413390528203 0x154c066800f0202 0xfc413385d08203 0xc0028a091456))) (q (q (w 0xc35f80050326 0x154c08080cd001e 0x9bc87040cd8aa2 0xabc7cd8ecb04b2) (w 0x3340be800f0006 0x2f0c402400f8aa2 0x142428785111046 0x1634403800307aa)) (q (w 0x336049800f1026 0x3b24085903d1019 0x20146318eaf03ea 0x142428785111046) (w 0x24c40980cd07aa 0x119c40a88070006 0x3362a9858d001e 0xfdc09b8dc51019)))) (q (q (q (w 0x208a080c7b1161e 0x404622850f0ebe 0x204c23a88150006 0x119c06686590126) (w 0x181440e4101801e 0x33440d8101021f 0x424066c553001e 0x4042f68eae8203)) (q (w 0x3c00180cd000a 0x181406d881c8203 0x1dc76480ab1046 0x33423388150126) (w 0x3c080881b1026 0x1814329881c80ef 0x33400280771d5e 0x3c080881b0006))) (q (q (w 0x1c441140778aa6 0x1dc481e850f101a 0x3342a98812819b 0xc04982af1d92) (w 0x1dc018800f102a 0x40c0558822819b 0xc440a80931d92 0x3c40980cd00ee)) (q (w 0x154c00780030256 0x13c38640038aa2 0x7b40928716801f 0x1de49488c2809f) (w 0x984453867521b5 0x24e0468003142e 0xfe2055c5f914f9 0x313c06a87450d9e))))) (q (q (q (q (w 0x1b82066c35904f6 0xc35f8ef5062a 0x252c21c89f481b7 0x40612e80db0456) (w 0x28b444d895f1de9 0x42145ce41038d7e 0x40c535822b068a 0x19d486d810103e6)) (q (w 0x40e00181f900ce 0x2272084ca2d0285 0x21c405480fb078a 0x226c44488471a0e) (w 0x46aa095c88d145a 0x210c1ea80a90a12 0x3a0afc4bf10ee 0x273c8a3400f81f6))) (q (q (w 0x3ec386800f0dfe 0x34545108886801f 0x210c1ea80a90a12 0xe425f800f10ee) (w 0x154c2c6812b0456 0x12c17f41038206 0x273c8a3819b939e 0x74e18a8e46834f)) (q (w 0xa9a0f9c07d0469 0x97486d83150c96 0x7d6001867500b2 0x12cc4688b990ee9) (w 0xccc55a81f48407 0x3992112c0030d7e 0xc5410b823507da 0xc33a805921b6)))) (q (q (q (w 0x399a10bc6bf03f2 0x89410b422f92d6 0xccc00186bf156a 0x23ac14e8bc0844b) (w 0x12f407d8475026e 0x8c64ef8b3f097e 0x29a20afc15f1109 0x69c46788a10e92)) (q (w 0x24b211fc0fb207a 0x14244438c6104c6 0x1d741ea80a91052 0x2214421815f08ea) (w 0x181c118823f10ee 0x40c11285530b1a 0x363437f42418c12 0x3ec13d847512a6))) (q (q (w 0x2a6a126c9df167e 0x97449642558d7e 0x2cfc0f3824c84d7 0x1fc1a141e793be) (w 0xf3c228829d15fe 0x198c0d0806b0fda 0x37c05586b9023e 0x210c43d8003070a)) (q (w 0xefc07940ab8a12 0x3ce35f89cf16be 0x5dc565854f22d9 0x3cc37f878b0ef6) (w 0xba463180ab125a 0x3e44148509110e 0x2a451480e901ea 0x11d4078875d07aa)))))) (q (q (q (q (q (w 0xcc4218fdf1102 0x163443b888510e6 0x162c46540ab8666 0x3ec81e88cf1142) (w 0x8942a981e70156 0x85a055c2410206 0x7e4447810114d6 0x3c6001867521b6)) (q (w 0xccc55a81f5042d 0x3c600186bf01e2 0x114c44781e72079 0x1c0c43c80fb1186) (w 0x154c05588a301e2 0xc645d380588157 0x120c7fa40f18006 0xc0cf84d50442))) (q (q (w 0xeb40f18bfa81e7 0x2f0415281350e9e 0x82c31f850f0812 0xc7c7d0869b113a) (w 0x22442c680030d7e 0x7942cf8d428203 0x95a081c5750d7e 0x173a08fc22307da)) (q (w 0x47c08181a19b4a 0x3ec08086e10446 0x154c446887108ea 0x335c25e84b901e6) (w 0x42a080c003096e 0x40e16988fb048a 0x154c25b81010456 0x1d3c3e08c8a8203)))) (q (q (q (w 0x11343db829d0492 0x142c28781050ede 0xf5407d8d810a1a 0x211c438889708ea) (w 0x416444888d1122 0xb4c1ea8d1511f5 0x8ac43b80331086 0xd8c1b285248217)) (q (w 0x92449f83950f06 0xf4417582ef0822 0xe5c2ae856108e6 0x36045af8cdf228e) (w 0x273c3a287871546 0x1bf437f86fb0f6e 0x41408580fb0e1a 0x19f42a9858d0202))) (q (q (w 0x40a080c0f301e2 0x1bfc4e78d81096e 0x21e423a822b0e1a 0x154c08088c3111e) (w 0x852080c0ab01e2 0x3e8434d88870c7e 0x40e00186bf063e 0x18fc5fd82451be9)) (q (w 0x167c2f2869707ee 0x1afc6d285fb0aea 0x1dfa082c11f0446 0x221c28790d11732) (w 0x11d4081892d020a 0x3c42a9887710e6 0x1bfa081c00319ae 0x11d44a98bb30aca))))) (q (q (q (q (w 0x13ea082c27b01f6 0x82c4688409019a 0x214c25b80031f42 0xd4c39740cd918a) (w 0x96c3fa8451072a 0x794168872d0e8a 0x232c0669023023e 0x4144508853118a)) (q (w 0x335c08180fb04f6 0x154c2c68003096e 0xcc08140cd81e6 0xed45e1410381e2) (w 0x4bc09980d28217 0x5d46528b5f1596 0x3ec36c8773132a 0x313c431839481a7))) (q (q (w 0x1eec75182eb05de 0x232c069874b0e66 0x4144508853118a 0x33408180fb04f6) (w 0x3c433e85530b1a 0x41443c40cd81e6 0x154c08080cd1186 0x9b2055c0ab01e2)) (q (w 0x3aac1d340cd8276 0x25848788089011a 0x1cf419e40898156 0x15d42f48d8d0436) (w 0x9ec8b68bb307ee 0x11d409b80fb065e 0x154c049819d00f2 0x258400180890022)))) (q (q (q (w 0xcf2049c0ab205a 0x1f1c39e810b1de2 0x15d46238a0d1b1a 0x4dc07d827b1766) (w 0x67412d807908ea 0x154c04680f301e2 0x43c400180890022 0x1e604980ab12c2)) (q (w 0x22637081ef01b5 0x353c3d980fd1d61 0x1b8a049c00321b6 0x172c1d040ab81f6) (w 0x1b8418f87bf0d36 0xc35f8b830442 0x436c4f78e4681a7 0x161a06dc0030d7e))) (q (q (w 0x24a078c5f317ee 0x24e6f789850872 0x22600190db0111 0x1afc4d78ae110dd) (w 0xd6442540f38006 0x12fc32080a91ace 0x2ad44f780f28203 0x16aa079c0030d7e)) (q (w 0x1afc8eb90db12c6 0x12b404541038006 0xc644b185ab15c2 0x1afc080850f01b6) (w 0x40c23a80890006 0x27bc76140898aa6 0x24c079808921b6 0x374c6f786bf156a))))))) (q (q (q (q (q (q (w 0x22600180790cb2 0x2cfc46790f310ed 0x3a45d68ae31142 0x37c6f381210c7e) (w 0x14246508f63070a 0x31e407885a907ea 0x5a43af91c712f6 0x29b44c283f7085e)) (q (w 0x374c62285530be6 0x22400180790cb2 0x36e2a9812a8127 0x277c03080fb0df1) (w 0x8fc6d88b0e81e3 0x3c623a80f1026e 0x3c459f823f10ed 0x24c044855301b6))) (q (q (w 0x3ce13d82b281e3 0x4dc23a88f9110e 0x268c11c88728207 0x1be486880fb0efe) (w 0x1e435f81030a1e 0x436c0b5410388ea 0x19646e98def0112 0x408a044c00300f2)) (q (w 0x2ac4081806b1d6a 0x3c40698b830442 0x31142a986bf0126 0xc03c86591ba6) (w 0x11d407940938112 0x1dc46b888f10f2 0x1e42a980931186 0x3c01940938112)))) (q (q (q (w 0xe406f8121096e 0x1efc53085bd0056 0x10e430a91571296 0x3714731816b1b3a) (w 0x374c04480930456 0x19640018553188a 0xc544b1400f80f2 0x682015c0030d7e)) (q (w 0x10e43e340898446 0x436c0b5802b0486 0x3912015cdef0006 0x2dd2049c4bf20f2) (w 0x40f4078d10901f6 0xbcc51440f38126 0x2cfc46788cb10ee 0x154c06d80f31142))) (q (q (w 0x196400780890056 0xf2437e40db80f2 0x2de44a980fb01e7 0x11d401581370206) (w 0x1e432c800f0112 0x4ae07d903c8207 0x428408184b70066 0x196400780890056)) (q (w 0x154c08a80db00f2 0x3c8448079001e 0x10c0ae40db80f2 0x9dc8ab8c551f92) (w 0x76469b846906e6 0x5ac13f8439085e 0xac06d822b1b8a 0xc2a9800f0112))))) (q (q (q (q (w 0x14c2007c0790cb2 0x63c802860504d2 0x2362015c00f00f2 0x235c4b0860504d2) (w 0x1e4007802b01b7 0x221c4a9889c801f 0xe1c7d5402b91a2 0x40e3ca857280f3)) (q (w 0x2ee424b815b1051 0x1544007415d86b2 0x5ae6d68bc0801f 0x115a0c7c267001d) (w 0x3cec4d182650f0e 0xc443c84750a22 0x403c49641a1801e 0x20a45d0825921da))) (q (q (w 0xc400188710342 0x2ed40b541a1801e 0x43b480786e082d7 0x4140b58ba104b2) (w 0x11d400181a101f6 0x28d42f24105801e 0x14ec73b8cd3087e 0x97c876859d06d2)) (q (w 0x1c413f822b04b2 0x79a0d0c00f0006 0x408c15e84b71f42 0x96413288d10f0e) (w 0x1a4434986fb04be 0x3f3c46180031062 0xc443b888d04f6 0x403c81141e7801e)))) (q (q (q (w 0x79c5d0825921da 0xc0d081051196 0x4162a9818f001e 0x2f2c12c80130019) (w 0x414006c26504be 0x17a2082c551001e 0x86c0f282570872 0x1cec36a833d0156)) (q (w 0x2d5c13d86fd0dfe 0xc45da90a116f2 0x63c0828659001e 0x6845d08af28343) (w 0x63c0018105001e 0x1c413f41a18aa6 0x340d0818f0cb2 0x3e2a8800f020a))) (q (q (w 0x7e4185828905bd 0x41600780030d7e 0x226c7d284b71599 0x22344388bbb1056) (w 0x63e0078003111e 0x277c1ab85111379 0x12fc17141a19052 0x79e07d8f77107e)) (q (w 0x1d140f383570729 0x3c0d08b570df6 0xbcc4cd41a1976a 0x79e43b8831119e) (w 0x21e4381899b1065 0x1c0d0c1e70342 0x3c0f88105031e 0x35340f98cf283eb)))))) (q (q (q (q (q (w 0x2b643c980e90e0a 0x7e444d8a2d1f2e 0x41444158117111e 0x1f5208bc00f111a) (w 0x59c18a81f384ba 0x59e00780030d7e 0x28a41748a5500b1 0x7c441d883f097e)) (q (w 0xeb2105c003001e 0x16c224821591d6 0x12fc25c84bd1c8a 0x2b641d48ae31856) (w 0xd5c2888a4501d2 0x45c5da81f10416 0x85e00781f502ce 0x29143a280e907b1))) (q (q (w 0x88e4198357072a 0x28a407f82e900b1 0x232c4678b3f148a 0x88c105821706ae) (w 0x2ed40fa811702ce 0x45e001800f03e2 0x3a6c45382952175 0x7e408b8319000a)) (q (w 0x45e0fa800f0006 0x6844388bbb1135 0x45c00781f102cf 0x45c00283b6822f) (w 0x45e00786bf03ea 0x18f437d806914a1 0x3a400a863902ea 0xc35f83110512)))) (q (q (q (w 0x3ac20facbb5001e 0x44c56c86e101d2 0x223c446882b145a 0x98c0f9420b8006) (w 0x85210bc00f0d7e 0x102c23884bf00b6 0x2b6457183a907ae 0x8562888c2b1782)) (q (w 0x25436c84bf00a1 0x1afc10a80e91286 0x2ed47c2811506ae 0x14610582172112) (w 0x2d3c04784051ac9 0x47c6ea862d203a 0xc6400786bf0112 0x143ea825d0006))) (q (q (w 0x3c35f81f500a2 0xff4128843e80a3 0x17441df84831e22 0x13541108699164e) (w 0x18c425b803309ba 0x63c0d0831f159a 0x1afc5da800303b2 0x7c40a6811700a2)) (q (w 0x1440b34095801e 0x3c0f8814d022e 0x3ec518904282cf 0x91c5bc87eb0bca) (w 0x44c12e8aab114e 0x59c00287d5038a 0x1afc08b8051012a 0x1460a6800f03e2))))) (q (q (q (q (w 0x414007811f0fa9 0x16204ac6bf03f2 0x1afc04a83151656 0xf9444e40958006) (w 0x45e447888d145a 0x25644e9835900c1 0x80a0a6c6bf026e 0x22ba0a6c14d167e)) (q (w 0x5344518591025a 0xefc4d2843e825b 0x18fc31e8117025a 0x23c20286390bd6) (w 0x72c0748015169e 0xc4414485e7129a 0x1afc0ee830b15c2 0x74208bc003001e))) (q (q (w 0x3f416f90bb045a 0xc547588b2b03de 0x3d7a096c0030d7e 0x3f416c814da0c2) (w 0x47c0fb80030d7e 0xb8414a814c82cf 0x47c0fb800f0d7e 0x24f4666414d82ce)) (q (w 0x42cc4ca806f0c0a 0x91c1cb8b4f0e96 0x7dc0d9800f04b6 0x1be0a682e9023e) (w 0x1bc74a8137010d 0x428435f812d0faa 0x3c04a8117042e 0x25408b8217209a)))) (q (q (q (w 0x1240a687d480df 0x1afc0378319000a 0x752024c00f0006 0x31145b482550756) (w 0x1afc2bc85d31bde 0x32d47cb406f801e 0x21e00785470a12 0xa04037825d202d)) (q (w 0x222444d8a2d0b16 0x3c024888f10e2 0xfdc129843e80df 0x116c2e18b7d0b5e) (w 0x151c2678509078e 0xac204ac00f0d7e 0x254030811786b2 0x277c4aa86fd1406))) (q (q (w 0x2c3208fc00f0d7e 0x3c2a380950a12 0x241459c8c6c812b 0x1c1408b802a825b) (w 0x3c35f87930f12 0x3ec17980c4822f 0x3d5444388ef018b 0x2540968117029b)) (q (w 0x47e09b800f023e 0x2543c38f551161 0x22bc4a984bf0df6 0x3de204ac11f10e6) (w 0x280c868828f0ff6 0x1bf45b4846f03aa 0x25542bc85d31bde 0x3c35f89df097e)))))))) (q (q (q (q (q (w 0x59e31e8170823f 0x17fa0b8c00f0a8e 0x37409681170b16 0x47e09b800f023e) (w 0x143c0c7c23d12a5 0x6864588873115e 0x25604a8171023e 0x3ec16d817111bd)) (q (w 0x25445188790e06 0xd6415886fc812b 0x1afc4ef806112aa 0x534096411f801e) (w 0x4dc0078117023e 0x37cc3ea41178342 0x3c35f85790112 0x1240378095042e))) (q (q (w 0x9c05a406f80a2 0x3604167856107a2 0x4cc39689950966 0x1d143a58f7b0a3e) (w 0xd6483a8bf106ce 0x21c10b408985e6 0xbcc465808911a2 0x22344678b3f0b16)) (q (w 0x231446188771f9e 0x14403788a110a6 0x18f46f3406f8092 0x21e0ec800f1fe6) (w 0x1e4c6c084e71f2d 0x28b4063891b0eea 0x2224448889b1a0e 0x256007888f10e2)))) (q (q (q (w 0x24474680fb035d 0x17cc1af8b790126 0x18d430e85d70bb2 0x151c1c2863d076a) (w 0x4dc00781d903ba 0x18142c588f6816b 0x24c06e8b79209a 0x14408b80b5042e)) (q (w 0x25409b806f001e 0x39644a9406f8092 0x1bc451887911ba 0x732037c049012a) (w 0x15847cb83d10916 0x1dd43c984b31b02 0x2cfc17980891236 0x21dc7e7888d119e))) (q (q (w 0x228442988c51186 0x124028815300de 0x1e007800680df 0x3c00286bf076e) (w 0x1e1c128885e812b 0x11547aa8f1107fa 0x21c06984b7113a 0x3c00181dd159a)) (q (w 0x44c3ea4087911a 0x3c00286bf010e 0x254850887101f6 0x2540374087911e) (w 0x2d65938a06812b 0x23143fa8343015d 0x4cc097904510a6 0x2d403b8591026e))))) (q (w 0x10fc5a883bf002e 0x120c10d826904a2 0x42c2e88f1107fa 0x137426a82210d32) (w 0x2b34318831f096e 0x3c00286bf0006 0x17810e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4868318102952823195203302366568480),(1,1826968),(2,1121518917392867442),(3,136904701632693),(6,15033966625),(7,1826931),(8,1008911882129981473),(9,98967590600851),(10,1728663),(11,338959457301945464309904104513006382325792),(12,4564081958898269513283227036680217),(13,6899861498672421486706),(14,8523418181985845526698),(15,53337808909396279935152094917897175055),(18,9298276037809067155484),(20,5276183186279395450902),(21,86447494243346121168486432),(22,69521204522110359302250644),(23,111060473430150),(24,1581239),(25,14564114486),(26,8762624936448243253829228864675862),(27,15100993671),(28,136351992594552),(29,1040432129505370247),(30,4464404830053416042522),(31,131956496031856),(32,114859537981668596111482906),(34,1139532212229529633),(36,67708074128166392610349088),(37,127243907144467898371072022),(38,131956093378672),(39,30829084315358019092299782),(40,67708074128166392610127904),(41,309514329630174497402702463008),(42,8375664074963968802930),(44,1040432681274515590),(46,8302034746649475555481),(47,15100993650),(48,1135043460572610649),(50,986393881107906624),(51,15503646784),(52,1135012671697158205),(53,14228750536),(54,8855396533165177831566),(55,74961665961874607268380704),(56,16980123835),(57,8457992613195251348008216243159057),(58,139103321718937),(59,1008926175781453851),(60,30830265051093924579459078),(65,1254459670602641915910),(66,47691105263052275726873275691327479834),(67,5050874655852523847627331017850912),(68,170161290062386625915819753959767356473366),(69,100615112966208),(73,9150666050929376895065),(74,69823731228512433275879456),(75,4612203968122623287321),(76,86748618551282849632485398),(77,139103657795805),(78,139103322177696),(79,1139547609688113266),(80,139103322218696),(81,8855473106453067997217),(82,5050914270236012110402122160537626),(83,139104932995288),(84,309521584070576447408052650016),(85,1396179110363324454),(86,124807925784691),(88,11437526317884447842329),(89,34456525915544701768908806),(91,16644530296),(92,1950094376470577177),(98,20106885878558996534003895430864437274),(101,542264284430134450178081685518),(102,102816485187731),(103,14765744262),(104,1013431426153185422),(106,34759015660898587941011482),(108,12618969128829184303129),(109,1035951072483213345),(110,41210936123061253877660362694176997402),(114,41210956499567300452563720556470689907),(115,1085495068377948360),(117,1085494518689120457),(118,4464359791307155259417),(120,131956831862807),(121,47691186083167295936606803687754645526),(128,475406758482079015850253705248),(129,8302007725051442626717),(130,127008559784117),(131,139103053766856),(132,5111781306087596012019184939827222),(135,131951596724248),(138,131956832157786),(140,1121520014421336178),(142,7859263322892843270280),(145,4868318102952823195203302232162329),(146,1823976541990764550),(149,4243161012901759082528),(156,14765744336),(160,8080493645739030790198),(161,5111721883151140672952911658221590),(167,126458938425544),(168,132506252378321),(170,594277112176858300195111624736),(171,127003996086386),(172,136904298930380),(173,123707273224246),(174,306284372701349540659086563992056210128922),(175,41210956469843742044047780361326215200),(176,123709622419609),(177,1445724207648178236),(178,12214255649),(179,9335092955421334741106),(180,139104395927756),(181,4543799549295909006867944270200854),(182,544759510679549847462585925770),(184,1139537714284503197),(185,2535578526833910179499284229259290),(191,106112536551457),(194,3578961116714380795926),(197,869298642468601872),(199,36573585126074029644898336),(201,9076779975098819215474),(202,1441187618846122001),(203,1841990940500246534),(204,157244860850208),(205,1042420474522404676951280640022),(206,1008926176184057889),(207,136905372786904),(211,1042420474522751468967538647062),(219,1540297597712261145),(221,1139543212446982356),(223,3689583026114675408906),(225,203417369329699),(226,126458468343898),(227,94018043199622),(228,98416089710726),(229,124804368777350),(231,1000285777286429109445917474850),(232,92918531571846),(233,74960226935671980765159544),(234,99515601338502),(237,139103321661585),(239,123709957578905),(240,121510733349021),(241,23757373539),(243,74961444416264046325014587),(246,1324114368224616454),(249,9076883571634144084082),(253,594277112176858300195380060192),(254,14351814606018777849871),(255,842266599142613106),(259,1787984033285242952),(260,37782289503680687360966685),(262,1013430325567782945),(263,37783396492986988307603488),(268,120960977551514),(270,1108007018663657586),(272,136903761952921),(275,842273197487530099),(276,9335065933273478987933),(279,74962256293718160636829811),(280,64472588387813156222251951906456297504),(282,101716906524814),(285,131956831617048),(309,1085467577835388982),(313,76473745573595479367024754),(318,1135030264285593633),(319,138554573078715),(321,626464158510085019016205443105),(324,100617462112370),(326,102816485367922),(327,99517816004722),(329,102816619585650),(330,100617327632498),(332,8302034751047790559389),(333,819754100241612915),(334,14315123814493904920648),(336,9335151504413232103592),(337,9076779975098819248242),(345,2332732147574122815094083148840986),(347,15033802785),(348,14698102799),(354,9187491979034602586227),(357,15237528551280588808230),(363,1598832848935682120),(365,37782289463144991978422294),(369,20106885871129542798751118058454253590),(379,11437526317883373985814),(387,1112523810350194843),(388,16577863885),(391,86447494099214436525146126),(393,1035951623581581447),(400,34760011924690706729615386),(405,15385107038258567012407),(406,15503966322),(407,12802585385937366638647),(410,11437256077716543168539),(417,1751918947952836614),(419,136352394838032),(435,2398346976348357214230),(437,74961665822243224925659200),(447,1080987620459896944),(452,123709823385745),(453,9076635854411171684467),(454,3357676757270472687638),(460,916151800548384049514617913360),(461,1085491220154237070),(462,710654055224984259508486725658),(465,1135039062661095559),(466,67103500542403732950974602),(467,12550619278),(468,2213875024315052933142),(470,3689727158897085054986),(476,135804518867086),(477,94909015754472937713262642),(478,1794187),(480,4868318102952823195198354429837334),(490,284757040223120367769809600544),(497,98968060395688),(498,37783211994024354503131168),(499,6369444181292312450041462837887002),(500,9335052420824927125704),(505,4482917660280064795871778228568211),(508,1842004685469474822),(509,8523395681581840605326),(511,9150449851753615007760),(513,369333656042602522),(515,8486502173637977514081),(521,306291020687183735636516129900061768417417),(524,1139547609016713330),(525,120960977551494),(527,135804854427849),(528,86447494243346119155220512),(530,4464404832802530656270),(531,56221839838157080735432850),(532,139103321989273),(533,8892344075504718643412),(534,14698545287),(551,16711925874),(553,842208868204732448),(556,7626493056676983223126425174900808),(562,123709890978001),(564,134702725243050),(565,9335047882586253582369),(572,8080633273269525471346),(573,299613227610234533879222730786),(574,117112149532786),(575,120410684416114),(577,16174973137),(578,8191340768106445422707),(580,41875712499087295967351537123170115616),(582,1008911881727647777),(585,4132561611054912176172),(586,36574249060222102464053273),(587,299616248522722925113529073690),(589,12080783502),(593,72844643635781692839125050),(599,105563317993505),(610,309521584070535900715809177632),(612,1035933477075992609),(614,2515308503280075556285756197109812),(616,136905775390937),(620,15053106169082507141192),(625,74961702850853658038632600),(635,1751930493898776586),(636,1751932692922064902),(638,136349911810081),(639,1017936123883069554),(640,4503239691824098032424754027577386),(650,14315123814493300858897),(653,227051298832398),(661,85772108693537),(665,1121520017105748125),(666,9113705002738891890841),(669,8043627195683057139855),(671,4243165518152599814166),(672,1080944184515412080),(675,1139531664151781490),(676,1135030266232520905),(683,36888957269950662928503186135892549654),(685,14698487950),(699,11585118278275161350194),(700,15504007282),(701,12550856839),(708,67404514350052444946505878),(709,4464621025926280831008),(712,981890284365807643),(715,12027750053606685204486),(718,8043622688235273388188),(722,3357577669831192477718),(731,9150454358654194024600),(732,119861331779730),(733,123709823844564),(736,76473745587110128620609650),(738,1017936125963493490),(744,1080992019110232232),(745,1117019715275235442),(746,8191340768109532520602),(749,1693472765024043064),(753,1017933375104016498),(758,15503564914),(759,16577388658),(762,999915679065972878),(763,16174891181),(769,1135039063399170220),(771,26106265702),(776,76472048338016765945921697),(780,76473708761179823500034248),(782,1139540460714762354),(783,74960485185565614680776737),(787,1085489568873054241),(788,175926222979101),(789,16712130674),(790,134705409581170),(791,135804921471090),(792,136905640812658),(793,1085489570215706822),(794,1099002568859426930),(796,1108019662846050418),(797,247613398103517339262421909510),(798,139104664068210),(804,842271545871089778),(806,139104933027954),(807,503638508511097501600358499547805483597858),(808,16577781874),(810,1117028512710443123),(811,9335160507216185147506),(812,15436898419),(818,14899667058),(819,1139547058120007795),(821,1139547610761887858),(823,842273746773524594),(825,1139547609688023154),(827,1139540463198052466),(828,123709756735648),(834,8276094731445308154166524625813526),(840,10552519497145680920598),(841,4611951758295341178902),(850,11585573202866460909618),(855,131956428562528),(862,846779545558401138),(865,252569994259103259348777099270),(866,1035949973643051142),(867,8892366593502050074822),(868,1139540462795399282),(869,14315123789751604543522),(870,460569009612011408488095957134),(871,1860016886029484039),(872,1540340482088296473),(873,15089887040847405711394),(874,3449143),(875,4243165518150653706262),(876,3514655),(877,3547451),(878,37782916774058281973399612),(879,1139543212312764632),(880,837768498281513018),(883,8191345281055814402163),(886,3449113),(889,1135039062660849834),(891,309521584070576445756839034909),(892,37783175050993310500126742),(893,3383583),(897,9150593972441799458873),(898,3547423),(899,14499591230488700059682),(901,8191340768108660023410),(902,157242712580128),(903,26576027750),(904,123709756645491),(905,1396182408629633049),(908,3350823),(912,1135039062661095539),(914,5111783788616877406275515687633011),(916,123709890977992),(918,3383607),(922,3547447),(924,3383611),(925,3416379),(928,139104395993248),(934,3547457),(942,29319808829438023770046493),(943,139104932995276),(948,109412816633991),(949,123709823656089),(950,3383639),(953,3514711),(956,2842911),(966,63145347823026137458639241922992365619),(967,1589839395187032124),(968,3252579),(970,123709890822301),(972,16175055053),(976,869297544567799922),(978,846779546565165170),(979,1116972981198831736),(980,842274297670320242),(981,999899733798363233),(984,29319845736440270149992480),(987,3416435),(988,35063091929821754662772762),(994,1080990916712775794),(995,98967590600846),(999,940939013525403965817992208413),(1002,9076779967951456764018),(1003,309519770017737200168606105614),(1005,3416445),(1008,122059750949009),(1017,1855545175393894417),(1036,4612231017209721708569),(1042,1135033562888102030),(1043,1085491220153868441),(1051,9335174009766783688818),(1060,837749804301860922),(1062,1121511768487010418),(1064,1112491370192781335),(1068,1008886590141939808),(1070,188030649040966),(1079,1135006073687965820),(1097,15100747921),(1100,1139547609687883890),(1118,14228791441),(1123,139104395944145),(1136,139104932864160),(1140,127007150391410),(1142,1139534415346737267),(1144,1067475171706224782),(1149,6936818044912748806259),(1152,16174710963),(1155,4464630029824785858585),(1156,14698102926),(1157,1117016414861107254),(1159,292764764252356630),(1160,170428060852274),(1161,1292568831142920221),(1162,1288079525166710806),(1164,14899847313),(1167,1017936124017287282),(1168,3449209),(1169,3088705),(1174,819754099772031030),(1175,36574286124865180886564896),(1177,1585329197751664657),(1178,1035947773545725979),(1179,2892063),(1182,8855473062466563088465),(1184,14765744338),(1185,8681480432176133911903036615426074),(1193,1288079525166899232),(1194,10551974509357860085815),(1195,8855301932278463569979),(1197,65590940846900451891003414),(1198,1288079525166710798),(1200,123158188392481),(1202,1013431975237787790),(1204,11437526296992653131814),(1210,37782510824073876493189162),(1211,725165861937872960),(1212,1080969473349779489),(1214,14698619084),(1215,1121502422705201312),(1218,139104396001482),(1219,292766963275579406),(1221,309521584070576447957808676896),(1222,132506252411040),(1224,9187491980683266064544),(1225,1139547606533513330),(1226,3514721),(1228,292766964819116057),(1229,292766415130648605),(1232,707150362641645626),(1233,3383643),(1236,2580767),(1237,4612208486017445404701),(1238,8265136760946588352608),(1241,8154420248466060157078),(1243,1013431976445870237),(1244,136904298733725),(1247,1013426478418231360),(1249,170978420654112),(1250,2398324448454615703574),(1251,9335169526510873321587),(1252,76473708689101886483497117),(1255,3449175),(1258,8458304593732594053434828837330961),(1260,1292563332980850710),(1261,100065961238662),(1263,1117015865104736310),(1265,1288079524898275357),(1268,9334894774494520754291),(1276,15839346875),(1280,2015457),(1281,3416411),(1289,66801121396443998319747208),(1291,127005875323022),(1292,1035947768780996691),(1295,8486340029205837258813),(1298,1008926173768187931),(1300,36574175444400737622622240),(1301,1121523863517569138),(1302,1117015865373171770),(1304,1135030266030686301),(1310,37783211921949166198521888),(1311,3039543),(1313,37783396492999085485949016),(1315,6899902032168378056819),(1325,1116998272919207993),(1326,2398346977998295793690),(1329,37783211921946417352228890),(1330,1139531664957284466),(1331,14698463374),(1332,1441218405574565920),(1334,139104396001450),(1336,777502511240898437642916806682),(1338,309514329630111447007919079450),(1340,16712130787),(1343,2804242887868810346502),(1345,11585073225236054728730),(1347,1085489569477017735),(1348,1085497268072218825),(1352,132506252443864),(1354,102816619503730),(1356,1139527816330846322),(1361,203424281813093),(1362,131954281717904),(1368,76171514222288359344644211),(1369,1693419988129873945),(1373,842257801975742578),(1374,132506252296390),(1375,950359589014364275),(1376,9150598492535645274264),(1382,1121515066619011186),(1387,123709823844512),(1393,3394610777814538125334),(1397,2066283061724913516558),(1403,105563586428961),(1405,1139516820744831129),(1406,3579064711049474424854),(1407,3579064711049474424846),(1408,1288061931168702486),(1411,12765709902292852490266),(1412,11409891470),(1413,122059750596747),(1415,29319845736440270149648410),(1416,1562812850090295378),(1418,139103389311181),(1419,16980394189),(1424,2066283061724913549334),(1426,396361849333006350),(1427,396355253806825498),(1428,842273745968119942),(1430,869297543762387097),(1431,4612172457769041354784),(1434,616568497394423793644719481041),(1436,9298276029017134923869),(1438,122059347337287),(1439,1117015867520663641),(1443,1013416031648391321),(1445,1035949974046195912),(1446,15168397520),(1449,1013431976714698841),(1451,157233854021658),(1452,1067476821644869837),(1454,157234122432537),(1456,549711573584510956456020017174),(1460,135255434215559),(1463,1035949974046179403),(1465,126458737066189),(1468,131956831862838),(1470,1558296054712582203),(1471,8744319691473646215200),(1474,4462635249165255837419295248351370),(1476,36574286156377732552253472),(1478,1013431976244936864),(1479,9298239979876734877750),(1481,16510623963),(1482,12617998490),(1484,1950127362490720288),(1488,106115020071065),(1493,1013431975707648145),(1494,5030592236878516465518603496013856),(1495,596758433233301074223644999712),(1497,4243192539749961654322),(1498,119859250954267),(1500,37783396492986989851140125),(1502,1035951072483262497),(1503,16711999710),(1504,3394610782210772647958),(1507,1139544860908806301),(1508,1135039062661112010),(1510,1135039062661095628),(1514,15503966391),(1520,4381495706021261461097490666356870),(1522,1855549571292463129),(1524,869295895300276381),(1525,999919527356243995),(1527,157240565096480),(1528,36573585126059736060846112),(1531,139104395952309),(1534,4243161005205177688106),(1535,3579078226248617910301),(1536,132506185105441),(1540,7017998476578380058617675509743622),(1543,132506990485703),(1548,252231819058216974),(1549,8043645190834743615543),(1550,14698078355),(1554,74962477695182193261084838),(1557,3579082725447983906838),(1567,292766413318397966),(1568,1139544862318362829),(1573,9187591041181961060522),(1574,11806479192865622130720),(1575,1441220604597854240),(1585,139102986281117),(1591,960671696029296940649682370594),(1602,1035949974650224842),(1607,16443465941),(1608,1121523865061097589),(1610,12619041175976855355464),(1613,5111724360241326109880550195560603),(1614,1040453573673566409),(1616,1008927827197239452),(1617,1117025214175879373),(1618,157233854021646),(1624,1035927981263011974),(1626,194068164837408),(1627,103366643761299),(1629,623996742277549348292310483094),(1630,3394610777814538043406),(1635,1585333595798110240),(1636,127008492830855),(1639,126456388042891),(1642,4243192539750364233750),(1645,869296444452053046),(1647,1540294300586934294),(1649,309521584070535900715876286496),(1667,9150449853955188408377),(1668,16711925943),(1669,96720817879233314876301344),(1675,37782510941183410327478304),(1679,1116992773347090489),(1680,12550815898),(1683,4464630030378501365815),(1685,11806479223652350337056),(1686,4611978784841578840090),(1691,102816485294234),(1693,1085489569544609990),(1694,14698545350),(1699,9298023807093950349466),(1704,1135039063399309484),(1705,14899789963),(1707,15168397482),(1708,76473561110659443088392348),(1713,72543814318143399229784206),(1715,37783211944481459865616416),(1722,128108541304966),(1725,15168282794),(1728,188022394601527),(1729,136905372827849),(1732,12886179873),(1736,864790096045736000),(1740,12282200097),(1742,102816753819818),(1746,16980394157),(1747,12550774938),(1748,100616723685511),(1749,9150566928848098377817),(1753,71633467020638500919140384),(1756,623989790068521253647527706780),(1762,15168258235),(1764,1135028616763613340),(1765,76170628670473784838586524),(1767,106115422920864),(1769,16175087789),(1770,75264709168105197135134887),(1773,1135039062661095571),(1778,14698561690),(1779,139104597450940),(1781,10552402403549195460640),(1782,188029843685398),(1783,1851531),(1787,14698545294),(1788,15101149329),(1791,4243165518151660650518),(1792,1116994972370542650),(1793,1116992773347287094),(1799,8154312114241414897696),(1806,896308694488260742),(1807,16443203765),(1812,102265051635847),(1817,549708248927772505289469345818),(1820,1139544861244358813),(1823,1135039062660710570),(1826,1117024664016519257),(1827,1116991675178483832),(1829,15436857483),(1830,103371422700243763445039126),(1833,132506319462602),(1834,981870491076845706),(1835,1013430877135913114),(1837,1666395641519816795),(1838,1135039057291722886),(1839,8302034753247350628509),(1841,15839543483),(1842,124806650757288),(1847,9150566931049000927325),(1850,9150404784419448447030),(1851,8043694750228364476572),(1854,120410617757850),(1855,12987016787981905428497),(1860,12618117945200270843926),(1861,8154375214670621786268),(1866,1080983769819512859),(1868,981870486713802769),(1871,126458535739592),(1873,11437499272096421175318),(1875,1022419932166848682),(1878,309521584070576447406509350944),(1879,810742502202212376),(1881,103366643785875),(1884,119857236893723),(1887,369333656042602510),(1889,1008905284121591904),(1890,10552375365460568571926),(1892,12215058455),(1893,123155504037921),(1898,170428060852262),(1901,176475307507738),(1905,41875225666782005104206695762565955729),(1906,67706560945638417969184794),(1908,1035911484024561697),(1909,226503757856800),(1916,123617129618052973334986786),(1919,122060556427411),(1924,132506252435591),(1927,16980222122),(1928,16174915754),(1935,4462635249165735560861499163648144),(1936,126458938482893),(1939,66498041368793302982434970),(1940,4611951758295139794958),(1941,2213875024314650247182),(1951,139102986346675),(1961,26106183779),(1962,12987070831177367224352),(1965,123709823656081),(1967,1654957),(1968,9298239983175136018602),(1975,65289705903524282327285908),(1978,11806461178467179749408),(1980,9298276025712023183453),(1981,849264650346164774728439889952),(1987,252231819058216986),(1989,138554573111420),(1993,11409866887),(1995,1585333595798208544),(1996,111830250545370408986042423),(1997,123155772538913),(2008,1540340481685938264),(2014,85766269313052),(2020,1017933375171158172),(2021,206716307021912),(2023,119858981978135),(2027,119857237680263),(2030,119859250946183),(2035,8264983604474263158880),(2039,74960116241692341310070841),(2059,1085469776858677306),(2061,123155772473377),(2064,123158188458017),(2065,981883686357368922),(2069,9150422813657874776121),(2070,1117015865776078881),(2073,292764764252356622),(2078,4243161012901758894102),(2079,1441218405574451232),(2080,1035911485299933273),(2082,1135026965348057115),(2086,131956831944768),(2090,981890281547448353),(2092,9150666030035837517881),(2098,837753100084912186),(2106,96718677800160054364004384),(2107,981868291314892833),(2113,136355549855864),(2114,842273747645841542),(2116,131956832206944),(2119,37783396492990289057120288),(2121,76473561115163589048770715),(2122,129757271949514),(2123,1288108114616737824),(2125,1414199006430904349),(2128,131956831895610),(2132,1080990366487117992),(2134,14697603155),(2136,138554573045899),(2137,1080990364205138054),(2141,98417700552850),(2143,65288783368158364753363089),(2146,9298023790046486437952),(2153,3394610782212584636438),(2155,105563586494497),(2161,75264524651112766155096154),(2165,124807523238060),(2168,123158188490785),(2170,11807033199947460124704),(2174,1022419930287661190),(2177,9335169526511208825020),(2182,4464634546622512422937),(2184,139102986379445),(2187,8486340029207381065789),(2192,1558308699096301627),(2193,1558357079218675771),(2194,1288061931168702478),(2201,8117508748118953459857),(2205,12550742158),(2206,14698619081),(2216,614087780911395617997314596928),(2219,1035930730847387782),(2224,9076622342514657140886),(2226,2176968032516785307677),(2227,4243016880121228558362),(2228,170979964272662),(2230,1558308699096301594),(2239,173176772624410),(2240,9187577554574280925337),(2243,1414190210337841178),(2247,3357676757270472687630),(2249,2312442301262406305528384630046738),(2250,15503540359),(2251,1139540460647653546),(2252,139104396001467),(2254,12617998514),(2255,15838306347),(2262,139104395804859),(2271,309519768837001462063827255318),(2275,139104395853993),(2280,136905775481002),(2284,138553901154417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221a057c00f1325 0x476205ac87314ea 0x254c57180850a1e 0x3d7c1fb80b501f6) (w 0x42240e28137001e 0x5c3ea825d015e 0x1bc0028087012a 0x3c35f80510092)) (q (w 0x55c23e8ee2802f 0x247c71f8def038e 0x1afc2bc85d316d2 0xc06f81dd001e) (w 0x36240be826902e2 0x23424d801712c2 0x4132024c01712c2 0x2ef435780518322))) (q (q (w 0x2584024826900df 0x1c24d4049802e 0x12400b8961011a 0x1a6413485d0810b) (w 0x2b34318831f09ba 0x3c00280030d7e 0x23402480850936 0x379a00bc01712c2)) (q (w 0x2992024c63d070a 0x3092042c00f02ce 0x1afc2bc8e3f049e 0x2140ee81d9001e) (w 0x5a042c01704ce 0x964151408784ce 0x3c35f8085012b 0x94c0364085802e)))) (q (q (q (w 0x1284147802d2176 0x175c2ec80e3043a 0x18d40d6861d1ab2 0x2bec1be863d1942) (w 0x2e8400786bf14ca 0x1572036c0030636 0x1bec3c390890126 0x1b45188b7916ae)) (q (w 0xc5d08bb504ce 0x5c00680850062 0x5c00786bf012a 0x1afc003819280db) (w 0x5c036800f000a 0x1afc5d08192800f 0x1742042c00f0006 0x1f545668a2b09ba))) (q (q (w 0x1afc003808704b2 0x5c007806d000a 0x23c0e340078006 0x19bc11a801d01fa) (w 0x178c149857b0f52 0x3c00181f9020a 0x762bc84fe802f 0x1a036c0170f89)) (q (w 0x7cc00ec00f003a 0x21e00786bf04c6 0x1f12036c00f00d9 0x1c0078017010e) (w 0x76402a84fe810f 0xa842e04055801e 0x3c00282730c9a 0x3342dc8acc811f))))) (q (q (q (q (w 0x2560078003109a 0x540a58589199d 0x387c69086390192 0x1afc0ec81dd051a) (w 0x1e92057c00f0006 0x2d610f800f048a 0x369c1228eb30295 0x1afc3ea80b5199e)) (q (w 0x2a52063c0af001e 0x1ac431c40cd801e 0x19244fc838f0192 0x10e429d81d11576) (w 0x1afc115913b0122 0x333c0eb80af001e 0x21c00380c7019a 0x31e0638006815f))) (q (q (w 0x3c14683712339 0x2e3c24481c481a7 0x1adc003825d001e 0xdd41a4800f0c5a) (w 0x2d410f8039015e 0x12342e28007010e 0x34c35f87d5048e 0x38e0078007015e)) (q (w 0x37541748f87171d 0x49c12e862d2176 0x9e4759848d0d7a 0x23c10f83750692) (w 0x1afc3ea80b501c6 0x21c00780af01a6 0x3c00385c5000e 0x24487e8aba811f)))) (q (q (q (w 0x33466785c52276 0x21c057808f019b 0x1f52047c00f000e 0x6e00786bf0036) (w 0xe5a071c00f0bd9 0x38c2ce80050e06 0x278c37d8745003a 0x230c45188331b12)) (q (w 0x1c007801710f2 0x25844874005811e 0x49c381806d04d2 0x3ec4518055012a) (w 0x23c003801710f2 0x87c8ca401d800a 0x7400d8ec31fce 0x16002808f000e))) (q (q (w 0x5c00282630f89 0x2d5a002c00f000e 0x79413c80fb13b2 0x3e4c1a48879056e) (w 0x3f9c10f8375016a 0x34c00d8ec3024e 0x1405780cd000e 0x160478007001e)) (q (w 0xe0018b2d0109 0xc043825f018d 0x3e5a001c007000a 0x12fc04440058f1e) (w 0x15442a98002800f 0x3e7e588ea8007 0x2f5200bc0030cc9 0xd64541401b8006)))))) (q (q (q (q (q (w 0x764578885120a 0x338a02ac0030659 0x233c4098dab0606 0x273c7d8843c80db) (w 0x2bfc37f83f7088e 0x11d409b895d231e 0xc36040858006 0x38044138ec4810f)) (q (w 0x1d240cd86fb145a 0x21c453480fb0e8a 0x22600188891136 0x24b42848c631051) (w 0x277c0af83d50eba 0x2ecc0e0827b10f2 0x98c387879103c6 0x23e23a86090b1a))) (q (q (w 0x2a240b480a11521 0x224047845f138e 0x3b92047c01b0be6 0x277c25f827b05e6) (w 0xc7198442812b 0x40fc1aa81ce8143 0x1d34057c125072a 0x331c3f6879300fe)) (q (w 0x1f4050844708c6 0x210c07a80f9010a 0x4ac81e887910f6 0x2d623a8137012a) (w 0x422063c4bf0255 0x26ac406882b104e 0x190423a910d01f6 0x222444d8871113a)))) (q (q (q (w 0x336001801b011e 0x7439f86d912a5 0xf2069c137110a 0x2d40ae888704f6) (w 0x22c201ec475026e 0xf601e8873041e 0x23c00d80cd01a6 0x3d52047c003065a)) (q (w 0x2032066c88f145a 0x32d406640e397ca 0x2ed4034836681fb 0x237c0628886820b) (w 0x31648288ef00c2 0x208a084c0fb05b5 0x3ec5f28105104e 0xac44386fb05e6))) (q (q (w 0x1a02015c003120a 0x186c2d98c4f1246 0x19041ac8db30c82 0xbcc4e18910820b) (w 0x21dc13d88a1119e 0xcb4047888d0036 0x9a4313408f8006 0x23e001808f0217)) (q (w 0x8bc04685dd142d 0x41640aa41139bf2 0x45e00d808f1102 0x226c6838a29111d) (w 0x7f448a411f945a 0x193c3de870512ba 0x3e1a092c27b0d96 0xd541a9812505de))))) (q (q (q (q (w 0x9ec09b858d01aa 0x2ecc7a98230824b 0x9ec46e84750256 0x47c2c6812d910a) (w 0x30220a6c01b022e 0x1fc07a850d1346 0x40f41ea87870102 0x11444ef8cc7010a)) (q (w 0xbcc38183ff1086 0x21608f81370b1a 0x54e3f6858b0fed 0x25407d893310f1) (w 0x1d2c37d8995122a 0x2140a983970e8a 0x42fa042c11f026e 0x3a445e882901c2))) (q (q (w 0x11d481e80a10eba 0x347c381803313be 0x54e09b82e905e6 0x2540958a2910f1) (w 0x534042808d02a6 0x6c08b811f026e 0x230c2c58876810b 0x23c04288cf1196)) (q (w 0x23ac09240858036 0x256442889b10d2 0x20040ed8a5b1f0d 0x4dc13d86a1012a) (w 0x25644d888501a6 0x12d401384c300f1 0x3b546c081350262 0x1db423a8b5701f6)))) (q (q (q (w 0xe5c3a286fb0e5a 0x21c468388470b1a 0x1e600d8085012a 0x45b428c80f514fd) (w 0x1bec4d18073122a 0x20403f87450e8e 0x20a41ab8c3f032a 0xbcc1ff884302b6)) (q (w 0x29fa069c137012a 0x268c039916d0a32 0x1fc3a2874701ea 0x30fc31483670102) (w 0x56c3f6882906ae 0x34c8b381371086 0x76c4434081826e 0x284201815d1c06))) (q (q (w 0x2344b283bf08ea 0x1e409b808108c2 0xc042801b012a 0x1cb47e78ea280f3) (w 0xbcc43b83970e8a 0x1e444688cf10ee 0xc2c11a40798036 0xec0fc808d00b2)) (q (w 0x111201dc9612042 0xfdc3b9808d1bda 0xcbc75184f10e66 0xec0b2870301f6) (w 0x6744b0807708ea 0x1e40c88011205a 0x77c25740118006 0x440478d990226))))))) (q (q (q (q (q (q (w 0x203201dc00300f2 0xe6202cc7ef1126 0x187c03a8ea3147e 0x59413d817d095e) (w 0x12dc1e381028103 0x118404680a10886 0x3ef402c81370102 0x11d401d816501f6)) (q (w 0x6240c1818d02fa 0xee001801100f2 0xec82a88931025 0x4603c81890022) (w 0x3e1c37e867f0655 0x21cc13d812b12a6 0x22242c888a100ce 0x16600880668077))) (q (q (w 0x17d413e80e10505 0x228c046850f0882 0xc284902112c2 0x244477c879c80cf) (w 0xd745d9873503c6 0x19047cc87b90f7a 0x37e425780751162 0x349c8b683f700ce)) (q (w 0x1640b2827b065e 0xec0be8d8908ea 0x22842c88889115e 0x1634008884b114a) (w 0x2442a0401180aa 0x1662a183888077 0x3aa033c19709b1 0x45fc00e40798006)))) (q (q (q (w 0x175409c8127118e 0x3ec0c2883f03c2 0x226c44288dd04f6 0x4420080790036) (w 0x1bfc5f7401d8006 0x21c407d804b16c2 0x2060018401145a 0x21646381070271)) (q (w 0x9ec17981271f0d 0xd6403488870baa 0x2fc4443408f8006 0x332204ac4bf1316) (w 0x23c04a40d38006 0x34c20d8509020e 0x6c040840100f2 0x46fa00ec01d0022))) (q (q (w 0x1c0c04288df01f6 0x1e400e888f10f2 0x7600d80110802 0x141c03e846f0195) (w 0x20fc0f0813d0ab6 0x106c28480fb030a 0x237413d80d30f4e 0xef4200889b110a)) (q (w 0x3ec02540798006 0x41c03e855a8097 0x221c29c8829224a 0x12c43888811486) (w 0x3e5c3c9878b0e0a 0x106a040c509097e 0x1004040808f81a6 0x46fc4d688328103))))) (q (q (q (q (w 0x34c20d80fb22ca 0x223c43c870304f6 0x6c00e80790102 0x379200ec0110802) (w 0x2da40e3847f02ae 0x74328857911d2 0x760088401077a 0x49c57e8b3d164d)) (q (w 0x21cc25f80fb16c2 0x7445188af0036 0x7600180110802 0x395c1d28c8f2125) (w 0x1004296809d0b76 0x327203cc003077a 0x206001872908ca 0x4400e8401011e))) (q (q (w 0xf1c22e843c803b 0x10c08e40eb8006 0x250420d86e7002a 0x4420080eb03c2) (w 0x2584878902102fa 0xc1968003003a 0x14bc200808e8087 0x4400e8043041a)) (q (w 0x3e5c2ab8cc68023 0x12c60c878b00fa 0x1314443827b01f6 0xfea00ec003097e) (w 0x12ba021c003011a 0xc0be81df0712 0x23e88882dc8097 0x1f1c23a84a30f61)))) (q (q (q (w 0x101c0488263145a 0x100444683f71ba6 0x223c44d8659130a 0x100444680890006) (w 0x2260088659130a 0xcf413c824f1a15 0xe343a686db01d2 0x4dc89084750efe)) (q (w 0x383c5fb41038436 0x98c54387c72206 0x230c59f84070122 0x374c5368103119e) (w 0x19644c2840107ee 0x2d443b41038006 0x19644c28401110a 0x86c5fe40b58206))) (q (q (w 0x19644c283f714da 0x7ac27c8c6e8207 0xcf419b829f03d2 0x1cb439c87c712d2) (w 0x29a43a2826304a2 0x214c46288cf1192 0x22405a827b0206 0x374c4c2821b0802)) (q (w 0x226008865914da 0x428205ac05b0679 0x23a089c0890022 0x3a428486cd1e7e) (w 0x12fc23a903d161e 0x101c3d5800b0122 0x40ca047c003026e 0x47609b811785e6)))))) (q (q (q (q (q (w 0x3bac396873907cd 0x9ec179811d00fa 0x4dc6d2808f16f2 0x420c8448659022a) (w 0x44e04480110226 0xfa41df8e4510b9 0x13401d855b14ce 0x44ca08ec0030802)) (q (w 0x11b424f8a5d06a2 0x49c714810707d2 0x244242855b11e2 0x2c54203800b085a) (w 0x10042f4821b0bbe 0xeea08fc0030cb2 0x156c6fb87750db6 0x162c026803b023a))) (q (q (w 0x428408f8b7904f6 0x44c84486592106 0x1f82044c0890022 0x1e342bb41138006) (w 0x1d1c39c89a30fb6 0x313c08fc3590e8a 0x226c48288cf1ef2 0xcec5f586ac824b)) (q (w 0x1d143a387390fb6 0x17ac10d8c4f0006 0x53620085df0bd2 0x226c4828359024a) (w 0x2a2092c0110cb2 0x10b20a9c847145a 0x55600184070c2e 0x2eb47bd90ad0961)))) (q (q (q (w 0x341c4388a2d01f6 0x223420085df02aa 0x196444e864102a6 0x54e04481250022) (w 0x142422a83511709 0x208c4208a5d01be 0x86c3e38b0f0142 0x98c23a890717fe)) (q (w 0x1847c9826904ba 0x1eac0048fdd0122 0xc82288d1080e 0x49400888d1007a) (w 0x2e1201ec1530112 0xb7413480df056a 0x1eac184825d084e 0x20c428480ff0716))) (q (q (w 0x1bdc4c5806d05d2 0x3f7425f8101098a 0xd6420380090016 0x165416540098006) (w 0xbcc83a8b890e8a 0xd6432088c910ee 0x4401e80091d5a 0x260a98089024a)) (q (w 0x12005c2f30039 0xcec09385050a12 0xd6435487e30db6 0x86c00588871cea) (w 0x177c2f485eb02aa 0x4940a980090802 0xc04480110cb2 0x268c89185e8800b))))) (q (q (q (q (w 0x34b4004c7450436 0x1dc32c800b989e 0x223c46f80111186 0xd640a68089000a) (w 0x1964002888f11be 0x452002c0890022 0x19041ac84bf1ace 0x42ca00ec0112106)) (q (w 0x746ed83a3077a 0x4432c90a11f16 0x1484480050112 0x5a436f40058022) (w 0x760088005138e 0xf60089083120a 0x108429780e51aad 0xc413845f0cb2))) (q (q (w 0x209c4118be50df6 0x58409040618006 0x3a40ea80d700db 0x21bc1fe84051c3a) (w 0x98c1cd84431602 0x30fc3a2807d0df6 0x200c01b845f072a 0xc0c41180031126)) (q (w 0x22644e884105d2 0x37dc1fb912111a1 0x268c187807d0736 0x2241c987450df6) (w 0x21040948497110e 0x117c12e806100d2 0xf4008801d113a 0x8a200ec003000a)))) (q (q (q (w 0xc41c88ed034a 0x2264be807880c3 0xdc40e81231101 0xfc4ab90b303be) (w 0x2c5c0448def2142 0x241a01fc0030cb2 0x206a050d0a1026e 0xd5c01f860500c2)) (q (w 0x2452e403fa142 0x4dc050803f072a 0x196458b8089022a 0x4400e8f8b2142) (w 0x2d72004c03d000a 0x1d14627401d8df6 0x208441f801d007b 0x2e09b800a803b))) (q (q (w 0x233a01fc52f019d 0xdc00e803f0016 0x764108097110a 0x1f3c03e8df7119d) (w 0x268c39c86fb224a 0x1863a387db0e8a 0x226c00486590039 0x65200ec011000a)) (q (w 0x224c41f880100c2 0x226c22f801d104e 0x7600180050012 0x2aca030c1630725) (w 0x20341cb87491242 0x2d32050c6412056 0x11d44d540cf88be 0x4432c80cf111a)))))))) (q (q (q (q (q (q (q (w 0xc413882b0c82 0x2400e80050142 0xc5a981048143 0x1f6c355850908be) (w 0xd643208c4f0e8e 0x7400280090142 0x2860018826803b 0x42cc6ed800b0229)) (q (w 0xbcc5bc80372162 0xc84186a10cb2 0x4dc09485228017 0x124c10391870f02) (w 0x2484341860b07ba 0x1d242c084170e72 0x28f403084910e8a 0xd6400584c5189a))) (q (q (w 0x7484186412142 0x4400285550012 0x23c36f88a2800b 0x5a4450810310e6) (w 0x261458b825d0802 0x22bc44480110cb2 0x1482680051162 0x147423d40098022)) (q (w 0x21cc1df8ebe8017 0x2442ea91511a76 0x1004416846f00fa 0x16440948de51212) (w 0x448268889024e 0x222200ec003000a 0x1f64353408f8202 0x140419e85090e72)))) (q (q (q (w 0x17ac0aa887304f6 0x10042f485df0436 0x196400e808f1142 0x22bc00486411112) (w 0xc0088005209a 0x3c2401f882c803b 0x23e44485910252 0x22bc32087b71cb5)) (q (w 0x11d458884f081af 0x5dc03e839b07ee 0x2432080d70dfa 0x74451808f115e) (w 0xc0028011209a 0x104207849281af 0xf3c26586a716fa 0x2a4414c880f0a12))) (q (q (w 0x1a0441684b7104e 0x280c3ed89210f9e 0x190437e86ff0e76 0x1a02020c00308be) (w 0x24844078683021a 0x13c4416877b104e 0xe6c1fb84751772 0x1040ba817700fa)) (q (w 0x190444480d70b1e 0x22a430288af0012 0x413400e88a3011e 0x10600180050022) (w 0x1424034821b14c5 0x100409c803f0bd2 0x23c02088a11e12 0x413400e88a308be))))) (q (q (q (q (w 0x22bc00486a10c82 0x4432c80051112 0x260f48968800b 0xc2f787ab05c9) (w 0x5d442886c0803b 0x21c453487450df6 0x1fc05740418006 0x17bc144916080ff)) (q (w 0x14242238138811f 0x222057cf97198e 0x209c07140899e42 0x464c16640d78006) (w 0x2436540e385ee 0x38c07b84f70166 0x405a004c1350262 0x231c84a40b38092))) (q (q (w 0x1040598bb50802 0x142f9825d0cca 0xc00890a11136 0x34ac1b280088083) (w 0x263a587330726 0x2034059c6d10885 0x3294050845f00fa 0x1b643b98995019a)) (q (w 0x22444468bb50012 0x225400b8871108e 0x26001889b2142 0x242423f80911091) (w 0x49c00483bd1bca 0x1d1400f851a8013 0x211c034882b0726 0x1bec06b401f913a)))) (q (q (q (w 0x181400f80fd16ae 0x5c683800910e2 0x227444d90a1112a 0x7e00880050082) (w 0x3365ab8937015d 0xfc03e80690849 0x3344478f090736 0x2400f888d0802)) (q (w 0x227400b88711a0e 0x4444d90a10082 0x391a004c003000a 0x255200fc04904c6) (w 0x233c44288dd1226 0x26c33b842a8083 0x303c31940cd8006 0x10420080850d92))) (q (q (w 0x5a400f883f019a 0x17cc332825d0f32 0x7e00189052106 0x144403987470329) (w 0x98c811404186ae 0x35e09b8bb50092 0x1063f680411051 0x10402482631fdd)) (q (w 0x9a4179870310ee 0x210c03f87ec8083 0x3ec07a80f90e9a 0x2bf457f87930b06) (w 0x2ebc2238cc7125e 0x3b6c5344049897e 0x9a4020804910f2 0x2400b85f301ae)))))) (q (q (q (q (q (w 0x1862020c25d000a 0x3340a881bb07e2 0x104024c5f30cee 0x287a020c0050022) (w 0x37203fc9570c0a 0x7c84480930b16 0x4dc0088b79000a 0x176c2dd40cd8012)) (q (w 0x248435c8a990c7e 0xd9c37f835100fe 0x33404d80fb16ae 0x4545bc813705e6) (w 0x2400f80170082 0x312020c011000a 0xac00b88d1208a 0x23e430288ff002e))) (q (q (w 0xae00880050082 0x2144638c0f0d8d 0x4400184010be6 0x66400e40418056) (w 0x162c5148b7905d2 0x1e1c382876d023a 0x422405784bf0f26 0x2400f80410112)) (q (w 0x76002802b0022 0xbcc7ba833516ad 0x1c1439a8017110e 0x10605787930e9a) (w 0x1f40348425110d 0x3c241cd803f0cca 0x100447f804111be 0xac00e88f90c0a)))) (q (q (q (w 0x240028011003e 0x5cc2d2401d8006 0x4dc00b888501f6 0x1a8400288cf1672) (w 0x1824004801d06b2 0xbcc68b8876803f 0x3f3c003402b897e 0x14c42988c510ee)) (q (w 0x422003c4bf0056 0x1c46188790e06 0x74002801f002e 0x425c1cd40078012) (w 0x82403983f70dfa 0x224c41f8e6f1002 0x4dc4cc88210142 0xc1ac88cf110a))) (q (q (w 0x37245b78208803f 0xbcc0508a911052 0x117c3508a5b02c2 0x27543f6402b8006) (w 0x3ec05088931052 0x313416d87471d92 0x1db4059402b8056 0x2843a2807d1026)) (q (w 0x21dc0f39075084a 0x19943cc801f0056 0x2400e8359000a 0xc003845f0022) (w 0x7e37d803c800f 0x143c3328bf116f1 0x2400e83592112 0x440039083022a))))) (q (q (q (q (w 0x422015c003000a 0xac02f8b7905e6 0x4400381152106 0x1e00e8009000a) (w 0x242423f80910f4d 0x72a015c3bd1bca 0x250c2f480c11b52 0x5d41d486d90436)) (q (w 0x7bc1f1403d824e 0x17bc17082e50512 0xfc04781d2807f 0xf407480ef1042) (w 0x10042fb83bd0bde 0x7c5ab403f8056 0xac093803f110a 0xf46f2401f86b2))) (q (q (w 0x10041de80e9002a 0x5d40938b60802b 0x2e643c9402b8006 0xae201ec703015e) (w 0x2d5c652803f824e 0x1bec4ca80af10f2 0xf462687450e96 0x74003801f002e)) (q (w 0x186a00fc0050012 0x4e46ba850916fe 0x100422f8f09157a 0x1c00e80090022) (w 0x2654057401f803e 0x19945bc90750e96 0x1400e80092112 0x1c008801f2106)))) (q (q (q (w 0x32ec31c403d8006 0x106c23f82950a52 0x17bc01b80151cba 0x2d5a00ac401077a) (w 0x1d1437d8425007e 0xf400a8b7920ea 0xd64003801f2106 0x44004801d0d42)) (q (w 0x13343404007800a 0xbb41e885931f2e 0x2c9c57e89210f0e 0x3ec37f86fb05c6) (w 0x19944398953097e 0x22bc44488a5000a 0x164445080111152 0x228a004c003000e))) (q (q (w 0x1445880090092 0x21ca004c0070022 0x22242878017031e 0x28440740159142) (w 0xecc54881b70a9a 0x1b1c5a58c85077e 0x203a00ec00308be 0x12dc0b08b270162)) (q (w 0xfdc27785091522 0x280c36a89cf003a 0x21cc4a986fd0dfe 0x5445187990cca) (w 0x22bc44480090d42 0x164445080111152 0x41340018005000e 0x1b12004c0070022))))))) (q (q (q (q (q (q (w 0xc032840108f2 0x11bc2018872802b 0x358c77f89410116 0xefc00a8483117a) (w 0x24245338df7024e 0xc03283bd0802 0x240088007000a 0x37dc00a89be803b)) (q (w 0x14008801d00ca 0x36a002c009000e 0x1e00281910022 0x2626488931dd1) (w 0x5625782691039 0x7600188930c4d 0x5400e889312f1 0x4400380090c0a))) (q (q (w 0x4132003c0050312 0x4400280070216 0xc5df40058006 0x260018d08800f) (w 0x67a00acab100d5 0xc227401d8066 0x8040de804e803f 0x9ec751812f05a2)) (q (w 0xae49b802a807b 0x325201fc1b10cf1 0x37943b183cf08de 0x49c1fc88290baa) (w 0x5e40bb912501f2 0x1e4c3c387050eda 0x210c2c68401015e 0x155401889df110a)))) (q (q (q (w 0x1bdc44340418006 0x524064882907d2 0x24242ad83cb0282 0x10403e840114ce) (w 0xef4018888513be 0x1b0a020c0030aaa 0x11cc1e880270822 0x3c25985610aba)) (q (w 0x42b42ae400f964a 0x181c28a4049964a 0x14241a3855f1cfe 0x12425c80d30836) (w 0x1e1c20080af11d6 0x3ec2c68ca50df6 0x142461540498082 0xf2c22381270836))) (q (q (w 0x10045338df71212 0x10407d804900fa 0x100404089408083 0x1bfc4e784b108de) (w 0x3b2470188291602 0xcc43c803f1216 0xd6c383403f8062 0x4f438a8a831066)) (q (w 0x9c73e81ed024e 0x3ec59284b308de 0x6f44e786fd0e76 0x1bfc36a80ab0402) (w 0x234c13d8c19194a 0x15d43528e7c8093 0x1004312862308de 0x216433f8048809f))))) (q (q (q (q (w 0x306415583bd11ba 0x106c027808104f6 0x1bf439d87b701a6 0x100413d858d194a) (w 0x20cc39d909a8093 0x41c0f086fd11be 0x49c20d8b570102 0x299c484855b0796)) (q (w 0x9ec200804900fa 0xfe02a8041007e 0x100405784bf0055 0x25f472f83a48057) (w 0xac44787110102 0x21c407d83bd0802 0x226c02a80030062 0x804007403f807e))) (q (q (w 0x1b544e787870156 0x2bac37f86fb1242 0x3e13d80fb194a 0x20c39989951265) (w 0xf60978133007a 0x84011916905a1 0x68c66d839e8043 0x221c41486670706)) (q (w 0x40f4054875d1d92 0x22144ef887708ea 0x8e2aa80311086 0x10646580c711f9) (w 0x214c04c803d16ad 0x3c095807d0042 0x3e001827b01f6 0x3c59f84bf0259)))) (q (q (q (w 0x155401880230082 0x1fba007c03f0b1a 0x3604132876d0fe6 0xc4438888d08ea) (w 0xfc0078a2d112e 0x3e13380550aaa 0x221a010c3f71979 0x11d44058bb90852)) (q (w 0x21dc48580191052 0xe44438888510f2 0x1cd401a40198062 0x204c26382f91d46) (w 0x2344349883103be 0x8e00180fb04f6 0xe0c2a18f271391 0x12540938bb50356))) (q (q (w 0x230c01184291026 0xb5a011c031119e 0x15f40f1840d0922 0x2ecc1c690d307a6) (w 0x4dc23a812b0806 0xd613d80fb0046 0xfc00780190b1a 0x14245da8bc0807b)) (q (w 0x106001876b03be 0x18fc44e83831c71 0x241c8868819176a 0x3ec23a8041101a) (w 0xf444d888d111e 0xcb401f800f0032 0x3e0018bbf0006 0x5f4388897d0cf1)))))) (q (q (q (q (q (w 0x106c29c80448033 0xf6200872101a6 0x34f476580bf1edd 0xf1c89e80eb1bca) (w 0x10040be81e1027a 0x12a41f9403f983a 0x406c48c825b0086 0x72c60e803f1f36)) (q (w 0x5f420080d30836 0x3c01e8003077a 0x5fa01ec00f0032 0x34007403f84ca) (w 0x3d6c23080d08083 0x6040124043811a 0x41dc3fa842903be 0xc0ef40258006))) (q (q (w 0xaa411981be808b 0xcf489080570402 0x280c0bd8ea31506 0x15f438287350db6) (w 0x337c66a87750ede 0x9ec07d84b712b6 0x26da024c13702ca 0x13f2027c00302fa)) (q (w 0x2b5c02785091a4e 0xc40b2817d0092 0x20340ef882a80a7 0xc3f781870302) (w 0xf4029802480af 0x1040be804300ae 0x26e45da4025801e 0x1fd44dc8e9880a7)))) (q (q (q (w 0x14ac192872480bf 0x12456b804f08d6 0x15c012867100be 0x5f401e80410086) (w 0x3e133800f0062 0x20c2012c1370a7d 0x234483b8f2903be 0x1424068807d004a)) (q (w 0x1d042b784b704ea 0x3ec0be845f131a 0xc018816504f6 0xf613a8056804b) (w 0x3e001800f0659 0xc22287691961 0x11bc28480ca8083 0x379403e8505009f))) (q (q (w 0x21fc49a89090802 0x49c007803111ae 0xec484405f8006 0x17c3028115009a) (w 0xee0078127026e 0x17a410d917f0679 0x136200865904f6 0x113c84180fb0055)) (q (w 0xc40078b79009a 0x2d41d6402b8006 0x434c39d857d081a 0x12e425e8bb3071a) (w 0x2d5c09584750dfa 0xc45bc827b01f6 0xec844802b022a 0x164c49e405f801e))))) (q (q (q (q (w 0xf44046892108b2 0x1bfc286850b0a1e 0x63c5938afd0132 0x420c04980fb16ae) (w 0xac08a805f089e 0xc401d908916f2 0x422401f8003001e 0x11e41e6402b801e)) (q (w 0xee2ad8a6700d6 0x4282015c2670055 0x99c015803f801e 0x1e45ac8bcc8057) (w 0x17e00184010bbe 0x2e4c02f82c50ca9 0x196401580310802 0xc4078405f801e))) (q (q (w 0xd445a34065801e 0x1bf439d90a91506 0x97c0228691176a 0x420a034c00f0056) (w 0x8c09b810f01da 0x3c0158555006a 0xf4c1d6402384f6 0x2a8c206805b0922)) (q (w 0xe348698403067a 0x4ac23a873b0f6e 0x14c0ba81150dfa 0xac13d80690046) (w 0x17c0078259007e 0x3c0188b7900ca 0x181488b88f88047 0x2504093837f1e56)))) (q (q (q (w 0x1f410d81ab1bca 0x179433c8ec90c5e 0x25f429a8bcd0076 0x10040448f210c06) (w 0x3c12c803f0062 0xc01580230d82 0x372c4d9814e806b 0x6c466d84290ed6)) (q (w 0x3a407d8ec902b6 0x3c12c802b0062 0x467c1d4403b8006 0x14246a8835115c6) (w 0x42a4214876b168e 0x97c0228bb5022a 0xec0078259007e 0x2072029c02b006a))) (q (q (w 0x1d8a02dc60501b2 0x8142cb81ed0e32 0x444343802707c2 0x410438982f9036e) (w 0x1b544e7805b1036 0x254c37f89210dda 0x14c5bc81152106 0xc422780350076)) (q (w 0xc011803f001e 0x150c2a389c88047 0x99c01140278062 0x238432a8a008047) (w 0xc8201ac17d0062 0x86c4bf850906a2 0x12471f86550ada 0x45412c86c1026e))))))))) (q (q (q (q (q (q (q (q (w 0x428432c817d006a 0xac01180310032 0xf201ac003001e 0x8c0158019004a) (w 0x3c844be4019806a 0x10c02b40258cf2 0xd6011817d0056 0x9e01384290a55)) (q (w 0xdec56083b91e3d 0x5f40ef89b717d2 0x104c509403b8006 0x97c854831b1366) (w 0x15b46dc852b0952 0xfe001817d136e 0x1260c581870475 0x158c03e80211909))) (q (q (w 0x16dc0b6803b0a12 0x77c560807b0092 0xc40b280fb001e 0xc0be802b0086) (w 0x372c269814e8043 0x9c01f80210a56 0x96402186c1089e 0x6401a81151c96)) (q (w 0xac011817d004a 0x41da00cc003001e 0x142406883f70052 0x15bc642805d04ea) (w 0x117c3cc898d007a 0xac00780250032 0x8c0b280fb02fa 0x15c2007c0030062)))) (q (q (q (w 0xc2b540198006 0x8e00184428043 0x1112012c0030add 0xc58540278006) (w 0xae0018b4a8053 0x2dca01ac0031755 0xc385403b8006 0xfe0018c9a807b)) (q (w 0x2e32021c0031b95 0xc27140498006 0x15e001840680a7 0x23c202dc0031c95) (w 0xc4c8405d8006 0x1960018d5280bf 0x8a2034c0030f31 0x3c00240038006))) (q (q (w 0x5f40018d8880e7 0x328c4be854c8007 0x117c4c680250092 0x1260078dea804b) (w 0x24d203cc00f2099 0x3e1c60c81270572 0x14e4093821880ff 0x5d2026c401009a)) (q (w 0x24d44648a1901e6 0x20607d8839009a 0x20ec02680010781 0x3ec0c280810c0a) (w 0x172026d0a104f6 0x195c20d866b0122 0x17631584010a72 0xd9c28483511131))))) (q (q (q (q (w 0x17408a893521a6 0x20e413c841908de 0x4284039899b00fe 0x108c339405d81f6) (w 0x20dc40d403b8076 0x1cc02e82e905e2 0x25f474a836680bb 0x20644c809f06a2)) (q (w 0x20429c8e950149 0x3ec850899b1076 0x2072040c0730076 0x20417482f1106e) (w 0x13401d805d0c0a 0x1bc03c80732112 0x4dc1ce403b801e 0x26c044811512a6))) (q (q (w 0x435a026d0a10076 0x136c0ac84af006a 0x1cc007804d0006 0xe039801f0076) (w 0x355a01ac27b00fd 0xd644ba81fb0436 0xc01a860511fe 0x4224850827b0cb2)) (q (w 0x35201ac00f209a 0x41341ac8605126a 0x2f2420d403b801e 0x4762026c4010746) (w 0xd402680010076 0x1964001800f209a 0x3c0374035a142 0x15dc47c4035806a)))) (q (q (q (w 0x1bf4000873b0c0a 0x9ec00181751642 0x13407d8115026e 0x428403c86590006) (w 0x3624299804a8003 0x5f40398035001e 0x1f402740018002 0x10044848de50432)) (q (w 0x1cc000801e8007 0x2d5c09380028003 0xee58b875e806b 0x177c30b82511bed) (w 0x13600084011aae 0x1f41df83f7004d 0x268c0bc84b509d6 0x1e4c3c387050eda))) (q (q (w 0xd0c28a87ee809f 0x37fc01683c30226 0x1ac070802b07ee 0x111c44a8891108e) (w 0x1ec161816e80bb 0x172c13485492302 0x1b8418f805d01be 0x4c4027855f04c6)) (q (w 0x5ac5e08127026a 0x11d425b90650972 0x13444681430a1e 0xec44e888f1ba6) (w 0x1cc00080690cb2 0x3a7a026c0fb00b6 0x177c558806b166a 0x196401d840112fa)))))) (q (q (q (q (q (w 0x49c39d8a70809f 0x237c01a80030dfa 0x313402440039162 0x1a7c36c874505d2) (w 0xeec309873f0e72 0x25f41d98c8f1d3e 0x10042ef807300d2 0x107c03540358002)) (q (w 0x355c10d8003006a 0x9ec32c803b001e 0x40398069009a 0x411423a82b28007) (w 0xd613d88f911a2 0x12645186f91141 0x111c8e882510045 0x8e356855f0bd6))) (q (q (w 0x1cf40f586d50155 0x9ec1d4833707f2 0x1854648405b81f6 0x86c11b85e10d52) (w 0x8c34286d300b6 0x1dd43c987e3005a 0x204c5cc80e10442 0x231446188c91062)) (q (w 0xecc034865910a6 0x25c1ac827b0d26 0x46fc17582ef05d2 0x26a42bb402381f6) (w 0x124011802d92a6 0x1b72011c27b01f6 0x17a42f083f70bd6 0x12607d804880b7)))) (q (q (q (w 0x1b3c42988c500cd 0x4cc09b812f00ee 0x313c59780d50e8a 0x360c2f5804906b2) (w 0xd4011806b079e 0x196401d800f0006 0x4034804d04f6 0x1984871400380e6)) (q (w 0x204c110869b0d3a 0xb44098221002a 0x3ec04b91bf05d2 0xd4024825d04f6) (w 0x3c0348003009e 0x1cc00086590076 0x3004039801f009a 0x12d2001c001001e))) (q (q (w 0x271405c859b0eea 0x2f045da80a1101a 0x222444680fb08ea 0x56284800f112a) (w 0x8e45080fb0dad 0x1cfc07d86d90d21 0x360a016ceb91506 0xd64016879516fe)) (q (w 0x1d7c00a8023006a 0x142422f805f02fa 0x33c03481591522 0x1cc00080030cb2) (w 0x6039801f001e 0x2001c00f0022 0x162000c003000e 0x39c62040038352))))) (q (q (q (q (w 0x28457b40118762 0x8e0008b78802b 0x8c016c00900e5 0x37da011c073000e) (w 0xd632c84011ca6 0x21dc287811f0729 0x1d7c4438359006a 0x21c4011800500d2)) (q (w 0x443c800f10e6 0x21dc1288d56806b 0xd6401a807d0fae 0x14034875f110e) (w 0x3c43988710046 0x7c000865910f2 0xaa01ac00f000a 0x21dc6e4820907ee))) (q (q (w 0x221c4388873019e 0x117c41480210ebe 0x3c002806902b2 0x401a815b0046) (w 0x196408c826a8057 0x98c00c81b50056 0xd422f815b02b2 0x3c002806904d2)) (q (w 0x8a00cc0010046 0x1400c8001003a 0x160398009001e 0x4002802d02c9) (w 0x12bc00190d68003 0x203a002c17d00ea 0x2007c8a11d12 0x1c400040198666)))) (q (q (q (w 0x371404881ca803b 0x333c2008041007a 0x196400b80010456 0x8e00084011b8a) (w 0x2015c655010d 0xda4000402d851a 0xee1b98000806b 0x201ec3710001)) (q (w 0x51c00040498456 0x13e0a28000809b 0x202cc13f0001 0xd24000405d8276) (w 0x19e1a6800080bf 0x2034c3790001 0xdbc000406b869e 0x1c61bb800080df))) (q (q (w 0x2682039c3750001 0x11a400040198032 0x1de0ff800080eb 0x203cccb70001) (w 0x369c000407b9b9e 0x2066ce800080ff 0x2041ce770001 0x3a9c00040859d66)) (q (w 0x22e7f380008113 0x2047ce8b0001 0x43f400040939652 0x2662ce8000812f) (w 0x204dc8fb0001 0x2e54000409f9f92 0x29669080008143 0x2054d1970001))))))) (q (q (q (q (q (q (w 0x466400040ab9cc6 0x2c68d68000815f 0x2059cc4b0001 0x184400040b5948e) (w 0x2fe4f480008173 0x2060c53b0001 0x1e8400040c7978e 0x32e70f80008193)) (q (w 0x2066cccf0001 0x209400040cf84fe 0x34e6a3800081a3 0x206ac57b0001) (w 0x34dc00040b7816e 0xe601c800081af 0x206cd0850001 0xe9c00040dba2ae))) (q (q (w 0x37e386800081bb 0x2070c2270001 0x2c243e3400188a6 0x35c03fc07f01c7) (w 0x3294093807d01cb 0xfdc02040e796ae 0xe545ab88728083 0x45a074c74d0e0a)) (q (w 0x38c6c8892d00fa 0x1fa075c26304ce 0x35c03581c90122 0x334024806b80ee) (w 0x2e403d40778056 0x31a037c06f0136 0x36c0718fd70196 0x5dc277807d0a12)))) (q (q (q (w 0xe5c3a286fb1346 0x2de408a904d05e6 0x36942f483f700de 0x196401c8127019e) (w 0x1be01180770092 0x32400e82591ec1 0x1fe179800080f7 0x1ec01c8b79209a)) (q (w 0x38a037c04900de 0x74067407b805a 0x17a05cc6590146 0x1a4046825b00f6) (w 0x1ee00e90f112c2 0x24404680972035 0x3b406880a281db 0x1bc05c807b019e))) (q (q (w 0x1ee84480770092 0x2de482680fb130d 0x19c06e835100fa 0x1de48b640a38092) (w 0x49c5bc811501be 0x1242f483f70146 0x1ec00f801d0cb2 0x196406740a38046)) (q (w 0x1ec00f80a30173 0x1ec006805080f7 0x7c00e80b8801b 0x36006908880a3) (w 0x39940718431238d 0x29b42f980b10152 0x147c005407b8092 0x1f6c49086a70d06))))) (q (q (q (q (w 0x1d1c3a4836506c2 0x1904179839700c2 0x214c46488d11142 0x1fc458400b90ee) (w 0x190425f83e480c3 0x28c03088868147 0x17842f582670016 0xe412e807b0cb2)) (q (w 0x1fc450400b8092 0x22c2030c87704ce 0x1bec3c38f55018a 0x1ec13384bf01be) (w 0x334035812704ba 0x12401c800b00c2 0x10203fc023001a 0x268c0bb8b0700fa))) (q (q (w 0x3e5c3c987870e0a 0x18403f88870a1e 0x334005806b024e 0x8c006825d00f6) (w 0x2ca005c0490072 0x18fc03a86a906a2 0xba460d82210d3e 0x17ac46888a10002)) (q (w 0x1bf43ed804923a2 0xf0c1a1404181be 0x12f4287829d11f2 0x12d42758131026a) (w 0x11d48b68cdf0386 0x1edc4e78aa30082 0x37c37e86ff1406 0x29e42f483f701f6)))) (q (q (q (w 0x32c8c040418092 0xd4426080b31016 0x11d4287805b0f62 0x7c43b8033110e) (w 0x12453c85e907ee 0x474430a82670082 0x3c440058087003e 0x3412e807b0092)) (q (w 0x4451400b8046 0x643c82670e06 0x144c1e983c30c75 0x12d409881350a2e) (w 0x273c8b684eb1c9a 0x11d437e86ff1406 0x17a41fb80fb01be 0x4043801f14f2))) (q (q (w 0x234c42b88c311be 0x124005887911ae 0x8c006825d00f6 0x41338c008003) (w 0x15c01c4001801a 0x16a005c04901aa 0x2bc46f8a3108ea 0x22c02f83512112)) (q (w 0x3546f7809301b2 0x230c32c80490002 0x5c000800b0046 0x600080090002) (w 0x2e00980710109 0x2c247eb800304ed 0x150c063400381b6 0x1e402f814b060e)))))) (q (q (q (q (q (w 0x106552838e801b 0x1b45488dc9008d 0x9472a81b502c2 0x17c01e82c11fae) (w 0x3ac131802d0102 0x1ec788826904ce 0x8c01c806f04ba 0x1dc09380010092)) (q (w 0x12016c0cd0056 0x1142574005803a 0x5f41348267004a 0x11e000802d000a) (w 0x12412c80c921d5 0xc4c29e804a80af 0x15c6c480970122 0x40028047019e))) (q (q (w 0xae03b802b005a 0x561348015095d 0xb6015826700a1 0x11e21886b30041) (w 0x32025c0dd0142 0x17ec0258003008e 0x33c043840502b2 0x1242f48d7b0156)) (q (w 0xb432c80010056 0x1a2c00840038046 0x21c05381590d1e 0x3600180010056) (w 0x4605280d71201 0xaec04c402d8092 0x14f4253869f011e 0xb401f86151522)))) (q (q (q (w 0x35ec055808709a2 0x117c13180490bd2 0x8c32c80010056 0x7c006800304ba) (w 0x84416e40038056 0xec72a809903de 0x36024805f00d2 0x2ec0408dc917c1)) (q (w 0x39540a580990042 0x117c02281611126 0x644838eae803f 0x9200cc127007a) (w 0x7c1348019036a 0x340678263002a 0x364049805f0496 0x2ac6bd8def0072))) (q (q (w 0x8c00b86590012 0xc00080370062 0x46c25740018092 0x2d412c80128007) (w 0x26024825f01ae 0x361b58ec9130d 0xca00bc1b90236 0x296c0da809d1832)) (q (w 0x984787801700da 0x1a400582110426 0x37403e800904f2 0x2f406b80a106a2) (w 0x29402480b50186 0x3ec0d386fe8017 0x48425b803301ce 0x9dc0448213001a))))) (q (q (q (q (w 0x360678351048a 0x46a00cc2450025 0x30642128a5b12ee 0x84410980d302b6) (w 0x342aa801903ae 0x2dc13c808d1bca 0x2841a880dd00fa 0x30c05e80d7157e)) (q (w 0x124052800b016a 0x1cc57b400b8012 0x39405a8013011a 0x2c004806701ae) (w 0x30c001400d8092 0x84c14d8261017a 0x5f400681d90422 0x15405280090016))) (q (q (w 0x431484740038002 0x262a004c8b11146 0x20a44ef88790a42 0xd9a005c885110e) (w 0x2404a82f3144a 0x3002004c0fb1462 0x2a006c267002a 0x4400140098012)) (q (w 0x1487840038092 0x1340174005803a 0x26a005c401009e 0x1640ea8e5d00d2) (w 0x2ec00b401180ba 0x234108821303a2 0x38c04c807d00c6 0x4400583510076)))) (q (q (q (w 0xc4ed80bf003a 0x560248001232a 0x20c85d80ad004d 0x27c02f80790182) (w 0x12dc0d38032802f 0x3c87a809d0e92 0x1b43ba8ec9036a 0x395405d801501d2)) (q (w 0x234108821303a2 0xec071809900c6 0x49c00e80bf1e1e 0x4400b83510072) (w 0xc00091950016 0xd4009400f8092 0x9140a5804104be 0x168412b8065011a))) (q (q (w 0x1bcc8ca800b0b46 0x5c0078013810e 0x48ca800b0022 0x1ea007c0490006) (w 0x7540754015817e 0x49c070805d00b2 0x14a00cc001232a 0xa400f81b50086)) (q (w 0x9a4131845f04ba 0x48ca800b1e22 0x99c00480030092 0x5400c801706a2) (w 0xc8ca80390016 0x260008049001e 0x440028013002d 0xc00091950016)))))))) (w 0x2400680090092 0x400d800100aa 0x1000e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h43 h55 h59 h61 h79 h87 h88 h95 h97 h103 h107 h117 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3916,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z972 18),(R u117 (R u103 Z1892 103) 117),Z2794⟩,⟨⟨(R u15 Z305 15),Z4046,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1259,(R (R Z2111 u97 97) u107 107),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4165,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1412,(R Z2323 u125 125),Z3464⟩,⟨(R u15 Z779 15),Z1541,(R u34 (R u18 Z2560 18) 34),Z3745⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3938,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u87 Z1052 87),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u88 Z399 88),Z4069,(R u88 Z399 88),(R u88 Z399 88)⟩,(R u18 Z1290 18),(R u98 Z2154 98),Z3177⟩,⟨Z615,Z1437,Z2345,Z3525⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),Z2634,Z3813⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3960,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1107 82),(R (R u103 Z2008 103) u119 119),Z2966⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1331 82),(R u43 Z2230 43),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z653,Z1479,Z2370,Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),(R u43 Z1754 43),Z2678,Z3847⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4009,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 (R u87 Z1214 87) 88),(R u103 Z2046 103),Z3007⟩,⟨⟨Z498,Z4142,Z498,Z498⟩,(R Z1390 u95 95),(R Z2271 u107 107),Z3385⟩,⟨Z711,Z1513,(R (R Z2460 u47 47) u64 64),Z3649⟩,⟨(R u82 Z914 82),(R u34 Z1815 34),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3921,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 (R u82 Z997 82) 88),Z1905,Z2859⟩,⟨⟨(R u87 Z332 87),Z4050,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1265,Z2117,Z3099⟩,⟨Z565,Z1421,Z2329,Z3489⟩,⟨(R u15 Z783 15),Z1547,(R u98 (R u82 Z2586 82) 98),Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3944,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u87 Z1063 87),(R u98 Z1948 98),Z2940⟩,⟨⟨(R u1 Z411 1),Z4073,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1299 18),(R u98 Z2161 98),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u15 Z621 15),Z1441,Z2356,Z3560⟩,⟨Z818,(R u34 Z1714 34),(R Z2641 u119 119),Z3821⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3986,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1119 82),Z2025,Z2978⟩,⟨⟨(R u65 Z450 65),Z4127,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1344,Z2235,Z3321⟩,⟨(R Z665 u79 79),(R (R Z1495 u95 95) u125 125),Z2376,Z3616⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1779 103),Z2682,Z3858⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4013,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 (R u87 Z1218 87) 88),Z2054,Z3015⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,Z1394,Z2285,Z3417⟩,⟨Z719,Z1527,Z2479,Z3666⟩,⟨Z926,(R u98 Z1829 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3926,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u88 (R u82 Z1007 82) 88),(R u34 Z1916 34),(R (R Z2885 u24 24) u64 64)⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z4057,(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,Z1273,(R u34 Z2128 34),Z3106⟩,⟨Z590,Z1426,Z2333,Z3496⟩,⟨(R u15 Z787 15),Z1606,Z2597,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u103 Z1988 103),Z2953⟩,⟨⟨(R u1 Z421 1),Z4078,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1308 18),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3221⟩,⟨(R u15 Z631 15),Z1446,Z2361,Z3575⟩,⟨Z822,(R u98 Z1735 98),(R Z2646 u119 119),Z3829⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3991,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u88 (R u87 Z1158 87) 88),Z2031,Z2992⟩,⟨⟨(R Z483 u2 2),Z4132,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1367 u31 31) u59 59),Z2261,Z3327⟩,⟨(R Z670 u79 79),Z1500,(R u127 (R u103 Z2416 103) 127),Z3632⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),Z2696,Z3863⟩⟩,⟨⟨⟨Z249,Z4034,Z249,Z249⟩,(R u88 Z1226 88),(R u43 Z2065 43),(R u127 Z3049 127)⟩,⟨⟨(R u43 Z522 43),Z4152,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1400,(R (R Z2302 u47 47) u61 61),Z3439⟩,⟨Z723,Z1532,(R Z2486 u128 128),Z3719⟩,⟨(R u87 Z950 87),(R u98 Z1839 98),(R Z2776 u53 53),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3933,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1012 82),(R u34 Z1923 34),(R u88 Z2904 88)⟩,⟨⟨(R Z378 u24 24),Z4062,(R Z378 u24 24),(R Z378 u24 24)⟩,Z1282,(R u98 Z2145 98),(R Z3119 u128 128)⟩,⟨Z607,Z1430,Z2338,Z3506⟩,⟨Z794,(R u88 Z1643 88),(R u55 Z2606 55),Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1093 18),(R u103 Z1999 103),(R Z2961 u125 125)⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1323 82),(R u43 Z2224 43),(R (R Z3226 u125 125) u128 128)⟩,⟨Z643,(R (R Z1470 u31 31) u61 61),Z2365,Z3589⟩,⟨(R Z827 u79 79),(R u98 Z1740 98),Z2656,Z3837⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4000,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 (R u87 Z1210 87) 88),(R u103 Z2042 103),Z2998⟩,⟨⟨Z489,Z4137,Z489,Z489⟩,Z1375,Z2267,Z3337⟩,⟨Z700,Z1504,Z2448,Z3639⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R u117 Z2733 117),Z3873⟩⟩,⟨⟨⟨Z293,Z4041,Z293,Z293⟩,Z1235,Z2096,(R u127 Z3062 127)⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z4157,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,Z1404,Z2309,Z3458⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1536,(R u117 Z2525 117),Z3735⟩,⟨(R u87 Z961 87),(R (R Z1875 u39 39) u53 53),(R u117 Z2787 117),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3917,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z984 18),(R u103 Z1893 103),Z2805⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z4047,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1260,(R (R Z2112 u97 97) u107 107),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4166,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,Z1413,(R Z2325 u125 125),Z3465⟩,⟨(R u15 Z780 15),Z1542,(R u34 (R u18 Z2561 18) 34),Z3746⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3939,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u117 (R u87 Z1053 87) 117),(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z401,Z4070,Z401,Z401⟩,(R u18 Z1293 18),(R u98 Z2157 98),Z3196⟩,⟨Z616,Z1438,Z2351,Z3553⟩,⟨Z815,(R u34 (R u1 Z1666 1) 34),Z2635,Z3816⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,(R u82 Z1109 82),(R (R u103 Z2009 103) u119 119),Z2968⟩,⟨⟨(R u65 Z446 65),Z4124,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),(R u43 Z2231 43),Z3317⟩,⟨Z654,Z1481,Z2371,Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),(R u43 Z1766 43),Z2679,Z3848⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4010,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 (R u87 Z1215 87) 88),(R u103 Z2047 103),Z3010⟩,⟨⟨Z501,Z4145,Z501,Z501⟩,Z1391,(R Z2273 u107 107),Z3395⟩,⟨Z713,Z1514,Z2472,Z3651⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),(R (R u117 Z2749 117) u119 119),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),(R u34 Z1906 34),(R u55 Z2860 55)⟩,⟨⟨(R u103 Z333 103),Z4051,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1267,(R u34 Z2122 34),Z3100⟩,⟨Z569,Z1423,Z2330,Z3491⟩,⟨(R u15 Z784 15),Z1548,(R u98 (R u82 Z2587 82) 98),Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3945,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u117 (R u87 Z1064 87) 117),(R u98 Z1950 98),Z2942⟩,⟨⟨(R u1 Z414 1),Z4075,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1303 18),(R u98 Z2163 98),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u15 Z622 15),Z1443,Z2357,Z3561⟩,⟨Z819,(R u34 Z1715 34),(R Z2642 u119 119),Z3823⟩⟩,⟨⟨⟨Z194,Z3987,Z194,Z194⟩,(R u82 Z1120 82),Z2026,Z2989⟩,⟨⟨(R u65 Z452 65),Z4129,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1363 u31 31) u59 59),Z2239,Z3323⟩,⟨(R Z666 u79 79),(R (R Z1496 u95 95) u125 125),Z2377,Z3618⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1791 103),Z2690,Z3859⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4014,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 Z1222 88),Z2055,Z3016⟩,⟨⟨(R u15 Z513 15),Z4149,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1395,(R (R Z2297 u47 47) u61 61),Z3432⟩,⟨Z720,Z1528,(R Z2482 u128 128),Z3670⟩,⟨Z937,(R u98 Z1836 98),Z2753,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u88 (R u82 Z1008 82) 88),(R u34 Z1917 34),Z2897⟩,⟨⟨Z357,Z4058,Z357,Z357⟩,Z1274,(R u34 Z2131 34),Z3111⟩,⟨Z592,Z1427,Z2335,Z3498⟩,⟨Z789,(R (R Z1629 u31 31) u64 64),(R u55 Z2600 55),Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3952,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),(R u103 Z1989 103),Z2958⟩,⟨⟨(R u1 Z423 1),Z4083,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3223⟩,⟨(R u15 Z632 15),Z1447,Z2362,Z3578⟩,⟨Z823,(R u98 Z1736 98),Z2647,Z3830⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3997,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u88 (R u87 Z1161 87) 88),(R u103 Z2039 103),Z2994⟩,⟨⟨(R Z484 u2 2),Z4133,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1369,Z2262,Z3328⟩,⟨Z671,Z1501,(R u127 (R u103 Z2422 103) 127),Z3633⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),Z2697,Z3864⟩⟩,⟨⟨⟨Z262,Z4035,Z262,Z262⟩,(R u88 Z1227 88),(R u43 Z2067 43),(R u127 Z3051 127)⟩,⟨⟨(R u15 Z524 15),Z4154,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1401,Z2303,Z3445⟩,⟨(R u15 Z735 15),Z1533,(R Z2487 u128 128),Z3722⟩,⟨Z951,(R u98 Z1840 98),(R u117 Z2781 117),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3934,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1023,(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u88 Z387 88),Z4063,(R u88 Z387 88),(R u88 Z387 88)⟩,Z1285,(R u98 Z2148 98),(R Z3120 u128 128)⟩,⟨Z612,Z1432,Z2339,Z3508⟩,⟨Z795,(R u88 Z1646 88),(R u55 Z2613 55),Z3773⟩⟩,⟨⟨⟨Z139,Z3957,Z139,Z139⟩,(R u18 Z1094 18),(R u103 Z2002 103),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z437 65),Z4095,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1325 82),(R u43 Z2227 43),(R (R Z3227 u125 125) u128 128)⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),Z2367,Z3591⟩,⟨(R Z828 u79 79),(R u98 Z1742 98),Z2664,Z3840⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4004,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u88 (R u87 Z1211 87) 88),(R u103 Z2043 103),Z3001⟩,⟨⟨Z491,Z4138,Z491,Z491⟩,Z1381,Z2268,Z3339⟩,⟨Z701,Z1508,(R (R Z2456 u47 47) u64 64),Z3641⟩,⟨(R u82 Z909 82),(R u34 Z1812 34),(R u117 Z2736 117),Z3874⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4042,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1248,Z2097,(R Z3068 u107 107)⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z4162,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,Z1406,Z2311,Z3460⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1538,(R Z2538 u97 97),Z3737⟩,⟨(R u87 Z962 87),(R u103 Z1880 103),(R u117 Z2788 117),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3918,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z986 18),(R u117 (R u103 Z1894 103) 117),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u87 Z329 87),Z4048,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1262,(R (R Z2114 u97 97) u107 107),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4167,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,Z1414,(R Z2326 u125 125),Z3467⟩,⟨(R u15 Z781 15),Z1545,(R u98 (R u82 Z2577 82) 98),Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3941,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1057,(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z406,Z4071,Z406,Z406⟩,(R u18 Z1296 18),(R u98 Z2158 98),Z3197⟩,⟨Z617,Z1439,Z2354,Z3557⟩,⟨Z816,(R u34 (R u1 Z1668 1) 34),Z2636,Z3817⟩⟩,⟨⟨⟨Z187,Z3984,Z187,Z187⟩,(R u88 (R u82 Z1113 82) 88),(R (R u103 Z2010 103) u119 119),Z2972⟩,⟨⟨(R u65 Z447 65),Z4125,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1337,(R u43 Z2232 43),Z3318⟩,⟨Z663,Z1490,Z2374,Z3614⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1769 u39 39),Z2680,Z3849⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4011,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 (R u87 Z1216 87) 88),Z2051,Z3012⟩,⟨⟨(R Z509 u66 66),Z4146,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1392 u95 95),Z2276,Z3412⟩,⟨Z716,Z1515,Z2474,Z3661⟩,⟨Z917,(R u98 Z1827 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z999 82),(R u34 Z1910 34),(R u55 Z2862 55)⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z4055,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,Z1268,(R u34 Z2125 34),Z3101⟩,⟨Z575,Z1424,Z2331,Z3493⟩,⟨(R u15 Z785 15),Z1551,Z2594,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 (R u87 Z1065 87) 117),(R u103 Z1985 103),Z2947⟩,⟨⟨(R u1 Z417 1),Z4076,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1305 18),(R u43 Z2174 43),(R (R Z3201 u61 61) u64 64)⟩,⟨Z628,Z1444,Z2358,Z3572⟩,⟨Z820,(R u34 Z1719 34),(R Z2643 u119 119),Z3824⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3988,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1121 82),Z2028,Z2990⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,(R (R Z1364 u31 31) u59 59),Z2240,Z3324⟩,⟨(R Z667 u79 79),(R (R Z1497 u95 95) u125 125),Z2380,Z3619⟩,⟨(R u18 Z894 18),(R (R Z1796 u97 97) u107 107),Z2691,Z3860⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4015,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1224 88),Z2063,Z3017⟩,⟨⟨(R u15 Z518 15),Z4150,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1398,(R (R Z2299 u47 47) u61 61),Z3434⟩,⟨Z721,Z1529,(R Z2484 u128 128),Z3716⟩,⟨(R Z940 u23 23),(R u98 Z1837 98),Z2767,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3931,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u88 (R u82 Z1009 82) 88),(R u34 Z1918 34),(R u88 Z2898 88)⟩,⟨⟨(R Z374 u24 24),Z4059,(R Z374 u24 24),(R Z374 u24 24)⟩,Z1277,(R u34 Z2135 34),Z3112⟩,⟨Z597,Z1428,Z2336,Z3500⟩,⟨Z791,(R (R (R Z1630 u24 24) u31 31) u64 64),(R u55 Z2601 55),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3953,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1082 18),(R u103 Z1995 103),(R Z2959 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4085,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z633 15),Z1453,Z2363,Z3579⟩,⟨(R Z824 u79 79),(R u98 Z1737 98),Z2652,Z3833⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3998,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u87 Z1167 87),(R u103 Z2040 103),Z2995⟩,⟨⟨Z486,Z4134,Z486,Z486⟩,Z1370,Z2265,Z3333⟩,⟨Z694,Z1502,Z2435,Z3635⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),Z2699,Z3866⟩⟩,⟨⟨⟨Z275,Z4036,Z275,Z275⟩,(R u88 Z1228 88),(R u43 Z2076 43),(R u127 Z3055 127)⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4155,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,Z1402,Z2304,Z3452⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1534,Z2488,Z3724⟩,⟨Z952,(R u98 Z1841 98),(R u117 Z2782 117),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3936,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1046 u23 23) u53 53),(R u98 Z1936 98),Z2912⟩,⟨⟨(R u88 Z395 88),Z4064,(R u88 Z395 88),(R u88 Z395 88)⟩,Z1286,(R u98 Z2151 98),(R Z3122 u128 128)⟩,⟨Z613,Z1433,Z2341,Z3521⟩,⟨Z796,(R u88 Z1649 88),Z2623,Z3774⟩⟩,⟨⟨⟨Z148,Z3958,Z148,Z148⟩,(R u18 Z1095 18),(R (R u103 Z2005 103) u119 119),(R Z2964 u125 125)⟩,⟨⟨(R u65 Z440 65),Z4097,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1328 82),(R u43 Z2228 43),(R Z3229 u128 128)⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),Z2368,Z3593⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2665,Z3841⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4005,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 (R u87 Z1212 87) 88),(R u103 Z2044 103),Z3003⟩,⟨⟨Z492,Z4139,Z492,Z492⟩,(R Z1388 u95 95),Z2269,Z3341⟩,⟨Z706,Z1509,(R (R Z2458 u47 47) u64 64),Z3642⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R u117 Z2745 117),Z3875⟩⟩,⟨⟨⟨Z300,Z4043,Z300,Z300⟩,Z1251,Z2100,Z3071⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,Z1407,Z2313,Z3462⟩,⟨Z777,Z1539,(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨Z963,(R u117 (R u103 Z1881 103) 117),(R u117 Z2789 117),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3920,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z995 u24 24),(R u117 Z1898 117),(R u55 (R (R (R Z2829 u23 23) u39 39) u53 53) 55)⟩,⟨⟨(R u103 Z330 103),Z4049,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1264,(R (R Z2116 u97 97) u107 107),(R (R Z3096 u59 59) u64 64)⟩,⟨(R (R Z564 u79 79) u107 107),Z1418,(R Z2328 u125 125),Z3488⟩,⟨(R u15 Z782 15),Z1546,(R u98 (R u82 Z2583 82) 98),Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3942,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u117 Z1058 117),(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z4072,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1297 18),(R u98 Z2160 98),(R (R Z3198 u61 61) u64 64)⟩,⟨Z618,Z1440,Z2355,Z3559⟩,⟨Z817,(R u34 (R u1 Z1669 1) 34),Z2640,Z3818⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3985,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u88 (R u82 Z1115 82) 88),Z2011,Z2977⟩,⟨⟨(R u65 Z449 65),Z4126,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R u43 Z2233 43),Z3319⟩,⟨Z664,(R Z1494 u95 95),Z2375,Z3615⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1778 103),Z2681,Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4012,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 (R u87 Z1217 87) 88),Z2052,Z3013⟩,⟨⟨(R Z510 u66 66),Z4147,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1393 u95 95),Z2283,Z3415⟩,⟨Z718,Z1516,Z2476,Z3665⟩,⟨Z925,(R u98 Z1828 98),(R (R u117 Z2751 117) u125 125),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3925,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),(R u34 Z1911 34),(R u55 Z2865 55)⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z4056,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,Z1271,(R u34 Z2126 34),Z3105⟩,⟨Z588,Z1425,Z2332,Z3495⟩,⟨(R u15 Z786 15),Z1552,(R u55 Z2595 55),Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3947,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1069 117),(R u103 Z1986 103),Z2952⟩,⟨⟨(R u1 Z420 1),Z4077,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3220⟩,⟨(R u15 Z630 15),Z1445,Z2359,Z3574⟩,⟨Z821,(R u34 (R Z1729 u2 2) 34),(R Z2645 u119 119),Z3825⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3989,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u88 (R u87 Z1156 87) 88),Z2029,Z2991⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,(R (R Z1366 u31 31) u59 59),Z2242,Z3325⟩,⟨(R Z668 u79 79),(R (R Z1499 u95 95) u125 125),(R u127 Z2411 127),Z3620⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,Z2693,Z3861⟩⟩,⟨⟨⟨Z244,Z4016,Z244,Z244⟩,(R u88 Z1225 88),Z2064,(R u127 Z3045 127)⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4151,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,Z1399,(R (R Z2300 u47 47) u61 61),Z3437⟩,⟨Z722,Z1530,(R Z2485 u128 128),Z3718⟩,⟨(R u87 Z948 87),(R u98 Z1838 98),Z2768,Z3902⟩⟩⟩,⟨⟨⟨⟨Z88,Z3932,Z88,Z88⟩,(R u82 Z1011 82),(R u34 Z1922 34),(R u88 Z2901 88)⟩,⟨⟨(R Z377 u24 24),Z4061,(R Z377 u24 24),(R Z377 u24 24)⟩,Z1280,(R u34 Z2137 34),(R Z3118 u128 128)⟩,⟨Z598,Z1429,Z2337,Z3505⟩,⟨Z793,(R (R (R Z1631 u24 24) u31 31) u64 64),Z2604,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3954,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),(R u103 Z1997 103),(R Z2960 u125 125)⟩,⟨⟨(R u1 Z426 1),Z4087,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),Z2223,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u15 Z634 15),(R (R Z1469 u31 31) u61 61),Z2364,Z3585⟩,⟨(R Z825 u79 79),(R u98 Z1739 98),Z2655,Z3835⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3999,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u103 Z2041 103),Z2997⟩,⟨⟨Z488,Z4135,Z488,Z488⟩,Z1371,Z2266,Z3335⟩,⟨Z695,Z1503,Z2446,Z3637⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R u117 Z2732 117),Z3868⟩⟩,⟨⟨⟨Z288,Z4040,Z288,Z288⟩,(R u88 Z1234 88),(R u43 Z2077 43),(R u127 Z3057 127)⟩,⟨⟨(R u15 Z529 15),Z4156,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1403,Z2307,Z3456⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1535,(R Z2511 u53 53),Z3733⟩,⟨(R u87 Z960 87),Z1852,(R u117 Z2783 117),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3937,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u87 Z1051 87),(R u98 Z1937 98),Z2922⟩,⟨⟨(R u88 Z398 88),Z4065,(R u88 Z398 88),(R u88 Z398 88)⟩,Z1288,(R u98 Z2152 98),(R Z3123 u128 128)⟩,⟨Z614,Z1436,Z2343,Z3524⟩,⟨Z797,(R (R Z1655 u95 95) u128 128),Z2624,Z3799⟩⟩,⟨⟨⟨Z159,Z3959,Z159,Z159⟩,(R u88 (R u82 Z1103 82) 88),(R (R u103 Z2007 103) u119 119),Z2965⟩,⟨⟨(R u65 Z441 65),Z4099,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1329 82),(R u43 Z2229 43),(R u127 Z3258 127)⟩,⟨Z652,Z1478,Z2369,Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,Z2670,Z3842⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4006,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u88 (R u87 Z1213 87) 88),(R u103 Z2045 103),Z3004⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,(R Z1389 u95 95),(R Z2270 u107 107),Z3352⟩,⟨Z710,Z1510,(R (R Z2459 u47 47) u64 64),Z3644⟩,⟨(R u82 Z912 82),(R u34 Z1814 34),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3876⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4044,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1256,Z2109,Z3087⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,Z1411,Z2315,Z3463⟩,⟨(R u15 Z778 15),Z1540,(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨Z967,(R u117 Z1886 117),Z2793,Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
