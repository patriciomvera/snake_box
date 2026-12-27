import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2539286 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879686315) (lf 14564368533) (lf 3195205)) (node (lf 87420906365063) (lf 16443220149) (lf 6376087631) (lf 3473791)) (node (lf 31337759301653) (lf 12685107357) (lf 1925327) (lf 119860592590926)) (node (lf 1302681) (lf 1053955576194228362) (lf 8658067577) (lf 1302681))) (node (node (lf 13355901063) (lf 97318524510375) (lf 5973286937) (lf 3277139)) (node (lf 11879456909) (lf 101167352037526) (lf 1892455) (lf 85772107743256)) (node (lf 32437673615379) (lf 12617973936) (lf 134156727894194) (lf 133056611369066)) (node (lf 56628540203047) (lf 14027432077) (lf 3490065) (lf 56628540203047))) (node (node (lf 11476770955) (lf 32439284441139) (lf 121510733439131) (lf 3408231)) (node (lf 14161240211) (lf 12416622745) (lf 66527500754985) (lf 128653330300956)) (node (lf 120407194820747) (lf 1035941177416278150) (lf 139104933028021) (lf 120407194820747)) (node (lf 11342766217) (lf 5436465225) (lf 3227941) (lf 11342766217))) (node (node (lf 918820095555379338) (lf 1089973376620331187) (lf 8389369885) (lf 3539315)) (node (lf 30238650343447) (lf 102816351084699) (lf 15906726115) (lf 102266795671606)) (node (lf 14832345243) (lf 1663051) (lf 136904768684216) (lf 14832345243)) (node (lf 102815948431499) (lf 14698569875) (lf 3408183) (lf 102815948431499)))) (node (node (node (lf 9799024774) (lf 11879686285) (lf 14564352151) (lf 3211591)) (node (lf 96217938911367) (lf 31339772698647) (lf 1585318752055656528) (lf 85771570872336)) (node (lf 14563877015) (lf 139100906021037) (lf 1695919) (lf 133054732320846)) (node (lf 1286289) (lf 6241755211) (lf 3187075) (lf 1286289))) (node (node (lf 40133852274697) (lf 11745452175) (lf 16711885001) (lf 3473755)) (node (lf 1543675923) (lf 66524279136309) (lf 1612345298024710182) (lf 113259898847256)) (node (lf 50031738740763) (lf 1745101) (lf 68727597867123) (lf 2031736)) (node (lf 100616656707719) (lf 44535523139599) (lf 3244315) (lf 100616656707719))) (node (node (lf 13624270987) (lf 63225878470707) (lf 120960977617050) (lf 3309929)) (node (lf 15944596496403) (lf 16711622825) (lf 136904835915945) (lf 100066161770526)) (node (lf 6862900449933387776138) (lf 7047094345) (lf 1135041812513849524) (lf 6862900449933387776138)) (node (lf 15637881001) (lf 114912858316945) (lf 3408175) (lf 15637881001))) (node (node (lf 17043571204103) (lf 4094074931) (lf 121510733389981) (lf 3375481)) (node (lf 10671562903) (lf 103366643761306) (lf 15772246187) (lf 128655075131446)) (node (lf 1302559) (lf 50033081278475) (lf 14020102025498824769596) (lf 1302559)) (node (lf 129205167055019) (lf 5973385299) (lf 3522871) (lf 129205167055019)))) (node (node (node (lf 4764852231) (lf 15906218125) (lf 118761350283414) (lf 3359055)) (node (lf 7600842263877932630150) (lf 1396146674501730326) (lf 1585337443753328720) (lf 113259361976336)) (node (lf 17044376608787) (lf 12684992669) (lf 1666395641519816754) (lf 128657491050586)) (node (lf 1417385) (lf 5436448781) (lf 3293443) (lf 1417385))) (node (node (lf 1006739467) (lf 1369121227708629008) (lf 136903761928345) (lf 3375457)) (node (lf 5570256915) (lf 66524279021593) (lf 15638257831) (lf 1245208)) (node (lf 102814874558611) (lf 1468216364308684806) (lf 13724936101522781667380) (lf 138555109113976)) (node (lf 127005875298439) (lf 12322848423038629232654) (lf 3522845) (lf 127005875298439))) (node (node (lf 7453250302387237781643) (lf 102816619602099) (lf 6241869909) (lf 3506539)) (node (lf 954848893111279762) (lf 32439015923739) (lf 136355079848104) (lf 126454441230366)) (node (lf 8043618171440365453450) (lf 15638012103) (lf 13872528070710125068344) (lf 8043618171440365453450)) (node (lf 58827026571307) (lf 63228026200147) (lf 3522863) (lf 58827026571307))) (node (node (lf 43433863553039) (lf 93091568025198314593337364) (lf 1135028616763703500) (lf 3219847)) (node (lf 10671546515) (lf 68723570860085) (lf 68726792478765) (lf 113262180548666)) (node (lf 1288081172555022350) (lf 113813212455051) (lf 139104664395965) (lf 1288081172555022350)) (node (lf 1053937981860438154) (lf 7852466261) (lf 3473723) (lf 1053937981860438154)))) (node (node (node (lf 10134610055) (lf 1360113478899417126) (lf 1777753) (lf 3490127)) (node (lf 1187857) (lf 101717107859607) (lf 194621209362531) (lf 1179664)) (node (lf 32437539397651) (lf 9298010295745849426076) (lf 134706483716275) (lf 1884262)) (node (lf 1368103) (lf 15906480331) (lf 3514795) (lf 1368103))) (node (node (lf 2885804043) (lf 11879686289) (lf 12765570287955625000986) (lf 3514795)) (node (lf 10403111059) (lf 12416639145) (lf 15503777959) (lf 102265050841116)) (node (lf 120409073885339) (lf 13490512007) (lf 136905641320629) (lf 120409073885339)) (node (lf 3825606697) (lf 13893165199) (lf 3473695) (lf 3825606697))) (node (node (lf 112709673787531) (lf 133603213631667) (lf 68725718605853) (lf 3391859)) (node (lf 1237015) (lf 1414162721943142426) (lf 1630362445917470794) (lf 138549069316126)) (node (lf 51131384569883) (lf 15638143177) (lf 136904835801273) (lf 51131384569883)) (node (lf 58827831861259) (lf 14698586323) (lf 3309875) (lf 58827831861259))) (node (node (lf 43432789794823) (lf 16443154611) (lf 1135028616360984732) (lf 3359103)) (node (lf 12282224791) (lf 68723570810909) (lf 138554371817676) (lf 1523770)) (node (lf 10671546511) (lf 129207314800843) (lf 139104060407996) (lf 10671546511)) (node (lf 7315234859) (lf 16443416787) (lf 3309885) (lf 7315234859))))) (node (node (node (node (lf 1138823) (lf 12684992683) (lf 16443482325) (lf 3227973)) (node (lf 113809185431687) (lf 9002857885867424759956) (lf 6376087583) (lf 3506559)) (node (lf 48929945346057) (lf 16980091067) (lf 1925295) (lf 126457662455886)) (node (lf 1302673) (lf 1053962173263995018) (lf 1056893) (lf 1302673))) (node (node (lf 13356032135) (lf 11879702699) (lf 8120901657) (lf 3342675)) (node (lf 14027202705) (lf 100617260679318) (lf 1612345848116297798) (lf 86871619387416)) (node (lf 50029859659795) (lf 178126521466952) (lf 134156727763122) (lf 136355146301546)) (node (lf 56628540137479) (lf 15906611405) (lf 3522833) (lf 56628540137479))) (node (node (lf 13624254603) (lf 63225610018867) (lf 121510733373595) (lf 3424615)) (node (lf 14161436819) (lf 16711622837) (lf 1621353597059530792) (lf 1277980)) (node (lf 120409073901723) (lf 5973286983) (lf 136905641074869) (lf 120409073901723)) (node (lf 15637749927) (lf 5436465169) (lf 3309861) (lf 15637749927))) (node (node (lf 918828892453707914) (lf 1089971177462849682) (lf 139103053766869) (lf 3178869)) (node (lf 30238650327059) (lf 846779546229620890) (lf 15906726059) (lf 113261912113206)) (node (lf 12684861581) (lf 50033081294923) (lf 2072701) (lf 12684861581)) (node (lf 129205167038635) (lf 16309182611) (lf 3424567) (lf 129205167038635)))) (node (node (node (lf 1105927) (lf 15906250925) (lf 14564253847) (lf 3342663)) (node (lf 113810124955783) (lf 30239992635415) (lf 1585337443887579224) (lf 86871082516496)) (node (lf 14563877013) (lf 139100906021021) (lf 128658297176238) (lf 136353267253326)) (node (lf 1253521) (lf 7315497035) (lf 3195139) (lf 1253521))) (node (node (lf 900812294115631238) (lf 792729753094504590) (lf 14564270233) (lf 3490139)) (node (lf 3422740499) (lf 66524279136297) (lf 15638257891) (lf 119856968712216)) (node (lf 85231410240267290920763402) (lf 14228750536) (lf 66528306159701) (lf 2064508)) (node (lf 127005875314855) (lf 12322848423588720623686) (lf 3375389) (lf 127005875314855))) (node (node (lf 11476885643) (lf 11289668611578937106450) (lf 120960977551514) (lf 3359083)) (node (lf 29139004497941) (lf 16711622809) (lf 136904835670185) (lf 102265185058846)) (node (lf 8043492070650799079562) (lf 7047159881) (lf 1135043461982617780) (lf 8043492070650799079562)) (node (lf 15637749897) (lf 114912858284177) (lf 3440943) (lf 15637749897))) (node (node (lf 43431850270727) (lf 7852171315) (lf 139103053766813) (lf 3424633)) (node (lf 10268893319) (lf 102816283967642) (lf 1062978719843958954) (lf 1490998)) (node (lf 17044242358287) (lf 58829174300683) (lf 14020102025498287898684) (lf 17044242358287)) (node (lf 129205167022219) (lf 6241820755) (lf 3359035) (lf 129205167022219)))) (node (node (node (lf 10134560903) (lf 8707709976289488486540) (lf 14497235094) (lf 3408207)) (node (lf 7600842271574581174410) (lf 1396146124410372118) (lf 1859683) (lf 119856431841296)) (node (lf 17044376608779) (lf 16980091053) (lf 1666395641519685682) (lf 1785946)) (node (lf 1482921) (lf 7315496973) (lf 3326211) (lf 1482921))) (node (node (lf 2885787659) (lf 11879702701) (lf 1117012018828214424) (lf 3408225)) (node (lf 10134659219) (lf 12416639157) (lf 128108608413863) (lf 138548666662936)) (node (lf 120407060603027) (lf 1468229558448218118) (lf 13724936103172250435636) (lf 120407060603027)) (node (lf 819750800968704134) (lf 14027448519) (lf 3359007) (lf 819750800968704134))) (node (node (lf 9887797121270329483274) (lf 133602945179827) (lf 6241869901) (lf 3539307)) (node (lf 954862087250813074) (lf 1414163272303001642) (lf 1925227) (lf 128653464518686)) (node (lf 8043618172539877081226) (lf 13490512009) (lf 13872528070709319761976) (lf 8043618172539877081226)) (node (lf 32438747488267) (lf 63228026183699) (lf 3178801) (lf 32438747488267))) (node (node (lf 25840603750411) (lf 12416622771) (lf 995415378645057692) (lf 3375485)) (node (lf 12282159251) (lf 33539064438813) (lf 139104127639757) (lf 119859250413626)) (node (lf 10551960965571011592206) (lf 129207314784459) (lf 139104597410012) (lf 10551960965571011592206)) (node (lf 1053944578930204810) (lf 7852433429) (lf 3506491) (lf 1053944578930204810)))) (node (node (node (lf 11208351879) (lf 1360113478899417102) (lf 8120901717) (lf 3539279)) (node (lf 10035389090457605750796) (lf 100617327796375) (lf 15705358563) (lf 133050571571216)) (node (lf 50029725442067) (lf 1548473) (lf 134706483585203) (lf 136354877866086)) (node (lf 30239724216359) (lf 13758980237) (lf 3547567) (lf 30239724216359))) (node (node (lf 5033287691) (lf 11879653521) (lf 12765570287955624935450) (lf 3539297)) (node (lf 12013723795) (lf 12416639129) (lf 1044962122311188646) (lf 113260167282716)) (node (lf 102815008776339) (lf 15503843527) (lf 139104664576213) (lf 102815008776339)) (node (lf 7046832169) (lf 936862535504150670) (lf 3490079) (lf 7046832169))) (node (node (lf 95118293049483) (lf 133602945163411) (lf 8389369941) (lf 3424627)) (node (lf 17044108140563) (lf 103916399648939) (lf 1630362445917470762) (lf 100067235512366)) (node (lf 10478164998020038606868) (lf 14564270217) (lf 136905574121688) (lf 10478164998020038606868)) (node (lf 10994520702001000833034) (lf 16309199059) (lf 3326259) (lf 10994520702001000833034))) (node (node (lf 43433863667727) (lf 12685090997) (lf 778331) (lf 3383707)) (node (lf 12282159239) (lf 11658900734476825231388) (lf 130307833036972) (lf 133053390143546)) (node (lf 87421510402190) (lf 120410416439435) (lf 1139544861982818492) (lf 87421510402190)) (node (lf 4094042157) (lf 14295916693) (lf 3350935) (lf 4094042157))))) (node (node (node (node (lf 1204359) (lf 11611234445) (lf 14832803989) (lf 3293509)) (node (lf 96217938911371) (lf 1499191) (lf 6375989279) (lf 3539327)) (node (lf 10330573028832560988168) (lf 139100906021045) (lf 1892559) (lf 128656685744206)) (node (lf 10537345169) (lf 1679437) (lf 1056889) (lf 10537345169))) (node (node (lf 7305658333200028598407) (lf 11879702695) (lf 16711885013) (lf 3359067)) (node (lf 7674638247921714299016) (lf 1515577) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 32437673615371) (lf 1679561) (lf 133605831098546) (lf 138554169589866)) (node (lf 10847144907794660253702) (lf 14832738445) (lf 3424537) (lf 10847144907794660253702))) (node (node (lf 10403045515) (lf 63225878454323) (lf 120410684874907) (lf 3457383)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 1621361843598065704) (lf 136349911810076)) (node (lf 120409073868947) (lf 7047028807) (lf 1135043461982863540) (lf 120409073868947)) (node (lf 12416589993) (lf 5436416017) (lf 3309863) (lf 12416589993))) (node (node (lf 1171471) (lf 1089973376486105234) (lf 121510733455517) (lf 3309941)) (node (lf 30238650327047) (lf 103366643826858) (lf 15772442827) (lf 119858981978166)) (node (lf 121508719730837) (lf 58829174317131) (lf 14020102025498824900700) (lf 121508719730837)) (node (lf 129204227498123) (lf 133605361344659) (lf 3473719) (lf 129204227498123)))) (node (node (node (lf 1543626759) (lf 12684992653) (lf 14161600663) (lf 3162443)) (node (lf 113811198828687) (lf 1396146674501828646) (lf 1585337443887579216) (lf 100065222246416)) (node (lf 7969822186296669536392) (lf 12685058205) (lf 1990771) (lf 138552290541646)) (node (lf 86871888822416) (lf 5167996941) (lf 3227907) (lf 86871888822416))) (node (node (lf 900812294652502150) (lf 1450033) (lf 16711884953) (lf 3539291)) (node (lf 5570224147) (lf 66524279136281) (lf 128108608643271) (lf 126454038577176)) (node (lf 102815008792731) (lf 1630279) (lf 66528306159669) (lf 136355683172466)) (node (lf 100617059360903) (lf 12322848423588720623630) (lf 3391773) (lf 100617059360903))) (node (node (lf 13624369291) (lf 11289920813158069854226) (lf 120410617757850) (lf 3391851)) (node (lf 46731190542357) (lf 9150418326558640242840) (lf 136355080093864) (lf 113260301500446)) (node (lf 8043618172539944263826) (lf 14027399367) (lf 2039929) (lf 8043618172539944263826)) (node (lf 1400875) (lf 114912791199944) (lf 3457327) (lf 1400875))) (node (node (lf 25840603766799) (lf 4094107701) (lf 139103053717661) (lf 3449251)) (node (lf 12282175639) (lf 1548349) (lf 1941613) (lf 136351656640566)) (node (lf 1288081172555055126) (lf 12175328519691929477130) (lf 139104664527069) (lf 1288081172555055126)) (node (lf 837765199746654346) (lf 7852433491) (lf 3391803) (lf 837765199746654346)))) (node (node (node (lf 11208302727) (lf 1433647) (lf 14497136790) (lf 3440975)) (node (lf 7600842271574581174406) (lf 101717107957927) (lf 63229100089443) (lf 126453501706256)) (node (lf 32437673631771) (lf 16980091037) (lf 1666395090623021106) (lf 136354072559706)) (node (lf 1482925) (lf 14027432139) (lf 3449251) (lf 1482925))) (node (node (lf 5033271307) (lf 11879702697) (lf 1794139) (lf 3440993)) (node (lf 12013707411) (lf 101717107974297) (lf 15504007367) (lf 86871887822876)) (node (lf 102814874558603) (lf 13893181639) (lf 139104933028083) (lf 102814874558603)) (node (lf 1035923583082487942) (lf 13893198023) (lf 3408159) (lf 1035923583082487942))) (node (node (lf 9887797121271134789642) (lf 133603213615283) (lf 8389369947) (lf 3285391)) (node (lf 954862087519248530) (lf 1414163272303001626) (lf 59930564976683) (lf 1294366)) (node (lf 1286173) (lf 14564335817) (lf 136905641238745) (lf 1286173)) (node (lf 58827831894059) (lf 1522266157712302098) (lf 3244337) (lf 58827831894059))) (node (node (lf 43432789794827) (lf 12685058227) (lf 1135028616763703452) (lf 3391869)) (node (lf 100615985488007) (lf 68723570860077) (lf 139104127639725) (lf 126456320278586)) (node (lf 10671579287) (lf 120410282221707) (lf 139104597409980) (lf 10671579287)) (node (lf 1417261) (lf 14564368595) (lf 3522875) (lf 1417261)))) (node (node (node (lf 13355835527) (lf 1360113478899384334) (lf 5973385241) (lf 3244369)) (node (lf 10035389090457605750792) (lf 101167352135846) (lf 16242229475) (lf 136349106503696)) (node (lf 32437539397643) (lf 1548465) (lf 133605898215603) (lf 138553901154406)) (node (lf 56628540153895) (lf 14832771277) (lf 3383707) (lf 56628540153895))) (node (node (lf 2885902347) (lf 797232803100295312) (lf 12765570287405265141786) (lf 3309923)) (node (lf 14161207443) (lf 16711622839) (lf 1908841) (lf 119857237147676)) (node (lf 120407194820755) (lf 13893165191) (lf 139104664576181) (lf 120407194820755)) (node (lf 11879653543) (lf 1712209) (lf 3522847) (lf 11879653543))) (node (node (lf 95118293082253) (lf 133603213598867) (lf 8389369933) (lf 3473779)) (node (lf 30238247673875) (lf 103916399648923) (lf 1630362445917274154) (lf 1425454)) (node (lf 10478164998020038606860) (lf 15638012041) (lf 136905574121656) (lf 10478164998020038606860)) (node (lf 102816082665643) (lf 133605361361107) (lf 3424565) (lf 102816082665643))) (node (node (lf 96216999387275) (lf 16443187381) (lf 778319) (lf 3408255)) (node (lf 6715326495144419672198) (lf 12685107381) (lf 138554371571884) (lf 136351925076026)) (node (lf 1302685) (lf 129207314768011) (lf 1056863) (lf 1302685)) (node (lf 7315365933) (lf 14832836821) (lf 3547567) (lf 7315365933))))) (node (node (node (node (lf 1204363) (lf 15906218155) (lf 14564352199) (lf 3342661)) (node (lf 113810124955787) (lf 31339772796951) (lf 6241853521) (lf 83572547584016)) (node (lf 10330573028832560971784) (lf 103916399599773) (lf 1892527) (lf 1687630)) (node (lf 1286297) (lf 5436448843) (lf 3162371) (lf 1286297))) (node (node (lf 1122313) (lf 11745452199) (lf 14564368537) (lf 3391835)) (node (lf 1204243) (lf 31339772813337) (lf 1612345848116068390) (lf 102264782405656)) (node (lf 50029859659787) (lf 1745097) (lf 2007157) (lf 1982578)) (node (lf 100617059377319) (lf 1695823) (lf 3490073) (lf 100617059377319))) (node (node (lf 11476787339) (lf 32439284424723) (lf 120960977617098) (lf 3178857)) (node (lf 1220629) (lf 12416524441) (lf 136904835915977) (lf 138548935098396)) (node (lf 120409073868939) (lf 5973352521) (lf 1117027414004367540) (lf 120409073868939)) (node (lf 15637815465) (lf 12396576851988690042896) (lf 3309867) (lf 15637815465))) (node (node (lf 17043571204107) (lf 3825639475) (lf 139103053766861) (lf 3252619)) (node (lf 10268893331) (lf 103366643826842) (lf 15772442795) (lf 126456051843126)) (node (lf 8117414155484147122316) (lf 58829979639883) (lf 14020102025498824900668) (lf 8117414155484147122316)) (node (lf 102816082649227) (lf 1089990970819895442) (lf 3506487) (lf 102816082649227)))) (node (node (node (lf 2617368583) (lf 15906349229) (lf 14497235142) (lf 3342667)) (node (lf 6420178585566483398790) (lf 1396146674501828630) (lf 1585337443887546448) (lf 102264245534736)) (node (lf 1269787) (lf 16980091061) (lf 1666395641519816786) (lf 126458467762266)) (node (lf 160532187676712) (lf 6241787981) (lf 3260675) (lf 160532187676712))) (node (node (lf 1138699) (lf 26941189333009) (lf 136903762026649) (lf 3318163)) (node (lf 3422773267) (lf 66524279119897) (lf 15638257863) (lf 128653061865496)) (node (lf 120407194837147) (lf 56630151028807) (lf 64329148440629) (lf 138554706460786)) (node (lf 127005875364007) (lf 12322848423588720590862) (lf 3490077) (lf 127005875364007))) (node (node (lf 13624500363) (lf 11289920815357093109778) (lf 1810525) (lf 3457387)) (node (lf 86321931657363) (lf 1531963) (lf 128108541313192) (lf 119857371365406)) (node (lf 8043618172539944263818) (lf 14564270279) (lf 13872528070710125199416) (lf 8043618172539944263818)) (node (lf 32438747504683) (lf 1728595) (lf 3506479) (lf 32438747504683))) (node (node (lf 43432789811215) (lf 7852236853) (lf 139103053652125) (lf 3187075)) (node (lf 100615985488019) (lf 33539064504349) (lf 68726792478797) (lf 138550679928886)) (node (lf 1288081172555055118) (lf 120410416455883) (lf 139104664527037) (lf 1288081172555055118)) (node (lf 1053944579064430763) (lf 6241853525) (lf 3440955) (lf 1053944579064430763)))) (node (node (node (lf 13355786375) (lf 25841409253391) (lf 14094483606) (lf 3457359)) (node (lf 7600842271574514024582) (lf 101717107957911) (lf 194620672491619) (lf 128652524994576)) (node (lf 50029859676187) (lf 139100905906333) (lf 134706483716307) (lf 138553095848026)) (node (lf 12081004712) (lf 14832738507) (lf 3482023) (lf 12081004712))) (node (node (lf 1812062219) (lf 11879702673) (lf 12765570287955625001034) (lf 3490145)) (node (lf 14161191059) (lf 136901614297269) (lf 15504007335) (lf 100066027552796)) (node (lf 120407060603019) (lf 15503794375) (lf 136905641320661) (lf 120407060603019)) (node (lf 3825541159) (lf 113813078204559) (lf 3440927) (lf 3825541159))) (node (node (lf 95117487743115) (lf 102816619585683) (lf 6241869853) (lf 3482023)) (node (lf 954862087519273109) (lf 1414163272302936090) (lf 58830516477995) (lf 136350046027806)) (node (lf 33537051025421) (lf 15638077641) (lf 136905641107641) (lf 33537051025421)) (node (lf 58827026554891) (lf 1522279351851835410) (lf 3277107) (lf 58827026554891))) (node (node (lf 25840603750407) (lf 12148170901) (lf 1135028616763637916) (lf 3416479)) (node (lf 10671546503) (lf 68723570860061) (lf 139104127393965) (lf 128655343566906)) (node (lf 10671579279) (lf 129206375243915) (lf 139104597278908) (lf 10671579279)) (node (lf 4094009387) (lf 14832804051) (lf 3178813) (lf 4094009387)))) (node (node (node (lf 11208417415) (lf 1360112928808026126) (lf 8120901705) (lf 3162451)) (node (lf 11879456911) (lf 101167352135830) (lf 16242262243) (lf 138548129792016)) (node (lf 50031738724379) (lf 1515697) (lf 134156727894226) (lf 1917034)) (node (lf 30239724199943) (lf 15906513101) (lf 3244301) (lf 30239724199943))) (node (node (lf 10403029131) (lf 1466419) (lf 121510733439179) (lf 3342691)) (node (lf 12013756563) (lf 136901614297257) (lf 66527500755017) (lf 126454307012636)) (node (lf 102815008776331) (lf 15503777927) (lf 139104933028053) (lf 102815008776331)) (node (lf 12416524455) (lf 5436465229) (lf 3178789) (lf 12416524455))) (node (node (lf 112711552966797) (lf 837769598330101906) (lf 6241755165) (lf 3506547)) (node (lf 17044108140551) (lf 103916399583387) (lf 1630361895557480490) (lf 136351119769646)) (node (lf 12684861595) (lf 8560262142083443769480) (lf 136905573990584) (lf 12684861595)) (node (lf 96218878664843) (lf 16309248211) (lf 3359031) (lf 96218878664843))) (node (node (lf 113809185431691) (lf 12685058197) (lf 778271) (lf 3441023)) (node (lf 1253401) (lf 12685107373) (lf 1925351) (lf 138550948364346)) (node (lf 10671562897) (lf 981897982156300426) (lf 25636634718) (lf 10671562897)) (node (lf 7315234829) (lf 16443449557) (lf 3178821) (lf 7315234829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcaa399c3df081d 0x19ec2d9473586aa 0x1cde33685ca8b67 0x108c35647398c86) (w 0x1cf621186b08e77 0x11c047473f8e52 0x1cee39d871a8e83 0x10ca3a1c66d0cd5)) (q (w 0x10ac195474586aa 0x19ac33686348857 0x19ae2d986308c6b 0x19e42bf474782e2) (w 0x19ec318459d8b3a 0x1d2e33d86788e93 0x123c3a6c57f0c62 0x17ae33d85ea8e9f))) (q (q (w 0x18bc2e147518c62 0x1d4e191818f0c0a 0x12a4322c5970c89 0x1d5e0df829e8eab) (w 0x15fc3a5c74b0cd1 0x1d6e1bc84468eb3 0x1cd23aec3df088d 0xf2c1954395872a)) (q (w 0x2fc292475f8792 0x16f62cd85bc8ec3 0x8622d0c6390b41 0x115c36147638342) (w 0x1a0c2bf47658e26 0x1d9e2dd85990d07 0x1da62e686570b71 0x5ba3b5c0d9053d)))) (q (q (q (w 0x6ac375476d8252 0x75410d476f8e32 0x1dce12e80088ee3 0x152a3bac0f902f5) (w 0xd5420a477784fa 0xcdc0da4779869a 0x12e420a477b8046 0x1dfe3b4816e8efb)) (q (w 0x97a3c0c0e102e1 0x81c2ba478384e6 0x10b42b047858406 0x1e2629a85228f0f) (w 0x18da160c2c1032d 0x195c30b46378c72 0x186631c86188c2f 0x16542f1478b8b9e))) (q (q (w 0x1e3e335848c8f1b 0x18c4312c67b0c49 0x1e4e2cc85f28f23 0x18aa3cac6770bd9) (w 0x19fc2bf47938f26 0xb022cac5950cff 0xdbc22542c1858e 0x109c21542c788ce)) (q (w 0x10ae2cb85cc884f 0x5360a780070299 0x16ec14885990bcd 0x165e3c685b6829f) (w 0x15fc2e686570d01 0x17423cbc21d0b9b 0x119c19545d18b36 0x1e6e33b86748f33))))) (q (q (q (q (w 0x157a2ccc5990b75 0x1e7629a85bb885a 0xc8a3cfc1c3032d 0xdec22547a18bfe) (w 0x1e9629a855e8f47 0xbfc190820105c9 0x158429c879e8f4f 0xc0c173479f8abe)) (q (w 0x1eae0a1817a8f53 0x4fc3d6c13b0011 0x1ec63ca85e08f5f 0x14823d9c29305aa) (w 0x19ec30847b58a6a 0xebc3dbc6310c23 0x1eee33b86268f73 0x16e23dec5350ab5))) (q (q (w 0x1cdc2f145b98c2e 0x1efe0a680508e6f 0x1b4a3e0c37b088d 0x9dc06a47c3892a) (w 0x8743b4817081ab 0x1f1e3b381708f8b 0xb923e4c5850e51 0x192a3e5c2fd04a2)) (q (w 0x75416b464b8cf6 0x65416647cd85ee 0x19b432d47cf8322 0x14443e8c5ef0cb7) (w 0x1b940d0870e8fa7 0xd7c1ec832a8fab 0x196433b85e08faf 0x1f6e31a84908fb3)))) (q (q (q (w 0xb9a3a8c7510921 0x161a3eec27304f6 0x42df87df8cde 0x7440eb87e1831e) (w 0x75e295855083a3 0x1962295c4230aa1 0x75410f47e38cee 0x16242c380008fcb)) (q (w 0x16263ca86408b0f 0x17b4320c6770b91 0x1f9e1fb84788bdb 0x1b7a3f4c3190641) (w 0x112236fc6fd03aa 0xcb420847eb8286 0x166e2cd85f48823 0x1f6c295c2ad0a55))) (q (q (w 0x3640bd45f58846 0x1fb60d084a88fb7 0x14423f7c4610ac9 0xbb42bb47f18a4e) (w 0x1ec414647f38a4e 0x118e23187988f63 0x15da3ccc3ff0a8d 0x190432c47f584f2)) (q (w 0x19660a284488c83 0xb52327c6570c9d 0x75426e46578492 0x193633b864c8fef) (w 0x13b42bc47f98bc2 0x1ff62cd82d28ff7 0x187a3ffc4030af1 0x20062ff861f8cde)))))) (q (q (q (q (q (w 0x1c32306c66f0c19 0x22c004466f8a52 0x201618185769007 0x1132403c23f053d) (w 0x19b4321480987be 0x1d5e3ab81b48c87 0x202e1dd83350655 0x203600f8023082d)) (q (w 0xeea407c3fd0655 0xcaa408c01b0046 0x4f40bd481386de 0xffc1ad832a902b) (w 0x206619e8416902f 0x156c2b0827d0a91 0x157c0e484ce9037 0xdf4226481d8ab6))) (q (q (w 0x1d5e3ab82a2903f 0x17fa410c3f7081d 0x17fe19180010fbe 0x1f7e28385030935) (w 0x91e12082470fc1 0x208e2b882810a95 0x15ca412c2590545 0x209e19583ff09f6)) (q (w 0x129415284bd0ab9 0x96417548298522 0xacc0da829c9057 0xbfc174482d8326) (w 0x20c61ff8572905f 0x11d623a832908ed 0x112a23bc3df0825 0x147a419c46706e6)))) (q (q (q (w 0xf7422488358806 0x132c214855a906f 0x156c0e4855e9073 0x1b6c036868c9077) (w 0xe741d280a48db7 0x5b4335848a907b 0x111c087844f107f 0x11341cb84489083)) (q (w 0x211612c85249087 0x1542423c6770b69 0x14a43a5c57f0e96 0x212e3a6848a9093) (w 0x10dc426c7bb0cf9 0x160c22a884f8afe 0xda42ff485188f6 0x1341c0436386c6))) (q (q (w 0x5c21b4c449088e 0x151a429c28f0b2e 0xb9a42ac2790a36 0xb4428a48578286) (w 0xd4c016485989be 0x4a40b64017802e 0x189e423862686a7 0x211e1b381170875)) (q (w 0x216e13c828105c9 0x5bc42ec66b091d 0x5b242fc06f0786 0xcec20b4861822a) (w 0x10e43c8848a90c7 0x219e12c852090cb 0x165614785950bc5 0x5b22f1c76702d9))))) (q (q (q (q (w 0x7ac415485d90ba 0x21ae1e0848e90d3 0x15fa436c4230915 0x1184425486f8cfa) (w 0x21ce22a884a90e3 0x15fc33a86770cf9 0xc8a2b2c5650ceb 0x1d242ef46078c0e)) (q (w 0x19f6043817a8bbf 0xb643a4c59b0d09 0x19ac0b648758afe 0x17a62fe85e890ef) (w 0x8620780210825 0x103a43cc2f705a9 0x5ba43dc0210682 0xafc2b0487d8cd6))) (q (q (w 0xa7c00f81b490ff 0x1d642a94881853a 0x181431786648eb3 0xa72441c3230a62) (w 0x180c19148858572 0x221e15e82a08c07 0x15ca444c37709d5 0x18c4246488b8a6a)) (q (w 0x223e09482d8911b 0x15fc33c867b1119 0x19ee0e184ce8cf3 0xc8a446c1290875) (w 0xdcc22346058c0a 0x149413c854a9123 0x203415048938a3e 0x3b415d829e912b)))) (q (q (q (w 0x2004191489784b2 0x22663dc848e9003 0x111a315c6390c55 0x51c226489b87fa) (w 0xb543a4857e913b 0x227e17683208e93 0x21362bf884d0871 0x103a450c30105cd)) (q (w 0x1bc3e348a38676 0x229e037816e914b 0x157a454c32d075d 0x2d406a48ab857a) (w 0x3560438802816b 0x1e02401c4031045 0x1614295478188fe 0xd4e24183528a57))) (q (q (w 0x217a2fac5850be9 0x11ec4394823890a 0x217623f885c90bf 0x2432c47b10c9) (w 0x164c00045918b22 0x162e2c580008b27 0x22c6c58d0001 0x16fc0c740018b1e)) (q (w 0x16fe2e0818e8b1f 0x9c20c7c5c3031d 0x180419142718bba 0x1706342857e8647) (w 0x16b22bfc6810afd 0x19b42d245ad8cee 0x9c633682708b4b 0x16ba2d3c6390b4d))))))) (q (q (q (q (q (q (w 0x17f42d145af8c72 0x16c62fe85b08b47 0xc8a2c5c6710b15 0x199c2c643238ce2) (w 0x16fe33385be8b1b 0x22e1c6670c05 0x18bc2c840018caa 0x177631786048b23)) (q (w 0x164a2edc5fb0bb5 0xfe442a45938bf6 0x17f61cf84fa8bf7 0x22300c58310bd) (w 0x18160618603867e 0x21e2309c7bb0c25 0xa5c3c1462f823e 0x19563dd886e8c73))) (q (q (w 0x1d4a333c367109d 0x7c225fc4bf0982 0x2f43ab466d8096 0x12c0a54671800a) (w 0x80c0f8467785ce 0x304340c2eb05ce 0x102414f4685800e 0x2156313816e909f)) (q (w 0x20d242fc5910bb1 0xfe4292483587ee 0x83c27d48738a42 0x116442348798aee) (w 0x22be02381f0915b 0x22c611f83cf0a45 0xa7a459c00502a1 0x15e245ac25b01de)))) (q (q (q (w 0xa9444f48b78606 0x22e60de829c913f 0x22ee08783cf0891 0x15a245ec33f082d) (w 0xf4c1b148bf8f36 0x2306257840e86c7 0xec245fc8bf10dd 0x36420a48c38c2e)) (q (w 0x1dae11f876a918b 0x22463c5dd0c91 0x18ba464c141027a 0x5b2316c62d0b36) (w 0x21e42b9462f821e 0x232e087844a90f3 0x1582466c3cf0825 0x116421c48cf857a))) (q (q (w 0x30c33848d1822e 0x234e17e82e88ce3 0xcb420b48d584c6 0x2366304833291af) (w 0x15e246dc3cf081d 0x20041eb48dd862a 0x20061b3843687af 0xcaa008c0110665)) (q (w 0x20c2199c46d08de 0x2f41f3483187fa 0xeaa46fc415081e 0x147a008c3ad0022) (w 0x238e1ff88e187b6 0x14ec47048e58656 0x239e29e852091c3 0xebc1d5803b06d9))))) (q (q (q (q (w 0x22f607d88bc91d3 0x112a475c337081d 0x2d408648ed86fa 0x23c618182e891df) (w 0x23ce2bb851b05cd 0x98a47ac33f0829 0x235417548f784ea 0x23ee3c7816c91f3)) (q (w 0xba247ec23f051d 0x24060f588ff826a 0x1a12481c0bf053d 0x80433646858186) (w 0x78c174490585ce 0x364466490785fe 0x242e1e785129213 0xcaa486c2590539))) (q (q (w 0x1052487c46908ca 0x18343d0491181ee 0xaf4190460d91d2 0xa84139826491d3) (w 0x3d40d889138546 0xcdc2148414922b 0x246620c855e922f 0x5ec20a80651151)) (q (w 0x10a4212832a9237 0x7b602581ec923b 0xcaa48fc0fb11e9 0x1cd2217c431085e) (w 0x157a218c3fd073a 0xb2c2b047358a92 0x27408181709243 0x105425982a0813b)))) (q (q (q (w 0x6ca081c0ed0ac2 0x12ec00f81bf0532 0xadc2ae41b3882a 0x6cc2b042998a82) (w 0xc242bc41b3866e 0xb7c27544b389ea 0xdcc41984f30af2 0xba405f826285bf)) (q (w 0x13fc24e492385ca 0x19fc32d850e924b 0x129e25e84a6924f 0x178a494c2810a91) (w 0xc5c2bc492b821e 0x132443f431789ea 0x24be1648560925b 0x24c626781930a91))) (q (q (w 0x122a1b1c3d106c5 0x118c44549338c62 0x24de070816c926b 0x24e61d18399088d) (w 0x247249dc4671115 0xcaa49ec3df1272 0x964173493f873a 0x250e227884a9283)) (q (w 0x24ee48e893d1275 0x222c2ba830b08e5 0xbfc190493d8a6a 0x251e12c8880928b) (w 0x133a4a4c16b0871 0x150c2af494b838e 0xc9c29f881c8a87 0x14541358532929b)))))) (q (q (q (q (q (w 0x13d42ba494f8a1e 0x254e487844a92a3 0x2556193833511bd 0x15a24abc0f90319) (w 0x18d424549598a52 0x256e1e784168c6b 0x12924aec32708e5 0xa82260c4c1033a)) (q (w 0xe5c407495f836a 0x258e05f844892c3 0x25961f180f30825 0x259e1ed85370a3d) (w 0x97a4b4c3e30825 0x175c125496b84ea 0x175e1fa83e68497 0x25b606080b910c5))) (q (q (w 0x103a4b7c32909f5 0xb9a4b8c33507c6 0x1e4c16b49738ee6 0x25d62a0855e8f27) (w 0x25de2b984310ab5 0x1942429c0e110a5 0x215445646518c32 0x25e62cd82d690ab)) (q (w 0xc824bdc20b0ae9 0xffc2a4497d845a 0x10e24c0c55d12ff 0x2f40044983823e) (w 0x1ada4c3c01f130b 0x115422b86ef0616 0x105c1db844c9313 0x7a417543b787c2)))) (q (q (q (w 0x184445484149317 0x26360f582ea9153 0x164a4c7c0f102f5 0x16424c8c121024a) (w 0xba24c9c123024e 0x30422349958272 0x1edc1d649978896 0x266e12e82e69333)) (q (w 0x267612a85390a41 0x267e17480bf05c9 0x5ba4d0c11f0f99 0x1b524d1c1170906) (w 0x20c1dd49a588fe 0x118c2244083867a 0x206c498881c934f 0x26a613c82629263))) (q (q (w 0xa9428787d90521 0x1f662ad85610a4e 0x261e20789870829 0x26ae19583fd0891) (w 0x105240ac0f11029 0xcf440c89ad8bae 0x26c605d8008935f 0x113422583f7127d)) (q (w 0x147c13c825e927f 0xf8c3b049b38a4a 0x26d61a783408ec3 0x14924dbc4170826) (w 0x9e429249b987be 0x14924ddc3df0a3e 0x26f61ef89bb04be 0x23e24dfc47d0e0d))))) (q (q (q (q (w 0xc7417449c183ce 0x26ae42189aa9387 0x224e2c509137d 0x10524e3c0f701e2) (w 0xfd619e881907ea 0xb4a3d8c7b105a9 0xcdc19545ed8bda 0x272e132829e9393)) (q (w 0x244c0da8193037e 0x273623d8712837f 0x11ca464c9a51192 0x273e2bb85750746) (w 0x149c16b87d10a1d 0x143e2bc857305da 0x1cac23087510f99 0x75424a839f0a1e))) (q (q (w 0x1b0c39386f90656 0x1de438f87190dba 0x140428283bb077a 0x4bc1ef84450882) (w 0x27142be89cd0286 0x20641e783f5021e 0x232419e84150832 0x1f62097c9a502ea)) (q (w 0x1f8c289439f892a 0x1d462e882188a1f 0xa423e8c2490519 0x1cfc15684910bbe) (w 0x24fc1ab839f0e52 0x102420683bb077a 0x1134393844f079e 0x6841bd88090896)))) (q (q (q (w 0x1b7400486b10e3e 0x3642be86eb0e32 0x3c407b850501d2 0x271409785010eea) (w 0x4bc0bd89cd134a 0xd4420a412f934a 0x139444d439f86b2 0x16342cf80528923)) (q (w 0x4be09789be80a7 0x24a22bec31b0abd 0xb0c0cb45718ae2 0x104c00e89b48bbf) (w 0x17b410f47d9882e 0x138c2fd85748bdb 0x26aa464c2e905ce 0x24a620b8413066e))) (q (q (w 0x104a4d5c1830121 0xedc00449b58186 0x21c0bc8177139a 0x269409789bf0116) (w 0x5e60be8474825f 0x8724d2c4330825 0x105a4dfc5d112fa 0x82c27d49c58772)) (q (w 0x269a4e6c3210aea 0x1fa21eec32b07ba 0x64c3f4c191037a 0xa7c14e80f5036a) (w 0x90417882d281eb 0x46c064815a85e3 0x46e24a85108193 0x97a433c53510cd)))))))) (q (q (q (q (q (q (q (w 0xe5c13a84eb05b6 0x247427985730aea 0x14d4290851f0186 0x274e181857493a3) (w 0x65c27a83090ae9 0x157c41d878304e6 0x148428f80c313a2 0x1ec34549d18a6a)) (q (w 0x1b434849d580e2 0x87a4eac9d50d9a 0x1ec3e345cd8b9a 0x1e5e0d0879693af) (w 0x1aea4ecc3df0a3d 0x276e37886cd022a 0x1be436a81150d85 0x277e230848a93bb))) (q (q (w 0x171a3fec7fd0b81 0x65a0edc1db0b22 0x7ca2e3c2350466 0x50c17541f38406) (w 0x278628483688407 0xf9a4f1c13f05d1 0x151a4f2c44107ee 0x1dda4f3c5750806)) (q (w 0x15424f4c52110e6 0x279c25946358c6a 0x248a4f3c30909ea 0x2341c049eb8612) (w 0x151a046c44d1086 0xe8c27d47ff8ffe 0x1e144f6c5770aea 0x15e410384fa93df)))) (q (q (q (w 0x27c64f783290806 0x1c1a2a2c7ff0a89 0x115c36347ff8786 0x1f7c29046c788aa) (w 0x1b1421186a093e7 0x1c5421186aa93eb 0x27e622b86b893ef 0xeaa4fdc6110759)) (q (w 0xd9c1d643ab86ce 0x27fe1f189b693fb 0x203640680231359 0xe0622688430701) (w 0x26b607b808902f5 0x241f0808d1029 0x7a40f38143135a 0xcb44618628811b))) (q (q (w 0x98c1734629886e 0x28064d8817a9187 0x280e4d8809102f5 0xc9419483e71349) (w 0x230e3ee88c2934b 0x1b1c35e84610e2d 0x19be3378708940b 0x15d2384c3fd0aed)) (q (w 0x12543734a078a6a 0x104c01080fc9413 0xe7423184729417 0x19ea1cec4030666) (w 0x15742af8a0d86b2 0xc9c33d8560941f 0x19ee507854907fe 0x15e2508c3030641))))) (q (q (q (q (w 0x5221cec575073a 0xc142ba4a13809a 0xb0c2af4a158a82 0x28661648a10942f) (w 0x754437864d09b5 0x28761b3843a9437 0xf9c46f80050681 0x7241ac84d0943f)) (q (w 0x75426d41c98ab2 0x28861f185248ab3 0x2512511c04d02a5 0x16143984a25857a) (w 0xaf414e4a278b06 0x28ae28284ce9453 0x1d5624a87550afd 0x992516c0f90541))) (q (q (w 0x9e428d8a2f8186 0x28ce1ab84ce9463 0xa7251ac1750825 0xd4443d4a3784f2) (w 0xc4c1904a39881e 0x2ec1324a3b8466 0x15ea51ec2a1053a 0x3b41504a3f89f6)) (q (w 0x1dd2521c1bd1483 0xd442b04a458f5e 0x11245024a47881e 0x8ec0cb4a49889e) (w 0x1ec3714a4b8472 0x8fc2938282949b 0x56c16a8569018e 0xbdc2d687950f36)))) (q (q (q (w 0x181c0398592818f 0x17f610585fc8b5b 0x27922b8c4030ae1 0x120c44649e58182) (w 0x25662c08958911b 0x2342423c481108d 0x121445348d18906 0x22b624088ac914f)) (q (w 0x279a241c4830ed9 0x10a4523476d832a 0x2456002891493cf 0x21224f0c50313c1) (w 0xc04a48498b02 0x10a44aa40938126 0xb7e23382de812b 0x199a4e0c0071381))) (q (q (w 0x1f3c4a246678902 0x1342218382948f 0x21cc2a58520949f 0xc002814894a3) (w 0x7ce0f9822a94a7 0x129252ac0650fb5 0xc4594a57892a 0x1f3c19048b382f6)) (q (w 0x296e31b848a94b3 0xc3c1904a5d88c2 0xf0c34f4a5f8566 0xf0c35d4a618e1a) (w 0xacc1904a638d12 0x99400281b494cb 0x29a600c82a094cf 0x147a535c1af141d)))))) (q (q (q (q (q (w 0x29ac1504a6d8812 0x257e40c895e94df 0x29c62ae8279053d 0x137a077c0ef1205) (w 0xfe4209490386ce 0xd761ae802c94e7 0xb9a53ac4091089 0x19b41734a778172)) (q (w 0x29e617e81950f96 0x27a253dc0ed053d 0x6ac24d4a7d84b2 0x29fe12c890d14a2) (w 0x2a064a381bd1219 0x18627c80610425 0x13e6115829505c9 0x65a541c251032d))) (q (q (w 0x2512542c2270f96 0xfe42a44a878466 0x1cac29487269513 0x2a3611183209517) (w 0x2a3e16482350641 0x267c174804d0295 0x2a4e20189309523 0x164a54ac3df0041)) (q (w 0x164a088c1130222 0xc1c541411381be 0x13aa183c2eb05d2 0x8ec5414925924a) (w 0x9641724a978472 0x2a6e079829e9533 0x964486801f053d 0x2a7e0c4823c953b)))) (q (q (q (w 0x15d2550c5570825 0x27942bb4aa38a8a 0xd3c4074aa58bf6 0x15dc553c413082e) (w 0x78c54c876c9553 0x2a942094aab85fe 0x25bc2a34aad852e 0x9f44b7c9ed1546)) (q (w 0x2ac649c84fa955f 0x2842548c4431521 0x82c5124ab3838e 0x6e00d8a68956b) (w 0xd5e1ab83550ac1 0x2a6a534c40b0975 0x82c5514ab784ae 0x6ac5414ab992de))) (q (q (w 0x256255dc29f0542 0x233a2c0c5810cea 0x25fc2b046759302 0x256616484c90aba) (w 0xa3a4bfc2c90ab9 0x25fc2ef49818492 0xafc0cb497f8aba 0x138c0f84abd856e)) (q (w 0xb9a271c2070a0e 0x13c4044abf860a 0x7744cf4ac18096 0x2b1615c81969587) (w 0x2b1e38181a10dc5 0x1c41b389990911 0x120c08a86bc9333 0x4244ab4ac982de))))) (q (q (q (q (w 0x190410c4957837e 0x14d42ae46418a22 0x1bc422b89989597 0x1bdc35c86f30d1e) (w 0x1fe41464999825e 0x92424a81a10ab2 0x2b3618182e48ff3 0x13141c583ed118d)) (q (w 0x145428883450376 0x86425284a909be 0x10ac24a81d50ff2 0x1f8c2f2864f0c8a) (w 0x684124828d0bc2 0x1b840ea86e8898b 0x231e2c286788ff3 0x1ad2567c5850e9d))) (q (q (w 0x1ae2568c11f0252 0x1e2c1d64ad3822e 0xd8426e478b8436 0x1d442e04ad589da) (w 0x1bb40d0871a8ea3 0x1bc41e189988e37 0x2a9c22449998d1e 0x2b661ef8ad79086)) (q (w 0xd361a683550e65 0x239a56dc115126d 0x78c54c4add84aa 0x24be264892e95bf) (w 0x2a62570c07b0f89 0x7b2571c2ff03c2 0x7b627582df0a06 0x10ea572c2590a45)))) (q (q (q (w 0x1b40b747938f26 0x116c2ee4ae78252 0x117422d860695d3 0x21ae20f886a95d7) (w 0x1262574c45d15d1 0x20dc19544998c7a 0x2bb6055824e906f 0x21f2577c0d902d9)) (q (w 0x136a43ec48d021e 0x4942c34af18c9e 0x25e64bc85c095e7 0x10ea57ac4bf0949) (w 0x285a26ac56b09aa 0x3942c34a178a72 0x341a385fe95ef 0xe4401883f30152))) (q (q (w 0x5b4245848d0ad2 0x19cc0ae815b02de 0x17ac2d785990c6e 0x45423082d50be6) (w 0xc62c1847f05ee 0x11fc094845511f5 0xf5c21c40a98b06 0xfce31388468723)) (q (w 0x14ca57cc4571305 0x149c4854afb87da 0x2bf629a85769217 0x19e257fc2f30b1d) (w 0x124c2ac4b0188ae 0xaac0cd828c9607 0x87c0b58292960b 0x2bce0908af2960f))))))) (q (q (q (q (q (q (w 0xbd40cf819b0b1e 0x21d416982f1160e 0x17042cd85e90ba2 0xbd60718af685e3) (w 0x14523fec1d50ff9 0x144257bc51115f6 0x18f40c784970a5a 0x2bee23185768c7b)) (q (w 0x2c2603b80730b21 0x2c2e27f849f0975 0xb4a586c7690435 0x9e433d4b0f83aa) (w 0xd644a54b11941e 0xcca4a5c7a51596 0x1e945658afd06b2 0x133c1ac855e9627))) (q (q (w 0x239a58ac2990a82 0xfc42984b1784a6 0xa721f8c54f0aa6 0x120a298c27504f6) (w 0xd9c3fb4b1980f6 0x2c6e0d38a3c8fef 0x28f258ec5411479 0xa8258fc21d0332)) (q (w 0x87c0b8819901b2 0x167e2c6859e9643 0xe4c01981ff00a5 0xb5c2b580db01be) (w 0x166c3cd886102ba 0x18ec31985bd0b62 0x93a019c11505ee 0x1d1c247405390be)))) (q (q (q (w 0x7fe0f388fe82bb 0x87a127c135060d 0x14a1c9c1710ed2 0x10644994053815e) (w 0xcac26585608ad7 0x1da63ff86988b63 0x20fa42fc10f10ed 0xf0c380483f822e)) (q (w 0x122c247845510ef 0x22fe22a88be91ff 0x5c2499ca4d0d91 0xb142af4a4d80f6) (w 0x1dc2d642c58a82 0x268c1e983e9070e 0xd1c2de84390876 0x19e42e0884b0f76))) (q (q (w 0xf4e08b845710de 0x20fa2d6c7210d82 0x1154349472188ae 0x45c389483f8d3e) (w 0x115c1f94b238d86 0x1c4c38f807b02de 0x2c9636186d51646 0xfce22b83f31345)) (q (w 0x28f2593c1290bc5 0xe1c21d4b298356 0x114c43786790f76 0xc002814a9657) (w 0x65c5418abe965b 0x2cbe13c8196957f 0x54e001800502a5 0x22598c1290dc1))))) (q (q (q (q (w 0x1c8a599c1370266 0xc2456f46df8dbe 0xad41298a7a966b 0x2cde1248748856b) (w 0x2c42c685a90255 0x10ec1b184388257 0x163612a82e686c7 0xcaa2d4c46b0af1)) (q (w 0x25342d84b398996 0x14e629c855c8b63 0x223a59dc5190ab9 0x11cc2bc488f83aa) (w 0x2cfe1008196967b 0x25ba5a0c1a114ad 0x4540b74b438606 0x2d1e1898196968b))) (q (q (w 0x1bdc3698ae70d2d 0x1b3457386909693 0x1b0403d8b4495cf 0x2d1637b87050da6) (w 0x1c04367807b1591 0xc3c0cb4b4b8de6 0x2d3e2648b4d8626 0x2d460ca830f13d9)) (q (w 0x2d4e2de816f0da9 0x1cc436289a10e29 0x1f325aac6fd0e46 0x1cc436286d7022a) (w 0x268c5a546d78dfa 0x2d5e2c1872a9347 0x2d6637c81d50e3d 0x23be07688ef14f5)))) (q (q (q (w 0x2d6e0c981950479 0x2d76378807b0d95 0x1ad22f6c1d50bd9 0x2d2c22b89f91592) (w 0x2d7e34186790b32 0x2b244d1c9a30d71 0x1c3401886ba96c3 0x27543b48b5e96c7)) (q (w 0xdf40044b5f8f92 0x290e521832096cb 0xa825a4cb490e21 0x2c643514b678212) (w 0x1a8e35486ab0d4e 0x2da638a87210d89 0x2dae35484230e15 0x2db637c8b190e25))) (q (q (w 0x2c645b7c4230df9 0x2dc64fb8b6b0d46 0xf0c34e84230d0d 0x2dce245848d16d6) (w 0x2762de85a30139 0x168e35984230e61 0x268e3658b5d1345 0x1a9a5baca051095)) (q (w 0x11843624b6f96de 0x1aec230870c96ef 0x122c22a8a6096f3 0x11843614b7b891e) (w 0xcc3864b7d8e56 0x18ec2de8b190d76 0x1ad4063819696ff 0x268c5688b7f0db2)))))) (q (q (q (q (q (w 0x18cc21a86c70d46 0x168a351c63b0b7a 0x1cc235acb7308aa 0x1ad45bd46c796ee) (w 0x71c48686748d6b 0x1b6615c8193037a 0x122a5bbcb110541 0x2e063a68b7b8e7e)) (q (w 0x31c14f85b515dd 0x189c50e40c7822a 0x8e43b44aef82de 0x27543b4815c9707) (w 0x2e1622a871282bb 0x2e1e4eb89db0bc5 0x8e410585a90319 0xbfc56f45a98642))) (q (q (w 0x2e2e54b88809713 0x6342358ab10af1 0xc844f6823b1462 0x279c5bd4ab18322) (w 0x16cc0528631005a 0x36447d816d077a 0x8e402b8045136e 0x5840c6814914a6)) (q (w 0x1134223810f089e 0x2407d8894971b 0xf7c0cb8b8d06fa 0x13fc440825304b6) (w 0x26da44ac21501fe 0x2e3615084170046 0x113c0b6866b16f5 0x1492335c447021e)))) (q (q (q (w 0x2e465148b8f896e 0x1cca59dc4ab1675 0x105a5c9c8cf095e 0x2e5e1508b958972) (w 0x2e4c2aa829b14d1 0xf7c5c88b3b13b2 0x2e3e5c7829c9723 0x11e2335c66b0899)) (q (w 0x10640ae818907fa 0xcdc25a88369727 0x1341b48b930e66 0x2e3c4d8866b06ea) (w 0x22f45cb80d91722 0x20de10a850b07be 0x5c40b6807b13b5 0xc9c1ff887a9727))) (q (q (w 0x3fc44a88369733 0x1ddc2018446906f 0x22564f4852309ca 0x243c47184e5088d) (w 0x26dc52983390866 0xa5c56c84170826 0x22561ef84ff112a 0xcdc25a88e30865)) (q (w 0x2e6e14b84170826 0xda25cccb990eed 0x1dde3bb83290806 0x10ca44ac2bd1129) (w 0x2419b804d1136 0x22f456c84170826 0x148c24d825b052e 0xf7c44a87770a3e))))) (q (q (q (q (w 0x20de07f8837057a 0xd042d9856b0e65 0x43c22789e702da 0x2d9440484470cd6) (w 0x2e3406c80fb01e6 0xae42b5c3df09fe 0x27540c489da912b 0x16f40b8816d00f6)) (q (w 0x11242278b7b0c76 0x2e4433589b1009a 0x22f45cb8b8f01b2 0xf7c15c82150a16) (w 0x20de07f8837112a 0x11401682390149 0x294c0c68431007e 0x202422381610292))) (q (q (w 0x28ac467881307be 0x65c12d89e712ce 0x226e4dd83df1372 0x20d439983b5088d) (w 0x226a41ac3df11c6 0x126c41a8893057a 0x140444dc3df0a0a 0xc8411d818c917b)) (q (w 0x2e460c881930632 0xf7c4048161088d 0x224c4f38b911026 0x1404282849b106a) (w 0x26c2409c2b907be 0x204c45e48358f82 0x133a41bc0ff106e 0x22ac45ec55d0852)))) (q (q (q (w 0xd4c5a54b9d857a 0x2e7e31d85bd1346 0x5740c48a050916 0x133c06c88cf0832) (w 0x2e7451889e7171a 0x13fc10a82bd1102 0x83c10583209743 0x240cb81e509d6)) (q (w 0xc8410481669747 0x83419042098622 0x632106c239014a 0x8342388ba58412) (w 0x10cc3a28325032e 0xa840118015082a 0x560a980fb0036 0x54e5028b9f16f5))) (q (q (w 0x36423881970412 0x2e8c15083771446 0x34c00a81b50012 0x85444082530a3a) (w 0xf6c1f18ba109fe 0x16c18f82128413 0x2406c81530622 0x2db2109c2150eae)) (q (w 0x1c1c247863b0b7a 0x25245a54a238ed2 0x18c42de862516c2 0x28140a98b7b0c76) (w 0x10640c48a229293 0x3ec1518023082a 0x2b1427384e10426 0x27da109c2b313d2))))))))) (q (q (q (q (q (q (q (q (w 0x16cc318848f0d6a 0x6244ea876902de 0x22225cfc167021e 0x7945cf84710746) (w 0x13aa0f2c31100b6 0x81402f821106fe 0x18c421988a89113 0xc944ea87690e0e)) (q (w 0x113c238818916f6 0xc440f28889173e 0x84c28e8297032e 0x82415980d31292) (w 0x3fc1e783e307b6 0x79641b8ba109fe 0x2dbc2d180a913ed 0x54c0c4876902ba))) (q (q (w 0x8265c680d90153 0x27543b488990e0d 0x268c5bf8b4a8427 0x28145bd863b0b7a) (w 0x26411c80a500ba 0x10cc19483cd0426 0xcb419c80170832 0x26dc3ec84170826)) (q (w 0x2e642918197052e 0x2e840f282090566 0x17641b80ff09fe 0x28a420484b1119d) (w 0xa820f2c2bd053e 0x22ac2ae84090962 0xaf428581e51462 0x82646088ce83cb)))) (q (q (q (w 0x147c104855514d1 0x2e5c5c7829b1676 0x79615e81e50a16 0x20fc38b89f711fd) (w 0x2d82109cb730d6a 0x29431d80650b7a 0xce620c835b0916 0x1e54318886d16a9)) (q (w 0x1ad650285b50b66 0x268c5a5812910c9 0x3fc50286b516e2 0xa0454f8a649113) (w 0x12dc5288521032a 0xe5c0284899853a 0x24c100847102c2 0x16c0c48321173e))) (q (q (w 0x5400481970622 0x3fc44c825301a6 0xf3c44483db07c6 0x20dc02e821503ca) (w 0x19411c883c9133 0x16f45b8817102ba 0x2dec192863b005a 0x16c5cf844f08e2)) (q (w 0xa8c06c80fb0012 0x27a456284b70622 0x1c1a454c2b301a6 0x134425d832d075e) (w 0xc445cf8471064a 0x18c4308876913aa 0xe7c25d44d18426 0x16c19586051183))))) (q (q (q (q (w 0x624268405f80be 0xa5414b819700be 0xacc06988a90a3a 0xf6c1f180ff1132) (w 0x8540f283cf1112 0x174285883700ba 0x27434c405f842a 0x84c0ae822d0c76)) (q (w 0x62419089d50ed2 0x94c0cb81530622 0x3fc5cb8b8f01b2 0x85441b805d03ca) (w 0xacc562409d80be 0x152c1ff840e82a7 0x2e6c4f48523096a 0x79407f809d0566))) (q (q (w 0x27602f821500ba 0x224c19388e310f5 0x79402f809d0936 0x84a02ec21500ba) (w 0x17e0c489d50e8e 0x6343e2831112f9 0x6240ae409d93aa 0x2a44978b910832)) (q (w 0xae40d582a101b2 0x17e02f8b908153 0x1e7c0f2c41902b9 0x36415c8191110a) (w 0x28c420488aa89a3 0xd040f2840e8a97 0x3ec268854b13ce 0x15720f2c2b901b2)))) (q (q (q (w 0x2e340e183419462 0x6240f2829f0542 0x2a605482b91722 0x17a0f2c1891721) (w 0x17e05482b901b2 0xd843b483ad0e0d 0x184410f81cd00a2 0x84c31d86310ba2)) (q (w 0x58c0af89d50126 0x8545c8832103ca 0x6640d481bd0012 0x17c14f82a104b6) (w 0x3fc02e80a90572 0x2e14395405d906e 0x223c34b405f8916 0x5c403686930d1e))) (q (q (w 0x17c31d85bd0b36 0x1bfc09487168127 0x1e6c0b685690153 0x122c31d86330b7a) (w 0x6244748a0505da 0x233c20c80930472 0x152c29389e71456 0x2e7411f8253032e)) (q (w 0x36410a85051102 0x1cfc04944d18a02 0x21844fa460581fe 0x281435a884b16de) (w 0x8fc30281890c67 0x3fc10a85051102 0x134402e8501106e 0x134606c883700ba)))))) (q (q (q (q (q (w 0x52302c0ff0e7d 0xfd451880d3173a 0xa8428281b51032 0x134414f825b04a6) (w 0x17441b80ff042a 0xfd607f8632802b 0x16e188805b02cd 0x166c16c81290e25)) (q (w 0x17e302805e89a3 0x17a268c1d509a1 0x2dd2319c8370e9a 0x239420a46b58312) (w 0xece1d983cb0792 0x5600a82bd0c65 0x1e7c24d84090a49 0xae40c888850356))) (q (q (w 0x57c02843c98a02 0x241da83b902c6 0x233c20781c711d2 0x8fc2a580930832) (w 0x64428081ef0792 0x3cc07d80d9042a 0x1a4c094868e8127 0xed60b8816d00da)) (q (w 0x24c02f863b0b7a 0x2e4402e883701b2 0x3fc00a82b903ca 0x105c1dc805080bf) (w 0x283c48e8a3106e2 0x57c31981910f3e 0x6f4004832102c6 0xa8412d81ab0352)))) (q (q (q (w 0x2e440f7805f053e 0x17407f82150a02 0x5600a82b90322 0x139c2de862f1055) (w 0x102424588450c76 0x18ba02ec0d90832 0x2431d88690b7a 0x281402e88cf16f6)) (q (w 0xc840e180f30602 0x13fc4a38a81112a 0x36454e890d0a02 0x9645c48153053e) (w 0x17e07d800880bb 0xbfc57182e70172 0x96402e8a79032e 0x29f425b849a8127))) (q (q (w 0x96414f8825057a 0x17a049c05d0126 0x29d4467405f81e6 0x70c53f829f0936) (w 0x24c15c88850356 0x5412c805d14f2 0x299200ac0ff042a 0x65411e818d061a)) (q (w 0x2de406386ba80bb 0x8b457086f10e1a 0x174140818911d2 0x141425886750aba) (w 0x66415e82151102 0x36400a80ff1452 0x210c1ba88408127 0x1a8c2de8b4a818f))))) (q (q (q (q (w 0x31c502848b0c76 0x2640c48009123a 0xaf410a850500ba 0x2e744558419032a) (w 0x9e445580fb0812 0x24c05d826504ea 0x24e06c801501fe 0xed20afc9d50f8d)) (q (w 0x1b5c39141638ece 0xf2e0c48b868793 0x85402e809d032d 0x66406c83cb01fe) (w 0x85414e88810a0a 0x1a74424869e813b 0x1d9c0b8806d0d36 0x2922a5c0d90c0a))) (q (q (w 0x1d3c1de83bb002e 0x241bd807f00ae 0x1cfc0cb86b50472 0x152c07980fb0796) (w 0x3fc04e82a50566 0x27604980d9002a 0x16cc3188b7d16f5 0x62428080ff1726)) (q (w 0x36407f821500ba 0x5405d82650126 0x21b41e4454b813a 0x16d42d987950c62) (w 0x43c223816d089e 0xdec1dd8051081a 0x3ec0048b8707ea 0x284051809f0312)))) (q (q (q (w 0x29942a581ef00ba 0xa6c1328531032a 0x364049809d0176 0x24e00a80ff042a) (w 0x27615e8a710ce9 0xa8404e84b11621 0x1c0204ec2bd053e 0x1b1204fc6f115ce)) (q (w 0x28637e87310062 0x30c27f8501136d 0x24c48982a3000a 0xf3410640a3802a) (w 0x1dec2198329032e 0x25c20b8413002e 0xa7c13280070186 0x1cac4248726802f))) (q (q (w 0x1ec5b18b5c812f 0x2df4245420d843a 0x8342e786370793 0x9d41908189045a) (w 0xacc02e829f047e 0x1da43a7420d842a 0x122c04b86c6879b 0x1b1c01986c487eb)) (q (w 0xfd404b86fd0e62 0xa941e680990312 0x14041068265053e 0x1401184150832) (w 0x28c0cc84ff036a 0x54049809d042a 0x30c494403381fe 0xf32051c9130546))))))) (q (q (q (q (q (q (w 0x54049809d0c0a 0x108c0c480a08a97 0x6640d88017041a 0x85414f82a1047e) (w 0x3fc00a8093013a 0xa8c05f80a28143 0x108c36340a39226 0x6243a68b7b07ea)) (q (w 0x24c04e80a1054a 0x14142a5801501fe 0xa8402e8a668143 0x25c394405d853e) (w 0x1742a5c2a5041b 0x3fc049809d0c0a 0x1760508215002a 0xc841168b590ea1))) (q (q (w 0x6d4002826504ea 0x85414f82a10332 0x1d3439f83f48c0b 0x17430282a50312) (w 0x24c04e80330142 0x1c1a019c01501fe 0xf043d0405d93ae 0x1cac383845b0b0e)) (q (w 0xf40b74093871e 0x17042cc85d1043e 0x212201ec0730d06 0xa8437f86fb054a) (w 0xf40b78199024a 0x37c2cc809300e6 0x1a0c3a7884b01b6 0x6fa01ec72900ba)))) (q (q (q (w 0x17633889130046 0x27620c8413082a 0x57a050c1931651 0x87a01ec03d01b2) (w 0x1a64036815f96b2 0xf428085c10ba2 0x28407f81e50cf6 0x540c98a3d0332)) (q (w 0x104a01ec0330572 0x1f1c06c81bf0ce2 0x70c467869d00da 0x64c10a8a3d0352) (w 0x79420c82b90142 0xcc01e84230572 0x256a019c01501fe 0x275c385403d865a))) (q (q (w 0x275c337874a83cb 0x94453c445b854a 0x2a0c54b8a248c0b 0x181425886748c5f) (w 0x28a4319c4ff057a 0x85406c815d0c5e 0xaf431982a08cdf 0x1a6c282866e8d37)) (q (w 0x2a5c4a2466f842a 0x1e9c0cb469b9506 0x1814351c69b0d3f 0x217c1fa46b5842a) (w 0x65c17f818905ce 0x1ad415282b3052e 0x13fc33780d902ba 0x26fa35ac0150066))))) (q (q (q (q (w 0x123c0c6863b0602 0x1a6c363c9d50ed2 0xa7c36bc2a10332 0x23d40e484ba8dff) (w 0xa540f08009067e 0x72617382e904ae 0x18ec2de816f021e 0x127c4ea8769091e)) (q (w 0x1d341fa44bb85fe 0xacc0cb84bb0312 0x13fc35a86ff054a 0x3fc00a80330cde) (w 0x18bc51444bb8a0a 0x19be34d88808c5f 0x18bc0f2845b042a 0x57407d81b501b2))) (q (q (w 0x12ec00a803301b2 0x2ddc44041e5842a 0x1b5c440445b857a 0x3fc22d854b042a) (w 0x85425d8033002a 0xd6439a41e583ca 0x94433a84cf064e 0xfd222dc2bd1102)) (q (w 0x18dc33782a50312 0x63a1fac45b0d06 0x2ba40fa82af0562 0x1cac3948197012e) (w 0xfd434c83c50c0a 0x140422d874f1096 0x5425d81e5042a 0x2de442540978066)))) (q (q (q (w 0x8ec190830113ae 0x36428281e582ba 0xabe15c81911576 0xac615c80d903c9) (w 0x212c06d80df0125 0x2401781e50e9e 0xa8414f81a904ae 0xcc04b82b90562)) (q (w 0x18c00980a48127 0x19c41bd836f0012 0xc0450284490896 0x1b434c823b0642) (w 0x178c3e3810f00ca 0xef415c819101b2 0x854425844f0e9e 0xb743d18a0480c7))) (q (q (w 0x95c00483210602 0xa8414f81a9037a 0x24c425844f00c6 0xcc04b82b9055e) (w 0x18c41e189fa80c7 0x15241fc82088127 0xaf42af82150c0a 0x54394841909fe)) (q (w 0x25e03184230066 0x1ca20f2c33b0829 0x5410a809708b6 0x25e03184230066) (w 0x82620c892f0e51 0x1c92157c4191471 0x15a4397871d0236 0x167443786730fc6)))))) (q (q (q (q (q (w 0x8fc52482af0a02 0xbb418082dd07f2 0xc8429385491452 0x1b64467855f0cf6) (w 0x1ca415c81930832 0x18c21180970412 0x2e3200ac0150066 0x1104596403387be)) (q (w 0xc3c3fa406382c2 0x3644eb409784ca 0x12ac53682a08413 0x14d456587a50962) (w 0x112402689b0855f 0x3641ef8b8f0cd6 0x122c227876501f6 0x6245c985b30c62))) (q (q (w 0xabc28280d902ba 0xc945a389cc8563 0x2e5c4708a310866 0x6ac25c84b7082a) (w 0xac414f82a104a6 0x292158c4ff055e 0x1241ee8817069a 0x148c11c8057009a)) (q (w 0x65c33580c7081e 0x26e41ef84b500be 0x1d9424540c781b2 0x6245c985b30c62) (w 0x4a4380434d82ba 0x5c40b6807b16ba 0x31c06c834c878b 0x141406c829702ba)))) (q (q (q (w 0xac415c82bd0566 0x12d44708432818f 0xf762098417069e 0x16c31d810f16a5) (w 0x1da40c689d5091e 0x1c0422b86ba80b7 0x16c0c48339164a 0xc4c2bc831f0422)) (q (w 0x2d244fe809e80b7 0x27542de86110e26 0x62431d86310ed2 0x16c22784730916) (w 0x10cc3a28325032e 0xa8c0d880090efa 0xf7c15c850509fe 0xf8c15983db01a6))) (q (q (w 0x230202dc2bd07ba 0x15d41d1832b066e 0x28c40cb83130aee 0xf6c02d82950a3a) (w 0xaf415c80c707ba 0x5407f82b10566 0x1d942b5850a80b7 0x2e4c2d986310916)) (q (w 0x36410a815d0312 0x31e18985a8813f 0x65c55888031069 0x26e44ec8535018e) (w 0x27b2063c50107be 0x29b43d2421192f6 0x1d9442542b18a6a 0xfd60b181890673))))) (q (q (q (q (w 0x126c58b80fb018e 0x27e06c809f0a02 0xf7c4dc84e50cd5 0x2d342708578818f) (w 0x13cc5a385788977 0x1024206835f0656 0xef425d852510e6 0x122c2478027089e)) (q (w 0x16cc2d28631020a 0x142c06383c50b6e 0x133406c80ff042a 0x6243a58b68818f) (w 0x148429389b902c6 0xa5c06385010936 0xa9415982bd0572 0x5407f80d9013e))) (q (q (w 0xc4c4a8409f80b6 0x1d944328712818f 0x6f4190831513ba 0xf3c51880c7032e) (w 0x8542858033171a 0x94c150805b002a 0x10ca019c09f053e 0x58e2098417069e)) (q (w 0x27641ef88e10a6a 0x14d450743c58936 0xc941c188108977 0xcf44c384330e8a) (w 0x10c405433d8006 0xecc03f80a500b2 0xc8418a818c8087 0x6d40e081bd0086)))) (q (q (q (w 0x238425d833d0012 0xcc280849b078a 0x85414f82a104b6 0x27c02d801501fe) (w 0x294c23183168067 0x105c56c8197069e 0x10e1ef89b70826 0xc4c27a81891679)) (q (w 0x261c2198325032e 0x1d5c00180231446 0x85428580430546 0x65c51880c68087) (w 0x27c07f83db0086 0x85428582b90566 0x16c01982bd002a 0x13d441884328087))) (q (q (w 0x104c20b8197069e 0x3fc10a850b0086 0xacc04f805b002a 0x10e01982b9057a) (w 0x166151833d0ead 0x2d2431d84d10df1 0x62422787670916 0x273a18bc3150aee)) (q (w 0x28c418b834f968e 0x58c1ef8059047e 0x10c280849b11c2 0xcc15982bd0572) (w 0x3fc10a805b013e 0x1df41504033802a 0x16e15e873e8087 0x16c20c87a50e7d)))))))) (q (q (q (q (q (q (q (w 0xce00a80ff0066 0x233c2af84b11639 0x3641e5815c813f 0x12c41a043178a0a) (w 0xc5c150829f172e 0x13ec1fb857a8683 0x26941f38195061e 0xece0618a3104ca)) (q (w 0xf160ca830f147d 0x65c00b80bf1749 0x10041fe83c504ca 0x104c0b1832907fe) (w 0x6c414f80a109fe 0x84453240178542 0x30c5188265061e 0x85414f8341002e))) (q (q (w 0x13fc18b803301fe 0x250c2bb4017802a 0x151c0cb83130683 0x12e405143c587b2) (w 0xd02051c3c5082e 0xecc151877d0f32 0x1c221a0c31309fe 0xd0420981630f32)) (q (w 0xae405181970626 0x3fc00b82b3057a 0x141418b80150066 0x1cfc20c809e802f) (w 0x5c07f805b01fe 0x29200bc033002a 0x2d942258045007e 0x22040e081bd0012)))) (q (q (q (w 0x113c1de8097053a 0x16cc318848b091e 0x5741a681891726 0x85406c80fb01e6) (w 0x19c44a18096807f 0x85401f829f171a 0x16e10a850b007f 0xc4c27a8545018d)) (q (w 0xae40cb850b013f 0x85402d82b3057a 0x2204002826480b7 0x150451e81c3036a) (w 0xaf4051c8cf0abe 0x85402d84190e7e 0x5c019801501fe 0xeec1b8891c80b7))) (q (q (w 0x1f1c1de800900ca 0x3ec079840b0e9e 0xce218bc0a301b2 0xb1c0de88e9062a) (w 0x99440c80bf036a 0x283c48e85411462 0x28c18b829f0542 0xdec0044317842a)) (q (w 0x178c087844b0683 0xd3606c80fb01e6 0xa7c04b867112c5 0x27e43794097869a) (w 0xca40c88826869b 0x105c0b181b5066a 0xa841d988190826 0x25c1fa80d9053e))))) (q (q (q (q (w 0x854280884b089e 0x264218bc0ff062e 0x3642f187c700ee 0x19944a783cf0826) (w 0x137c1c585dd0c0e 0x125432687e30ab2 0x1cb436f872310de 0xe2e2808b6f0e76)) (q (w 0x107421084230146 0x158c07f83170832 0x10243eb40a3842a 0x9c1638449081a) (w 0x3642f18105021e 0x151a013c6830b4e 0x15dc082c79914e6 0x9e01381970626))) (q (q (w 0x4145a6844f0aed 0x113c01383f501b2 0xa943a7884b077a 0xaf415c84cd0566) (w 0x108c1c540278146 0x9c20c841d0842 0x5c02d80a3057a 0x158c07f82150066)) (q (w 0x1a140b14017802a 0x36441281b10012 0x122c31d85bd02da 0x27c445b8a07089e) (w 0x43c10a84ff09c6 0x2a6412c82e70096 0x2a7400440278606 0x21140cb86710572)))) (q (q (q (w 0x142c5c484e7162e 0x2a6412c82e70096 0x247c00440338606 0xcc013841912ca) (w 0xb9c02580ff042a 0x9e1818a9904b2 0x16e45b80630011 0x7c442282070ce2)) (q (w 0x9c28085050936 0x96454c82e70096 0x5400b8303042a 0x57411d86a2804f) (w 0x85427f860501b2 0x16a412b83e680c7 0x18c55d829f172e 0xaf447482110a7e))) (q (q (w 0x2aa2031c4ff0606 0x23c414b8aa5020a 0x284427b820705ca 0x28e55c896f1546) (w 0x13fc302830300c6 0x58445b4063842a 0x634100820b060e 0x28a431783079506)) (q (w 0x23a449788cf0962 0x2ab447843178606 0x2a8c508820705ca 0x106418b8ab912de) (w 0x85427f860500c6 0x66436340638606 0xc5e14f82a1152e 0x8ec54b882d0d45)))))) (q (q (q (q (q (w 0xc5c06c815d01f6 0x85415e88e902bb 0x8ec5c543178606 0x8540ae8a108717) (w 0x854285876d02a6 0x241a0aec063062e 0x2a0c0c684b302c2 0x233c0e38881152e)) (q (w 0xc5e18182bd11d2 0xa7c15081bd1505 0x8240a983b39422 0x142c18b8b6b0eda) (w 0x854031815d0832 0x9c00a801701fe 0x2204351830680c7 0x57618188e9057a))) (q (q (w 0xe641dd80650f8d 0xccc45b84fb0bfa 0x63446784290816 0x5740c8823b038e) (w 0x1404302850501b2 0x22da0aec30311d2 0x82c0c680950666 0xa7c1d98a970b52)) (q (w 0xc0c15e88e902ba 0xc0c28086050146 0x5c07f8027042a 0x17ca00ac01500c6) (w 0x5436a401794ba 0x140424d82b0802b 0x2b7c24d8a7c804f 0x81c060805a80c7)))) (q (q (q (w 0x2b8c54c884505ce 0x1f3202dc30304b2 0x61c4ee86c3002e 0x5e39586f90e3e) (w 0x5c07fc0150d61 0x82c11e401789fe 0x1be401886c282bb 0x45c37942098e56)) (q (w 0x1b459043078d72 0x16d43ca87cc862f 0xf2e0c48686878b 0x99401582770219) (w 0x61c01588ee87eb 0x10541ed81ab066e 0x3b448f84130542 0x3fa211c4190d62))) (q (q (w 0x5c00a84230316 0xcdc06183f48847 0x29ec48f84150826 0x28420c86b101da) (w 0xcdc0c586b0866f 0x5e00a80170846 0x18ec2de89dd02dd 0x19ec51e4337891e)) (q (w 0x8c06181be87eb 0x29ec20a84130542 0x108e20c81bf81da 0x12c6076895f1719) (w 0xcda25cc18701fd 0x12e428089d50ed2 0x133601181b4866f 0x106407684150542))))) (q (q (q (q (w 0xf6c0e088ee89a3 0x134407684130542 0x85425c83370832 0xcda268c01701fe) (w 0x3fc10a84d10846 0x1dac4304337802e 0x624018c6a10062 0x1a9c35986830b32)) (q (w 0x28f2211c337002a 0x108a268c88114ce 0xf1219bc3370316 0xc63508031022a) (w 0x16642e883170795 0x75401886830b82 0x5435386b30d5e 0xcde0c38031866e))) (q (q (w 0x854440823f0411 0x290a00bc017066e 0x5c0c981910632 0x46a00bc3370062) (w 0xc6393871f1516 0x1b52081c42d0205 0xaec3584017802e 0x5e00a80170413)) (q (w 0x2d9a19bc1870d61 0x1ca415d87a50976 0xaec3ce43c589fe 0xc5c0c5869c8797) (w 0x17c42f9842b0b32 0x1b7c53d823f05b2 0x1b1408a8215078a 0x12e415d83cb0dfa)))) (q (q (q (w 0xd3a18bc01701fe 0x6ac1ed8a3107be 0x29ec15a82a1172e 0x21d215ac2bb01da) (w 0x6640ea821f02d6 0xa7c1508b45047e 0x170406c85990ba2 0xad21e2cb870d06)) (q (w 0xad600b80ff0972 0x2e341ef818b16bd 0x12e428082bb01da 0xad418b854d01fe) (w 0x27745ac8874856b 0xad453d823f0df2 0xad607f82bb0972 0xc5e43083530d79))) (q (q (w 0xf121e5c5ad0e21 0x3fc15d84b90a0a 0x106401f43c589fe 0x201c16c403f837e) (w 0xc5c0ea816b01b2 0xf4c37944239592 0xf2c21186b90df6 0x17042cd86830b32)) (q (w 0xf161e286f88797 0xf1407f82bb007d 0x5c2808215056a 0xf4e20c8942807f) (w 0xf2c28581bf012e 0xaec25c8017042a 0xad41e2803f01fe 0xfe15d8102802f))))))) (q (q (q (q (q (q (w 0xf2200bc0170da9 0x1ca204bc59d0c62 0x1ca201fc0ff007e 0xa7c0e18109119e) (w 0x85412c890d128e 0x5c07f82bb007e 0x64c33d8a408207 0x5c15d821508b6)) (q (w 0xfc07f81030e52 0xa7407d89b0807f 0x106407680428207 0x3fc15d8187012e) (w 0x5c44b80fe837f 0x5bc0368698856b 0x1a6c100882f021e 0x1a0c2cc8197128a))) (q (q (w 0xaec10a888104a2 0xf160df801701fe 0xb7433c83fb1491 0x4341908769016a) (w 0xa840e081bd0316 0x25c20c80ed053e 0x5c07f82bb030e 0x3fa05ac501078a)) (q (w 0xc438c41c181da 0x70414f823f0063 0x21bc3f180ff0576 0xfc0df82b5016a) (w 0x2d63bf821a807f 0x2a0425b88e70d3d 0x6fe5088259121a 0x21f20e0c16111e1)))) (q (q (q (w 0x80445b88f1089e 0x8f40ae876913aa 0xfc50882150a0a 0xd5c1ce42b5802e) (w 0x23c44f284b086af 0x8f40ae8201116e 0x284410a81bf056a 0x6fe00b803f01fe)) (q (w 0x3fc0c880ed0765 0x3fe01f8017037e 0x2d403d85010d51 0xb9c30281cd021e) (w 0x8ec54b8197159a 0x8b407f818b0472 0xc0c00a82151422 0x54104803f002e))) (q (q (w 0x4241d940158daa 0x1dd200bc2bb119e 0x6d4001801b02a2 0x3e45c682a107be) (w 0x3bc501403f916a 0x298a05ac265000e 0x1d3c07fca6108c2 0x11844fa41519096)) (q (w 0x18c40a88b730b46 0x5f400a41bf8b3a 0x106407c80428413 0x82400a850502a2) (w 0xfc3f482a08087 0x140407a825301f2 0x82410a8043002a 0x54610a850a807f))))) (q (q (q (q (w 0x28c440c87e90369 0x54407c82a1141e 0x85410480f504a6 0xfe01f80150086) (w 0x2be215ac8710d85 0xf3c1ef89f70c5a 0xad420c89f50826 0xfc07c872b0df2)) (q (w 0x85410480f5047e 0xc8201fc0150086 0xfd407a8b5b04ea 0x25e39f809681eb) (w 0xfc104804301ea 0x5201fc015042a 0x540c0803f0306 0x1b043fb86ba807f))) (q (q (w 0x50456c40438d7a 0x58c24888e281eb 0x6fa104c3df152a 0x22c28541bf8a02) (w 0x540be8096856b 0x25e01f82bd0576 0xe7634e80710e15 0xd721e2c397149d)) (q (w 0x12041d541cb8396 0xeae23d8af886bb 0x27a1e4c47f10c1 0xadc538409f832a) (w 0xfee05d8a768797 0x2b82211c19312b1 0x11f4435445b890a 0x12462c187ee88fb)))) (q (q (q (w 0x22fa23fc47f11f5 0x11ec39044b18b06 0x121624289d6896f 0x11f225cca9105d1) (w 0x120450e447d8b0a 0x11ee23d84b089c7 0xd8a0f6c4f303d9 0xf0c1d643638902)) (q (w 0x2514100882e8903 0xc601887288963 0x95c272c0870011 0x6ac14f801b0a16) (w 0x944150882f032e 0x95c00d8009008e 0x14763ba80f9053e 0x5dc0a1880d1489))) (q (q (w 0x112c4d2454581f2 0x241c49284fd0746 0x11c02481810a3a 0x15143ba801b0012) (w 0x3e4150829f04ae 0x124319867a8093 0x3e414f82a104a2 0x72415a80088093)) (q (w 0xb9c457804704ae 0x11e3ba80f905d2 0x65a0e4c215093e 0x269415182e100c2) (w 0x50c09f813b0a8a 0x60c0be80f90392 0xc7c15982b90302 0xaf40df831b057a)))))) (q (q (q (q (w 0x5f40c181810092 0x12604b8015042a 0x18c17381b10f59 0x54c15e82ff15c6) (w 0x12412c8825053e 0x12600a809701f2 0x2ae2030c207032d 0xde41e6406396b6)) (q (w 0xce4425844f0896 0x6fe2828768812f 0x7261878b5b14c9 0x126a15ac7fd0e3d) (w 0x8040f8433989c2 0x13f64f28aa6879b 0x15dc19083a3008e 0x4140318aa3093e))) (q (q (w 0x11e18181c901f2 0x240d8833d0a15 0x12c4f881430276 0x9644128a9905ce) (w 0x60c07c8303008e 0x201c15a40478302 0x113c2bb82ed0636 0x3e4082884b0df2)) (q (w 0x12402381830392 0x280a031c215002a 0x1c05f80c310c6 0x1e445bd410584ca) (w 0xad64fb84570756 0x2454082877d0545 0x106420a841300ba 0x60c0e480f900c6)))) (q (q (q (w 0x85400a8049008e 0x5ec087874880bb 0xa8419e8009010e 0x146c4e782ed0636) (w 0xf7c1f18059047e 0x1be428588e102c6 0x6040be80f90936 0x17410a8015008e)) (q (w 0x6ac1a740598092 0x72414f82a10a36 0xf741ed83df042a 0x10c23987fa80c7) (w 0x1c4c21983ab064a 0x273c2fd82a30efa 0x189432580630636 0x1da44cc848f0c62))) (q (q (w 0x14141e783df07b6 0x5f407c805907ba 0x5402381810306 0x10e024805d042a) (w 0x104c1e783df0569 0x10c20c89f516de 0x12410a804700ba 0x540c0817d01f2)) (q (w 0x2aac56283b28087 0xae407789ca80b3 0x1640be8197012e 0x5407c81830392) (w 0x124021809f042a 0x10c27f8059013a 0x5407c81830392 0x2ec2150092)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(8,827042477460491789297842208840),(10,824245601818099759),(11,76473745614111932826353817),(13,101167351849095),(16,14497235079),(19,76473745663675169838137495),(24,111834936590392112474538034),(25,76473524244186294685982894),(30,10067009607),(31,76169189653280003300507695),(33,9150639003486646943791),(35,76473708729630984662007967),(36,1135007720002011183),(41,34456525915544701768908806),(44,76473708734134584289427606),(45,76473524226161450547519646),(46,9150675032283665907759),(47,12282159242),(48,130304208887976),(65,936862535503716487),(70,986391134476787871),(73,13023824697839591759886),(74,1121529362753642697),(79,1139547061408850093),(80,8929264565456276480169),(81,626472622208496603462660186292),(84,9298140900131283918875),(90,329427562573343697744939493296927128289414),(99,139104597401773),(100,85837127803408787347546131),(106,113810124980367),(122,1094495116645810315),(127,9298086840444423741521),(129,828762947891421322),(136,1841989291971141638),(137,15089576277628300705802),(141,13651113095330943262770),(149,25087350714439489479065606),(151,95),(166,981886983952629915),(167,1292563883072208918),(168,128658297176111),(169,12416639148),(174,1067450430144184464),(175,11142887365091109683214),(177,1117009269914534038),(188,138553297944735),(199,222104838832168),(217,75264192600716640591093934),(223,15503327313),(224,1139532214310355101),(228,1139511323186806928),(229,128103306305670),(232,32340684347767820887670790),(235,113643749955256794804297784),(237,17531121683048928624328710),(242,127008090218646),(246,626468692609219500911581560987),(249,579413066993516285054074077322),(255,846779546028187787),(257,986391134678106271),(260,74962366992193150830952583),(262,9298276038904417812536),(264,1139544861848338609),(265,7140032177226632345236223594332254),(291,17833685210871661313736710),(293,14757656497436332810258),(295,6899906535768945041547),(312,127243722429311588778786836),(332,1139547610493149365),(343,9335174031210414801079),(344,9335174031210079256727),(346,5030577369506646626164851364814877),(352,12416549017),(354,1139547609419391129),(355,1139531116141191322),(367,9335110971468977643707),(376,2596457942689168883803926728884255),(378,1751930493697449994),(387,8043618171433854951451),(395,86446239585475346231975958),(401,216059672625224),(409,139103053611165),(411,1286168),(412,15906685155),(416,986402131471908998),(422,981886983817895994),(425,1288079525166702614),(427,9335174027360647741624),(430,12322906976431257542726),(433,856689267197407851383156326406),(436,8634067138824709456076),(448,8634062630277010899082),(453,69520134538887693547716753),(456,57491423245152963830706379065936527378),(457,28411490944058791454490638),(458,119311240405195),(462,9150512881256066572303),(463,15638012054),(469,1558295504352665629),(473,9334894775594703487126),(474,708167595791243879978815971350),(475,8080606234080112173199),(482,128657693171867),(484,1288061931101593622),(485,1121523862846480534),(486,1053939631262097546),(489,121510598541406),(491,4206235996809310306322),(504,7627107077052457967525339045756980),(505,3948013102772724670478),(506,623997044361362731071933178036),(509,103366643605651),(520,118761349890119),(529,1135044011537260713),(531,14564294809),(533,3481903),(535,136903761952921),(536,14832836817),(557,2914801762269296582678),(561,139103053766856),(570,138553297944732),(571,133605361385622),(573,68727262109756),(574,193522167308361),(575,4722780858017908998166),(576,12322848423038628798478),(577,1288079525166702606),(578,576504186167091222),(584,1711436585663037469),(588,222109000056931),(595,1612416766616059942),(600,102816686645402),(601,1139539913106481325),(603,4722776358816328163350),(604,66800641758581733673123996),(605,9335174031210347692199),(607,36573880323514957748928556),(608,13208413748962376736809),(610,297140369993872321539377389615),(614,1035937327380496551),(616,599232499111769452597506064552),(618,517286689427102108695301729244003095109658),(625,12765628834750780792858),(626,932332543839166598),(636,465521978879489530049099808910),(638,1089992619550007446),(647,1878064824006098994),(661,1693419988129865753),(664,103916131229862),(668,1121529913448792245),(673,1121515068766748853),(674,73146911993219184143327378),(684,13355929156955920621615),(690,4722929496601989464156),(696,134706416558269),(702,136905573990589),(703,28455207006),(704,4612231017210527318076),(707,213856219643910),(708,2941243),(709,216055242899462),(710,1094478076094881946),(711,213308745809960),(712,222652312666118),(713,224851335921670),(714,4722789852024635015190),(715,2547999),(716,3514655),(717,3547451),(718,27717009502),(719,147885521977350),(720,3514641),(721,1135043455740772441),(722,3449113),(727,3514653),(728,76473745605120677899600041),(729,3383583),(732,2744607),(733,136905573728409),(734,3547423),(735,218256548134952),(736,28992077918),(737,218258695880776),(739,12081045679),(742,4722789847075960176654),(744,3547439),(747,1089990971155439762),(749,3350835),(750,222656742391880),(751,136901614207144),(753,576512431430516758),(756,3547447),(757,3383611),(758,32340979549720044529565710),(762,4464634533977390506009),(767,3099395317538511470598),(768,8389353560),(769,127006948868234),(770,1053945129424298158),(771,224306009833544),(774,55497418992198156086805039802011418694),(776,3383631),(777,2842959),(779,3481935),(780,3514703),(783,3187027),(786,3383643),(787,2842911),(788,492728548786953075409384194062),(789,3514715),(794,38690090862203211298308152),(795,3514721),(796,837771247530205330),(798,8195009592078595304595239553302568),(800,287236849347309189185243791398),(801,3449191),(802,3481959),(806,3416427),(807,3481963),(808,2974031),(810,23287824478),(811,11585073225236054728730),(812,990912328639144083),(813,3449203),(819,4722848418613416312911),(822,1053937981860438171),(824,1035943925054292115),(827,539798683541831705747122258066),(828,70375053164624),(830,932332544376094859),(831,28186771550),(832,8633918497494601515146),(833,28723642462),(834,1053958323832209555),(877,6715398548333900587023),(909,9150620988537844391975),(921,133605361385670),(923,2548015),(924,2941231),(926,10201538649),(927,16644243545),(928,6420237140058287759494),(929,3449209),(932,4722789854223926706202),(933,4722911482202540408888),(935,70375053131856),(936,4722789847626051567654),(937,3099395317540793450536),(938,38689869460746878073749542),(940,4722911475605470642232),(941,1058466873409683663),(942,133605428519114),(943,116562259992721),(944,133605830647955),(945,11142297321521979711530),(946,14631010397),(947,19261292638),(948,13825605713),(951,92919940562998),(952,11142315338119512449038),(953,1094477525801844870),(954,100615985512590),(955,623996742240606324399093170361),(956,14027399318),(960,1288059732078305294),(961,837771247731761298),(962,139104596893867),(963,136904768422041),(964,1139547611231568050),(965,232756908816962640674497576974),(966,3449143),(967,1292603468108496976),(969,232760536037143348928926007322),(970,3416379),(971,38689426680315922522431502),(972,1117027414004408500),(976,213310893555784),(977,990912328437547147),(978,1139547611231617208),(979,102816686686381),(980,139100771729562),(981,986391133402873998),(983,102815008776326),(984,18136064262251954405949466),(985,18136064257745605194104854),(986,1139547611231699122),(987,2892111),(988,13023824698389683552270),(989,3416411),(990,1139547611231748312),(991,4422065477593258662771390460035211),(992,990912328639307915),(993,8633787858466026315806),(994,28411527860064937010446350),(995,576512431430483982),(996,2031745),(997,102816619602090),(998,94905289007684416478355482),(999,1116994424628682904),(1000,11437499272096421175334),(1001,1418697662014439474),(1002,8486484158686758821927),(1004,1035943376841785487),(1005,87421510336535),(1006,102816753819802),(1007,1859759),(1008,1918659564040838266886),(1009,3416435),(1010,11142315338119445266446),(1011,1135028616293875868),(1013,990912328639144095),(1014,13208332681418425950255),(1016,1666466560019808306),(1017,139102985822269),(1020,8633913996085943459883),(1022,38689574254271261716135983),(1023,13825089553),(1024,104576031423286146071412815),(1025,136355885326525),(1026,139104597278907),(1028,133605361270938),(1031,121510599164104),(1033,5111768925175640055365918715527320),(1034,120407194755214),(1036,115462613680263),(1037,9298280542513307254996),(1038,1121530463070650568),(1039,1058466323049431179),(1040,121510532128966),(1041,4722762843069643702289),(1042,1094477526070509718),(1044,7261870236196289693586831184281622),(1047,102815948423322),(1049,1139539913039519898),(1052,136905573867689),(1053,136905573990569),(1054,8154384215269987958920),(1055,1135026962529230864),(1057,120410617782426),(1059,104576031414278396255133725),(1060,4612231017210527285304),(1061,70375053164632),(1062,4722789871818260496410),(1063,977397129965658290),(1064,68725584314442),(1065,28411823044005510452027406),(1066,2535566148037980298538850506194958),(1067,986391685037965471),(1068,7505387856700126030729720984199195),(1069,134702725243050),(1070,4722762843619399516182),(1072,10551960980964509982742),(1075,9335174031210079281335),(1078,12987084355170590228505),(1079,27918336094),(1080,576529478089113629),(1082,4722789853673566847002),(1083,981897974504890385),(1084,1139544861848600780),(1085,1035946675645563080),(1087,1121523865061089449),(1088,8486331036855090659496),(1089,37481017459623294560436276),(1090,100617260703910),(1091,136901479940246),(1093,1139547611231781084),(1094,12765561280205473407007),(1095,94904624852840169098043423),(1096,1058466873409683661),(1101,41875611072180672064354627844033462424),(1102,986403780672577675),(1103,11811659833),(1104,102816283861146),(1105,127008090243279),(1106,4722789864667407892497),(1107,1288072926217846801),(1109,136905573990583),(1110,104576695564619044209549341),(1112,134156726722611),(1113,65893320073950822701056135),(1115,139104060407995),(1116,828762948696940713),(1117,120960976576539),(1118,9187577553474836431016),(1121,73146948904731627220058258),(1122,14497136663),(1123,66526762467408),(1124,76473708734147778764562586),(1125,120960977551387),(1126,14496743507),(1127,136904768684215),(1128,12765709898993713274909),(1129,102816485294234),(1130,73146911988722182323912850),(1131,14094090311),(1132,1765467133854670854),(1133,14497136723),(1134,139104060407965),(1135,1089990971088339142),(1136,139104530219221),(1139,1139544311555596466),(1140,136901815623856),(1141,127008090243273),(1142,1058466873409224843),(1144,139100771664026),(1145,76473524199153047258488986),(1146,127008089751687),(1147,1089975025887764626),(1148,8929066404872709161106),(1150,1396214294534086678),(1152,1058449279075721355),(1153,13355924648408021327914),(1154,70729097265498520244568235),(1155,129205167038618),(1156,14496194583),(1157,1666466566462398514),(1158,1094477526137757862),(1159,121510733349021),(1160,118760544657543),(1162,8929264565456209174663),(1163,136904701452438),(1164,136905573728345),(1165,827009234103651465859982557263),(1166,16711885004),(1168,136904768684185),(1169,8929070911221921120426),(1170,1090000867967975594),(1171,4722888963654916227154),(1172,1040451924539949206),(1173,698128317295091734),(1174,1121523315305275561),(1175,136904701575337),(1176,76171514204267913521299656),(1177,7600878300365559554063),(1178,9335174031210750632136),(1179,10551960978765486702617),(1180,130306826453197),(1181,1139547611231641817),(1182,626472924476854018960980017339),(1183,986403230916870298),(1184,1094478076094898330),(1186,102816686669997),(1189,9335174031210347692209),(1190,1139547610359202005),(1193,986399382491603098),(1194,1089990971088298185),(1195,40213812364024743892296834088684355718),(1198,995415378108162204),(1200,121510599155912),(1203,136905506963669),(1204,133605159518355),(1205,851282596369686674),(1206,127007485812883),(1207,76473708765685620539818156),(1208,1094493470600011923),(1209,8965964399367460831366),(1210,1139547609419415733),(1211,9335174031760506552529),(1212,4722789854223926640666),(1214,12617973809),(1215,136905574121644),(1216,11437499272096421175318),(1217,104575551798932480008347677),(1218,116008611299462),(1219,118760544723082),(1220,6973711533054328791094),(1221,1058448728716075162),(1222,1058448728715903115),(1223,87421510377614),(1224,1842004685268148230),(1225,1824007878944710662),(1226,986391685037899933),(1227,120960977551507),(1229,1094478076094660755),(1230,1121529913046163637),(1231,103366643761299),(1232,94905289007702009469853725),(1235,1139531116342476954),(1236,1103514961828012178),(1237,7600842272124269838470),(1238,96217939001479),(1239,8929206030203710750855),(1240,98416425255046),(1241,8966135548799832473746),(1242,118759269515411),(1243,1035943376841785478),(1244,133605831172274),(1245,133605831172277),(1246,8966135553747634798738),(1248,8929066404873044705419),(1249,102816216858778),(1250,115462613680271),(1251,10671546506),(1252,127007821758663),(1255,9335151499467107565724),(1256,9335174031210683580598),(1257,139104597409979),(1258,927828394320977935),(1260,134156727894235),(1261,7600896314770914394139),(1262,102265185861659),(1263,12987084357369613451293),(1264,990912328639283375),(1265,846779545692659851),(1266,133055739748507),(1267,136903292166328),(1269,76473487157030168680571050),(1270,1139544861848338604),(1271,1139544861848338603),(1273,134156727500975),(1274,1116978479696125980),(1275,1117012564556595289),(1276,837755298839748666),(1279,8966153560996902494342),(1280,6604650535400697315462),(1281,510085402036187522577743298694),(1282,138553096110173),(1283,1139547611231781052),(1284,8486321992267675230262),(1285,7969939295830436675730),(1286,128108541452455),(1287,1121530463070388391),(1288,139100771778736),(1289,7490215850328657715346),(1290,1139547610761617589),(1291,136905506881717),(1292,1139547607473193129),(1293,38689611206327097360867375),(1295,599232500292505204447992463560),(1296,133605830836371),(1298,1121499123834814637),(1299,16913465473),(1300,136901480038566),(1301,128106997809320),(1302,101167352037535),(1303,1089987120784113843),(1304,134704335896755),(1305,128108541386920),(1306,118761349963931),(1307,1103483076057931942),(1308,1049465171511754958),(1309,139100570378413),(1310,8929061902373466046630),(1315,9150427333757626589336),(1316,1135022565288525917),(1317,12081045649),(1318,10551960991960700018710),(1320,9298276039463032750258),(1322,87421509361679),(1323,13208386729564038815782),(1324,9150431837357253959832),(1325,1932114615195107416),(1327,139100503318704),(1329,927827294809628700),(1330,103366375415984),(1333,9187577528183787217063),(1335,9187577528183787217046),(1341,101167352135833),(1342,76171477315281164759933111),(1345,842273747646120104),(1346,6899906538517992636583),(1347,102816686661805),(1348,1135041812513841332),(1349,138554706436213),(1350,103366442475691),(1351,136901815558313),(1353,623997044472097262901458043080),(1354,133605361385607),(1355,842273747646161041),(1356,1094478076094898346),(1357,101167352135827),(1360,1121531011484033174),(1361,9335169527061367193780),(1362,76473708765672976156090523),(1363,121510129402006),(1367,626472622319213121990771024044),(1369,1139538811380236457),(1370,1121526611894001837),(1371,102816686727315),(1372,76473708765685620539818161),(1373,8523238036351483216022),(1374,136901614297260),(1375,9334894775044209442970),(1376,133605361016971),(1377,846779546028318867),(1378,101717107966124),(1379,8486430115490425069607),(1380,86446239585475346231975950),(1381,1139547611231748280),(1382,139100771729578),(1383,66526762434640),(1384,711654509138894875),(1385,6862891406993494630427),(1386,1630433370859986986),(1387,120410617364630),(1388,133605360877718),(1389,86441664356074460052430873),(1390,1139544311555645621),(1394,1099011913835569335),(1397,224308761436232),(1398,11289920815357093109783),(1399,264947581558443103175456276494),(1400,1914089222441812010),(1401,1751932692720738310),(1402,7261402250730260869058943500255270),(1403,921139219441970303187357696050),(1405,1139544860841803964),(1406,1139547611231649980),(1407,14314948153214964662301),(1408,576512435457490973),(1409,13356465085861937504303),(1410,11437526291494759424041),(1411,6288294709540321106910483858055195),(1412,1823983689688825871),(1413,1089998668676251814),(1414,1292559484488859662),(1415,11585037196439035723823),(1416,76171514204267911373545639),(1417,9335174031207529119901),(1418,76473745605103084304244904),(1419,1139544311555612853),(1420,10551947481162623344671),(1421,73146875104243433854066857),(1423,6125886919503658430242193880244238),(1425,119857236664347),(1427,4722789871266356781078),(1429,576512435457466394),(1431,134702188298408),(1432,6863008500583537827867),(1433,120407060603014),(1434,9335147005211651268781),(1435,38689869402176441069002778),(1436,1121524414548639913),(1439,98967926169768),(1440,108203104088588605979025455),(1441,76473708765685620472709292),(1445,5801308950768048777652101677006895),(1446,16980091048),(1447,1139547610560651453),(1448,139104597393589),(1451,2064513),(1452,128655343083563),(1453,99517682008208),(1462,10552519497140513660959),(1463,1116994972370542650),(1465,871584748658467005222938722396),(1468,1135020366264770638),(1469,12987624804170586636380),(1470,16912711773),(1472,1116976279062298716),(1473,113261577347153),(1475,4178636939805184104236678524428310),(1478,8486448143090188738710),(1482,127007687237782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539286,get4 s2539286 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539286 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e38983ab0d85 0x25e1ef8209136d 0x2763ec88b3136d 0x123c318862500c5) (w 0x2dba031c7690df2 0xf3c03189f5056a 0x16402e8097013a 0x724021850109fe)) (q (w 0x5f407c8049042a 0x10e00a81810306 0x16614f8a2f1719 0xecc12b85450961) (w 0x17607c82a1053e 0x30c3ba89c51405 0x9940028007017e 0x3e415e829f00ba))) (q (q (w 0x12ea031c1830392 0xaf41508063055e 0x3e402482150086 0x4e44504043802a) (w 0x23c41038b428093 0x284a031c3031546 0x1494224844704b6 0x2761808994812f)) (q (w 0xb8c077c2570011 0x13e404281770112 0x4125408583ba 0x8261a986d4820b) (w 0x65a125c0430db9 0xa841288257834e 0x65a132ca87053e 0xae418f831b010a)))) (q (q (q (w 0x21607c82650566 0x8d40cb42a38496 0xbf449582e2846b 0xa7406c82210daa) (w 0x2a1c11a8251053e 0x79c03e822a8443 0x3ec07981a70012 0x2a1c0c68265032e)) (q (w 0x884190830105fa 0x832110c2a30496 0x88611082a50e7a 0x1ca2132c32d1189) (w 0x1f2c52842218442 0x29f412c890d044e 0x92c281849b0442 0x92c54382568443))) (q (q (w 0x29ec07682a104a2 0x92a110c2210576 0x1f8c01842578a06 0xcc2151c23f10de) (w 0x264425283450c16 0x12543aa88a500d2 0x1c7c38c86990df2 0x1f1c33f86430e4e)) (q (w 0x3e40cc86d50bc6 0xa8c14f829d01b2 0x1a6110824b046e 0xa741f5819915e9) (w 0x125411f8245124e 0x16042b384ef09e2 0x2a2c38f80310df2 0x1f8c32187190e4e))))) (q (q (q (q (w 0x1674437867f0ce6 0xc84395872905da 0x832034c0690442 0x1a415d82a50e7e) (w 0x36407c820880d3 0x94c4dd829f0e26 0x92c37c849b0b8e 0x1da2104c5c10b7a)) (q (w 0x1cfc33c818b0a12 0xfc43884610dba 0x1c4a01fc6c30e56 0x2b3c3ff86011026) (w 0xc3439f8699032e 0x61c0c4817d0622 0x1cac1048321007e 0x1dda01fc0690442))) (q (q (w 0x8264ec83df0a12 0x268411f89b90e25 0x25e2106c2f70ffa 0x1c4c22c811f09aa) (w 0xbdc10686dd0412 0x17042cd871f0e56 0x21bc3dd859d0ce6 0x180444d87128413)) (q (w 0x5f439f874f0ed2 0x82436181890e56 0xfc15d82b90df2 0x1ca403482210936) (w 0x1a628186dc807f 0x189416a88b11305 0x64c58d42098bd6 0xc441198320841b)))) (q (q (q (w 0xfe12b803e8443 0x92a050c2b90141 0xfe01f82578a0e 0x2332151c8eb0655) (w 0xae410642af8832 0xc0c30280a2841b 0x63448080088147 0x3b407d80f30716)) (q (w 0xc0c18f805d0766 0x17601f80a3013e 0x1745088a651589 0xfc18180a3013e) (w 0x7c4023805a80bb 0xb9c02585010936 0x17412c8a990066 0x1f2a019c03f0606))) (q (q (w 0x11e1818ab90446 0x13e414b8aa50fb1 0x2a8c0318061159a 0x11c5088a650572) (w 0xcc28183030a12 0x22140cb4047807e 0x126c473822703ba 0x11c28182591532)) (q (w 0xce01f83030066 0x27b2023c8b91101 0xacc52f8225146e 0x14b425f405b861e) (w 0xa943ac874b03ae 0x65a02ec1f51476 0x19a41c7805d00b6 0x1c9c2ce884b0e9e)))))) (q (q (q (q (q (w 0xcc10687290e32 0x16e01f824b0a06 0x60c3b283df012d 0x1d3c22787690312) (w 0xcc02d85091096 0xce12585030936 0x1d540cb8b170e4d 0xa841968199034e)) (q (w 0x3b415d84151476 0x126c38c871f0e7e 0x92c28180330832 0xfe12b8033807e) (w 0x254a02dc1dd032d 0xc2455f405d826e 0x78455f406385d2 0xb1c195406380c6))) (q (q (w 0x2c9c3804097866a 0xf6c291409f8de2 0x75e23584488147 0x1a4a125c4570d7d) (w 0x3cc56c425790ee 0xaee00289ae856b 0x28a163c1410cf9 0x96c51040a38a76)) (q (w 0xc461ba844684b7 0xda219ec3e10cb1 0x2a4c40e43118622 0xda60788968869f) (w 0x1cca1c5c14111d9 0x1f34370438f9392 0x2bf21eec6e90d6e 0x5ea1f5c5350afa)))) (q (q (q (w 0x1672045c0f70116 0x6420a44bf825e 0x1bc349401d803a 0x14760978b270f8e) (w 0x1b3c36686670da5 0x4bc28e809e8a5b 0x4bc0948438813f 0xd4c2a2c6270a3b)) (q (w 0x152632a851c8a8f 0xfa1e9c12f07a5 0xc9c238454b825e 0x24c2464471864a) (w 0x24e09783c300e2 0x17322b3c3670f25 0x229a2b4c12f0342 0x15ae09783c30f1e))) (q (q (w 0x2c622bdc3d70a39 0x147429645458a8a 0x16a61f1825e8b4f 0x2dea2d6c17d0da9) (w 0x2d642b345cd825e 0x159e09782cf0e3e 0x147a2f5c0bb0c71 0x1c7a2fdc55b095a)) (q (w 0x16d43dd870709c6 0x1b544ea81290906 0x113c28386dd0312 0x17f60bc84ff08ea) (w 0x147c29082c30b51 0x18b6455860b8abe 0x14b609785490a59 0x4bc2a4c5490d99))))) (q (q (q (q (w 0x18bc2a286d48c5f 0xf3c29685030dba 0x5e42fe847110f6 0x103a0bcc583089e) (w 0x4bc33c452d8bf6 0x1cac0bc87128a8b 0x17ee40086d282f3 0x56097801500d1)) (q (w 0xf4a2fec12f1095 0x1b020bcc17916ae 0xf4e09786671306 0xda420980f91365) (w 0x21bc3dd83d286d3 0x21b435743d3825e 0x1a0c33386370e46 0x27dc425462f825e))) (q (q (w 0x47c3614633825e 0x4bc43787bb09c6 0x1c041d586ba8c73 0x26cc05d85248c97) (w 0x3b424d86598826 0x169c1e784130546 0x1a0c3dd863716f6 0x19ae09782cf10de)) (q (w 0x17ee097851d0bf5 0x11b4237844f0cd5 0x19542fd466b82f2 0xf5c05688608bf7) (w 0x19be09786bb0d9a 0x138c1d48ac90da5 0x2cac1a383e90cde 0x169c21d848d0916)))) (q (q (q (w 0x1a0c3dd85990c6e 0x169e0978ad110de 0x53e097814f02d9 0x1b0a337c32512b9) (w 0x4bc341862b1306 0x2d2c2c287668ceb 0x19ee09782cf0e2a 0x169e33d850d0b4d)) (q (w 0xda620784b506d1 0x4bc3e487690cf1 0x169a33ec44f0306 0x16a44f945a7889e) (w 0x169c36e850710f6 0xb3c3e4803f0cfa 0x169e097817916a2 0x126c4f985a90a3d))) (q (q (w 0xa8c24d45a98a0e 0xc9c192851f0547 0x169e33785a68cfb 0x169c3e4817d0cd5) (w 0x19ac50d87108cd7 0x97c36e85210926 0x2d443e4803f0b52 0x13b4199867d07c6)) (q (w 0x5e42d383150aea 0x21ea249c12f059e 0x1954325436986d2 0x18bc31945a7825e) (w 0xda41e785a70302 0x19bc167844f0f92 0x4bc5c386cc86d3 0x1b4c1e486c08c5f))))))) (q (q (q (q (q (q (w 0x4bc34186390b32 0x19ec3e482cf0c5e 0x21ec06c85070dba 0x1f241e9462f8826) (w 0x18bc1e785a70e26 0xda61b4844f0f92 0xda2151c2a30cb1 0x152438043698cde)) (q (w 0x1f242fd43d3825e 0x1f241e98713025e 0x113c15183cf02fa 0xda4237853b059e) (w 0xfa151c49302f2 0x4bc151803f8f92 0x1c4c3e486748547 0x19bc27f887b079e))) (q (q (w 0x1c1a1b4c2a3089e 0x4a40b983d380f6 0x4bc34185990daa 0x104c06c817d0e26) (w 0x140c1b487c90dba 0x147436a41738546 0x4bc3e486830c56 0x5cc1e7817d0e26)) (q (w 0xcaa0b9c44f06d2 0xe8c26384ad1042 0x2d340638a070936 0x20ec31682c3032e) (w 0x5cc29a87a50ab6 0x17f20b9c179059e 0x5cc20c844f0f92 0x1c542c286328547)))) (q (q (q (w 0x82608f820886d3 0x159a245c12f0915 0x124e38386c3023e 0xaf424d82b114dd) (w 0x14d45a885a90a0e 0x1526264897e895b 0x113c24984ad0db9 0xff44e782ed059e)) (q (w 0x5cc15181790a6a 0x10a40bc83330e26 0x822249c1730546 0x60c3b44209825e) (w 0x159e0978489095b 0x15ea104c2090d85 0x3242da80cd0f76 0x1ac45b683c102b6))) (q (q (w 0x122436a87070d86 0x16ac318856715a2 0x4bc167850d0412 0x10b429a841900d2) (w 0x273c1c2871305da 0x14d41fe844f08e6 0x124c0b982a302f2 0x5cc15184290666)) (q (w 0x2c8c42a40c982f2 0x336097871f0daa 0x1a320b9c07b0ad1 0x16a0bcc6950342) (w 0x7fc4b9420984aa 0xdc035812a84ab 0x18941d6843709c6 0xf0c24686310c22))))) (q (q (q (q (w 0x1b4c345812f06ce 0xba410482e680d7 0x8260978aee8257 0x199c1d883cf0821) (w 0x18a2151c12f06ce 0x4bc2098415079e 0x6c407d88248823 0x36415186968363)) (q (w 0x19e424284190786 0x15fc30b806b1096 0x4c4004406b825e 0xa720ffc1ff04aa) (w 0x95612c8abd0356 0x1b5435880e11499 0x1aa151c12f0dd6 0x554227818913aa))) (q (q (w 0x5f436e870716ae 0x324389850700d7 0x4b44d6449388ea 0x18c40c385cc89c7) (w 0x113c0978a270b3a 0x79c004456788ea 0x21ec28d881c8af7 0x2a3c0b0812a8b3b)) (q (w 0x1be4035812b8602 0x1ae2b384750192 0x1ac379812b08e9 0x124c28585670192) (w 0xfdc1fe887a80d7 0x124e0b082e68257 0x1baa2d3c12f1701 0x1b522d4c7190342)))) (q (q (q (w 0x5ce38c86eb02e6 0x124a2d5c0c90df1 0x17f2249c3010b3a 0x16ac249841916ae) (w 0x11c42b38475089e 0x19fa035c06b09fe 0x38c1c84471825e 0x2cac1a3841b0f76)) (q (w 0x231c425886f0bc6 0x1aec3668117025e 0x1b0a1c8c7010e16 0x21bc3dd86d5108e) (w 0x1f242d34475825e 0x27b41088a468927 0x113c24945678606 0x1b8a2d3c1810b3b))) (q (q (w 0x11d438f43918722 0x1f2428683910e26 0x2b321c8c44f0b4e 0x274a23ac3030cee) (w 0x139c2708acd0a32 0x1466097884c89cf 0x4bc5bd87690f71 0x1a322d3c1830f92)) (q (w 0xe7434387690bea 0xcb438385a700e2 0x21ec4648175082a 0x60418184330306) (w 0xf8c28d8474873b 0x86c52d85ce88eb 0x2844116823b13aa 0x21ec20c84330582)))))) (q (q (q (q (q (w 0x78c0cb839d08ea 0xe5c29384eb039a 0x1f2423989cf0746 0x139c56e88e10cde) (w 0xe4427f85030dba 0x1ac2d58303089e 0x61c2ce42c1825e 0x7144a542c18582)) (q (w 0x20741fb852c838b 0xe8c48e866f139e 0x14d42d5830313a6 0x7021c8c06b0582) (w 0x2c4c41c82c300c2 0x11b4185893d0666 0xb0429a839108de 0x2a620e0c06b0b56))) (q (q (w 0x702025c9410096 0x65a01fc12f007e 0x12c182830904aa 0x2b941f181b10012) (w 0x213c3d2404b8a6a 0x12c24d8b35157a 0x14d4433825915ca 0x1ac0e0803f0df2)) (q (w 0x4ac50f403f8192 0x18d2025c03f10f6 0x4bc0b6406b825e 0x5b609781708193) (w 0x5ba0b8c12f091d 0x4bc21d416f825e 0x95609784388383 0x1232160c12f086d)))) (q (q (q (w 0x4bc2444333825e 0xe76097843c8723 0xeba1d6c12f0759 0x4bc1d843af825e) (w 0x10de09787c68763 0x212221cc12f0f89 0x4bc2ca443b825e 0x11b609785c0887b)) (q (w 0x1a0a23ac12f10dd 0x4bc2bf4489825e 0x460978010891b 0x178a247c12f10e9) (w 0x4bc48d44e7825e 0x15fe097860c8a5b 0x260a2cac12f0e9d 0x4bc3aa459d825e))) (q (q (w 0x16ae09789268b4f 0x1e2a2e0c12f126d 0x4bc2b245cd825e 0x178e0978ac88acb) (w 0x1d222c0c12f0b01 0x4bc56d45f5825e 0x18360978ace8bf7 0x1ff226ac12f09a9)) (q (w 0x4bc1784625825e 0x18a60978b0085e3 0x1e5a316c12f0ea1 0x4bc595462f825e) (w 0x18d609789788c67 0x214a31cc12f16e5 0x4bc59b464b825e 0x10e09780428cab))))) (q (q (q (q (w 0x12021c9c12f0725 0x4bc18b4481825e 0xed609783b4862f 0x84a32cc12f13bd) (w 0x4bc3ac4213825e 0x19d609788708cd7 0x2c9a019c12f0065 0x4bc5264677825e)) (q (w 0x150e1618542825f 0x19e635f82f70de9 0x9562da87bb04a9 0x19ee064835315a5) (w 0x284418182c31245 0x19f4161805a8cfb 0x5b202dca111432 0x9941d7467f80de))) (q (q (w 0x1074210860684cb 0x1a2e28386dc8d07 0x1a6e15b8a370abd 0x1a761df84530665) (w 0x5ba34fc39f099d 0x2c340b646a1822a 0x1ad63db83328d47 0x19c60028671136d)) (q (w 0x263235ec5bd08d9 0x42c069413f827e 0x1040b3840104ee 0x4d400382e905ce) (w 0x34e1ad802c8083 0x2492085c1d5091d 0x50c22541678972 0x12e630983ac84ef)))) (q (q (q (w 0xf161dd85010789 0xdfa309c6270739 0x87436e437f872e 0x15f62be85768c4f) (w 0x1902360c5010935 0xb5a320c1a10492 0x126a0fec1fd03f2 0x16e445346c78956)) (q (w 0x1b40b746cf875a 0xc5c33d86f28daf 0x222c49a803e862f 0x143e28784748cf7) (w 0x2c2a36cc1170b81 0xde422646df865a 0x1bee22a848a86f3 0x14e237fc30105d1))) (q (q (w 0x193c24645398586 0x1c4606182628e13 0x65a38bc2a700a5 0x27b413c896f151e) (w 0x15044f6472183ba 0x18642444725832a 0x5b407281108e5b 0x19b4172411182de)) (q (w 0xd9c1ce466d85ce 0xfa401d85fe8e5f 0x18cc2ce888d015a 0x16640b7800d0c56) (w 0xd1c08a84e70912 0x1b3a006c5450bfa 0xf7c131434780de 0x11842a2459d87c2)))))))) (q (q (q (q (q (q (q (w 0x284c22446338b06 0x2d6c1904447888e 0xe7c56c881a8d9f 0x1cce28287068e63) (w 0x1c1c3b48367068d 0x2a0a1a3c6990e3e 0x69c17282951476 0x2413e8ab68e6b)) (q (w 0x7740cb81e713da 0x6b40d3873503d2 0xc1418481968e6b 0xa7a182c1a70e6a) (w 0x69c541819704f6 0xa54543427b85fe 0xb8e13d81dd05c6 0x2a0c0cb82b3053d))) (q (q (w 0xb8e0d382e30613 0xf62d3803d0a31 0x116401e8b11144d 0x1c4c28186c30e3e) (w 0xa540048147026a 0x1cac38c8199017e 0x1c9c0d682e3021e 0xc1413d8a99035e)) (q (w 0x4c409a8008807b 0x6be13d8ac28263 0xa560ee823309f1 0xa5414f81dd0079) (w 0x9ec0d78009008a 0x69c18481ad05c6 0x6be3e4854a807b 0xb9201ec03d110e)))) (q (q (q (w 0xa5c0a981dd05fe 0xc0c5134153807a 0x8aa019c5070066 0xba4022827b8b8e) (w 0x26c400c827a852b 0xb94128829b052a 0x22019c03d0066 0x79c081427b956e)) (q (w 0x40e019803d02a6 0x79c08181ad04f5 0xf2019c03302a6 0x22b4389410380be) (w 0x1cac54486c30622 0x197c31588f10602 0x140c38f84950a22 0x1b5408181e70e32))) (q (q (w 0x94411f8727010a 0x149c383829d05ba 0x9ee0a9890d0ae2 0x1f418081090319) (w 0x157c2ae81c70456 0xf4284850704f6 0xcc042810303ce 0x2a1c541403d82a6)) (q (w 0xf60a9829d007a 0x40c01e81e70529 0xf60a9829d04a2 0x2a1c535885b032d) (w 0x40c0f3803d034e 0x137a019c1530066 0x4a437c403d8e12 0x7ac46a40858e26))))) (q (q (q (q (w 0x200c2244103827e 0x54e124848e827f 0x9ee2de816d0da9 0x1c0a286850701) (w 0xb8e0f589e2852b 0xec2182c3fb02f5 0x1f9c226430980f6 0x28cc052448f8896)) (q (w 0x10dc36a41cb8396 0x11441744f996ae 0x2a1c1008a97011e 0x641288197128a) (w 0x11447845a7852e 0x286454b8741011e 0x169c03280d909f2 0x1572047c0330032))) (q (q (w 0x2a3227cc65b0fe2 0x2a1c11a45a785b6 0x1c4a11ac5a70456 0x8140f840cd819a) (w 0x3ec0774205814a 0x3ee5ab804281df 0x94411a45a791e2 0x3e404782970536)) (q (w 0x1c261fc83e68cbf 0x142a32fc65f0db9 0x11bc0204735925a 0x18c39a891d08df) (w 0x249209ac901026a 0x1554585850b03d6 0x119c1cb83a3139e 0x2c2c285473b8652)))) (q (q (q (w 0x15dc2bc855509e6 0x155648e840b0e76 0x94427b8735032d 0x13ea39ac65f042a) (w 0x4d42aa8735156a 0xa6c077865f042a 0x2ce40cb473584b2 0x15e439a84b309e6)) (q (w 0x15542af853f0ac2 0x197c10a8251026a 0xa5c12c829b01de 0x59e0f581668967) (w 0x1b5438f82090e25 0x7ac03d86d483d7 0xba408781470e0e 0x157c2b68167089e))) (q (q (w 0x4d4259829b0aaa 0x3e414b865f042a 0x18a0f5c25901de 0x15840f582e11566) (w 0xa6c12c81350aaa 0x197c10a829701de 0x3ee07d865e826b 0x1c242af4135826a)) (q (w 0xddc49241eb8bae 0xb7416d85a68413 0xc2209ac65f026a 0x1582097c12f0b72) (w 0x15e4084866f1456 0x93c0ae8147031a 0xc0c5088063167e 0x2474237818c80c7)))))) (q (q (q (q (q (w 0x6440e388cf002e 0x2a5c1818a1100c6 0x23c11a80fb1422 0x3e4077829b04a2) (w 0xeea00bc297026a 0xdc420580510742 0x2aec5884063923a 0x9640cb82bf0542)) (q (w 0x1a82047c01704a2 0x1af424140ef8d7a 0x6f40e28a3c81f7 0x1b5403d80cc8213) (w 0x336383872b0d86 0x84209ac5090e0d 0x10c36e41c58a6a 0x34209ac1350087))) (q (q (w 0x25d414184010166 0x18a059c541061e 0x111c0a6800900fe 0x21fc2b880f30812) (w 0x70c0f78a0f0976 0xc4c0cb81a70356 0x60c0598a4b0642 0x2d5c28081890316)) (q (w 0x28a414f801f0e0e 0x1c9200fc135057a 0x25d41ac84cf09fe 0x2d5c15e82750532) (w 0x18e09a87c9003e 0x2ce189823911d1 0x2d5c0598063032d 0x1c9a031c1350f92)))) (q (q (q (w 0x283c25d85270236 0x36415085050ede 0x17bc2cc865b0792 0x140416a871f0be6) (w 0x1be436189dd0daa 0x62411f82850e0e 0xbb400f8b570306 0xaf4031823b0642)) (q (w 0x9a00fc1350f92 0xa8451e8acb0992 0x255a013c2b90326 0x1f4c587406381e6) (w 0x1254031829f047e 0xbb418a85270e4e 0xc8450784bb10fe 0x6ac0e1876f0dba))) (q (q (w 0x9c0d381a9037a 0x1c1c37c85010e3e 0x9e15c801f050a 0x1f240138b570269) (w 0x1f2409a4027826a 0xc4c4a588e880c7 0x2d5c0e4819709a2 0x4d438385090a0a)) (q (w 0x18c15e8027003e 0x9e2a08b50803f 0x285c29c8a0d1451 0x289c2a5406384a6) (w 0xc340c486ce81a3 0x13fc023411b8566 0x297c12882b30c0a 0x6a6019801e829b))))) (q (q (q (q (w 0x6c45b83570789 0x13340da820b0962 0x5c15083b3037a 0x23a43838505008e) (w 0x6a409a87c9057a 0x10a023c01f0606 0x2a1209ac04716ae 0x23c14e81a9834e)) (q (w 0x34415e8135150e 0xa8200fc01f008e 0xaf4023ca29002e 0x3460ca89ea811f) (w 0x147a09ac46709f9 0x160c32c41ab8a6a 0x8d62c186fa836b 0x7b211cc7c10621))) (q (q (w 0x161403541ed86e6 0x4ae193812a80d7 0x40a11dc5830ce9 0x24040b34103800e) (w 0x7a60f4872082cf 0x26d2127c4290e61 0xadc58a42518176 0x966079867084a7)) (q (w 0x180a0b3c2e302cd 0x3d456c8417027a 0x175411840f587be 0x7341c942838b7e) (w 0xa5e25c81c0850b 0x64c0d782bd0211 0x132456580a08213 0x424050c1af057a)))) (q (q (q (w 0x16448a80b48213 0x65451d820b140e 0x3e414f801f074e 0x2c7a05ac1af057a) (w 0x28ec10586dd140e 0x8b40d782bd032a 0xa7615882a08537 0x292c159c0710d31)) (q (w 0xcc50886dd029a 0xade0d782bd003e 0x6bc15e81a71459 0xae401381968573) (w 0x1b5436e8a3b0a06 0xaf400f806f00e2 0x69c14e42b9835e 0x141c0cb849b041a))) (q (q (w 0x140c11b8a5f053b 0x2cc36a807b0dba 0xadc15c86990306 0xade0d782bd003e) (w 0xaf451d85030539 0x138433d429d835e 0x2b2c1ac850b0562 0xe9c1508a3d0f4a)) (q (w 0x2840d782bd003e 0x1b5414282088563 0x6bc48e80f900be 0x21fc285805901b2) (w 0x283c25d81c30ade 0x7c1d382b10332 0xa7436e82b7057a 0x65c08488e90142))))))) (q (q (q (q (q (q (w 0x2d436a4059835e 0xa6c2e785990d42 0x16418980b30642 0x1be415b81af057a) (w 0x1b54256829680b3 0x1d941f9811f06ce 0x13fc57d871f0e26 0x25d4187825306b2)) (q (w 0x1640c985410532 0x6bc15e801f074e 0x16637c82b702aa 0xebc00b89e511ad) (w 0x2e0c3d38a99116e 0x65c59f84b10416 0x8742e78619029a 0x66436e822d037a))) (q (q (w 0x11c0198a110606 0x7c1d382b700b2 0x189a019c1af057a 0x2d5a02cc22d0466) (w 0x29ac0e440338066 0x17e0d782bd0a82 0xe3401a859f00a9 0x168430c809b075a)) (q (w 0x173c22d80df01b6 0x7d411080590dba 0xc8411681bd032e 0xf0c037805f062a) (w 0x1ac436a869916ae 0x1b0c0c3817d0312 0x6bc15e801f0332 0x57450340358066)))) (q (q (q (w 0x28ec0598a3d0642 0xaf40ca81910626 0x65a02ac1af011e 0x6bc04780550562) (w 0x15408d86c280ab 0xce01a8b570066 0x6bc0c9850704a5 0x2d5c0198055853a)) (q (w 0xce0d78035011e 0x289447482fd032d 0xcc0214035835e 0x297c508829d00b3) (w 0x10a02fc1af057a 0x2e5202ac03300aa 0x65c10588b713ca 0x5c1818a9911e2))) (q (q (w 0x8940a68b3f159a 0x17c15e8047037a 0xdfa00bc055035e 0x142c49281670886) (w 0x2a6410588b7002e 0x53459f819711e2 0x11c18181bd044a 0x7c1d3805f00aa)) (q (w 0x16200bc1af057a 0x22f434d40558a06 0xaf41fa820d04f2 0x28a402c8507002e) (w 0x23a202fc1af011e 0x6c02a85c703e6 0x17c031808f057a 0x240d780590a0e))))) (q (q (q (q (w 0xaf451482a10176 0x96c004401b835e 0x141c24d801b035a 0x2a6c004405580b2) (w 0xaf400b80551622 0x6c0d681af0a0e 0x6e02c850300b2 0xa844db8a31141d)) (q (w 0x7c1d380f9053e 0x6c00181af057a 0x36434f83ca80ab 0xaf41fa8193086e) (w 0x17e00b8033035e 0x3b419584690319 0x259c4db89e70472 0xaf400f83a707be))) (q (q (w 0x126c00d8003035e 0x21400a834680c7 0x15401983a70e26 0x54031408f803e) (w 0x154037808f00be 0x1b5434c8033003e 0x2a1c0d4401580aa 0xaf400a804700b2)) (q (w 0x8dc01a4015835e 0xaf40238059034e 0x1efa00fc015035e 0x29421883950eba) (w 0x15c0e588cf01a6 0xfd40cb8537044e 0x5c50781a70502 0x6c03e801f0006)))) (q (q (q (w 0x62c0c4818311d2 0x540d782bd046e 0x8ac0ef8318806b 0x23a40c480350a62) (w 0x5c0d7823700fa 0x10c00f80150036 0x141c02c40158066 0x3fc2fe4015802a)) (q (w 0x38437240178b2a 0x62c015401b8d56 0x4a4378401f821a 0x1cba015c6cd0e02) (w 0xc1c0b740338252 0x97429240358bc6 0x1af40b7404387c6 0x14e1338052808f))) (q (q (w 0x3202ac2930522 0x83c445400d88ae 0x19441d6405795fa 0x17e1e986d480b3) (w 0x172031c0e70189 0x10bc490405d86f6 0x23e216841280fb 0x104c22480b90011)) (q (w 0x1d741ef802106fa 0x5c41e08aea8143 0x95406440b38916 0x34e29a883a816b) (w 0x195a06fc1d50c69 0x16d43ca8981113e 0x1b92076c5b70f1a 0x34c0cb40ff9662)))))) (q (q (q (q (q (w 0x43600289fe8213 0x1654531845704ad 0x1b4077411b8bfa 0x3be5ab86c30daa) (w 0x1ba20a6c5830ac9 0x5844e7415d9412 0x30c3c182e90882 0x14d40d587b507ee)) (q (w 0xce43e7872700ae 0x11ca0b3c20f040e 0x15dc28f83f70882 0x69e17e858c8327) (w 0x8120d4c3c30b29 0x1b436a41ad879a 0x2d3c4bf41af8d32 0x10941ed887a837b))) (q (q (w 0xf8c4b541c3864e 0x72629a81ab0a42 0x2bf20e5c0e106a5 0x1b7c1d741c98392) (w 0x160c22a854483bf 0x11441e0860683e7 0x1a7434185fd0b2a 0xe72102c4890c6e)) (q (w 0x18ac09184e7015a 0x1ad41d640ad8912 0x11342248361089e 0x19fc03782648413) (w 0x836396835c8417 0x2c0a107c5090db9 0x114c3d0422189da 0x2744393422588a2)))) (q (q (q (w 0x8de0ea82f0844f 0x143a11cc9b90e4d 0x94e12481531176 0x1b8a12acaaf13d9) (w 0x2962037c68d00de 0x543c282010a6a 0x1b1c3de42578606 0xe8c0b0891d0326)) (q (w 0x248c29a8a0715fa 0x1f2418188f10e4a 0x7340c9c01516ae 0x2954149425b96b2) (w 0x1d8c39c8b4084cb 0x26a400383cc84cf 0x5410887251246 0x1c941304281838a))) (q (q (w 0x543e481c50502 0x104a140cb57042a 0x17ac3c180c3123a 0x281c1d180610326) (w 0xb2400a827315fa 0x2a843c242858f92 0x1c4433e819707f6 0xb24142826104c6)) (q (w 0xc8413980150f92 0x65a140cb570502 0x6ac142c49b0a92 0x25ac13080c30a6a) (w 0x1f245ab83030626 0xa04130c275002a 0x1ac4070843884eb 0xa5e29287268503))))) (q (q (q (q (w 0x92452b858905a5 0xa6e181866c8533 0x137214ec50d1545 0xb243e4405980b2) (w 0x43c3d4429f8642 0x7d412082828543 0x1a8c0cd81970df2 0x1b54070864b0726)) (q (w 0x1bac12d818d0132 0xb4a141c6b1002a 0x26c12382d902ae 0xf7c4e7409b86d6) (w 0x1c9c05185350f12 0x5437587c90fa2 0x1c1c04d85cc8147 0x67c2d485050ed2))) (q (q (w 0x1e342d080a30336 0x17242e585cf0f2a 0xa9413a825b0436 0xc8400a86eb0e3e) (w 0x65c0fa86990d86 0x26e3e48725053e 0x9c4014852f0f41 0x1c9c17780cb020e)) (q (w 0x164c07a818f0d06 0xd9438985910b0e 0xa62d2836706d6 0x474065c2ef0fc1) (w 0x186c2cd82d905a6 0x36406e80290902 0x1ac400a86eb051e 0x281c27680588053)))) (q (q (q (w 0x924123872706d6 0xb4c1b580ca80b3 0x37430a85ef075a 0x54375828f0052) (w 0x46406540298d62 0xeb416c82d306d6 0x17942f086170f2a 0x1da438380590052)) (q (w 0x96c0cf85a90a0a 0x54375871f054a 0x65c0fa83210596 0x8bc3e48725053e) (w 0x28a014c1830d32 0x26c014815f0e6e 0xa0c0c186c30df2 0x1c9414f82a504ea))) (q (q (w 0xa619087c90596 0x1c9c3da8221140d 0x9ec37c86530492 0x5f436a80e10c96) (w 0x1c7c15282750052 0xb2c35880150dd6 0x3f2014c3210f92 0x104c010817507f6)) (q (w 0x95c2bc855713ca 0x1ea433682070f0a 0x1f241658029159a 0x9d410a80150642) (w 0x1664828acc8053 0xee420c87690721 0x3643ed84170826 0xbcc3f0409b889e))))))))) (q (q (q (q (q (q (q (q (w 0x1b540be86c3023a 0x66c0cf826d0d46 0x172c3c68293051e 0xb4c16c80150dd6) (w 0x96c10d85c90f2a 0x47c22487128147 0x60c0be86c30136 0x75c361409b821e)) (q (w 0x1b5444781150e26 0xf3c05880a30136 0x92416c8513021e 0x1bac0e287270df2) (w 0x149c00a871f0f92 0x17243f187950422 0x8b410d85cf0c6e 0x9d4014805904b6))) (q (q (w 0x1b52014cb57042a 0x17cc2cc81810d42 0x1ed43638aca8137 0xb4c12487270147) (w 0x1bac37c86c30136 0x96c00a87c90596 0xc5418182ed04ea 0x1c1a04dc02916ae)) (q (w 0x1414264876903be 0x17ec36a81830e32 0x6640d086170b32 0xb4c2f685f10be6) (w 0xb2405187270492 0x1be436186b1032e 0x96c00a871f0dd6 0xc5418182ed04ea)))) (q (q (q (w 0xa45ab830f0626 0x1eca014c7c90136 0x62c12486b101c2 0xc0c18a86f913ba) (w 0x2d5c00a86eb05da 0xa840a7409b8daa 0x1ac426280e10df2 0x26c190818b054a)) (q (w 0x16a438c87b50e4e 0x292c38385050936 0x9d436a807b035e 0x1bac38f854d0052) (w 0x1f245ab8027002a 0x1ebc0ba82ba8137 0x131437c87a910ae 0x126c38c87b50e4e))) (q (q (w 0x1a6403887070a0a 0x9d419082a50a9a 0x54375871f0052 0x1f245ab809b0306) (w 0x12f427c85ee8147 0x1be4124829905a6 0x28c17683030636 0x542d486eb04b6)) (q (w 0x126c3da8727092a 0x141438c871f04ea 0x60c34c80710e0e 0xa43e48b570136) (w 0x1be418180588147 0xeec4bb85270c82 0x12a41b084ed065a 0x193432184df09b6))))) (q (q (q (q (w 0x99c2e485cb097a 0x1254051822d0432 0x16a438c87b50e4e 0x1c438385050936) (w 0x2d5c04d81830d32 0x1943e4871f0dd6 0x96c10a80150052 0x3b40e5402984ea)) (q (w 0xa1202cc0e10252 0x2d42038c7b50a6a 0x132c0cb409b8a7a 0xd64279880e8147) (w 0x15042ae85750aee 0x1c9a058c2c3061e 0x275414040cb8f12 0x241c02c86f881bb))) (q (q (w 0x19bc0be81610daa 0xc842bc85570096 0x14043898313018e 0x1bac0148b5709fe) (w 0xb242ef404b802a 0x16bc22b815a81eb 0x1ec416a81010be6 0x924361811f0f66)) (q (w 0xc8437c82ed062a 0x1c4c02580f51422 0x2d5c27f87190342 0x12e00a86eb0052) (w 0x287a080c03f1115 0x28e44a683130146 0x1e1c21682c50642 0x1c9c02586b10596)))) (q (q (q (w 0x2d5c27f85010202 0x15bc2af404b8052 0x13cc07a891d0642 0x2d5c014804b09ea) (w 0x15840e381968097 0x3d448e80a392ea 0x2d5c01484f509e6 0x3d40518b56820f)) (q (w 0x173c31b83908147 0x258427581cd0432 0x1da418e8579089e 0x106405884291496) (w 0x6840148b570146 0x41c11680150dd6 0x1c2418f89e68163 0xdfc1cb80070656))) (q (q (w 0x8042bc853f124a 0x12740588313018e 0x1c6402581070202 0xa45ab850109fe) (w 0x540f1867c8097 0x22058c0c70a6a 0x104c0788175103e 0x144c36a83cf0042)) (q (w 0x17842cc87e30bf6 0x1be412487d10bce 0x1c9c23586c30162 0x149c29a85570af2) (w 0x3d435880c709ea 0x2d5c19082a50596 0xa427f87190342 0x2c600a86eb0096)))))) (q (q (q (q (q (w 0x16c2063c1ed1065 0x24d424e4101923a 0x40419284f3018e 0xc4c18780f5032e) (w 0x12c01484ff16ae 0x205406e86d4818f 0x28e4048800900fa 0x249421f837d0042)) (q (w 0x292c21480a30402 0x281c2a0846308ce 0x8b408385750af2 0x1c640d080c70162) (w 0x85402584ff0a02 0xa45ab80150dd6 0x1c940cb40218f92 0x1b741198a8f0053))) (q (q (w 0x1be2025c7c90042 0x1b74286805900b6 0x16600a86eb0042 0xf3c3c688fd0f11) (w 0x1be40e585470b6e 0x2bf43c2844f0326 0x38402c87270a6a 0x540cb86eb0d62)) (q (w 0xb2c16182a5151e 0x1b7402587c90642 0x8fc4f9404b8042 0x1e34393828f0a6a) (w 0x17ec08a85b701da 0x38415282330df2 0x65c51d82cb0d62 0x8436e8a8f004e)))) (q (q (q (w 0x16600a87c90dd6 0x8436e81dd0325 0x144c1e789e080b7 0x9244c085e10fc6) (w 0x15e4393852709ee 0x1b0c23580570aee 0x38402d86f900b2 0x28ec15282cb0d62)) (q (w 0x1bac3898027032e 0x1b7454780150096 0x1c1a025c7c90042 0x66411581770a5a) (w 0x185c4c087d101b2 0x1bac330865d0bd2 0x8436e8509002a 0x1254283871880b3))) (q (q (w 0x149c2ab80590a22 0x14243b48a3b054a 0x60c01086dd0466 0x1f600a86eb0492) (w 0x10a42128afb139d 0x28ec152817d00b2 0x1b7411985090ed2 0x1660c187c90042)) (q (w 0x1f242ba84f71239 0xd4446d85148147 0x141c38c84cf092a 0x1f402c80a30ab6) (w 0x1c7c37587270492 0x2a3c02586d50df2 0x8436e87c9002a 0x543ef860a80b3))))) (q (q (q (q (w 0x1f629a80210dba 0x27cc28f83e50f05 0x1f41fe89cf0fbe 0x5402c853515fa) (w 0x1f2402586d502fa 0x16601086dd1476 0x260416c810f0fb5 0x144433085e90b36)) (q (w 0x8a438c8527092a 0x1c9c124850713de 0x1640e68061140e 0x2a3c0ca8a3b054a) (w 0x5437580210dba 0x1be402586d50e3e 0x1b7454780290f92 0x65a014c7c90042))) (q (q (w 0x2a3c014802700b6 0xa63e480210dba 0xa4025c02100d1 0x13cc48e89748053) (w 0x16e0c086b080b3 0x16ec35840618daa 0xa9c299407d8bf6 0x3642ee89810cca)) (q (w 0xcb43838417065e 0xe1425e84a30a12 0x15342b181010aba 0xf3c3c685f10c8a) (w 0x1f4030851507da 0x17bc32d85110a4e 0x141c38c84950492 0x195c2f985990e3e)))) (q (q (q (w 0x12c13080710e4e 0x1b0c01086dd05da 0x1f240cb80f5062a 0x12e014830f0626) (w 0x112c1f083750011 0x4044d684671086 0x47c08a87130daa 0x65c283804b021e)) (q (w 0x1b743e480f50d86 0xc3c18a83130042 0x5437540218052 0xc0c37c80210097) (w 0x294439340218052 0x18629087268053 0x4fa010c02116ad 0x80a038c9d90b3a))) (q (q (w 0x1c9a03ec3810186 0x1ec02340a3821a 0x292c4ea40478042 0x60c15987068163) (w 0x16450a40b18162 0x1582013c2c3004e 0xf7c3934059894e 0x3762918726818f)) (q (w 0x127a076c7730e4d 0x145c39340f58a1a 0x41e28682628203 0x5c2086c50d07cd) (w 0x8424541158042 0x53e29a8726827f 0x15420abc53b0e4d 0x842a9415b8042))))))) (q (q (q (q (q (q (w 0x586010854e82bf 0x1c9a0b8c3db0e4d 0xf8c393417587ca 0x63e28d872682ef) (w 0x1c9a0c9c0210665 0x8421b419984ba 0x72e4048726838b 0x1e620efc50d0939)) (q (w 0x842fe41ed8a1a 0x84601088228407 0x1c9a10cc0210879 0x8442e42219116) (w 0x8be28688de8453 0x11b212bc021097d 0x84238425b8042 0x986010847484bb))) (q (q (w 0x1232131c0210911 0x8433342678042 0x9d601084e684e3 0x1c9a13dc93b0e4d) (w 0x14344aa428191e6 0xa164b887268507 0x1c9a04ac50d0129 0x842ca4299937a)) (q (w 0xa862868930853f 0x23e2153c99d0e4d 0x14344e042b18a1a 0xade28689e48567) (w 0x230a15cc99b0e4d 0x842d542bd8a1a 0xb163da8726857f 0x1512169ca950e4d)))) (q (q (q (w 0x8423f42d98042 0xb862868a8a85b7 0x25ba178ca070e4d 0x143421143078a1a) (w 0xc3e5658726861b 0x17d2188cac10e4d 0x2b6439343138042 0xcbe01084d48633)) (q (w 0x1c9a199c0210c49 0x1e94393434795fa 0xd5e01083f086a3 0x18b21acc0210c51) (w 0x8425b43658042 0xdce010862e86d7 0x18e21bbc0210909 0x8432a437d8042))) (q (q (w 0x84e010821286ff 0x19aa018c50d0061 0x8433b438d8042 0xaee28682ba8723) (w 0x1c9a15ac2b50e4d 0x842b543938ec2 0x24e0108092872b 0x1c9a01fc03f0e4d)) (q (w 0x7fc39341b18362 0xe5e010856883ff 0x1c9a1d0c50d11ed 0x8428c438f871e) (w 0x27e010809e875f 0x5ca1a7c50d069d 0x8434e41738042 0x6ae0d587268767))))) (q (q (q (q (w 0x1c9a1e5c7bd0e4d 0x14344d443db942e 0xf8e2868a8887bf 0xf20a9c02102a5) (w 0x84006403d8042 0x7a628681e8801b 0x7aa081c50d0205 0x8400b41eb8a1a)) (q (w 0xf96010850e802f 0x4d21f3c50d0e11 0x143406841358a1a 0x15e02b872681a3) (w 0x1c9a08dc0210235 0x28439341098212 0x42e010810a8143 0x1c9a07dc02101f5))) (q (q (w 0x8405940d381a6 0x10e02187268167 0x1c9a0e4c1c90e4d 0x8406f41a7834e) (w 0x816010820481bf 0x1c9a1f5c3eb0e4d 0x8410443f188ee 0xfd628687108413)) (q (w 0x1c9a0d4c0210351 0x8405641c38386 0x836010820c815b 0x94a11bc021046d) (w 0x143412a40218042 0x26e04d872684a7 0x982038c0710e4d 0x18dc13142558f76)))) (q (q (q (w 0x60c3b4829e87fb 0x8c4c384190a12 0x281416c40238006 0x26b40a184e30803) (w 0x8aa205c5090ed2 0x2a3c2e3819703ba 0x8c0448303004e 0xd6c012422b8816)) (q (w 0x960b18433080e 0x941ff85670801 0x27da012c0150ed2 0x46c383871f06ba) (w 0x105419682630c32 0x3dc2718181004a 0x26b40a185030112 0x8ac28487690046))) (q (q (w 0x7a407640238306 0x23c418187a903ce 0x15ec17440258046 0x281424940898572) (w 0x126c014807103d3 0x8c0d380890a0e 0x5f40128503002a 0xacc03e40298302)) (q (w 0x140c00a808d0562 0x9428481e900e3 0xa6014818102fa 0x1da40be80710801) (w 0x1faa038c0250306 0x31c004837508f2 0x10c20080230396 0x141c0be81c30936)))))) (q (q (q (q (q (w 0xa40c1876900e2 0x1ebc28480250a06 0xcbc16b40238046 0x9608f845905ee) (w 0xa6133849515e1 0x1b82038c3ab0d89 0x1f637b86f51682 0x80a046c44f0405)) (q (w 0x62435b41a7869a 0x7a6124810a8387 0x96a115c6310229 0x1c438a42b98b7a) (w 0x1b9407d86c880e3 0x2ec18c42f78dc2 0xa6614c82390726 0x220f6c55703d9))) (q (q (w 0x2f406a432f8032 0x1fc3af83ba81ab 0xd6e03681c480ff 0xd761a981290c25) (w 0x41a1c9c8cb04e9 0xac434081f1032a 0xcbe05e832e87ff 0xe4c205c44f05b1)) (q (w 0xcbc1dd83bd0daa 0x5b2197c40d01b2 0xd6c34a4393835e 0x16641c986d486b7) (w 0x1fc28486dd04c6 0xf6420680d9065e 0x3641c986dc865f 0x4121c9c2630b32)))) (q (q (q (w 0x216401b826b015e 0x71413a82bf0a2a 0x24374815d0016 0x984326825d0cb6) (w 0x4162848392815f 0x1ab42af82ad0e35 0x144c15281a10a4e 0x1f412489810526)) (q (w 0x4c075835f097a 0x14241ff86dd0012 0x2bc2f486430cb6 0x4143af825b04ba) (w 0x102405e83cf01b2 0xcac2228361081a 0xdec28283d906de 0x31c00a8501065e))) (q (q (w 0x73415886ca80fb 0x193428a84df0492 0x97413087c30cb6 0x1f436486d30da2) (w 0xcbc1b084450a0a 0x5405e83cf018e 0xd74370407d8a02 0x61418b40af8dca)) (q (w 0x1b741318599076a 0xc07e81058a12 0x1f405e86d501b2 0x7cc4fb4185802a) (w 0x21e440e80a9053e 0x3ac1dd83bd04ea 0xe0c00480d90032 0xf9c14186d5030a))))) (q (q (q (q (w 0x8bc1fb8329017a 0x141403e8409081a 0x43c15840a98a02 0x43c1ff418584ea) (w 0x2f406c850904ea 0x140405480150daa 0x61602781848507 0xef40c988791409)) (q (w 0x95c31881850776 0x3f40c381c500ca 0xfdc05482830006 0x36411783e70652) (w 0x10342048015017a 0x2a636a850100fa 0x1b403b817900a9 0xbc28486dd0db6))) (q (q (w 0x9d40e285e9059e 0x3640c5850504b6 0xc07e80a90daa 0x83a017c0bd002a) (w 0x1561318599076a 0x1f401780d90209 0x5400180fd0daa 0x1474349402f817a)) (q (w 0x36402a41058d1e 0xa4202ac6d500fa 0x68434382930e2e 0x17a401b86db00da) (w 0xd6c12d8275038a 0x2c07585090dba 0x36402a82cf0012 0x141436a8015017a)))) (q (q (q (w 0xba202ac0a9005e 0x1b9405782c11312 0xa44168805280db 0x1b40d087630526) (w 0x17442f4810f006e 0x96c13a81c50c56 0x2e00583cf04c6 0x270c08786130191)) (q (w 0x2c387835d0dea 0x1b741cd80a5045a 0x14240d683610706 0x36400980190106) (w 0x140403e8015079e 0x1d7c01785050daa 0x24054817100aa 0x3e4005c02f017a))) (q (q (w 0x3dc05e83408027 0x271c00540198016 0x14e03886fc805f 0x156029852b0d61) (w 0xfac50282c10e25 0x184175852700aa 0x1d0c131862b0936 0x92c160405584ba)) (q (w 0x8fc14987d50342 0x1e34131862b00aa 0x142436e86eb04ba 0xcac0be866f0a0a) (w 0xbc0268371009e 0xd8400983cf01b2 0x64204840d045e 0xb041b440138016)))))))) (q (q (q (q (q (q (w 0x18ac43c881d140a 0xfdc0be850504c6 0x4c193832907f2 0x2c1b083cf0032) (w 0x2c07485010812 0xeec1de82d88027 0x4c225844f081a 0x261200cc00b01aa)) (q (w 0x3dc00580190282 0x5f450240198016 0x3a439f402f85b2 0xb6414f844f07d6) (w 0xeec1de802f0812 0x64009840d010e 0x59c4e9404d8016 0x53c1a882a70212))) (q (q (w 0x13407b898480ab 0xbc005404d8016 0xca41f3850110f2 0x64026810d07ee) (w 0x13941dd4019817a 0x4c2068019077a 0x2e00580bd01ee 0x54001818701f9)) (q (w 0x66086803e8027 0x2bfa017c91d1415 0x464199858705de 0x67c0f48249023a) (w 0x2c0f2404d8336 0x36418c406d9146 0x1d4093816e80e3 0x1f606d811280eb)))) (q (q (q (w 0x24a2041c0e104e9 0x21e12c83e101e6 0x3dc040c08102f5 0xeb4308822a814b) (w 0x112c4cb81488153 0xcf405d8aa6815f 0x114c2288882817b 0x3940d1882881ab)) (q (w 0x3ce24d829881b7 0xf0403a82f50449 0x98c14f82030b32 0x8941a1820c81f3) (w 0xf0446c4109890e 0x3941d683b10b16 0x44e13181c50c32 0x46614785970191))) (q (q (w 0x6c428382a30db9 0x3dc28282b90e0e 0x43c140411d81d6 0x18ac3b2839d0616) (w 0x2144395826304e2 0xcfc08e8417079e 0x13fc38f871306ce 0x47639983a7007e)) (q (w 0x1d9404981830d31 0x1c7c1b386dd02fa 0x6243b440938e26 0x17c1f980a90d86) (w 0x1c7c1b380930daa 0x1b7420c871309fe 0x62c3b440a98e0e 0x1ca41d384190c1a))))) (q (q (q (q (w 0x16a41464149885a 0x140c17286dd047e 0x59e0f186eb05fe 0x5e60a281470011) (w 0x1f44155808f0e51 0xe42c3858f033a 0x1ac413a86a101ca 0x1e3417982ef0b82)) (q (w 0x97418981530b32 0x43c053824904c6 0x4f436a80c10172 0x4cc36181450df2) (w 0xe600a86eb0e32 0x2e411c86c10145 0x1a2a01cc039017e 0x1664350896d00be))) (q (q (w 0x51437c86d504c6 0xe409e81330d86 0x1aa047c2b50073 0x10642148729055a) (w 0x4bc034406b889e 0x1c1c1c0832d0daa 0xcac0358285081e 0x1ac406e85270806)) (q (w 0x36407880e70176 0xd8442180070632 0x5d401c8449089a 0x75c39540a38dd6) (w 0x23e04780a2817f 0x2b5a051c929136d 0x4be00280071362 0x2f2099c0c30072)))) (q (q (q (w 0x2f601c80c31086 0x1b544ee8237017d 0x9943f240bf8df2 0x2fc0be86c3009a) (w 0x54375824903d2 0x99c12e842b0f1a 0xde438f808f0dba 0x142437c803907c2)) (q (w 0x1c0998680809b 0xe402683790a12 0x26c4051404d87c2 0x28e0618005000e) (w 0x2f601c80bd05cd 0x21c17581cd02e5 0x13438380391252 0x1b541bb80d9042a))) (q (q (w 0x35a043c04d0e0e 0x10140b2809102fe 0x1406287ab04fe 0x21c07887eb000e) (w 0x85401c804d017a 0x1b744c58380810f 0xe40268007010e 0x13401c80a307c2)) (q (w 0x28e24a871e810f 0x19fc36181890d31 0x1b5435880e10bf6 0x2f637582630b32) (w 0x229c05fc18b0d31 0x2f403180cf13ba 0xe41318599002a 0x21c37c804d0e0e)))))) (q (q (q (q (q (w 0x18e1f081330daa 0x5f403140bd8302 0xf844f389a68187 0x1ca43b486330e56) (w 0x13401c82a5055a 0x5437580bd0d62 0x1da41f08208817b 0x2f44c087db00ca)) (q (w 0x1be402687070072 0x23c043825d0f1a 0x1b0c03180150dd6 0xe603181830186) (w 0xeaa026c765027d 0x1b0c389804d055e 0x95c13186310c56 0x18e01c817d01e2))) (q (q (w 0x5ec00380051355 0x1be401180f10276 0x944340408780c6 0x5f402684190a02) (w 0x1c12b8631010e 0x1be4011813b0072 0x2c8c13a406380c6 0x9ac1a480d4810f)) (q (w 0x56c0af813f046a 0x16dc2d987430c62 0x23e06482290232 0x3b413782d50df1) (w 0xd2406e80d5047e 0x56c0af81150a4e 0x16cc3ca87430c62 0x1c00285b50b6e)))) (q (q (q (w 0x1c4c22a872902ee 0x19c1e340bd8072 0x170c17a861d00ea 0xe32033c451044a) (w 0x1c4c08a80670692 0x2f40b783fd070a 0x5dc06c8413084e 0x1ca404780e10d62)) (q (w 0x18c36a80390e26 0xcda05ec0150dd6 0x80c3b280bd055a 0x5439486eb0072) (w 0x30e0738412817b 0x5dc05e84190e7e 0x1eec1c381c0817b 0x2d416d85b507ae))) (q (q (w 0x107421084550192 0x39c06586b10e56 0x106420980d90176 0x18c36a8713014e) (w 0x29e05e803902ee 0x113c3958315068d 0x1b0c318813f046a 0x384064836b0b66)) (q (w 0x1ac421680c2816b 0x5dc05e80a7016a 0xe438980150dd6 0xd1a053c0630daa) (w 0x2363958303011a 0x2a42ad8101081d 0x2a625a85050956 0x1c62046c6010119))))) (q (q (q (q (w 0x1b740d783730a0a 0x8b40e381970466 0x11ea05ac0150dd6 0x2d405ec32105da) (w 0x1a6459183950e0e 0x149c0c0818b0daa 0xb2c1a8855f0e56 0xf6c21a87651242)) (q (w 0x1caa05ac08d0832 0x34c1648527017a 0x2bb414840bd9076 0x30e3a9819d051a) (w 0x86436180e10b59 0x176c061826905f2 0x11ec0a684ef0d06 0x108420e80150dd6))) (q (q (w 0x30e22a825b0bd2 0x8fc1cf80d90431 0x149c030881d0ab6 0x126c02a872b0186) (w 0x96c2f481670e3e 0x5437582cf0e32 0x23435882a503ea 0x104202ac9450596)) (q (w 0x3f402f872b08aa 0x1c7c1b38093068e 0x1b74383803f0086 0x141405484ff023a) (w 0x251416580550a0e 0x10e00a843505fe 0xf6c02180bd032d 0x10c20c808c8087)))) (q (q (w 0x2d451a818c8087 0xc7459f82e91496 0x71c0cb87a7031e 0xc7c2af83db0ac2) (w 0x156021808d0832 0x1540c3817d1415 0x2cfc3d3899f031e 0x157c2b081c7032e)) (q (w 0x10641ed831f063a 0x10e00a8043011a 0x16a412d85e90521 0x103a02ac6eb0dba) (w 0x65c25787a7031e 0xf6c49785610abe 0x18615282ad0e52 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,14161666199),(6,50031738740765),(8,100957333674368742474727496),(9,711655062921953419),(10,183),(11,1135020366265188440),(12,8154442781860782784658),(13,8043600154838469697559),(14,14496686215),(15,534850550051423518200377278598),(16,66499000275189672045895722),(17,12550791327),(18,940939013525403961419945697309),(19,139104932552885),(20,517973337956999210),(21,8043708259925788049435),(23,75263380822356014283292818),(24,111834936590387714158649394),(25,104576031409769848825667615),(26,10552519497145680912398),(28,1794195),(30,58830449360938),(31,121510666289266),(32,8117544776917985763467),(33,136901747949659),(35,43433863667738),(36,120409074057373),(37,54),(38,193528677498968),(41,104581233963612967367802962),(42,1035927981530742806),(43,1139547609687761010),(44,108208048306936699987476518),(45,1302552),(46,986402131270672523),(47,113260301246479),(48,69823435918420483672301593),(49,1302675),(51,47521787338733452763676324387493175311),(52,1925166),(53,8154438272207464882201),(54,15503917263),(55,7600878292668978028559),(56,120406858940439),(58,1288079526508879883),(62,1841989291702673418),(63,7822351843439678726283),(64,716157013214765191),(65,30238650351641),(66,119859249930267),(67,119857236664342),(68,6936818041062712983666),(69,113810125045895),(71,2454453839877118463421898794680342),(73,1053962171250368591),(74,1121516167875862643),(75,9335038906177552965786),(77,139103925870706),(78,120409073991837),(79,65894058065304357844541462),(80,1058466873409732722),(81,128650578813027),(82,87421510361223),(83,9865936922),(86,50032745373715),(87,66499000662538279307149450),(88,927840491163475983),(89,1837662170402979919),(95,1253392),(99,14698569842),(100,157232243359766),(102,76170960693846113145552943),(104,9334894774494520754291),(109,7261870236196289693586831184224263),(110,134154512908402),(111,481918149437284378),(118,842271545871089778),(119,9297870667656605327377),(121,8634112174819372351602),(122,15705333875),(124,3357703781616747536407),(125,50031738740750),(127,8043618185727237677083),(129,71031291804385585078034547),(130,856720400505489511869548060688),(131,819754100241612915),(132,14315155337492139024463),(133,481917599077490714),(134,981901281160478835),(136,15090724712026491559950),(137,252563647029520802937779109898),(141,981897978934591576),(149,126458669998286),(151,986403779128803475),(152,102814874558598),(154,9335047917221608341619),(159,23623073880),(164,14563876943),(167,139104933027954),(168,128658297176111),(169,517946396431958042),(171,139104664330354),(174,8634112154473641828406),(176,1693419988130267192),(177,1117009269914534038),(182,157232243326990),(183,157232243359758),(184,14295916658),(187,14161174642),(188,120409073868934),(199,134704335839346),(201,23623073872),(204,102816350888050),(211,981886983817855034),(212,5906227217),(213,1139547610090717298),(215,86871082655759),(217,75264192600716640591093934),(218,193522435817501),(222,9335174031760170655916),(223,15503327313),(224,1558296054712582170),(225,100065289355292),(226,2080555022),(228,76473745587108477205397618),(229,120410080493682),(232,32340684347767820887670790),(235,1139531116342124698),(237,17531121683048928624328710),(239,15436898419),(244,4243233054552609906714),(245,9187460449436949430387),(246,1103501218133999731),(249,8389353552),(254,1414190210337841178),(255,6936818041062914310258),(257,753752),(258,224306479620121),(261,100955858448253203230482449),(263,1695790),(264,396360199998488593),(265,106394770402113085169139856),(268,30790016974870),(272,1139547610761887858),(274,213311497658440),(275,9335174026812032729202),(283,37782879731931553494065183),(285,8389328925),(291,17833685210871661313736710),(295,76171514100675225480020118),(297,76473708729631534552023155),(298,347),(299,413),(301,432),(302,420),(304,416),(305,428),(307,424),(314,2080587798),(315,990912328102273183),(317,1139547609621012594),(330,8634062628076712738963),(331,124258908258418),(332,1017933924792713330),(333,9335106446426121814188),(334,9335169523759611019379),(335,720976),(336,76171514150217021142925427),(343,10067058771),(344,6899902032168378056819),(345,6899902034917157068915),(347,121510196109427),(349,981898528287678579),(350,56826413437437135541125235),(351,63779392733266),(354,1139547610090455154),(355,986402128519151755),(361,120411019862130),(364,753744),(367,9335110971468977643707),(368,138546586230899),(369,1058449279075737739),(376,1139547610761625714),(378,1751930493697449994),(379,8043618185734217187342),(386,6936818032266620067982),(387,76473708729631534216478835),(388,12322780866295170981919),(390,1135044010798555251),(391,1139547610493157490),(392,120407999996018),(395,10552519497145680912406),(396,120406859235442),(401,216059672625224),(409,481918149437308975),(411,1286168),(412,15906685155),(419,1139547609687883890),(422,981886983817895994),(423,76171514150219770190430323),(425,1288079525166702614),(427,931043344219167655751412285492),(428,6107562013),(433,856689267197407851383156326406),(434,26391433527334),(437,409875946682949654),(441,463901001410535438),(443,43433863667734),(446,12987624833859011608668),(447,517946946456313882),(448,8634062630277010899082),(453,1058466873409265803),(455,8523382169133691535474),(456,50031738740758),(459,463901001343385614),(462,1558295504352788506),(464,851280397144834163),(469,1558295504352665629),(470,1504246261309063182),(471,50583642456090),(473,193520154042445),(475,8080606234080112173199),(482,8154397743114857177230),(484,1288061931101593622),(485,1139547610493419634),(486,1053939631262097546),(489,113252852031503),(494,6369256027706776000641441565368346),(495,1103481976277581939),(497,1135041810433212531),(498,63779392602162),(504,120411019985010),(506,950359589014364275),(509,103366643605651),(512,138553096110160),(517,1810512),(531,14564294809),(533,3481903),(541,563016481593032760),(561,139103053766856),(574,193522167308361),(583,9298145413631751454874),(584,1711436585663037469),(585,16644243548),(588,222109000056931),(598,13825728593),(608,13208413748962376736809),(654,12765561280206010277919),(662,100953275647418391828496463),(673,136903694917813),(684,13355929156955920621615),(701,842269349062525062),(702,1139547611298758872),(703,6774587278111916776881606179225670),(704,563016481593065532),(707,213856219643910),(709,216055242899462),(712,222652312666118),(713,224851335921670),(716,3514655),(717,3547451),(721,1135043455740772441),(724,126456051392551),(729,3383583),(733,136905573728409),(734,3547423),(736,1288059732078313497),(744,3547439),(756,3547447),(767,3099395317538511470598),(768,8389353560),(771,224306009833544),(780,3514703),(783,3187027),(789,3514715),(793,8389263389),(795,3514721),(798,8195009592078595304595239553302568),(801,3449191),(802,3481959),(806,3416427),(807,3481963),(813,3449203),(828,8486340029207381065789),(831,1288072926217814033),(832,8633918497494601515146),(834,1053958323832209555),(837,1892398),(848,1288061931101593614),(875,1288055334031802385),(876,10551947467966604615705),(877,6715398548333900587023),(895,102815746990234),(921,1892430),(927,16644243545),(937,3099395317540793450536),(941,1058466873409683663),(945,11142297321521979711530),(946,14631010397),(948,13825605713),(952,11142315338119512449038),(956,14027399318),(960,1288059732078305294),(966,3449143),(976,213310893555784),(977,990912328437547147),(980,139100771729562),(983,102815008776326),(989,3416411),(1000,11437499272096421175334),(1002,8486484158686758821927),(1006,102816753819802),(1008,1918659564040838266886),(1010,11142315338119445266446),(1014,13208332681418425950255),(1017,139102985822269),(1020,8633913996085943459883),(1026,139104597278907),(1034,120407194755214),(1036,115462613680263),(1038,1121530463070650568),(1047,102815948423322),(1053,136905573990569),(1054,8154384215269987958920),(1055,1135026962529230864),(1057,120410617782426),(1084,1139544861848600780),(1094,12765561280205473407007),(1095,94904624852840169098043423),(1096,1058466873409683661),(1102,986403780672577675),(1104,102816283861146),(1107,1288072926217846801),(1128,12765709898993713274909),(1129,102816485294234),(1134,139104060407965),(1144,139100771664026),(1146,127008089751687),(1150,1396214294534086678),(1153,13355924648408021327914),(1156,14496194583),(1157,1666466566462398514),(1159,121510733349021),(1160,118760544657543),(1163,136904701452438),(1164,136905573728345),(1166,16711885004),(1175,136904701575337),(1177,7600878300365559554063),(1180,130306826453197),(1183,986403230916870298),(1190,1139547610359202005),(1200,121510599155912),(1214,12617973809),(1215,136905574121644),(1216,11437499272096421175318),(1223,87421510377614),(1224,1842004685268148230),(1225,1824007878944710662),(1231,103366643761299),(1235,1139531116342476954),(1240,98416425255046),(1243,1035943376841785478),(1258,927828394320977935),(1261,7600896314770914394139),(1262,102265185861659),(1270,1139544861848338604),(1271,1139544861848338603),(1274,1116978479696125980),(1275,1117012564556595289),(1276,837755298839748666),(1280,6604650535400697315462),(1282,138553096110173),(1288,139100771778736),(1304,134704335896755),(1308,1049465171511754958),(1309,139100570378413),(1316,1135022565288525917),(1351,136901815558313),(1379,8486430115490425069607),(1382,139100771729578),(1386,1630433370859986986),(1401,1751932692720738310),(1403,921139219441970303187357696050),(1410,11437526291494759424041),(1411,6288294709540321106910483858055195),(1412,1823983689688825871),(1420,10551947481162623344671),(1425,119857236664347),(1431,134702188298408),(1433,120407060603014),(1448,139104597393589),(1453,99517682008208),(1463,1116994972370542650),(1468,1135020366264770638),(1470,16912711773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539286 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb8c17483110125 0x14b2046c7af0046 0x86430c80d9095a 0x1b438387af04c6) (w 0x18600a86eb00c2 0x2c8c36e830103fd 0x1eec30c839d0612 0xf3c130826306ce)) (q (w 0xcb41f884130e26 0xcec38f8707067e 0x141c1bb86dc8127 0x36436a87070153) (w 0xcec19f81790632 0xd9c184868a816b 0x98c30c80b50e26 0x1c7c36a8707065a))) (q (q (w 0xdd444e40b58676 0x24181808c817b 0x106411d408d8332 0x5f4361833f00c2) (w 0x2d4046872b00b6 0xcfc19d870709fe 0x8ec395405b847e 0x23439940b58832)) (q (w 0x6043588061016a 0xc11f817d0d86 0xdac05e871280c3 0x36420c84270812) (w 0xc4402d82ea811b 0x21c063840f02f2 0x4c07e86c3011a 0x36436a8015000e)))) (q (q (q (w 0x2d64508b22811b 0x3b405c8039014e 0x1b5404680398012 0x5e418882ea811b) (w 0x4c06c80870173 0x2f636a8039000e 0xe40038013010d 0x1ca2043c0d902d2)) (q (w 0x1bac02a82ad0086 0x1da40f94055802a 0x1c4c39585050306 0x1ebc03080b90f52) (w 0x1c4a030c0630012 0x11e202ac02300aa 0x210c478837b0256 0x2e6188889d0892))) (q (q (w 0x1ac40308055018e 0x5f43d780e90012 0x2e202ac0d900c6 0x66400980c702f2) (w 0x23405e8039010e 0xc62009c0550daa 0x1d941d7403982f2 0x80a02ac7131646)) (q (w 0x1863b28055055e 0x21e0098039030e 0x8fc36e85a90525 0x1b0c18088a10112) (w 0x21c35880e10db2 0x98c2cc87130dd6 0x4c01c825b0bd2 0x4c40304087802a))))) (q (q (q (q (w 0x1860098039010e 0x3b4053810f0169 0x5c400c40878012 0x105420b85050082) (w 0x1c18088a100b6 0x4c01c808700c2 0xfc40280cc8033 0x5a404486dd0a0a)) (q (w 0x105c0c7801909fe 0x4c01c806100b6 0x1cac12a88d08083 0x105c1e780410606) (w 0xe4030871300b6 0x10600c86c30026 0x15ec36e85050199 0x6402082eb0f52))) (q (q (w 0x21c003806109fe 0x66009803902d2 0x60402187650925 0x1c4c00c86d502fa) (w 0x1ac200cc0130072 0x1b5400a86eb0106 0x52404984148073 0x13fc28287070072)) (q (w 0x43c3d786d500c2 0x2fa009c0130032 0x1c1c16984190422 0x58a00cc0c71032) (w 0xc0c13d857702ae 0x6d409f872b089e 0x4c1698419018e 0x1ac42e085b30c62)))) (q (q (q (w 0x4c00a86eb0032 0x6406c82748033 0x1400186c30296 0x660b4810f0026) (w 0x1ca439f82ad011d 0x1ac400a86eb0086 0x61c35880e10073 0x1bac00c81390e26)) (q (w 0x13200cc10f002a 0x1c4c02180418e7e 0x50c131863702fa 0x1b540c080190daa) (w 0x61c02a40198032 0x1c1c40c8055879e 0x3ac0c086d50292 0x154209405b8026))) (q (q (w 0x60407586d500b6 0x8fc10c40558026 0x38401c8b231142 0x1c4c0218729055a) (w 0xe600a86eb0d62 0x3dc04580810235 0x1cfc01c86d502fa 0x4c38980190086)) (q (w 0x17a447e403980aa 0x4fc293863b01ba 0x1ac439482ad00d6 0x3dc2278961005e) (w 0x210c20c80d901d6 0xb4c22683190892 0x1400c8039018e 0x4e00a86eb0026)))))) (q (q (q (q (q (w 0xac200cc27d03d9 0xb3c04f402f802a 0xf141aa840e8073 0x10e15b8463066a) (w 0x2c04b87790775 0x156225844d07ee 0x17434c80ef0df1 0xef41dd8335012e)) (q (w 0xfdc28486dd05b2 0x113c226800b058e 0x1c6202dc37b0896 0xb84394405d8146) (w 0x24fc20383ba80c3 0xfdc030824f0542 0x1134282800b0896 0x145411f87a906f6))) (q (q (w 0x196c02d805d057e 0x14141e7850104ba 0x1134063837b089a 0xdec226405b86f6) (w 0x20f40c5802c80c3 0x1440f781910402 0x243c231848f074a 0x16c1bd80030f46)) (q (w 0x1ca2016c5010a12 0xc2028c72b0b02 0xbb4173806b847e 0x97432d844f00a2) (w 0x118c1dd8407069e 0xb4225893f0a0a 0xb6280837b00c2 0xb4193833500fd)))) (q (q (q (w 0xdec0e5805b06f6 0x14620c8202805b 0x112c22783b9082a 0x1134005837b005a) (w 0x7a4347402d86f6 0x5bc36b86db0d2e 0xa6436e82630b32 0xb40a3810f002a)) (q (w 0x16e28485010936 0xb40a3850101e5 0x10c2bc4061802a 0xb5c37784ed05da) (w 0x1fe41ee86e10ab2 0x4dc087815d0dd2 0x193412d859b008a 0x54016814704c2))) (q (q (w 0x10e28486dd0a02 0x1aba022c1e90df1 0x10c07080450316 0x43c02d806104ea) (w 0x51c28085090dba 0x7a414c4043805a 0x126c36486d30d96 0x1b7400a85010086)) (q (w 0x5040a3810f0a12 0x1122016c505005a 0x7e40ed4043818e 0x1161b3890309b2) (w 0x16e38582ad0d51 0xec1e8841f0bfd 0xeac09f8193070e 0x18ac31b816f111a))))) (q (q (q (q (w 0x164a01dc4570b32 0x71413a80790246 0x166403a820500fa 0xe2416c406184c6) (w 0x98c30c83bf075a 0x5bc03c836280fb 0x19e13a816f00ce 0x1fe3d0841b0405)) (q (w 0xbd407c841b0f41 0x206131859900ea 0x16641df83c100cd 0x1b72033c2630c56) (w 0x74c3f04083808e 0x162c3044087839e 0x23641f81048113 0xfc40638939084d))) (q (q (w 0x24e060810c811f 0xeba04bc10f02a5 0x20204fc2751212 0x95c31883910766) (w 0xf8407884128147 0xa941968058814f 0x3640058291081e 0x16609182748017)) (q (w 0x1aca05ac1dd0db9 0x16442e240b98c02 0x3437240bd834a 0x702060c6e10d6e) (w 0x202061c2d90752 0xecc37e86e108fa 0x422040c2630c6e 0x1bb439180f905ea)))) (q (q (q (w 0x316131859900ea 0x161a065c4190415 0x1ba43d08367015a 0x28c131859900ea) (w 0x30c062845108fa 0x1e413a86370766 0x28e131859902de 0x2ac1268b090bb1)) (q (w 0x11740c940ad84d2 0x186406540c3877e 0x96c131829f0b7a 0x106c05940c58786) (w 0x2ce061847d0c0e 0x9d4227810f0085 0x37c36e40cb8406 0x33e072816c819b))) (q (q (w 0x98c31581290145 0x180420c809e8147 0x1e406740d388aa 0x33e21481b280f3) (w 0xf3c43c89390ae5 0x35628885150a4e 0x1a4a05ec1b70179 0xd4c18b80d78312)) (q (w 0xd1c02b81bc81bb 0x26406e40e7829e 0xe613185990072 0x6c062818b0119) (w 0x5420983cf0066 0xce06c82630c56 0x106421680b90035 0x1c3422a851c811b))))))) (q (q (q (q (q (q (w 0x104c01983cf0e02 0x13fc070871f011a 0x98c315803901b2 0x5401f80e70df2) (w 0xe4405487008067 0x23405486f0811b 0x2c6406b8034811b 0x31428386dd00f6)) (q (w 0x126201ac2630b32 0x13b436e85591612 0x1c3418a85790a0e 0x3407d80d30d76) (w 0xd4380802b0e0a 0x13fc01f84a102d2 0x234130864d01c6 0x1bcc04086f08057))) (q (q (w 0xcc00a808d0056 0x1a940c5806e8057 0x1b8c370806101f6 0x5401580338dca) (w 0x166458c868a8057 0x1aea01ac71304c6 0x1c04354800d030e 0xd601c80e1006a)) (q (w 0x1a3c102818b0d4d 0x1d402c867f0b26 0x7aa01cc2630b32 0x104c47a801f016e) (w 0x106448b82cb125e 0x36407080f90d4e 0x1bcc37880790072 0xac1318599006a)))) (q (q (q (w 0x161c112807e803f 0x1e403a808100b2 0x1bcc378847d0766 0x166400f80350dfa) (w 0x5412b82630c62 0x7c00a8032803f 0x66c0fd8230803f 0xdb419987e50ee2)) (q (w 0x49430785d30226 0x11c03e899115e6 0x3142e8868b00f6 0x10d4250824904b6) (w 0x7c37c80e501c6 0x2c2431e402b8152 0x54c0b781e9039e 0x2c1432d82630b32))) (q (q (w 0xce124825d0f1a 0x1b74019818713b5 0x38c07086a90a0e 0x1bc438584a102d2) (w 0x61c02d40338056 0xcc13a821913b6 0x5a401586f10492 0x43c28380828067)) (q (w 0x364019801f0632 0x141c17680cc806b 0x23c2278b790af2 0x1c143548b330406) (w 0x106419f80350de2 0xc641f88417021e 0x36427f80e1018e 0x2a401ac01f0066))))) (q (q (q (q (w 0x1064232838e8073 0x31c06580431086 0x5a413a810f13b6 0x7c01980350072) (w 0x16ec48584128067 0xa4a01ac2cb085a 0x9244c08121017a 0x38401a86a88073)) (q (w 0xd6378824901b2 0x3c01c818913a9 0x9d4149803713b6 0x1bc41248035038a) (w 0x9743c6865b0056 0x3e01984a102d2 0x3841f8842d0d61 0x3c019801f01b2))) (q (q (w 0x141c36e807b038a 0x1a840e1400f8e0e 0x1a3428386dd1266 0x16643718169018a) (w 0x54370801504c6 0x1c72007c505001e 0x7a458381a1046e 0x1e340ea86eb0492)) (q (w 0x7e12d85d104ba 0x152015c46b11b9 0x118c06c8065026a 0x1adc05783c90d42) (w 0x137c27683610056 0x754373815d0052 0x98432682630b32 0x5a400a800f003e)))) (q (q (q (w 0x2c1a019c71f005a 0xde12481e90b52 0x1e3438f81d50066 0x5412d85d104ba) (w 0xac35b4033801e 0x24cc01486a109da 0x7540b480150dce 0x16640ea8033006e)) (q (w 0x174412e878d04c6 0x3c38f801f04b6 0x16442fc4033802a 0x1cc055824505f6) (w 0x223c06f81fd00ee 0xbdc01481550722 0x1b9c06086e501fe 0x96c2cd81d502d2))) (q (q (w 0x2c1a014c00f002a 0x9240f4888f0faa 0x7c2b180330052 0x96c3c685d10b36) (w 0x754007801504ba 0x2b54225401f8e3e 0xa62014c46b0056 0x7c007849b002a)) (q (w 0x2b406f40338dba 0x5a417b83910216 0x97a01bc0ff0dca 0xe60d582c502ee) (w 0x7c38f8015006d 0x1c4a01bc0330dba 0x214021c72b01a6 0xd5c0dd824680ab)))))) (q (q (q (q (q (w 0x7ec17d815500a6 0xd942fc8665079e 0x1cc58482c5052e 0x8fc120828b050e) (w 0x37c0b780e301ca 0x158c04282750216 0x19a42cc862b00aa 0x126c01b825704c6)) (q (w 0x7c38f81d5001e 0x1ab200fc0330dba 0xfb41ea4033830e 0x201bc5150a22) (w 0xfb41ea862101b6 0x125428a85110a4e 0x1e3412487190062 0x3c12e865b0c86))) (q (q (w 0xa6409081250252 0x12c38f849b002a 0x19e2029c085001e 0xdc24a871d0066) (w 0x54c0ec80010c42 0x10d414c837f0492 0x10c12e865b002a 0x9d407180e501c2)) (q (w 0x12c38f849b00a6 0xb141664033801e 0x64451d818707ca 0x13ec2938a31032a) (w 0xf3c2bb844b0732 0xc54235802b05a2 0x544ee802903ae 0x984326849b02d2)))) (q (q (q (w 0xa6042810f001e 0xdc015c4950e31 0x54c0ec80010c42 0x5421a82990492) (w 0x1afa021c25d0cb6 0x1c3c356800d030e 0xbec01d8036801b 0x17dc331862115ee)) (q (w 0x144417a800104de 0x54c24a81f703b2 0x97432d837f0492 0x9d407280e304c6) (w 0x1c4c05187068003 0x4284803f0392 0x3940708043001a 0x158c014827501c6))) (q (q (w 0x126c00a804b0066 0x600f871f001e 0x10b420a400d8a06 0xdb4184832d0d62) (w 0xd403e89910c1e 0x3640b580e501c2 0x97432d82630c32 0x2b1c149401f824a)) (q (w 0xaa4394402986ee 0x1f440e781b90fc2 0x125c0d0839706e6 0x7c31f8623006e) (w 0x494090816b1322 0x39421a865b09a6 0x92400085010052 0x3436e825d0f1a))))) (q (q (q (q (w 0x1a4200fc015001e 0x11c36b86a90316 0x140401480e1003e 0x166436e8001002a) (w 0x3412e878d04c6 0xd2007c249001e 0x21a00fc0010a02 0x9b400f8729160a)) (q (w 0x38c07282170fa2 0x9d40b7837f02a6 0x9240078085008e 0x1e3413185990dba) (w 0x3e006825d0cb6 0x1c41bb85010e0d 0x109c354401f821e 0x80c227875b1122))) (q (q (w 0x3841f880c70832 0x7c023827501b2 0x14040238706803f 0x4007801f010a) (w 0x2072000c00d0dba 0x150c209894d07c6 0x4025400d864e 0x38c04483308003)) (q (w 0x437c400f81ca 0x2e005800c8003 0x69a006c7690815 0x436a401f96de) (w 0xf3c07b88188003 0x125428a80630012 0x196c38f85050e32 0x1be4124802d04ba)))) (q (q (q (w 0x83a014c0010a02 0x27dc4fa811f03d2 0xac288401f803e 0x254036881d0a4e) (w 0x1be4124825d0cb6 0xa40268419003e 0x140438f82630c6e 0x7e000817d0302)) (q (w 0xa63b4873f053d 0x29c19689110011 0xe2c210845f0afe 0xd3435386b913f2) (w 0xfbc22784d30de2 0x3dc004402b8832 0xf94293857c8067 0x29c0198413079e))) (q (q (w 0x92420c844f0716 0x98c30c80290056 0x60c3b482d9053e 0x7c000818102fa) (w 0x1da40be82d90eca 0xae00f80010306 0x5f40158b7d05b1 0x7c00081830ed2)) (q (w 0x7a40ac83328057 0x125438185070dba 0x9241ac870101aa 0x1c7c0be86f10d76) (w 0xb64227825d0cb6 0x40c187690056 0x25c2254033803e 0x1824008836109ae)))))))) (q (q (q (q (q (q (q (w 0x1ab422f84210646 0x186406a84950d7e 0x113c12e865b04c6 0x82008c24907de) (w 0x1b740ea83330fe6 0x1d9400882490a0e 0x5f40c080330df2 0xb64227829f0e3e)) (q (w 0x40c187690056 0x5f416c8b7d003e 0x7c00081830ed2 0x6040c180288023) (w 0x88200fc5010002 0x419c8183001a 0x140427f801f044e 0x8ea006c011002a))) (q (q (w 0x7e361872b0e7e 0x106422780a11409 0x14043b4801705b2 0x34000818302fa) (w 0xa643b2400d8022 0x4400a873f0406 0x5f40c0800d0936 0x141401440218002)) (q (w 0x8400081810306 0xbc41d1891c8043 0xf2c4bf831b00ae 0xe424d84ab061e) (w 0x3400a809b029e 0x1c4a010c0110042 0x1b0c39580250532 0x19cc000817d0df2)))) (q (q (q (w 0x96c12b862b0b36 0x9600a849b04c6 0x1b0c39581bf0c65 0x94000818302fa) (w 0x3438f80110042 0x27d40d486ba8003 0x11841be400d8d12 0x3600b800d0b46)) (q (w 0x7c2008c2150121 0x79c36e4021842a 0xa611186dc804b 0x1a12015c2150479) (w 0xacc36e4033842a 0xde54786dc806b 0x1a0201cc21516b5 0x85414a403b842a))) (q (q (w 0x12e10a83cc8087 0x1b72029c2150535 0x85406740238046 0x5400086ea80ab) (w 0x15e27887528003 0x202ac4c700a9 0x4c0004059859e 0x94c0148a108027)) (q (w 0xa60008303016a 0x2b344cf83df13d9 0x4181802901a2 0x1ac024402980d2) (w 0x16e000825d0cb6 0x18cc01e83a90221 0x1b54395805d0166 0x95c31886eb0e0e))))) (q (q (q (q (w 0x1b0c394825b0b7a 0x83c0e6871f00b6 0x18e04e800080b7 0x90c248841b00ad) (w 0x30c23e81b50982 0x1cac02e803105c2 0x18c437587070e32 0x99c32282570ce6)) (q (w 0x1ca4018c25d0cb6 0x1c7c10780630d86 0x15e034802900b6 0x9c1818037032d) (w 0xaf448c40278002 0x1da41f08b2f053e 0x1240c48381006e 0x9405a81390602))) (q (q (w 0x1e0435840258002 0x18cc3b483a90316 0x1cac02e86c3007a 0x9c01286eb0e0e) (w 0x96c2de81cd016a 0x15c36a80690e3e 0xe02012c001041e 0x234c175803507ea)) (q (w 0x2fc35840358002 0x1c1c07088a7006f 0xd408782750dd6 0x16f436a820f004a) (w 0x2012c06904b6 0x78c000403585fa 0x1260a18000807b 0x202bc2dd0001)))) (q (q (q (w 0xc04000405b825a 0x1b6173800080c7 0x2037c2eb0001 0xc0c0004071816a) (w 0x1de17f800080eb 0x203ec1e10001 0xcc000407f8f5e 0x20616f80008067)) (q (w 0x2017c02f0001 0x2844000408391e2 0x21e15e8000810b 0x2044c82f0001) (w 0xec000408d8fba 0x23e13b80008077 0x2048c6ff0001 0x10c00040979142))) (q (q (w 0x2661fd80008087 0x204dc1030001 0xac4000409d860a 0x28e3d480008143) (w 0x2053c8d30001 0x8c000405380a6 0x8e02c80448003 0x9600a80250025)) (q (w 0x1b0c0c381890425 0x1a412b86310062 0x83c034871f0e52 0xa600980250052) (w 0x9e0418071004d 0xc607080610dc5 0x24a013c0270051 0x1aa2022c413129a)))))) (q (q (q (q (q (w 0x1bac216829f00ce 0x1c4c01880450832 0x16f408780c901b2 0xc610786d504b6) (w 0xb1402b803f068d 0x1a424d80270062 0x9e0148025041e 0x1c1c38f80790045)) (q (w 0x34c091812700ba 0x193c12d85bd00d2 0x1bac395871304ce 0x9c10780130daa) (w 0x60008015004a 0xe8408382730641 0x634580008047 0x87a012c2c30641))) (q (q (w 0x10ac4ea80278b52 0x64042402984ce 0x26dc280804b13de 0x2ec00280070826) (w 0x28c03a810707ea 0xfd44db40198002 0x1403180970132 0x41c04b801e8063)) (q (w 0x6428080290316 0x7a01fc001039a 0xa40c5803f0062 0x640e680010a02) (w 0x1b6436b8036803f 0x1b0c0168713022e 0x1b5437580970076 0x196c03582630b32)))) (q (q (q (w 0x400f815104ba 0x14440e401f8032 0x112c1f18325089e 0x28e2018c44d091e) (w 0x14441d856107c6 0x6242748031140a 0x65c16485010052 0x640e68001007a)) (q (w 0x2c8c04f401f803e 0x62450282030832 0x6bc10f40298e26 0xc6133842b0b52) (w 0xec08383f5025d 0xc40004037805a 0x73436a80370052 0x544000801f0032))) (q (q (w 0x26da00cc001003e 0x140400283f50176 0x104a00fc0a100de 0x2ec0198a4900a2) (w 0x20c04880a100de 0x660008019003e 0x7e14e8207060d 0xa612182a90519)) (q (w 0x192430f899307a9 0xfa41a584c30c8e 0xa2c21d816107ca 0x95c334819b0512) (w 0x582018c0e50a52 0x87c0e882ab0376 0xa60188029043a 0x1d8a018c07700d9))))) (q (q (q (q (w 0x1c64133842b12fa 0x29c04681cd006a 0x6637580010032 0x654029827916a1) (w 0x3e1a2800e8067 0xde133842b0435 0x1ab2012c0350049 0x17a01ac6950316)) (q (w 0x98c2cc816f0a02 0x1b540008019021e 0x38436b8034807b 0x4131859904ea) (w 0x3c2524035821e 0x99c322805d0fda 0x1cc13a80470342 0x43c131859902de))) (q (q (w 0x400c803d006a 0x28a007c6eb0daa 0xa3c064823f021e 0xc8435482a501c2) (w 0x16f42f480b10316 0x141412d803313aa 0x3c000807b00ea 0x6c07c86a88033)) (q (w 0x104c4d38419085a 0x28c00f83f500aa 0x141403a80330106 0x364070816f021e) (w 0x412d81c50b7a 0x1b54007801901ea 0x6600784ff0dd6 0x65a00dc4ff001d)))) (q (q (q (w 0x8b401280230062 0x10c01781cd006e 0x7c19b8b22803f 0x16640b7810f061a) (w 0x6c0e280e104c6 0x17c000800f0032 0xb84014401f8002 0x17a4395871f0e52)) (q (w 0x174425082570cd2 0x71407280e304b6 0x4131859902de 0x64007801f07a6) (w 0x141436a80010036 0x3e00a86eb001e 0x6600080111401 0x28408381950041))) (q (q (w 0x263c004401b8076 0x3c04d80010022 0x400c803a803f 0x3dc15d4019801e) (w 0x8e1db88148043 0x401689b10075 0x3c0c1801e8053 0x41c051401f802a)) (q (w 0x65a018c0150066 0xc34012c02b004a 0x60c3b482d88057 0x24027808f089e) (w 0xaa017c00f005e 0x224012402b80fa 0x84a012c30d0056 0x6401282630c6e))))))) (q (q (q (q (w 0x4018802f0306 0x660078181003e 0x1002012c1510001 0x7c012402b8ed2) (w 0x60c00840198032 0x6400380f102f6 0x5a003c00f0002 0x7420c891d0102)) (q (w 0xc8401c81068023 0x5403a80a3010e 0x18dc008800c802f 0x29400b82630056) (w 0x5ec27f81df02fa 0x14001801b01ee 0x3c00381810002 0xd643894003802a))) (q (q (w 0x12402d87690d86 0xe00781830006 0x19401340058a02 0x20c0e68031013a) (w 0x96c2e8800f00ea 0x22003c0150002 0x22c01680290046 0x1c6400582a08013)) (q (w 0x98c31b804d0832 0x974321825b0bd2 0x5437585a9012a 0x2413186370082) (w 0x6040008505000e 0x3c001817d000a 0x124010807e8003 0x4c001800f0002)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h48 h55 h56 h59 h61 h80 h95 h96 h107 h111 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2539286 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1103 82),(R u98 Z2158 98),Z3633⟩,⟨Z331,(R u82 Z1332 82),(R u63 Z2396 63),Z3884⟩,⟨Z568,(R u96 Z1529 96),(R u127 (R u119 Z2846 119) 127),Z4104⟩,⟨(R u96 (R u80 Z809 80) 96),(R Z1901 u97 97),(R u63 Z3265 63),(R u96 (R u80 Z809 80) 96)⟩⟩,⟨⟨(R u65 Z129 65),Z1156,(R u48 Z2241 48),Z3703⟩,⟨(R u80 Z393 80),(R (R Z1392 u95 95) u123 123),Z2594,Z3918⟩,⟨Z630,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2960 u123 123) u125 125),Z4159⟩,⟨Z935,(R u98 Z1944 98),Z3397,Z935⟩⟩,⟨⟨(R u65 Z226 65),Z1236,Z2309,Z3786⟩,⟨(R u65 Z450 65),(R u96 Z1432 96),Z2656,Z3956⟩,⟨Z659,(R Z1795 u97 97),Z3004,Z659⟩,⟨(R u82 Z999 82),(R u48 Z2016 48),Z3491,(R u82 Z999 82)⟩⟩,⟨⟨(R Z295 u66 66),(R Z1283 u81 81),(R u48 Z2345 48),Z3841⟩,⟨Z518,Z1490,(R u119 Z2727 119),Z4034⟩,⟨(R u80 Z701 80),Z1852,(R (R Z3122 u123 123) u128 128),(R u80 Z701 80)⟩,⟨Z1057,(R u107 Z2103 107),Z3574,Z1057⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1114 82),(R u107 Z2200 107),Z3644⟩,⟨Z343,Z1349,(R u48 (R Z2457 u16 16) 48),Z3896⟩,⟨(R u80 Z598 80),Z1535,(R u127 (R u119 Z2852 119) 127),Z4111⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1910 34),Z3318,(R u96 (R u80 Z817 80) 96)⟩⟩,⟨⟨Z159,(R u119 Z1171 119),(R u107 Z2257 107),Z3738⟩,⟨(R u1 Z408 1),Z1398,(R (R Z2620 u55 55) u59 59),Z3928⟩,⟨Z634,(R u98 Z1739 98),Z2966,(R (R Z4163 u56 56) u120 120)⟩,⟨Z951,Z1962,Z3445,Z951⟩⟩,⟨⟨(R u65 Z233 65),Z1248,(R (R Z2325 u111 111) u125 125),Z3799⟩,⟨Z460,(R u96 Z1438 96),Z2682,Z3964⟩,⟨Z665,(R u34 Z1811 34),(R Z3016 u114 114),Z665⟩,⟨(R u82 Z1011 82),Z2041,Z3538,(R u82 Z1011 82)⟩⟩,⟨⟨Z305,(R u18 Z1293 18),Z2364,Z3858⟩,⟨(R u107 Z545 107),(R (R Z1497 u95 95) u125 125),(R u119 Z2742 119),Z4045⟩,⟨Z724,Z1867,(R Z3200 u61 61),Z724⟩,⟨Z1064,(R u34 Z2119 34),Z3579,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1121 82),(R (R u107 Z2218 107) u111 111),Z3680⟩,⟨Z349,(R (R Z1366 u31 31) u59 59),(R u48 (R Z2461 u16 16) 48),Z3906⟩,⟨Z619,(R u96 Z1540 96),(R (R Z2934 u59 59) u61 61),Z4128⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),Z3325,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1208 u32 32) u56 56),Z2269,Z3758⟩,⟨(R u1 Z424 1),Z1414,(R u119 Z2627 119),(R (R Z3936 u56 56) u120 120)⟩,⟨Z650,(R (R Z1768 u33 33) u43 43),(R Z2990 u50 50),Z4167⟩,⟨Z963,(R Z1984 u55 55),Z3458,Z963⟩⟩,⟨⟨Z244,Z1262,(R u48 Z2330 48),Z3808⟩,⟨(R Z507 u66 66),Z1464,(R (R Z2699 u114 114) u120 120),Z3975⟩,⟨Z669,(R u98 Z1828 98),(R Z3094 u59 59),Z669⟩,⟨Z1027,Z2070,Z3543,Z1027⟩⟩,⟨⟨Z310,Z1311,(R Z2376 u112 112),Z3868⟩,⟨(R u107 Z551 107),Z1507,Z2762,Z4053⟩,⟨(R (R Z749 u16 16) u31 31),Z1882,Z3222,(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1072 u81 81),(R u34 Z2131 34),Z3594,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1151 u31 31) u55 55),Z2223,Z3686⟩,⟨Z353,Z1375,(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3914 u56 56) u120 120)⟩,⟨Z624,Z1551,Z2947,(R (R Z4154 u56 56) u120 120)⟩,⟨Z917,(R u98 Z1937 98),Z3337,Z917⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1222 96),(R Z2299 u61 61),Z3763⟩,⟨(R u65 Z443 65),(R u96 Z1425 96),(R u119 Z2639 119),Z3945⟩,⟨Z654,(R u107 Z1781 107),Z2995,Z654⟩,⟨(R u18 Z981 18),(R u119 Z2003 119),Z3464,(R u18 Z981 18)⟩⟩,⟨⟨Z277,Z1274,Z2339,Z3835⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3980⟩,⟨Z681,(R u98 Z1839 98),Z3117,Z681⟩,⟨Z1043,(R u107 Z2091 107),Z3560,Z1043⟩⟩,⟨⟨Z318,(R u82 Z1323 82),(R Z2381 u112 112),Z3880⟩,⟨(R u107 Z557 107),Z1519,(R (R Z2800 u114 114) u120 120),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u80 Z755 80),Z1892,(R (R Z3227 u125 125) u128 128),(R u80 Z755 80)⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3603,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1107 82),(R u98 Z2160 98),Z3635⟩,⟨Z333,Z1337,(R u63 Z2398 63),Z3885⟩,⟨Z574,(R u96 Z1530 96),(R u127 (R u119 Z2847 119) 127),Z4108⟩,⟨(R u96 (R u80 Z811 80) 96),(R Z1903 u97 97),(R u63 (R u48 Z3267 48) 63),(R u96 (R u80 Z811 80) 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u119 Z1159 119),(R u48 Z2242 48),Z3706⟩,⟨(R u80 Z399 80),(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3919⟩,⟨Z631,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2961 u123 123) u125 125),Z4160⟩,⟨Z937,(R u98 Z1948 98),Z3399,Z937⟩⟩,⟨⟨(R u65 Z227 65),Z1239,Z2311,Z3787⟩,⟨(R u65 Z452 65),(R u96 Z1433 96),(R (R Z2670 u50 50) u56 56),(R (R Z3957 u56 56) u120 120)⟩,⟨Z660,(R u34 Z1801 34),Z3007,Z660⟩,⟨(R u82 Z1000 82),(R u48 Z2020 48),Z3495,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1285 u81 81),Z2361,Z3842⟩,⟨Z524,(R Z1494 u95 95),(R u119 Z2730 119),Z4038⟩,⟨(R u80 Z711 80),Z1854,Z3177,(R u80 Z711 80)⟩,⟨Z1058,(R u107 Z2106 107),Z3575,Z1058⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1115 82),(R u107 Z2205 107),Z3651⟩,⟨Z344,Z1355,(R u48 (R Z2458 u16 16) 48),Z3897⟩,⟨(R u80 Z604 80),Z1536,(R (R u119 Z2855 119) u120 120),Z4112⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1911 34),Z3319,(R u96 (R u80 Z820 80) 96)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1176 u95 95),(R u107 Z2258 107),Z3739⟩,⟨(R u1 Z420 1),Z1403,(R u119 Z2621 119),Z3930⟩,⟨Z639,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2968,(R (R Z4164 u56 56) u120 120)⟩,⟨Z952,(R Z1979 u55 55),Z3451,Z952⟩⟩,⟨⟨(R u65 Z237 65),(R Z1256 u17 17),(R (R Z2326 u111 111) u125 125),Z3801⟩,⟨Z471,(R u96 Z1439 96),Z2693,Z3965⟩,⟨Z666,(R u34 Z1813 34),(R Z3017 u114 114),Z666⟩,⟨(R u82 Z1012 82),Z2044,Z3539,(R u82 Z1012 82)⟩⟩,⟨⟨Z307,(R u18 Z1297 18),Z2365,Z3860⟩,⟨(R u107 Z547 107),(R (R Z1499 u95 95) u125 125),(R Z2751 u125 125),(R (R Z4046 u56 56) u120 120)⟩,⟨Z735,Z1868,(R Z3201 u61 61),Z735⟩,⟨Z1069,(R u34 Z2122 34),Z3589,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1126,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3682⟩,⟨Z350,(R (R Z1367 u31 31) u59 59),Z2488,Z3908⟩,⟨Z620,(R u96 Z1541 96),(R (R Z2935 u59 59) u61 61),(R (R Z4129 u56 56) u120 120)⟩,⟨(R u82 Z907 82),(R u34 Z1924 34),Z3327,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u96 Z1210 96),(R Z2275 u112 112),Z3759⟩,⟨(R u65 Z434 65),(R u96 Z1421 96),Z2630,Z3939⟩,⟨Z651,(R (R Z1770 u33 33) u43 43),(R Z2991 u50 50),Z651⟩,⟨(R Z964 u81 81),(R u119 Z1990 119),Z3460,(R Z964 u81 81)⟩⟩,⟨⟨(R Z270 u2 2),Z1265,(R u48 Z2331 48),Z3809⟩,⟨(R Z509 u66 66),(R (R Z1469 u31 31) u61 61),Z2700,Z3976⟩,⟨Z670,(R u98 Z1829 98),(R Z3096 u59 59),Z670⟩,⟨Z1037,Z2083,Z3545,Z1037⟩⟩,⟨⟨Z314,(R u82 Z1316 82),(R Z2377 u112 112),Z3873⟩,⟨(R u107 Z554 107),Z1508,Z2787,Z4055⟩,⟨(R Z750 u31 31),Z1886,(R (R Z3224 u125 125) u128 128),(R Z750 u31 31)⟩,⟨(R Z1074 u81 81),(R u34 Z2137 34),Z3595,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1153 u31 31) u55 55),(R u48 Z2235 48),Z3688⟩,⟨(R Z377 u16 16),Z1381,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3915⟩,⟨Z625,(R u96 (R u80 Z1644 80) 96),Z2948,Z4156⟩,⟨Z922,(R u98 Z1938 98),Z3339,Z922⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1225 96),(R Z2300 u61 61),Z3764⟩,⟨(R u65 Z446 65),(R u96 Z1426 96),(R Z2644 u123 123),Z3949⟩,⟨Z656,(R u107 Z1789 107),Z2997,Z656⟩,⟨(R u18 Z983 18),(R Z2006 u111 111),Z3465,(R u18 Z983 18)⟩⟩,⟨⟨Z281,Z1277,(R u48 Z2341 48),Z3837⟩,⟨Z513,Z1478,(R (R Z2722 u55 55) u61 61),Z4017⟩,⟨(R Z694 u16 16),(R u98 Z1840 98),(R (R Z3118 u123 123) u128 128),(R Z694 u16 16)⟩,⟨(R Z1044 u17 17),(R u107 Z2093 107),Z3561,(R Z1044 u17 17)⟩⟩,⟨⟨Z320,(R u82 Z1325 82),(R u63 (R u48 Z2385 48) 63),Z3881⟩,⟨(R u107 Z558 107),(R Z1526 u32 32),(R (R Z2802 u114 114) u120 120),Z4062⟩,⟨(R (R Z776 u95 95) u111 111),Z1893,(R Z3229 u128 128),(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3613,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1108 82),(R u98 Z2161 98),Z3639⟩,⟨Z340,Z1341,(R u63 Z2402 63),Z3886⟩,⟨(R Z590 u16 16),Z1533,(R u127 (R u119 Z2849 119) 127),Z4109⟩,⟨(R u80 Z814 80),Z1905,(R u63 (R u48 Z3270 48) 63),(R u80 Z814 80)⟩⟩,⟨⟨Z139,(R u119 Z1162 119),(R u107 Z2252 107),Z3733⟩,⟨Z402,Z1394,(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨Z632,(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),Z4161⟩,⟨(R Z940 u17 17),(R u98 Z1949 98),Z3434,(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z231 65),Z1242,Z2320,Z3789⟩,⟨Z455,Z1436,(R (R Z2673 u50 50) u56 56),Z3959⟩,⟨Z663,(R u34 Z1802 34),(R Z3013 u114 114),Z663⟩,⟨(R u82 Z1007 82),(R u48 Z2029 48),Z3505,(R u82 Z1007 82)⟩⟩,⟨⟨Z300,(R Z1286 u81 81),Z2362,Z3848⟩,⟨Z529,(R (R Z1495 u95 95) u125 125),(R u119 Z2738 119),Z4040⟩,⟨Z716,Z1855,(R Z3198 u61 61),Z716⟩,⟨Z1059,Z2109,Z3577,Z1059⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1119 82),(R u107 Z2211 107),Z3661⟩,⟨Z346,(R (R Z1363 u31 31) u59 59),(R u48 (R Z2459 u16 16) 48),Z3901⟩,⟨Z615,(R u96 Z1538 96),Z2912,Z4113⟩,⟨(R (R u80 Z825 80) u112 112),(R u34 Z1912 34),Z3321,(R (R u80 Z825 80) u112 112)⟩⟩,⟨⟨(R Z191 u66 66),Z1182,(R u107 Z2259 107),Z3741⟩,⟨(R u1 Z421 1),Z1404,Z2623,Z3934⟩,⟨Z647,Z1746,Z2969,Z4165⟩,⟨Z960,(R Z1982 u55 55),Z3452,Z960⟩⟩,⟨⟨(R u65 Z238 65),(R Z1259 u17 17),(R (R Z2328 u111 111) u125 125),Z3803⟩,⟨Z472,Z1444,(R (R Z2695 u114 114) u120 120),Z3969⟩,⟨Z667,(R u98 Z1826 98),Z3071,Z667⟩,⟨Z1023,(R (R Z2058 u112 112) u120 120),Z3540,Z1023⟩⟩,⟨⟨Z308,(R u18 Z1299 18),Z2374,Z3861⟩,⟨(R u107 Z548 107),Z1500,Z2753,Z4048⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1877 u33 33),Z3220,(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1070 u81 81),(R u34 Z2125 34),Z3591,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1129,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3683⟩,⟨Z351,Z1369,Z2499,Z3912⟩,⟨Z621,(R u96 Z1542 96),(R (R Z2938 u59 59) u61 61),Z4131⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3333,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z201 1),(R u96 Z1213 96),Z2276,Z3760⟩,⟨(R u65 Z440 65),Z1423,(R u119 Z2632 119),Z3940⟩,⟨Z652,(R u107 Z1777 107),Z2992,Z652⟩,⟨(R Z966 u81 81),(R u119 Z1996 119),Z3462,(R Z966 u81 81)⟩⟩,⟨⟨(R Z272 u2 2),Z1268,(R u48 Z2332 48),Z3823⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u61 61),Z2710,(R (R Z3977 u56 56) u120 120)⟩,⟨Z671,(R u98 Z1836 98),Z3111,Z671⟩,⟨Z1038,(R (R Z2086 u33 33) u43 43),Z3547,Z1038⟩⟩,⟨⟨Z315,(R u82 Z1319 82),(R Z2378 u112 112),Z3874⟩,⟨Z555,Z1509,Z2788,Z4059⟩,⟨(R u80 Z751 80),Z1887,(R (R Z3225 u125 125) u128 128),(R u80 Z751 80)⟩,⟨Z1076,(R u98 Z2145 98),Z3596,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1154 u31 31) u55 55),(R u48 Z2236 48),Z3691⟩,⟨(R Z378 u16 16),(R (R Z1389 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3916⟩,⟨Z626,(R u96 (R u80 Z1646 80) 96),Z2958,Z4157⟩,⟨Z926,(R u98 Z1942 98),Z3341,Z926⟩⟩,⟨⟨(R u1 Z211 1),(R Z1231 u120 120),(R Z2302 u61 61),Z3773⟩,⟨(R u65 Z447 65),(R u96 Z1427 96),Z2647,Z3951⟩,⟨Z657,(R u107 Z1790 107),Z2998,Z657⟩,⟨(R u82 Z997 82),Z2011,Z3467,(R u82 Z997 82)⟩⟩,⟨⟨Z287,Z1280,(R u48 Z2343 48),Z3839⟩,⟨Z515,Z1479,(R (R Z2724 u55 55) u61 61),(R (R Z4030 u56 56) u120 120)⟩,⟨(R Z695 u16 16),(R u98 Z1841 98),(R (R Z3119 u123 123) u128 128),(R Z695 u16 16)⟩,⟨Z1051,Z2096,Z3566,Z1051⟩⟩,⟨⟨Z329,(R u82 Z1329 82),(R u63 (R u48 Z2390 48) 63),Z3882⟩,⟨Z559,(R u96 Z1527 96),(R (R Z2805 u114 114) u120 120),Z4063⟩,⟨(R u96 (R u80 Z806 80) 96),Z1898,(R u63 Z3235 63),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),Z3620,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),(R u107 Z2198 107),Z3641⟩,⟨Z341,Z1344,(R u48 Z2446 48),Z3895⟩,⟨(R Z591 u16 16),Z1534,(R u127 (R u119 Z2850 119) 127),(R (R Z4110 u56 56) u120 120)⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z1906 34),Z3317,(R u96 (R u80 Z815 80) 96)⟩⟩,⟨⟨Z141,(R u119 Z1168 119),(R u107 Z2253 107),Z3735⟩,⟨Z406,Z1397,(R (R Z2619 u55 55) u59 59),Z3924⟩,⟨Z633,(R u98 Z1736 98),Z2965,(R (R Z4162 u56 56) u120 120)⟩,⟨Z948,Z1958,Z3437,Z948⟩⟩,⟨⟨(R u65 Z232 65),Z1247,(R (R Z2323 u111 111) u125 125),Z3793⟩,⟨Z459,(R u96 Z1437 96),Z2681,Z3960⟩,⟨Z664,(R u34 Z1810 34),(R Z3015 u114 114),Z664⟩,⟨(R u82 Z1009 82),(R Z2034 u56 56),Z3524,(R u82 Z1009 82)⟩⟩,⟨⟨Z302,(R u18 Z1290 18),Z2363,Z3854⟩,⟨(R u107 Z542 107),(R (R Z1496 u95 95) u125 125),(R u119 Z2739 119),Z4044⟩,⟨Z722,Z1866,(R Z3199 u61 61),Z722⟩,⟨Z1063,(R Z2115 u97 97),Z3578,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1120 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3670⟩,⟨Z347,(R (R Z1364 u31 31) u59 59),(R u48 (R Z2460 u16 16) 48),Z3902⟩,⟨Z618,(R u96 Z1539 96),(R (R Z2933 u59 59) u61 61),Z4127⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1916 34),Z3323,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z194,Z1188,Z2265,Z3756⟩,⟨(R u1 Z423 1),Z1410,(R u119 Z2626 119),Z3935⟩,⟨Z648,Z1752,Z2975,Z4166⟩,⟨Z961,(R Z1983 u55 55),Z3456,Z961⟩⟩,⟨⟨(R u65 Z239 65),(R Z1260 u17 17),Z2329,Z3806⟩,⟨Z486,Z1447,(R (R Z2696 u114 114) u120 120),Z3971⟩,⟨Z668,(R u98 Z1827 98),(R Z3093 u59 59),Z668⟩,⟨Z1025,Z2064,Z3542,Z1025⟩⟩,⟨⟨Z309,(R u18 Z1306 18),Z2375,Z3866⟩,⟨Z550,Z1506,Z2761,Z4049⟩,⟨(R (R Z748 u16 16) u31 31),Z1880,Z3221,(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1071 u81 81),(R u34 Z2128 34),Z3593,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1141,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3684⟩,⟨Z352,Z1370,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3913⟩,⟨Z622,Z1546,Z2946,Z4132⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1936 98),Z3335,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1216 96),(R Z2297 u61 61),Z3762⟩,⟨(R u65 Z441 65),Z1424,(R u119 Z2633 119),Z3944⟩,⟨Z653,(R u107 Z1780 107),Z2994,Z653⟩,⟨(R u18 Z972 18),Z1997,Z3463,(R u18 Z972 18)⟩⟩,⟨⟨Z276,Z1273,(R u48 Z2333 48),Z3830⟩,⟨(R Z511 u66 66),(R (R Z1471 u31 31) u61 61),Z2719,Z3979⟩,⟨Z679,(R u98 Z1837 98),Z3113,Z679⟩,⟨Z1039,(R (R Z2088 u33 33) u43 43),Z3559,Z1039⟩⟩,⟨⟨Z317,(R u82 Z1322 82),(R Z2379 u112 112),Z3875⟩,⟨(R u107 Z556 107),Z1510,Z2799,Z4060⟩,⟨(R u80 Z752 80),Z1888,(R (R Z3226 u125 125) u128 128),(R u80 Z752 80)⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3598,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1155 u31 31) u55 55),(R u48 Z2240 48),Z3697⟩,⟨(R u80 Z387 80),(R (R Z1390 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3917⟩,⟨Z628,(R u96 (R u80 Z1649 80) 96),(R (R Z2959 u123 123) u125 125),(R (R Z4158 u56 56) u120 120)⟩,⟨Z934,(R u98 Z1943 98),Z3375,Z934⟩⟩,⟨⟨(R u65 Z225 65),Z1235,Z2307,Z3774⟩,⟨(R u65 Z449 65),Z1429,Z2655,Z3955⟩,⟨Z658,(R u107 Z1792 107),Z3003,Z658⟩,⟨(R u82 Z998 82),(R u48 Z2013 48),Z3488,(R u82 Z998 82)⟩⟩,⟨⟨Z293,(R Z1282 u81 81),(R u48 Z2344 48),Z3840⟩,⟨Z517,Z1481,(R (R Z2726 u55 55) u61 61),Z4032⟩,⟨(R u80 Z700 80),Z1850,(R (R Z3120 u123 123) u128 128),(R u80 Z700 80)⟩,⟨Z1052,(R u107 Z2102 107),Z3572,Z1052⟩⟩,⟨⟨Z330,(R u82 Z1331 82),(R u63 (R u48 Z2392 48) 63),Z3883⟩,⟨Z565,(R u96 Z1528 96),(R u127 (R u119 Z2843 119) 127),Z4064⟩,⟨(R u80 Z808 80),(R Z1900 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u80 Z808 80)⟩,⟨(R u18 Z1095 18),(R u98 Z2157 98),Z3632,(R u18 Z1095 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
