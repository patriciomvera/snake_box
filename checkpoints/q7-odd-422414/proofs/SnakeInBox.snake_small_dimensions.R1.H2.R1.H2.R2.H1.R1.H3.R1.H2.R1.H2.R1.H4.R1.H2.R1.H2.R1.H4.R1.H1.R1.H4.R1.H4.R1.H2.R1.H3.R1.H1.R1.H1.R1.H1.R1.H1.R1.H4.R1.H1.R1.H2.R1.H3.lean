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
private def s2577457 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 100066027552796) (lf 155659) (lf 155659)) (lf 8486322021408760414342) (lf 99740291233316286277107722) (lf 68727597867123)) (node (node (lf 43433863553039) (lf 138550143057966) (lf 43433863553039) (lf 43433863553039)) (lf 1360112928808026126) (lf 12470404363979179180050) (lf 3514795)) (node (node (lf 10268893319) (lf 128658296356966) (lf 10268893319) (lf 10268893319)) (lf 101717107859607) (lf 121510733455517) (lf 3350935)) (node (lf 10537361549) (lf 16980091053) (lf 8121032777) (lf 3391859))) (node (node (node (lf 2617368583) (lf 100066161770526) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 7315529805) (lf 139104933028021)) (node (node (lf 113810124955783) (lf 119859250413626) (lf 113810124955783) (lf 113810124955783)) (lf 11879686289) (lf 14564253847) (lf 3244315)) (node (lf 14563877013) (lf 136901614297269) (lf 6375989279) (lf 3440975)) (node (lf 10671546511) (lf 696393) (lf 15906726059) (lf 3391869))) (node (node (node (lf 9740205143287027277830) (lf 12215148598) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 102815948431499) (lf 44535523139599) (lf 136904835801273)) (node (node (lf 3422724115) (lf 15704342595) (lf 3422724115) (lf 3422724115)) (lf 133603213615283) (lf 14564368537) (lf 3211559)) (node (lf 50029859659787) (lf 1414163272303001626) (lf 8929278099347788546210) (lf 3440993)) (node (lf 1466531) (lf 13490512007) (lf 139104127393965) (lf 102264245534736))) (node (node (node (lf 13624369291) (lf 16643981347) (lf 13624369291) (lf 13624369291)) (lf 7315267629) (lf 663631) (lf 139104597278908)) (node (node (lf 954848893111279762) (lf 15369715802) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416622771) (lf 120960977551514) (lf 3359031)) (node (lf 120409073901723) (lf 68723570860077) (lf 1612345298024710182) (lf 3359083)) (node (lf 56628003282983) (lf 15638012103) (lf 202317388120144) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 113260167282716) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 120410282221707) (lf 68727329415221)) (node (node (lf 43432789794823) (lf 113261912113206) (lf 43432789794823) (lf 43432789794823)) (lf 11745452199) (lf 6241820755) (lf 3244301)) (node (node (lf 12282159251) (lf 133056611369066) (lf 12282159251) (lf 12282159251)) (lf 101167352037526) (lf 139103053717661) (lf 3227973)) (node (lf 12684861581) (lf 9298010295745849426076) (lf 136904835915945) (lf 3277173))) (node (node (node (lf 4765048839) (lf 113260301500446) (lf 4765048839) (lf 4765048839)) (lf 32438747504683) (lf 14027432139) (lf 9298262528114529304756)) (node (node (lf 7600842263877932630150) (lf 128655343566906) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 32439284441139) (lf 14497136790) (lf 3359007)) (node (lf 17044376608787) (lf 136901614297257) (lf 193520355475544) (lf 3162451)) (node (lf 1302681) (lf 1745091) (lf 129207851638955) (lf 3383707))) (node (node (node (lf 2885787659) (lf 13825064995) (lf 2885787659) (lf 2885787659)) (lf 129205167055019) (lf 12322848423588720623630) (lf 1121530463204868280)) (node (node (lf 3422773267) (lf 16643981379) (lf 3422773267) (lf 3422773267)) (lf 133603213598867) (lf 1117012018828214424) (lf 3244331)) (node (lf 87421711769739) (lf 103916399648923) (lf 893029) (lf 3539297)) (node (lf 1384611) (lf 8486430125394151096454) (lf 1135037413527748780) (lf 15369109520))) (node (node (node (lf 95117487743115) (lf 100067235512366) (lf 95117487743115) (lf 95117487743115)) (lf 12684992683) (lf 5436448785) (lf 3187075)) (node (node (lf 17044108140563) (lf 136354072559706) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 6241869909) (lf 3506487)) (node (lf 8043492070650799079562) (lf 11658900734476825231388) (lf 15638257831) (lf 3506539)) (node (lf 56628003266567) (lf 15638143177) (lf 1990771) (lf 119856968712216)))) (node (node (node (node (lf 1597579) (lf 126454307012636) (lf 1597579) (lf 1597579)) (lf 11879653543) (lf 8043708269824413548682) (lf 112434676543674628493180980)) (node (node (lf 113809185431691) (lf 126456051843126) (lf 113809185431691) (lf 113809185431691)) (lf 26941189365777) (lf 7852499029) (lf 3522833)) (node (node (lf 12282159239) (lf 138554706460786) (lf 12282159239) (lf 12282159239)) (lf 66524279136309) (lf 1135028616763703452) (lf 3162439)) (node (lf 1288046537603203086) (lf 12617973936) (lf 1925227) (lf 3375481))) (node (node (node (lf 13355835527) (lf 126454441230366) (lf 13355835527) (lf 13355835527)) (lf 58827831894059) (lf 14832771277) (lf 66528305946681)) (node (node (lf 10035389090457605750796) (lf 13825065027) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 63225878470707) (lf 5973385241) (lf 3490079)) (node (lf 32437539397651) (lf 16711622825) (lf 1859683) (lf 3359067)) (node (lf 1253521) (lf 1876173) (lf 7315742797) (lf 3506559))) (node (node (node (lf 2885902347) (lf 1876003) (lf 2885902347) (lf 2885902347)) (lf 8633859947400709554314) (lf 14027448519) (lf 68727329235005)) (node (node (lf 10403111059) (lf 13825253454) (lf 10403111059) (lf 10403111059)) (lf 8929061901273685835922) (lf 51133398212635) (lf 3408175)) (node (lf 120407060603027) (lf 103366643826858) (lf 1941733) (lf 3359079)) (node (lf 1482921) (lf 7047028807) (lf 1892559) (lf 136349106503696))) (node (node (node (lf 1171471) (lf 113261375242286) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 663569) (lf 3260675)) (node (node (lf 30238247673863) (lf 15704342629) (lf 30238247673863) (lf 30238247673863)) (lf 9002857885867424759956) (lf 68725718605853) (lf 3391803)) (node (lf 1286173) (lf 16980091067) (lf 15503777959) (lf 3285391)) (node (lf 100617059377319) (lf 1663051) (lf 1666395641519685682) (lf 128653061865496)))) (node (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 12416589993) (lf 5436448843) (lf 136905641320629)) (node (node (lf 113811198713999) (lf 138550679928886) (lf 113811198713999) (lf 113811198713999)) (lf 3288702993) (lf 16443449557) (lf 3375385)) (node (lf 48932092846103) (lf 66524279119897) (lf 778319) (lf 3195211)) (node (lf 1288081172555022350) (lf 811075) (lf 1630362445917470762) (lf 3539321))) (node (node (node (lf 7305658333200028598407) (lf 138549069316126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90068884478223274941366282) (lf 14832738445) (lf 1693419988130136120)) (node (node (lf 7674638247921714299016) (lf 1876035) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816619602099) (lf 8120901657) (lf 3227941)) (node (lf 50031738724379) (lf 33539064487979) (lf 106994141370980030466244642) (lf 3342685)) (node (lf 417827) (lf 12027628456416746422278) (lf 8389500973) (lf 86871082516496))) (node (node (node (lf 10403045515) (lf 15704342563) (lf 10403045515) (lf 10403045515)) (lf 3288703019) (lf 936862535504150670) (lf 1711436585126035516)) (node (node (lf 1220629) (lf 133054732320846) (lf 1220629) (lf 1220629)) (lf 7852171315) (lf 12765570287405265141786) (lf 3522863)) (node (lf 102815008776339) (lf 1548349) (lf 57731273252903) (lf 3506535)) (node (lf 1876149) (lf 7047159881) (lf 7315726417) (lf 10200834072))) (node (node (node (lf 25839664226311) (lf 126455514972206) (lf 25839664226311) (lf 25839664226311)) (lf 25841409253391) (lf 114912791199888) (lf 3350935)) (node (node (lf 100615582834835) (lf 16643981413) (lf 100615582834835) (lf 100615582834835)) (lf 1396146674501730326) (lf 6241755165) (lf 3522875)) (node (lf 51131384569877) (lf 139100906021021) (lf 7047274569) (lf 3457393)) (node (lf 127005875364007) (lf 50033081278475) (lf 134156727894194) (lf 86871887822876))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102265050841116) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 120410416455883) (lf 66528306159701)) (node (node (lf 25840603750411) (lf 102266795671606) (lf 25840603750411) (lf 25840603750411)) (lf 97318524510375) (lf 12470512450370236071954) (lf 3547567)) (node (node (lf 12282175639) (lf 133056342933606) (lf 12282175639) (lf 12282175639)) (lf 100617327796375) (lf 139103053766861) (lf 3547567)) (node (lf 12684861595) (lf 16980091037) (lf 8121032745) (lf 3424627))) (node (node (node (lf 4764852231) (lf 102265185058846) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 5436448781) (lf 136905641074869)) (node (node (lf 113811198828687) (lf 12483076154) (lf 113811198828687) (lf 113811198828687)) (lf 11879653521) (lf 1769670) (lf 3391773)) (node (lf 14564139161) (lf 12416639145) (lf 6241853521) (lf 3457359)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 15772442827) (lf 3416479))) (node (node (node (lf 900812294652502150) (lf 12482723875) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167038635) (lf 44535523106831) (lf 136905574121688)) (node (node (lf 1812127763) (lf 15705071722) (lf 1812127763) (lf 1812127763)) (lf 102816619585683) (lf 16711885001) (lf 3309863)) (node (lf 50031738740763) (lf 1414163272302936090) (lf 1876069) (lf 3473761)) (node (lf 1859747) (lf 15503843527) (lf 1135037413930598604) (lf 13087408144))) (node (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 5436465169) (lf 139104060407996)) (node (node (lf 954862087519248530) (lf 126458467762266) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685058227) (lf 120960977551514) (lf 3408183)) (node (lf 120409073868947) (lf 68723570860061) (lf 15638257891) (lf 3391851)) (node (lf 56628540153895) (lf 13490512009) (lf 202317388120112) (lf 10201096216)))) (node (node (node (node (lf 1597575) (lf 119857237147676) (lf 1597575) (lf 1597575)) (lf 7046832169) (lf 129207314800843) (lf 68727597867093)) (node (node (lf 43433863667727) (lf 119858981978166) (lf 43433863667727) (lf 43433863667727)) (lf 11745419407) (lf 7852433491) (lf 3244303)) (node (node (lf 100615985488007) (lf 136355146301546) (lf 100615985488007) (lf 100615985488007)) (lf 100617260679318) (lf 139103053652125) (lf 3260741)) (node (lf 14832607389) (lf 1548473) (lf 136904835670185) (lf 3309941))) (node (node (node (lf 13355786375) (lf 119857371365406) (lf 13355786375) (lf 13355786375)) (lf 58827026571307) (lf 14832738507) (lf 9298276040562678857908)) (node (node (lf 7600842271574581174410) (lf 133053390143546) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 63225610018867) (lf 1622166) (lf 3408159)) (node (lf 17044376608779) (lf 12416622745) (lf 193520355475536) (lf 3277139)) (node (lf 1302673) (lf 1679561) (lf 1062978719843958954) (lf 3408255))) (node (node (node (lf 1812062219) (lf 13825761358) (lf 1812062219) (lf 1812062219)) (lf 129205167022219) (lf 12322848423588720590862) (lf 136904768684216)) (node (node (lf 5570256915) (lf 16644595832) (lf 5570256915) (lf 5570256915)) (lf 6863008549520194945170) (lf 1794139) (lf 3309867)) (node (lf 102815008792731) (lf 103916399583387) (lf 958565) (lf 3162467)) (node (lf 1417379) (lf 1646665) (lf 1925351) (lf 126453501706256))) (node (node (node (lf 95118293082253) (lf 102266258800686) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 663625) (lf 3195139)) (node (node (lf 30238247673875) (lf 138553095848026) (lf 30238247673875) (lf 30238247673875)) (lf 16443187381) (lf 6241869901) (lf 3522871)) (node (lf 8043618172539944263826) (lf 12685107381) (lf 128108608413863) (lf 3539307)) (node (lf 56628540137479) (lf 14564270217) (lf 64329148424243) (lf 10201374744)))) (node (node (node (node (lf 1335443) (lf 128653330300956) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 8634004080183119200394) (lf 112434676557187076642734132)) (node (node (lf 87420906365063) (lf 128655075131446) (lf 87420906365063) (lf 87420906365063)) (lf 3288719405) (lf 6241820693) (lf 3178773)) (node (node (lf 6715326495144419672198) (lf 138555109113976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772715033) (lf 1135028616763637916) (lf 3211591)) (node (lf 10551960965571011592206) (lf 581699) (lf 59930565173291) (lf 3424633))) (node (node (node (lf 11208417415) (lf 128653464518686) (lf 11208417415) (lf 11208417415)) (lf 58827026554891) (lf 15906513101) (lf 66527500640313)) (node (node (lf 10035389090457605750792) (lf 13826023502) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 63225610002451) (lf 66526426865689) (lf 3522847)) (node (lf 50029725442067) (lf 16711622809) (lf 63229100089443) (lf 3391835)) (node (lf 86871888822416) (lf 1876181) (lf 7315742765) (lf 3539327))) (node (node (node (lf 5033385995) (lf 1876131) (lf 5033385995) (lf 5033385995)) (lf 8633913990596238000266) (lf 13893198023) (lf 1711436585663037532)) (node (node (lf 12013723795) (lf 15369617486) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 12765570287955625001034) (lf 3440943)) (node (lf 102814874558603) (lf 103366643826842) (lf 2007269) (lf 3408231)) (node (lf 1876137) (lf 5973352521) (lf 1892527) (lf 138548129792016))) (node (node (node (lf 17043571204107) (lf 119858445107246) (lf 17043571204107) (lf 17043571204107)) (lf 8707709976289488486540) (lf 114912858316945) (lf 3285391)) (node (node (lf 30238650327059) (lf 15705350250) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 8389369941) (lf 3440955)) (node (lf 51129237069845) (lf 139100906021045) (lf 1044962122311188646) (lf 3375473)) (node (lf 100616656707719) (lf 50033081294923) (lf 1666395090623021106) (lf 133051108442136)))) (node (node (node (node (lf 1006706695) (lf 10603487262) (lf 1006706695) (lf 1006706695)) (lf 11879653513) (lf 6241755211) (lf 139104664576213)) (node (node (lf 96217938911371) (lf 12482797626) (lf 96217938911371) (lf 96217938911371)) (lf 11879702701) (lf 14564368533) (lf 3424537)) (node (lf 10330573028832560988180) (lf 66524279021593) (lf 778271) (lf 3244363)) (node (lf 10551960965571011592206) (lf 1630403) (lf 1630362445917274154) (lf 3187075))) (node (node (node (lf 1122313) (lf 11677319203) (lf 1122313) (lf 1122313)) (lf 90068884532266470469812234) (lf 8707854109071898132620) (lf 1693419987324829752)) (node (node (lf 1204243) (lf 1876163) (lf 1204243) (lf 1204243)) (lf 100617462112403) (lf 66526426767385) (lf 3260709)) (node (lf 32437673615379) (lf 33539064422427) (lf 133606435250403) (lf 3318163)) (node (lf 811043) (lf 12027736542807803314182) (lf 110016824868412175078228012) (lf 9663963152))) (node (node (node (lf 11476787339) (lf 15704809578) (lf 11476787339) (lf 11476787339)) (lf 4094009387) (lf 1712209) (lf 139104664395965)) (node (node (lf 15944596496403) (lf 136353267253326) (lf 15944596496403) (lf 15944596496403)) (lf 4094107701) (lf 121510733373595) (lf 3162419)) (node (lf 120407194820755) (lf 33539064504349) (lf 1612345848116297798) (lf 3539303)) (node (lf 1026919682631073954) (lf 7047028745) (lf 7315726385) (lf 10939990040))) (node (node (node (lf 43431850270727) (lf 128654538260526) (lf 43431850270727) (lf 43431850270727)) (lf 1360113478899417126) (lf 114912791167120) (lf 3416479)) (node (node (lf 10268893331) (lf 16644874360) (lf 10268893331) (lf 10268893331)) (lf 1396146124410372118) (lf 8389369885) (lf 3178813)) (node (lf 51131384569869) (lf 12685058205) (lf 7047274537) (lf 3482023)) (node (lf 127005875298439) (lf 58829979607051) (lf 16376553650) (lf 10469269532))))) (node (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 113813212455051) (lf 66528306159669)) (node (node (lf 43432789794827) (lf 12214362166) (lf 43432789794827) (lf 43432789794827)) (lf 11879702699) (lf 1744981) (lf 3383707)) (node (node (lf 100615985488019) (lf 136354877866086) (lf 100615985488019) (lf 100615985488019)) (lf 101167352135846) (lf 121510733389981) (lf 3178821)) (node (lf 14832345243) (lf 139100905971869) (lf 108807751456828358694338600) (lf 3473779))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 7315628109) (lf 9298276040563618513076)) (node (node (lf 6420178585566483398790) (lf 15369453626) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 797232803100295312) (lf 14497136790) (lf 3490077)) (node (lf 7969822186296669536392) (lf 12416639129) (lf 1585318752055656528) (lf 3490127)) (node (lf 10671595665) (lf 1646787) (lf 15772442795) (lf 3473789))) (node (node (node (lf 1138699) (lf 12483584058) (lf 1138699) (lf 1138699)) (lf 129204227498123) (lf 43435743043599) (lf 136905574121656)) (node (node (lf 3422740499) (lf 16241279043) (lf 3422740499) (lf 3422740499)) (lf 133603213631667) (lf 14564270233) (lf 3424553)) (node (lf 85231410240267290920763402) (lf 1414162721943142426) (lf 827491) (lf 3490145)) (node (lf 434217) (lf 13893165191) (lf 1135037413930598572) (lf 113259361976336))) (node (node (node (lf 7453250302387237781643) (lf 16912449571) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234829) (lf 5436465169) (lf 3129438)) (node (node (lf 954862087519273109) (lf 128657491050586) (lf 954862087519273109) (lf 954862087519273109)) (lf 12148170901) (lf 14698496154) (lf 3424567)) (node (lf 120409073868939) (lf 68723570810909) (lf 128108608643271) (lf 3441003)) (node (lf 30239724199943) (lf 14564335817) (lf 202317387923504) (lf 13087473688)))) (node (node (node (node (lf 1204363) (lf 10469810204) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 120410416439435) (lf 68727597867061)) (node (node (lf 81605370723237347941498886) (lf 12214640694) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 792729753094504590) (lf 6241853525) (lf 3326223)) (node (node (lf 10671546503) (lf 138554169589866) (lf 10671546503) (lf 10671546503)) (lf 1515577) (lf 1135028616763703500) (lf 3293509)) (node (lf 1302559) (lf 1548465) (lf 1049465172316979368) (lf 3342709))) (node (node (node (lf 10134610055) (lf 10604027934) (lf 10134610055) (lf 10134610055)) (lf 58827831877675) (lf 15906480331) (lf 2039929)) (node (node (lf 7600842271574581174406) (lf 136351925076026) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 63225878454323) (lf 1777753) (lf 3440927)) (node (lf 32437673631771) (lf 16711622837) (lf 193520355442768) (lf 3342675)) (node (lf 1286297) (lf 1745097) (lf 1941613) (lf 3441023))) (node (node (node (lf 2885804043) (lf 14630469667) (lf 2885804043) (lf 2885804043)) (lf 6862972516324592599178) (lf 12322848423038629232654) (lf 2072701)) (node (node (lf 5570453523) (lf 16913031292) (lf 5570453523) (lf 5570453523)) (lf 8929043885775664726162) (lf 51133398278219) (lf 3326251)) (node (lf 120407194837147) (lf 102816351084699) (lf 1876195) (lf 3309923)) (node (lf 1482915) (lf 5436416071) (lf 1925327) (lf 128652524994576))) (node (node (node (lf 918820095555379338) (lf 11677491246) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906218155) (lf 5436416017) (lf 3219847)) (node (node (lf 17044108140551) (lf 15435874405) (lf 17044108140551) (lf 17044108140551)) (lf 12685058197) (lf 8389369947) (lf 3211577)) (node (lf 8043618172539944263818) (lf 12685107373) (lf 15504007367) (lf 3178861)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 1666395641519816786) (lf 15369175064)))) (node (node (node (node (lf 1597587) (lf 133051376877596) (lf 1597587) (lf 1597587)) (lf 11342766217) (lf 8634058123378647646346) (lf 139104933028083)) (node (node (lf 96216999387271) (lf 133053121708086) (lf 96216999387271) (lf 96216999387271)) (lf 3288719401) (lf 7852433429) (lf 3277077)) (node (lf 1253401) (lf 66524279136297) (lf 1135028616360984732) (lf 3342663)) (node (lf 1288081172555055126) (lf 614467) (lf 58830516477995) (lf 3449251))) (node (node (node (lf 13355901063) (lf 133051511095326) (lf 13355901063) (lf 13355901063)) (lf 58827831861259) (lf 14027432077) (lf 1693419988130267224)) (node (node (lf 11879456911) (lf 14630469699) (lf 11879456911) (lf 11879456911)) (lf 92487031301390908245950482) (lf 8120901705) (lf 3178789)) (node (lf 32437539397643) (lf 9150418326558640242840) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 319523) (lf 1026937276964864194) (lf 68726792478765) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 15435874339) (lf 5033517067) (lf 5033517067)) (lf 8633913991695749628042) (lf 113813078204559) (lf 1711436585663037500)) (node (node (lf 12013756563) (lf 126457662455886) (lf 12013756563) (lf 12013756563)) (lf 3825639475) (lf 12765570287955625000986) (lf 3457327)) (node (lf 120407060603019) (lf 103366643761306) (lf 1892455) (lf 3424615)) (node (lf 1482925) (lf 7047094345) (lf 1695919) (lf 85772107743256))) (node (node (node (lf 25839664226315) (lf 11677769774) (lf 25839664226315) (lf 25839664226315)) (lf 1433647) (lf 114912858284177) (lf 3293443)) (node (node (lf 30238650327047) (lf 16241279077) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501828646) (lf 6241820701) (lf 3473723)) (node (lf 51129237069837) (lf 103916399599773) (lf 1908841) (lf 3408241)) (node (lf 127005875314855) (lf 58829174317131) (lf 134706483716275) (lf 136349643374616)))) (node (node (node (node (lf 2617319431) (lf 10940039198) (lf 2617319431) (lf 2617319431)) (lf 15637815465) (lf 7315497035) (lf 139104664576181)) (node (node (lf 113810124955787) (lf 13087752250) (lf 113810124955787) (lf 113810124955787)) (lf 11879702697) (lf 16443482325) (lf 3490073)) (node (lf 10330573028832560988168) (lf 11511025036863824265240) (lf 6376087631) (lf 3342667)) (node (lf 10671579287) (lf 1663171) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 13745036271623) (lf 11678277678) (lf 13745036271623) (lf 13745036271623)) (lf 102816082665643) (lf 1695823) (lf 136905641238745)) (node (node (lf 1543675923) (lf 15435874371) (lf 1543675923) (lf 1543675923)) (lf 133602945179827) (lf 12691900403601361141784) (lf 3309861)) (node (lf 50029859659795) (lf 32439015923739) (lf 8634112179769926238370) (lf 3375457)) (node (lf 1368227) (lf 13893181639) (lf 139104127639757) (lf 10939924496))) (node (node (node (lf 13624270987) (lf 16241279011) (lf 13624270987) (lf 13624270987)) (lf 7315234859) (lf 5436465229) (lf 139104597410012)) (node (node (lf 29139004497941) (lf 138552290541646) (lf 29139004497941) (lf 29139004497941)) (lf 7852204085) (lf 14765744330) (lf 3277107)) (node (lf 102815008776331) (lf 68723570860085) (lf 1612345848116297766) (lf 3309929)) (node (lf 1368103) (lf 14027399367) (lf 7315529777) (lf 95667712540696))) (node (node (node (lf 25840603766799) (lf 133052584837166) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417102) (lf 63228026200147) (lf 3449251)) (node (node (lf 10671562903) (lf 16912449637) (lf 10671562903) (lf 10671562903)) (lf 101717107957927) (lf 105181121517887267174711324) (lf 3309885)) (node (lf 10478164998020038606868) (lf 16980091061) (lf 66527500755017) (lf 3506545)) (node (lf 6715398561535624495238) (lf 99739700883462732043010058) (lf 16309305522) (lf 10940022812))))) (node (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 129207314784459) (lf 68727329415253)) (node (node (lf 25840603750407) (lf 13087719478) (lf 25840603750407) (lf 25840603750407)) (lf 11879702695) (lf 5973385299) (lf 3211529)) (node (node (lf 10671546515) (lf 138553901154406) (lf 10671546515) (lf 10671546515)) (lf 101167352135830) (lf 139103053766813) (lf 3195205)) (node (lf 12684861589) (lf 139100905906333) (lf 136904835915977) (lf 3178869))) (node (node (node (lf 4764917767) (lf 13087522846) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 7315496973) (lf 9150688575524852891828)) (node (node (lf 7600770206283894702214) (lf 126456320278586) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1466419) (lf 1769622) (lf 3522845)) (node (lf 1269787) (lf 16711622839) (lf 1585318752055656528) (lf 3539279)) (node (lf 1302685) (lf 1679555) (lf 15772246187) (lf 3359103))) (node (node (node (lf 1006739467) (lf 1597603) (lf 1006739467) (lf 1006739467)) (lf 102816082649227) (lf 12322848423588720623686) (lf 136905573990584)) (node (node (lf 5570224147) (lf 16241942642) (lf 5570224147) (lf 5570224147)) (lf 133602945163411) (lf 16711884953) (lf 3162411)) (node (lf 85232590957988797898440714) (lf 103916399648939) (lf 860261) (lf 3514795)) (node (lf 10773348927599370633250) (lf 15503777927) (lf 1067481769849749676) (lf 119856431841296))) (node (node (node (lf 9887797121270329483274) (lf 16912769148) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879686315) (lf 663629) (lf 3162371)) (node (node (lf 1237015) (lf 133055537627226) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 1810525) (lf 3473719)) (node (lf 6862900449933387776138) (lf 11658617006051033448476) (lf 15638257863) (lf 3457387)) (node (lf 56628540203047) (lf 15638077641) (lf 202317119488048) (lf 113259898847256)))) (node (node (node (node (lf 1335435) (lf 15369207836) (lf 1335435) (lf 1335435)) (lf 89464347826477860678582280) (lf 129207314768011) (lf 112434528969722038816768052)) (node (node (lf 96216999387275) (lf 15369420854) (lf 96216999387275) (lf 96216999387275)) (lf 1450033) (lf 7852466261) (lf 3490065)) (node (node (lf 12282224791) (lf 136355683172466) (lf 12282224791) (lf 12282224791)) (lf 31339772813337) (lf 995415378645057692) (lf 3342661)) (node (lf 17044242358287) (lf 1515697) (lf 1117020815994978472) (lf 3252619))) (node (node (node (lf 11208351879) (lf 15369224222) (lf 11208351879) (lf 11208351879)) (lf 32438747488267) (lf 13758980237) (lf 66528306077785)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 8120901717) (lf 3473695)) (node (lf 50029859676187) (lf 12416524441) (lf 193520221225040) (lf 3211609)) (node (lf 1286289) (lf 1745101) (lf 8389501035) (lf 3473791))) (node (node (node (lf 5033287691) (lf 14631067738) (lf 5033287691) (lf 5033287691)) (lf 8633913991695816810658) (lf 114912858300615) (lf 68727329366109)) (node (node (lf 12013707411) (lf 119860592590926) (lf 12013707411) (lf 12013707411)) (lf 8929061900174174208146) (lf 51133398278171) (lf 3359023)) (node (lf 102814874558611) (lf 846779546229620890) (lf 1908965) (lf 3342691)) (node (lf 1417385) (lf 5973286983) (lf 1925295) (lf 133050571571216))) (node (node (node (lf 918828892453707914) (lf 13087653934) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 5436416017) (lf 3227907)) (node (node (lf 30238650343447) (lf 15436914790) (lf 30238650343447) (lf 30238650343447)) (lf 16443220149) (lf 6241869853) (lf 3359035)) (node (lf 8043618171440365453450) (lf 12685107357) (lf 15504007335) (lf 3244397)) (node (lf 88859811120682653817520134) (lf 8560262142083443769480) (lf 1666395641519816754) (lf 126454038577176)))) (node (node (node (node (lf 873787397950750854) (lf 136349911810076) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637749927) (lf 1679437) (lf 136905641320661)) (node (node (lf 113810124972175) (lf 136351656640566) (lf 113810124972175) (lf 113810124972175)) (lf 3288719377) (lf 14832836821) (lf 3211543)) (node (lf 48929945346057) (lf 66524279136281) (lf 778331) (lf 3162443)) (node (lf 1288081172555055118) (lf 680003) (lf 1630362445917470794) (lf 3506553))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (lf 90067113590792198824411146) (lf 15906611405) (lf 1693419988130267192)) (node (node (lf 11879456909) (lf 14631329882) (lf 11879456909) (lf 11879456909)) (lf 92487031319405306755432466) (lf 5973286937) (lf 3195173)) (node (lf 50029725442059) (lf 1531963) (lf 106994141352965631956762658) (lf 3244381)) (node (lf 352291) (lf 1630279) (lf 8389501005) (lf 85771570872336))) (node (node (node (lf 10403029131) (lf 15436374118) (lf 10403029131) (lf 10403029131)) (lf 1417261) (lf 13893165199) (lf 1711436585662906428)) (node (node (lf 801725406134829203) (lf 128656685744206) (lf 801725406134829203) (lf 801725406134829203)) (lf 4094074931) (lf 12765570287955624935450) (lf 3506479)) (node (lf 120409073885339) (lf 102816283967642) (lf 57731273482279) (lf 3457383)) (node (lf 1876141) (lf 5436416009) (lf 128658297176238) (lf 86871619387416))) (node (node (node (lf 17043571204103) (lf 15369355310) (lf 17043571204103) (lf 17043571204103)) (lf 26941189349391) (lf 114912791199944) (lf 3326211)) (node (node (lf 10256632912558071889926) (lf 16242221170) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1396146674501828630) (lf 8389369933) (lf 3506491)) (node (lf 51131384569883) (lf 139100906021037) (lf 8121032807) (lf 3441009)) (node (lf 100617059360903) (lf 58829979639883) (lf 16376553698) (lf 138548666662936)))) (node (node (node (node (lf 1543626759) (lf 95668115193886) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 6241787981) (lf 139104933028053)) (node (node (lf 96217938911367) (lf 113262180548666) (lf 96217938911367) (lf 96217938911367)) (lf 11879702673) (lf 16443416725) (lf 3522841)) (node (lf 14563877015) (lf 12416639157) (lf 6376087583) (lf 3359055)) (node (lf 10671579279) (lf 1859779) (lf 15906726115) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 12214255651) (lf 22541666230281) (lf 22541666230281)) (lf 96218878664843) (lf 44535523139655) (lf 136905641107641)) (node (node (lf 1812111379) (lf 15436636262) (lf 1812111379) (lf 1812111379)) (lf 102816485367955) (lf 16711885013) (lf 3326245)) (node (lf 32437673615371) (lf 1414163272303001642) (lf 8929260084949279064226) (lf 3408225)) (node (lf 1400995) (lf 15503794375) (lf 139104127639725) (lf 100065222246416))) (node (node (node (lf 11476885643) (lf 16241680498) (lf 11476885643) (lf 11476885643)) (lf 4094042157) (lf 5436465225) (lf 139104597409980)) (node (node (lf 10182981059645553156114) (lf 14630559834) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852236853) (lf 14765744282) (lf 3309875)) (node (lf 120407194820747) (lf 33539064438813) (lf 1612345848116068390) (lf 3342697)) (node (lf 30239724216359) (lf 14564270279) (lf 7047094321) (lf 100065759117336))) (node (node (node (lf 43432789811215) (lf 136351119769646) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899384334) (lf 63228026183699) (lf 3482023)) (node (node (lf 100615582834823) (lf 16913309820) (lf 100615582834823) (lf 100615582834823)) (lf 101717107957911) (lf 139103053766869) (lf 3326269)) (node (lf 10478164998020038606860) (lf 12684992669) (lf 66527500754985) (lf 3539313)) (node (lf 8486285992611741450374) (lf 99740291179273090748661770) (lf 2007157) (lf 95667980976156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111a48ac5490b75 0x246623089178a32 0x246e1c983990ab5 0x24760da81bb0ab9) (w 0x9f248fc3e50769 0x1ea43a8492180fa 0x1aa63d486a89247 0x1fba492c7950da5)) (q (w 0x24a62bb89278972 0x2412495c05b0149 0x1e543c94927924e 0x1e4c3ca8776925b) (w 0x24be1f284c88eef 0x1b3a498c4c50769 0x1aa43c846cf8f52 0x1e4c3ca87409267))) (q (q (w 0x18d249ac52d0f27 0x50c45349378aee 0x1aa439e493991c6 0x199249ec1991277) (w 0x1e4249fc6850f4e 0x1ea43d349418f52 0x2516332873d1287 0x1ea437749478a5a)) (q (w 0x252e23887ca9293 0x1af24a6c4710f71 0xe8c0e3870d0e76 0x254633f8756929f) (w 0x84c18349538ac2 0x250e4a1879092ab 0x250437049578cca 0x256620584dc9283)))) (q (q (q (w 0x247a4adc30d060d 0x1ea43b944298852 0x17f24afc7a712bb 0x1a0c359496181aa) (w 0x1c243c7876e8d67 0x1a3a2ddc3a30b76 0x79c13d468f8e8e 0x2596367877292c7)) (q (w 0x1a043d8c7b10cc9 0x1dec35749678d62 0x39c18349698daa 0x25b6238852c92d7) (w 0x65a4b7c1010951 0x16427049718286 0x145c28d882a92e7 0x25de118827c92eb))) (q (q (w 0x5a4bcc81f1046 0x1b6a4bdc1c10592 0x43c0d146db8f36 0x25fe175862a92fb) (w 0x2606306835d0ca9 0x260e14a85830bc5 0x26161ee83e50951 0x12a23a8c95d0ea1)) (q (w 0x25a40cb495d8ae2 0x26260778198930f 0x197a4c5c2e10595 0x192a4c6c26904da) (w 0xdbc457498f898e 0x264e19581da9323 0x1cfa4c8c3831321 0x12f24cac7a10f46))))) (q (q (q (q (w 0x5a25ec66d0e5e 0x219c46688810136 0x1cbe3a387448cdb 0x1c92391c77b0e45) (w 0x265e36b87258e8e 0x14aa4ccc67d0dc9 0x55400b499b9276 0x1ea4398499d82a2)) (q (w 0x1bc24cfc73d0e63 0x268e35589a18f46 0x2274422899d1141 0x22dc4278016933b) (w 0x55c0a78153109f 0x1cc43cf499d933a 0x219c4668016934b 0x22744228016934f))) (q (q (w 0x1eb63d68664908b 0xcbc4c9489d8cfa 0x140c20184e09327 0x130626089309353) (w 0xbe2498c67f0da9 0x340b549ab861a 0x540b3416b82da 0x214c00b416d8022)) (q (w 0x26b61ce84dc90a7 0x23aa4d7c51711c1 0x1ea437049b18a2e 0x26d64a082f89367) (w 0x1ba24dbc2a70681 0x26e635882f90d02 0x26ee2a885530cb9 0x1dfa4dec9990d59)))) (q (q (q (w 0x5a4dfc5e70d06 0x1eba420c8871082 0x199436a89c18ef6 0x1b624e1c27f0dab) (w 0x140c1da49c58d06 0x27263d187a0938f 0x191a340c6810d61 0x272e30a86b1898e)) (q (w 0x76a4e6c21703b5 0x23fc43388810536 0xadc33986dc939f 0xa7444046738d76) (w 0x1c141d146dd939e 0x6fc0e08350939f 0x15442a9865e93a3 0x264e4e8899313a7))) (q (q (w 0x219e47f886703b5 0x19e60e386790d7d 0x191a35fc40d09c1 0x99c1a849d18c2a) (w 0x27324eac36d0722 0x191c32585530c32 0xdc41a949cd837a 0x276628b884e93af)) (q (w 0x276e13f86cf0e79 0x27760de81c10615 0x5840ae8159109d 0x27861cd84aa93bf) (w 0x1c7a4f1c6150bf1 0x279639e871f8f52 0x1e8c39949e78896 0x27ae30a864293d3)))))) (q (q (q (q (q (w 0x112c4f6c7230d5d 0x249649286e493df 0x1c1a4f8c30d0c8d 0x19225ec3a3097a) (w 0x1e54390416b82d6 0x27ce20684dc8e43 0x179a4fac5770abd 0x21bc00b49f78ea2)) (q (w 0x277400b483d907a 0x212c00b49dd93c2 0x146c418484b9166 0x27ee299883293f3) (w 0x27fe28d89fd906a 0x20ba071c2e501c5 0x146c40e42e58a36 0x15342a985f69403))) (q (q (w 0x9fc4b481989407 0x28160de81fe92d3 0x229c418812d1021 0x28264b38198940f) (w 0x282e1b582b906a1 0x28362a785530c89 0x3e607c82c3060d 0x18e23bcc67f0ef1)) (q (w 0x1ea43b04a0f8c02 0x18ea508c7910ec3 0xd0a509c5e10eee 0xcd250ac3630462) (w 0x139250bc1cf03aa 0x1e543c14a1987e2 0x222c0f388e28f07 0x1e043d186e29437)))) (q (q (q (w 0x16bc2bb8a12943b 0xb8417483529427 0x28863cd8666943f 0x288e0e380030d6a) (w 0x18e2119c22b0466 0x12e431c4a258c06 0x28a63008836944f 0xbd2515c7a30f01)) (q (w 0x287417b49419282 0x287417d4a2d8bde 0x1e8c3a94a1d8bde 0x6a43f347818f02) (w 0x28a65148838945f 0x199e33486670005 0x1dd2334c9a10ea5 0x18042f847539392))) (q (q (w 0x28c6498827a8eeb 0x28ce456823110fd 0x222251ac51911b1 0x146446d4a378a32) (w 0x28ee28c88dc9473 0x233a51ec16109bd 0x129251fc5170a32 0xc5c3eb44a5876e)) (q (w 0x290e15883449483 0x195a341c6830df1 0x289a37cc4fb06c6 0x79c2b04a27862e) (w 0x70c2a6853e948b 0x291e4a4879e8a7f 0x1b9a524c4fb0ca5 0x1e4c31d4a4b8cfe))))) (q (q (q (q (w 0xa5c2f34a4d8a5e 0x15dc31d4a4f88e2 0x146428d882894a3 0x29564ba840b14a7) (w 0x208252bc51b0fad 0x13fc4e34a598a36 0x22ca4e3c4dd09ff 0x146c4134a5b8a32)) (q (w 0x189a500ca01002e 0xb9c3304a5d8932 0x298628d881e94bf 0x298e27385ff0cc1) (w 0x13fa532c16309bd 0x146c4194a67877a 0x1dee3bd876694d3 0x292c3ab4a6b8dea))) (q (q (w 0x15843348a429497 0x29be158834094db 0x1d8a538c2310b35 0x146442547638f46) (w 0xd0c535859894e7 0x29d6341833e94d7 0x9f253bc779149d 0x146444f496592ca)) (q (w 0x56428b88a094f3 0x145c4714a7b82b6 0x29fe24e866294fb 0x2352540c39d09c9) (w 0x14645174a838a32 0x1ca2517ca39062e 0x2a1638287298f36 0x293623885771499)))) (q (q (q (w 0x1c1438bc79b0e2d 0x2372543c3a307fa 0xdc43304a898c02 0x2a3614785e49517) (w 0xc1a547c5af0cb1 0x16bc2f24a91854e 0x2a563ca87549527 0x12aa4aac9551409)) (q (w 0xed254bc033006e 0x26142538a99892e 0xdc22c49858862 0xf7c2534a9b805e) (w 0x2a7e20183b4953b 0x178a550c15b0345 0x2a8e13d855d0b26 0x2a9624c83eb0769))) (q (q (w 0x9ea553c3c50955 0x2aa617c8925924a 0x190c32582eb0c51 0x9ec2ab85989557) (w 0x1dcc36887670bc6 0x1bd4342867b0cfe 0x16bc1a186ef0de2 0xd5a2abc23106c6)) (q (w 0x17fc321467b854e 0x1d5c55146ef8aea 0x19f433f87730da6 0x1b8437286e70d0a) (w 0x79c18b857705f2 0x191c110858c8cfb 0x1d442af467f8c86 0xa5c33e46858bce))))))) (q (q (q (q (q (q (w 0x1b863bd859a8da7 0xc2a36cc9bf0db1 0x1f6c00b46f192aa 0x114425147518fca) (w 0xc51087048ecf 0x173c29e47058746 0xabc51147db8ba6 0x27dc2ae49558552)) (q (w 0x18aa4dfc57703ce 0x5a4fbc65b05de 0x154c55541c98392 0x8c45354a218c86) (w 0x2a8e162830a94d7 0xed424c85c70cb9 0x2abe1628356955b 0x74418f81ff0609))) (q (q (w 0x2ac61b6835483ff 0x1972559c3590cc5 0x19f44744ab58932 0x21cc3f488e311ca) (w 0x79c49282fa8cfb 0x14f62a6853c924b 0x21c255bc51911ad 0xebc2894ab98a32)) (q (w 0x1d1c3be45118a22 0x140c20384e08a27 0x25be260896e8efb 0x137c55dc49d0bed) (w 0x162c2618642957b 0x190c1108646957f 0x2a7654e84aa9583 0x2b0e434807d0f7d)))) (q (q (q (w 0x2e2339c673038d 0x14a2562c4310872 0x139c563c1951276 0x1394564c4dd024e) (w 0x139421584de9597 0x2b3e16285fc959b 0x18e2568c7a30d55 0x18044a1c6651286)) (q (w 0x2b564a2852895a7 0x199426989e90f55 0x1374030841295af 0x26f40cc4ad989be) (w 0x5841a94adb85ee 0x167419e85f295bb 0x13942d4835695bf 0x16bc2cb45a982c2))) (q (q (w 0xac1f1804295c3 0x65210fc21f15c7 0x2b443994ae58286 0xfdc09784d68e67) (w 0x2b9e49d852c95a3 0x4b40ca4ae9832e 0x12e449a863a95d7 0xf0c25549358aee)) (q (w 0x2bbe27684d695db 0x2bc626a899f0a51 0x1782289c5130e89 0x1b923a2c57908d6) (w 0x111a372c2f7113a 0x65244ec52d13ca 0x26f417b4af392ce 0x2b9e573819495eb))))) (q (q (q (q (w 0x2aba57bc4610bc1 0x117c2964af98496 0x2bf625c852895f7 0x199257fc4610a59) (w 0x13ec56a4b018f56 0x22041bc87fe9607 0x2b52582c4ed09de 0x1e8c3d54b0789da)) (q (w 0x1eae33287a18f42 0x1c3c1d14b098ca6 0x2c2e3cf86548e1f 0x156c33289c10ead) (w 0x1e8432c47578aee 0x1a0c3d947a18cca 0x2c3633283451383 0x1baa587c93b0329))) (q (q (w 0xd425346eb8e06 0xd8c1a04b118946 0x178428985249627 0x2c441e484a2962b) (w 0x2c6625684a2962f 0x192a58dc93b032d 0x12b42534b1d8652 0x2c864ab8936963f)) (q (w 0xc1418380331409 0x255e4ab863a9647 0x1e2a4afc95f0cc9 0xe8c308870d0e76) (w 0x2c9e2bb855a964b 0xe8a594c3230609 0x1d4c32947098e12 0x251429247538bc2)))) (q (q (q (w 0x2cb630a865c9657 0xd12597c73d0a55 0x1ea45974b318286 0x16323d3c6650f4e) (w 0x50c26b47a9842e 0x12ac08184c89667 0x1c341d14b358946 0x2cde20384dc8e1b)) (q (w 0x18aa59cc5310bed 0x2cee2fb85fd05ce 0xc1a59eca970611 0x2cfe1628103064a) (w 0x14aa5a0c2610b75 0x2d0e03f844913ca 0x14b2542ca850745 0x1d1c39a49e793ce))) (q (q (w 0x2d1624b84dc8e6b 0x19925a3c16509c9 0x1d5c43c49c19382 0x2d2659088788eaf) (w 0x1d524e0c9c10681 0x139c3d347218e42 0x2d2e1b783528eab 0x15725a6c3c30945)) (q (w 0x1fc5044b4f83ba 0x2d4e03f819696a3 0x21fa5aac3b70895 0xc9c3234b579692) (w 0x14fe1cf853e96b3 0x14f2067c0cf01c5 0x70416740e38386 0x7f60de81fc859f)))))) (q (q (q (q (q (w 0x18a229ec5530c4d 0x70c2a046278aa6 0xb360e082cc8a83 0x93a126c1bf0499) (w 0x6fc129424f837e 0x9460df825084a7 0x802208c39d0821 0x7041684201837a)) (q (w 0xf261cd83c885a3 0xb2a312c5530c49 0x154c4bf42cb8382 0x18ae2a9862a8c53) (w 0x105212ac1bf04a9 0x15442e34415873a 0x104e1ce84128b8f 0x1632214c39d0851))) (q (q (w 0x153c2c7458d8a9e 0x17262a885c88b1f 0x17122e1c5510b85 0x7044c545c58aa2) (w 0x262e2a98aa492ff 0x1f6a52ec55314b9 0x12744fb47db8386 0x8e60db823893ef)) (q (w 0xeea308c54b0c21 0xe5420043bb8726 0xffe1ca83fe8803 0x8ea1fec39507f9) (w 0x151c2c2423b836e 0x184e2a586128b0b 0xada307c54b0c1d 0x6e415a42b78372)))) (q (q (q (w 0x12061cb8480856b 0x8da241c3970905 0x6d40f74237836e 0x7b60da81ec83df) (w 0x14da1dcc3930771 0x6ec29a45378376 0x14e60dd85388a6b 0x2b924c4c51b1311)) (q (w 0x145c5774aa58a3e 0x28be5178a5295cb 0x7fa4c2c9e11309 0x6dc11941ff839a) (w 0x227628c889c8467 0x2b9a577c517160d 0x145c5784ae78a36 0x19d633a800295e3))) (q (q (w 0xa33bc6770005 0x19bc001466b8cd6 0xe33880028cdf 0x71a338c6b5038d) (w 0x1ae40e346b58d6e 0x1ae635d81c68d6f 0x83a0e3c6bd038d 0x1c1c1d1420f8d8a)) (q (w 0xe8e38583a28d77 0x199235ec7b30cc9 0x1e8c35146658f5e 0x1a6e3ca869a8d47) (w 0x1a72107c795041d 0x1d1c352469d8e8e 0x1a4638186908d4b 0x1a9a34fc7030d3d))))) (q (q (q (q (w 0x1e6c3a546a78e06 0x1c0e3cd87108d8b 0x1c62363c79b0d8d 0x1e7433547078f3a) (w 0x1ad63ce86b48cd7 0x19ba35dc79d0d75 0x1e3c35b466f8f1e 0x1c263c787088d6f)) (q (w 0x1ae2001c7710005 0x1dc41d146b98ee2 0x19d639d86748747 0x1a32385c73b0e19) (w 0x1c04366468d8e02 0x1bfe38086fe8d9b 0x5a33bc7010ced 0x73400b41bd837a))) (q (q (w 0x70e0e18016839b 0x5a0dfc1bf002d 0x72c00b41c18382 0x1c0640e80168397) (w 0x5a386c857002d 0x1ff400b471190be 0x1cee43180168e33 0x5a3a3c85b002d)) (q (w 0x240ed40178f7a 0x3e00781da8013 0x76a009c01303b5 0xe6429b41db908e) (w 0x14d61cc85348a6f 0x14da29cc3990a71 0x151429a45378a8a 0x14e62a285388a6b)))) (q (q (q (w 0x38a3a5c8bb10a5 0x15342a04771873e 0x1e3e2a687da8a83 0x70a3cac55313ed) (w 0x22ec0ed41c3873e 0x1e6e21985c683b7 0x1c32380c8270e01 0x231c388470d917e)) (q (w 0x1c6640387188e23 0x1d1a39dc8cb0e75 0x1f0c00b47479186 0x1e761b88992802f) (w 0x129a3d1c1391625 0x240e047af81a6 0x27a458047b3801e 0x1f0e1fb8ad68f7b))) (q (q (w 0x253a3edc3d3129d 0x9422bec57d0afe 0x9a412847fd80be 0x1792403c35706a6) (w 0x19d436f481d92be 0x214e37582f6908f 0x21ec570877b0cc9 0x198413885c690af)) (q (w 0x217e02d825090b7 0x20f2431c5d110e1 0x22ee00780130012 0xd4c1a885c10ff9) (w 0x1c0b748bf8cc6 0x21ec2d787a082df 0x1ef63de84d68f43 0x2072463c3710cc5)))))))) (q (q (q (q (q (q (q (w 0x16405249938b5e 0x424088883c93ef 0x2c1e108830495af 0x12aa589c12709bd) (w 0x159c2514b5b878e 0x2a362d68a8c96bb 0x207a5afc0e715e5 0x39c2544b61832a)) (q (w 0x25ae153896a96c7 0x14cc49b8a1115c1 0x34441e4a118c02 0x1845b2c4a71622) (w 0x253a5b3c4dd09be 0x20f25b4c5b90b6e 0x17825b5c15f02b6 0x16bc2f04b6d92be))) (q (q (w 0x2dc6093819496df 0x187c42dc85b0cb9 0x2dd61f884dc96e7 0x13525bbc3270c95) (w 0x14f25bcc12f09e2 0xdac1aa4b7b85de 0x12aa5bfc2cd16fb 0xc42554b81876e)) (q (w 0x19745bd86629707 0x2e1638983ba96f7 0x198a5c3c3b70945 0x21dc45d4b898706) (w 0x2e2e1c186609177 0x198a241ca850905 0xeea542c4e7160a 0x2c1622489190046)))) (q (q (q (w 0x2caa5c6c5ad1711 0x3f42534b2b88c2 0x142428583b4971f 0x2e4e23087a69723) (w 0x2dec55ac4971569 0x2b7e56f84d896f7 0x160c2f382090c6d 0x2e5e2d78652972b)) (q (w 0x12e43ff81ad0fb9 0x2e66295852d09de 0x2e625cdcb871231 0x21fc23087b10e5e) (w 0x18ec16e86109733 0x2e7e24c85f6973b 0x186c2fb4ba1876a 0x2e765ce86349747))) (q (q (w 0x19525d2c61d0bf1 0x22ea5d3c5e504be 0x1cdc27e4385870a 0x33424047098e12) (w 0x12aa39bc5ef0bda 0x10025d4c3c70202 0x2eae2258447009e 0x2eb63d8872f15fd)) (q (w 0x2d025d7c11116b5 0x15dc2f085e7084a 0x2ec6252855a9683 0x2ece212841b0b2d) (w 0x139c5d684ad16cd 0x1d7a5cccb9910e6 0x55428a475f8cf2 0x2ede1df84a2976b))))) (q (q (q (q (w 0x2ee632b89950a51 0x2e4a5ddc601172d 0x103c2704b999732 0x2efe1f88448977b) (w 0x2f061ab837704a1 0x12aa5e1c37106a9 0xf1c2544bc581ce 0x2f2617182cc978f)) (q (w 0x6525e5cb7f06ad 0x54c1aa4bcd9336 0x3ec41e4bcf8496 0x3541834bd18202) (w 0xd4c13387fc97a7 0xdb4121835497ab 0x2f662db85e097af 0x13825edc0e7094d))) (q (q (w 0xb141824bdd87e2 0x27b64f6844897bf 0xed25f0c4fb0a55 0x2f1a5f1c5050a02) (w 0x4342544be5821a 0x2fa62738b9297cf 0x2fae5d58717139d 0x19625f6c3270721)) (q (w 0x13ec1b1852b132a 0x2fbe0d387fe932b 0xc2c18482e1059d 0x2fce256852c97e3) (w 0x14aa5fac4ad0c8d 0x1c45aa4bf788c2 0xed25fcc1a30952 0x2f1a5fdc4c3097e)))) (q (q (q (w 0x2fcc5b34bfd8222 0x1ec4397887308c2 0x125c218891e97e7 0x2ffe3138646923f) (w 0x2eb25f4cbe917e5 0xccc3254bf3895a 0x2cc08b81989803 0x1d763ae8584822f)) (q (w 0x192c254856b0611 0x54426f456b8206 0x84c18081fc9807 0xc0625485730066) (w 0x301631083210c89 0x192a603c4ad15a9 0x198a180c3bf0602 0x1982604c5bf06ee))) (q (q (w 0x16aa605c62106e6 0x1df42de86630696 0x354166477d880e 0x14fa606c35106aa) (w 0x30463be8c0f8b96 0x304e33886c7046d 0x22045f484ed1725 0x305e2ba855e982b)) (q (w 0x1de432986ef0bc1 0x1bbe39f89c90e86 0x189a60cc3210c8d 0x49c5794c1b85de) (w 0x16fc1c38662983b 0x19845608384870f 0x307e198864a870b 0x2e242d685e10aea)))))) (q (q (q (q (q (w 0xe1431088bb08c2 0x139c27787ff070e 0x24fc3b98c151732 0x1184597438597d2) (w 0x189a1c2c93f070a 0x2e6a45dc58d03a2 0x21ec3d8872507ee 0x19da1c2cbe9070a)) (q (w 0x21ac56f823508fe 0x13ac2748a850e1e 0x167441d886d10ea 0x156a435c5970b5a) (w 0x43c5b04a85970e 0x2fcc1c24adf81ce 0x2cbe39e8528870b 0x2cb25b0c6191831))) (q (q (w 0x16bc58a4b9989fe 0x9c43304be988c2 0x2e6e38f8b9a97e7 0x137260ac0ef0329) (w 0x2cb260cc437085a 0x1cbc3b44c218a06 0x308e60c8bfa8ed3 0x2dba612c2c506a5)) (q (w 0xb042fd4c2788c2 0x139c56a4c298c32 0x2fec6118c209857 0x308e2d7887a9843) (w 0x2cb432f83790a1d 0x257c2f34c2d8c2a 0x30c61b68390985f 0x1352619c2c51645)))) (q (q (q (w 0x140894c35831e 0x30e610e858c986f 0x16643038055150d 0x14cc2ad4a878ca6) (w 0x8144a74c3b876e 0x106412d86070c12 0x194c2f187450bc2 0x16bc42b855d0b32)) (q (w 0x21ec43c87a10a66 0x2a543b185cd0ba2 0x1eb458087730f3e 0x20ec4368875127e) (w 0x15d443e838510e2 0x17346114c3d9102 0x21c449f879f0ca6 0x190c2ff8881070a))) (q (q (w 0x187c33f4c23987a 0x7ac434461f875a 0xfec1938677187b 0x1c3c29585d90b2e) (w 0x192c2f6847d08fe 0x15d42bc84170bfe 0x156c2b083b50cfe 0x187c25183b7077a)) (q (w 0x174443d88790a66 0x2a543c187630b9a 0x24fc3d68b010e7a 0x21b443a887710de) (w 0x21f41c288711076 0xffa1fdcc071846 0x184a611c9cf0e2e 0x30fe2f685f305b2))))) (q (q (q (q (w 0x218a620c5bf0cbd 0x2dcc1da4863870a 0x215c2d78a8696e7 0x1e7c1c2886d10ea) (w 0x21ec5808763127e 0x1eb454a8a8490af 0x128c53384dc950b 0x2a142ec859707e2)) (q (w 0x119c23588571102 0x2c0439e87630a56 0x173443d8533127e 0xe14438887710de) (w 0x218c43c887d10e6 0x17921fdcc0707f6 0xaac2f748578a26 0x17344384a678c12))) (q (q (w 0xef42514a85870a 0x310e24b8958950f 0x1372622c6010cad 0x1e4c2944c47889e) (w 0x14cc5c387568f27 0x2b54256887d10f2 0x9642cc4c4990fe 0x81c0e385b30bc6)) (q (w 0x181431d855d0e16 0x15dc23584670c06 0x20ec43688751692 0x24fc3c887730a66) (w 0x2c043b187ad152a 0x312443d4b4990f2 0x312e35d87129893 0xfec54288631891)))) (q (q (q (w 0x31261d6850e87f7 0x78e2bf81e30ab9 0x178a2bfca050611 0x19141c88575051e) (w 0x1c2c3c5860e989b 0x31462158a98989f 0x43c2068acb103d 0x39c1c2887115ae)) (q (w 0x2b5e06a84de9597 0x313e16f848f189d 0x17da629c109094d 0x313c3294c558c2e) (w 0x58c2724c4f8cb2 0x15ec12f86b898af 0x183c2f085e50f12 0x313c24782df08ce))) (q (q (w 0x1dcc3cf87450ca6 0x21ec2d7893f0f42 0x22044318879150a 0x17a441d886d10ea) (w 0x17da247cad507f6 0x1854542886301c6 0xfec437887f091e 0x6640f5808c87f7)) (q (w 0x207c43480450abe 0x39c0818bd1076e 0x1a3425384a3171e 0x1e9c23884670e1e) (w 0x21e42bb886d10ea 0x1ec434084b5095e 0x12e43ee87ad152a 0xfec4318385095a))))))) (q (q (q (q (q (q (w 0xb8c16543fb95aa 0x1a362c38642891f 0x14b235cc70b0f15 0x2a9a3d0c5e10a26) (w 0x54440f883d16be 0x27cc26f8127029a 0x21c427d87ff09ce 0x22042768873070a)) (q (w 0x10b4331483b87f6 0x2d7e0688aec9103 0x17642ae80290ab5 0x30fc266859710d6) (w 0x21e432685331692 0x28ac3b187b10e6a 0x1e2c3d68a951602 0x21b443a846b0e16))) (q (q (w 0x2f461fd84eb09d2 0x14b45e88a8510f5 0x218c41d893f0e7a 0x30f25e8c87310fa) (w 0x133c253886b15be 0x190c2ff85ed099a 0x158443f857507b2 0x20ec1fd87570ab6)) (q (w 0x1cd43408533095a 0x2c0451587630f62 0x2e1c43c87ad152a 0x2a1443d85d1095a) (w 0x21f41c2887117a2 0x1e4431a44cd90e6 0x19742ff8736899f 0xfc439485970b5a)))) (q (q (q (w 0x21d424484dd139e 0x2ecc26584e710da 0x1ae461f47578a66 0x11ac3ab85ed0922) (w 0x28ac2968bb31692 0x24fc580873d0ec6 0x21d42e6887b0a66 0x20ec32683fb10da)) (q (w 0x21e41c28871099a 0x2d922f6c87d10c6 0x17b425684df13e6 0x139c1c28871099a) (w 0x18545ab44cd87f6 0x2e342f045ed8bfe 0x139c2bb893f0ee6 0x148c27787ff1076))) (q (q (w 0x2e2a3abc3fb10f2 0x13bc3ff883b09ce 0x1d5c43f47ff87f6 0x133441d86150bda) (w 0x1d5e1d785c68bdb 0x21c42e885ed0ffd 0x289a2f6c873070a 0x207c43481951266)) (q (w 0x12ac08680e71596 0x17fc06a83bd107a 0x2e8c2fb85fd0992 0x13043ee85d101c6) (w 0x256443f8403024e 0x308426e89f309be 0x21dc4378b67095a 0x20ec26683fb09ce))))) (q (q (q (q (w 0xe161c288710bda 0x25b41fdc5130bcd 0xa9c18244cd88e2 0x1f7631086468bdb) (w 0x19823ffc0ef15b5 0x1a0c1a1481f8c3a 0x218e137865e9077 0x189a435c28f0721)) (q (w 0x21c6322886f8932 0x215e238885712d9 0x179a43ac13909a9 0x16a42fe48778aea) (w 0x12ac22a84e48b53 0x21e65aa84a888ab 0x2bba43dc05f037d 0xd8c32c49338972))) (q (q (w 0x16042c18b68950b 0x2b6e12583569597 0x222a56fc1070345 0x4fc33b4b4987ee) (w 0x5842724b558276 0x4c007884096af 0x55c1aa4b65911e 0x2d960048b6496cf)) (q (w 0x2e725c5c9e50891 0x223c5b246b98d72 0x2e76164835296cb 0x24da5e8c2170401) (w 0x25ec2fe4c3d925a 0x2ce45704c59910e 0xd5406a83509673 0x317609c8a1498b7)))) (q (q (q (w 0x317e097851f032d 0x20e2630c5d514c1 0x2942631c8371422 0x16b42cb8765125a) (w 0x17a42998c6316f6 0x29a426d83f1095a 0x2fec41b831714aa 0x294c20184c114ae)) (q (w 0x146c41382e512ea 0x1e64073885298c7 0x17fc5008a27154e 0x17f42fb82a701aa) (w 0x15540718c63106a 0x20dc18b840d14aa 0x100c2608a5717f6 0x209c172897514a6))) (q (q (w 0x174441847998a36 0x146c529879910a7 0x318e2e88a528f33 0x26162558985188d) (w 0xed426e84970ecd 0xb945298975104e 0x28040888a588ecf 0x137c623c0d10f32)) (q (w 0x103422784a3123e 0xb9452989850ece 0x11cc23a8975104e 0x344500444f94a6) (w 0x26162e68a688ecf 0x29aa632c4dd12e9 0xb422c4a6b86c6 0x29aa633c3c5154e)))))) (q (q (q (q (q (w 0x35441185fd13fe 0x1644093897502c6 0x28545238a8e94d7 0x5944118a4786c6) (w 0x16bc0718a6b1402 0x27e441389750b22 0x13944c28a6b824e 0x31942738be30ff2)) (q (w 0x271c41c85d514c2 0x1744413897505ca 0x2616529844f18ce 0x1164048876709c9) (w 0x319c4c283bd0956 0x113e227897514a6 0x9fa4c2c4ff09bd 0x26d45284c6583ba))) (q (q (w 0x17544fc8a6103ce 0x12b418b8a530ba2 0x2fec41b84ab01ce 0x294c22784030946) (w 0x26d641382e512ea 0x31a608481111401 0x295c63489b514b1 0x103425184ab098a)) (q (w 0x294c1de8975089e 0xfbc5fd8836936b 0x31ae41385750aee 0x10342518c470955) (w 0x2942623ca5312ea 0x156c491879112b6 0x38c5d189ff0aee 0x256e25384ad0aaa)))) (q (q (q (w 0x29644ad83c31061 0x129c25f8799106e 0xf1450080d101aa 0x13fc26f8c47076e) (w 0x209c17289b5076a 0x113c206840314aa 0x294a4daca5312ea 0x20d24ffc44f08a6)) (q (w 0x34c41b8a110bfa 0x128c25584ad17f6 0x2af459d4c6d904e 0x20dc25c8a11106a) (w 0x2fec2514a119072 0x28044b78a571422 0xb942aa80e318da 0x103420183f1104e))) (q (q (w 0x29545348a5312ea 0x27fc4da8839089e 0x27fc63189f9188e 0x11c4509444f889e) (w 0x1ee46348a59062e 0x12b45348839089e 0x295c5fd88370956 0x209c17284a30982)) (q (w 0x139424b8bb492df 0x294c4b7840d09ba 0x27da4b7c4a312ea 0x139448f845918ce) (w 0x100c25185d509ba 0x25d452982e512de 0x1fe24b7c44f104e 0x29842738be314d6))))) (q (q (q (q (w 0xb942ea84dd09ca 0x20e42aa882712ea 0x25bc1de83c514d2 0x294c4b7845314a6) (w 0x2aac45d867e92df 0x26d64e28c649177 0x25ba4fbc5cd14a5 0xb324b7ca530b9a)) (q (w 0x16b42f249f985ce 0xf143b384a693ff 0x137426f8c470f32 0x1d9e4ba8a5313e6) (w 0xed406a895b106d 0xef46348a0116e6 0x311c52c83b7078a 0x137426f87670806))) (q (q (w 0x25d452982e513e6 0x1d9e413896f13ee 0x14bc6358a770e85 0x128c256891f07d6) (w 0x139c27f8503077a 0x294c17284710ece 0x113c3dc882712ea 0x214c5298c6112de)) (q (w 0x125c26f42e594a6 0x1d9e5258560889f 0x9f23c0c7810bdd 0x1b6413f4799938a) (w 0x2a4c11889648db3 0xb9628d82e490a7 0x2a82227c44f0769 0x34c0e0495b820e)))) (q (q (q (w 0x17dc17382ca92cb 0x16d432a42cb8bfa 0x25be1ef83c88b6b 0x6844bac4ab094e) (w 0x17542e982e5013e 0x17dc17385fc93ef 0x1de45498a3a9403 0x17bc26487850c42)) (q (w 0x3823c2c5ff0932 0xf043c282f10936 0xb9408684ab094e 0x19841e084fe81c3) (w 0x14cc2f785ff0956 0xf0409184c88f0b 0x12ac25384990c7e 0xc2c18482cf0bee))) (q (q (w 0x28ea508c2e5021a 0x1e0c2cc87850b5e 0x290c37a86f30ef6 0x28d413485330562) (w 0xb2c5418ab704a6 0x234c3c785d30b9e 0x1c00282f314b6 0x68c0b0889f024e)) (q (w 0x28fc172809f021a 0x382379c2270a32 0xa743e2800908e2 0x6ac1c6838f0536) (w 0x2a5c146828f0352 0x28d416885330562 0x1bcc1658a83156e 0x227c3c785d30b9e))))))))) (q (q (q (q (q (q (q (q (w 0x4340d18161029a 0x234c1728007013e 0xbcc52d8a3f0a32 0x2b345fd864681c3) (w 0x17bc1868a2f0bfe 0x28fc4cc878305ee 0x188400742d194b6 0x28b4517829b053a)) (q (w 0x23742d6865f0bfe 0x13941f88ae10b2e 0x68c07382d10eca 0x27dc4ad884b02be) (w 0x14cc51f82e501c2 0x174c54185cf156e 0xa341c6851911a6 0x212c0af84e500c6))) (q (q (w 0xb9407089f712b6 0x2f2a168c519147e 0xac416846f3848e 0x212c0af86f3113e) (w 0x146417289f712b6 0x28d407082f3147e 0x1e161ef844e85a3 0x2b344bd85a90825)) (q (w 0xe341aa45a982c2 0x16a402e8247051a 0xb2a1c6c16109ca 0x129a2d4c00d0f1e) (w 0x29cc08384ab0f0a 0xbcc4698acd0b52 0x296c07082d1071a 0xb461728519147e)))) (q (q (q (w 0xb940af815b14e5 0x2b34227438d947e 0x6f4145895a889f 0xb4452d8a3f05ca) (w 0x283a145c0e1071a 0x12e42d4ca39145e 0x12e452647859472 0x28e451784e7141f)) (q (w 0x28742ff864509be 0x28d429982130562 0xb2c5418bd10402 0x28fc55b878f0ba6) (w 0x1f1400682f314b6 0x3f43f3889f0356 0xa2c04d81a301ce 0x3841c682d103ba))) (q (q (w 0x8062e7851905ca 0xdc428a878f1579 0xd5426f8acd0316 0x3410082470de6) (w 0xbcc070838d0516 0x2842070ca5b147e 0x7dc185830905c2 0x256c0d18161071a)) (q (w 0x296c51f878f13ee 0xb940708a37021e 0x1d9c17d40e18baa 0x79c13f42018a66) (w 0xb4608387508517 0xed23b3c58d0c89 0x79c38649f7877e 0x8c42998a6c9427))))) (q (q (q (q (w 0x79c2e68747145b 0x21042e8870d1702 0x2774165871113ba 0x56c5b581c3108a) (w 0x292e093816102be 0xc1a516c1e71459 0x7441098a4d859e 0x28b2109cbf1140a)) (q (w 0x29f4109888b1702 0x17a42e685d111ca 0x145c4508873024e 0x67452589d902ba) (w 0x12aa109c2e501c2 0x29561728a53833a 0x15dc23882970d09 0x18540d588e90f8e))) (q (q (w 0x285415389b10bf2 0x21cc11882e5068a 0x1f1a52bc0e10a2e 0x9ec52cc2970356) (w 0xedc52b86f51262 0x29f411881e714aa 0x17342e888e501c6 0xb940ce89e1024e)) (q (w 0x202c070851710e6 0x292c28b88a10292 0xb940ae80e1033a 0x6ac52787c694ab) (w 0xa9c1a286f50ef2 0x145c0ce81270616 0x295c334855e94c3 0x49c1728a6103ba)))) (q (q (q (w 0x38428b88730462 0x295e30a85f68cd3 0xedc334857711d2 0xb9452c85571362) (w 0x145c4398a7d024e 0x239407184ab01c2 0x295444585cd0ba2 0x202c450821311ce)) (q (w 0x5740a489e10a2e 0x3840ce8a4b13b2 0x784511414985ca 0x173447241e983d2) (w 0x239a2abc5170427 0x164451680e30bfa 0x145c439888b0aae 0x29f437884ab076e))) (q (q (w 0x5245af8a7b01aa 0x278409380e11496 0x14ba071c2e5033a 0x143a0a4ca930a26) (w 0x19a6330865f086e 0x38a4d8c2970f81 0x38e172819d154e 0x9ec17d82270cf5)) (q (w 0x9fc03c82328cf7 0x283447d4a2d84f6 0x12b40a482129497 0x17342d788e494ab) (w 0x192c2ff85750ea6 0x13ec2388a550c8e 0x69c0d5880b0f8e 0x2a4c1094a558a2e)))))) (q (q (q (q (q (w 0xc3417c86e70ef2 0x6ac3e3847114aa 0x84e28b80e714b2 0x23a2507c317141d) (w 0x1f1c27d8a0f0426 0x79c0d381ab1016 0x38443988eb0fd2 0x38c0d180fd0a2e)) (q (w 0x1b1c338421385ca 0x1be432b823b06ca 0x1d425686430bfe 0x151c2ba857b0b72) (w 0x2a4c2f2827f0a5e 0x24c439789c9149e 0x1b9c37486e30ef2 0x11c455482f9036e))) (q (q (w 0x312c1dc4a5583ce 0x16dc03c8a618726 0x1d4c36c86850a92 0x191c32585ff0aea) (w 0x11c425684b70962 0x17fc37c823a80f3 0x16e433886450d8e 0x6dc03a85470aea)) (q (w 0x9ec13f8a4f0bca 0x1cfc4e287791392 0x14bc0a487490e86 0xc34189830f00f2) (w 0x1d623881e714aa 0x20f436cc40d09c9 0x1d621e80750df3 0x38403a82970df1)))) (q (q (q (w 0xb94086810701ce 0x1e437589aa80eb 0x204c54981490efe 0x79c14b81a70b9a) (w 0x384238807517de 0x1d617280e7087a 0x1d40d586d9002d 0x1d6172810d020e)) (q (w 0x3f403a86d905a1 0x1c6203ac2e5021a 0x13ec270840d034e 0x434083807509ce) (w 0x84c17280e30346 0x41c36c89a680eb 0xb9407181a3021a 0x1b6439d40798426))) (q (q (w 0x38c0d1810d020e 0x1e403a821305ca 0x1d1c369801680eb 0x102c206883d0ea2) (w 0x39c07081ab09ca 0x68c08680fd020e 0x1d410982e501c6 0x43436c884080eb)) (q (w 0x145c4458079820e 0xb94071897d00ea 0x1d617280e30346 0x145c44580790345) (w 0x1e617280e312fa 0x19f2109c0e30db1 0x384172851714b2 0x28b2168c5910aaa))))) (q (q (q (q (w 0x1d6c15582b3138a 0x1a142b08a1d0af6 0x128c33f83b70bfe 0x14cc0f38555150e) (w 0xdc41c0824e8cfb 0x10cc21a866300ca 0x2fec2028459123e 0x239a219c0110942)) (q (w 0x22d446f80e70cfa 0xe2c2878660886b 0x185433f86470756 0x26bc30f82e5034e) (w 0x26bc28b84348c3f 0x19f64e2827a886b 0x10d603c84710869 0x10d2342c5170f8d))) (q (q (w 0x164416884330c3e 0x3f42aa80e301c2 0x1a1414b8075135e 0xb9403c80e70356) (w 0x1d610985570426 0x84c03a851710e5 0x8c4492407581c2 0xa5c3a387110562)) (q (w 0x5c2e682cb108a 0x6fc4b281ab06ae 0x20f40e189d91502 0x39c083810d00ea) (w 0xb94071897d01c2 0xac417a407580f2 0xb9403a81a280f3 0x1744477407581c6)))) (q (q (q (w 0x174436c870c8427 0x38c0d1895b021a 0x29f2071c07505ca 0x1d603a80e30ba2) (w 0x38e1cc85451445 0x12a2168c51911a5 0x2a0a219c3e907c2 0x7740f38039078e)) (q (w 0xe607080751572 0x132421ac5a31689 0xf040918771064e 0x12ac2538baf1422) (w 0x2fc41858309057a 0x155e07085d68247 0x19e337868900cd 0x5841c68a970245))) (q (q (w 0xb9403a8a3f0346 0x28bc4a08a508247 0xa5c518461f9472 0x2b1452187c50dea) (w 0x1374113824d04ce 0x2fec60c84070b56 0x28d429f82b10c3e 0x38455c8a5b147e)) (q (w 0x2a0c256889f05a2 0x2cb446e424d80ea 0x16b427384fb1472 0x11c42f2852f137e) (w 0x1dcc0d587c5052e 0x15843ac89230e5e 0xe412682cb0a62 0xac2568a830aae))))))) (q (q (q (q (q (q (w 0x12ac25383b7078e 0x20240af80e11572 0x5840a68123146e 0x68c093838d147e) (w 0x256c03a851905ca 0xe603a8a3f05ca 0x18e41da84ad176d 0xa9c2fd85ff093a)) (q (w 0x296c51c8a2f05ee 0x43c51b80e705a2 0x1d451f8acd09be 0x48e1728039033a) (w 0x12742fd897f0c91 0x128c2b283bf076a 0x1bac496812317f6 0x1dc42ce876b0eca))) (q (q (w 0xb4452d82cb0a62 0xfc456684df021e 0x38455c8231066e 0x674272840f156e) (w 0xe4083810d14e6 0x48e03a8a3f05ca 0x166a126c5190fcd 0xbdc373877b0b5e)) (q (w 0xed451d849d13e2 0x39c51f83bf130a 0x38455c8231033a 0x43c51b8a350562) (w 0x2fec25182e50072 0xe3603a8a5b05a2 0xe3454181e70401 0x296c5fd84a3076e)))) (q (q (q (w 0x39c16880e11572 0x43c51b8a350562 0x80603a82e50072 0x28fc4c287851475) (w 0x28ea1c6c2d114b6 0x18e42d485ff0cbe 0xe341df84a3095a 0x16b429983591506)) (q (w 0x1e442cd859d067e 0x1b8c4d9877b1342 0x28e451782f70dce 0x48c51a82b10402) (w 0x39c0708ab90462 0x3f4126810f146e 0x2adc1f88acd09be 0x29cc0ce84e5081e))) (q (q (w 0xb9401c8107021a 0x1dc2070c075147e 0x125c55d84a30ada 0x62c16683710a2a) (w 0x29e41ab835505c6 0x2b34207806301c2 0x67451f84e509be 0x41c0868a73021e)) (q (w 0xe603a82e50072 0x306a03ac38b0c8d 0xc44b740e18cb6 0x1d9a091c4ab094e) (w 0x12b425242018986 0xe40d08122849b 0xefc227438d85ca 0x101e4f084ab094e))))) (q (q (q (q (w 0x67c51f82d1071a 0xb4617280390342 0xb441c6c4570955 0xe617280390342) (w 0x129a168c1a70a21 0x21ac13f42e58992 0x2f041a9444f938a 0x155e27384e08a5f)) (q (w 0x9ec19f81dd0bd9 0x25922d4c9c50d06 0x42e18483050216 0xd76154835d067d) (w 0x7ba2f6c5af0ca9 0x5f20f7c66b0d82 0x17ba06dc13301b6 0xdc432f41338a66))) (q (q (w 0x20404587b88c3f 0x20a403e87c48c93 0x11942f3465b8c92 0x1a2636a82808d0b) (w 0x1e82369c3470721 0x22c50446d588c2 0x1be60f389c28dcf 0x1d4e2308b8b0a59)) (q (w 0x227c414812d1011 0x1d9627d85288eb3 0x1af23b3c4610891 0x19d4365478594ea) (w 0x2438847a1846e 0x231a492c8f7001e 0x224a0c5ad09ce 0x1eca4b7c29d0536)))) (q (q (q (w 0x94a4bfc29d0536 0x2442249ab84d2 0xd5a4d7c8a5001e 0x4c4d749bf82c2) (w 0x270e0ae8354935f 0x20bc004800f0e01 0x14f24ecc82f0026 0x18e24f8c65f093a)) (q (w 0x27c460447938f26 0x30324f8c3770b7e 0x28c209437786ee 0x14f2051c4e5159a) (w 0x10dc2e34a1194fe 0x263450ec6610cbe 0x28be13685c6945b 0x28b41d7849d0cc6))) (q (q (w 0x28d65f9865c9463 0x2062312ca110c49 0x1f52508c4ed09de 0x1fa251bc8170972) (w 0x25d251cc8e90972 0x11c449a4a3b8baa 0x290e2e98a3a947f 0x1122528c4ef1005)) (q (w 0x1d3c29b4a558e3e 0xfdc2234a598cf2 0x296e0d587c0888f 0x104e2728acd0825) (w 0x29a6086809f0345 0x29a40df80a312b5 0x92412381611502 0x29ae0b083548147)))))) (q (q (q (q (q (w 0x68a536c2cd06a5 0x2a40d14a7392ca 0xebc1724a7792ca 0x287c53642e58756) (w 0x202c27d88ea94db 0x2a2446c4a799422 0x1f4c30087ce94f7 0x29fe24b866094fb)) (q (w 0x2242541c6150cbd 0x2043df4a898a66 0x2aa614e81da9543 0x20ca555c5ff0bf5) (w 0x12e442b4ab78b5e 0x129c58881129573 0x2540478700958b 0x191c1f487a8812b))) (q (q (w 0x1ea43254b5f8c8a 0x2d7c3138499075a 0xb6c20f87da96d7 0x194c2f0825f0412) (w 0x13823edc5e30caa 0x11ea5b9c40f02aa 0x178a23cc4790756 0x17d429f447b8aee)) (q (w 0x2f061b88390976b 0x197a5e8c06102cd 0x191a1b9c62106e6 0xcc45e04bef865a) (w 0x2c043b1859897e7 0x311e1fb882a9837 0x20ca625c3f709ad 0x55c26f4c618b9a)))) (q (q (q (w 0x2db62d78b6c98c7 0x190411083e90b1d 0x190611885988443 0x198a633c4ed1055) (w 0xc9c6184c6989ce 0x31b6193830498d7 0x1992637c5d10b19 0x1ef24a9c53312a6)) (q (w 0x12e43eb47bd8272 0xf9e1f3858c98e3 0xc12639c3f71219 0xf8458b4c7585ce) (w 0xe041c84c778946 0x34c1674c798536 0x2f8263dc309060a 0x6b43dc87f908e2))) (q (q (w 0x40c1844be18362 0x276263fc21118fb 0x2772640c331065a 0x43c4be815d02b2) (w 0x128c1f0864a9907 0x321e26f8a78990b 0x11844444c8989ce 0xa841518b649917)) (q (w 0x3236045888896cb 0x36415385ff05e1 0x27240be83410cae 0x3661b186a31342) (w 0xbc638780830ced 0x1e3a2a0c39f0a81 0x9bc3cd46a3873e 0x38624e80e08f1f))))) (q (q (q (q (w 0x31423cdc54f0f51 0x147c59947a9873a 0x1ece00987b29667 0x2de2568c51d15a1) (w 0x14845a94b798a3e 0x147e28f897096a7 0x1b524b8c0390709 0x6ec07146d58a32)) (q (w 0x27c60ea89f081c7 0x2b62628c4c31909 0x280c59d4ad9935a 0x120e1cb84829677) (w 0x1e82611c3951845 0x28345af47a1836e 0x2fa628c8be896bf 0x2b2a5b4c54916d1))) (q (q (w 0x6d40f44acb8a8e 0x15f62a3857c83d3 0x2b2642c51915fd 0x1eca055c0ab000a) (w 0x130c54340ad83b6 0x1d9e28c87668f67 0x1df25fbc51917ed 0x14643a9477d8a06)) (q (w 0x1bce00686f28ea7 0x1f0a595c5191655 0x140c60847c38a3a 0x2f860d48be09823) (w 0x1052647ca171861 0x26ba648c06109b6 0xb45c149af914a 0x1400381669707)))) (q (q (q (w 0x26ae4d5828c9927 0x157264ac5d51111 0x140b74c978a66 0x6ac3df416f8346) (w 0x326e23887be9933 0x1cbc2944c9d8356 0xc7c1be8390993f 0x237423187d29943)) (q (w 0x1edc23188089947 0x329e18f8390994b 0x32a616780071409 0x2a3a655c02d0611) (w 0x2d7a656c73f1392 0x76c0de41f983f2 0x7dc5214caf801e 0x1c842254a438612))) (q (q (w 0x1ad4376831c8e43 0x241c2bb8912863b 0x1bb627787c68d6b 0x1612658c07b0165) (w 0x2a9c2bf45858ebe 0x191417383068aff 0x15dc32288368ebf 0x15dc4874cb38aea)) (q (w 0x15dc4854cb59206 0x4c3864cb79202 0xa7414d896f001e 0x3c009873a9973) (w 0xc9c65dc8fb0012 0x86610c829b063e 0x2782082c10517a5 0xa1c1844bd3821e)))))))) (q (q (q (q (q (q (q (w 0x32fe1fb859c997b 0x27b2660c0d10225 0x330e0c989ed87ee 0xd4a662c3ed0085) (w 0x1ff41a94cc781a2 0x33261b581d51416 0xc1a665c31b129d 0x7d43b84ccd8206)) (q (w 0xb145ef8ccf8bfa 0x334e0d787f899a3 0x335623184fb0f72 0x335e619821117bd) (w 0x23ec47b860111fd 0x269c300892499b3 0x2400780130e76 0x1b41394cdb99b2))) (q (q (w 0xbf41a8406d8b86 0x4c0e14cdd851a 0x337e2a68009001e 0x6f2670c2b90159) (w 0x76c0078ce38026 0x30c2672c2891416 0x119446c4ce78536 0x13c44744ce98f9e)) (q (w 0xa0c1c84ceb902e 0xe42676c36b1416 0x180444b4cef850a 0xcc414e839099e3) (w 0xd54030816899e7 0x15dc31b4cf598b6 0x4ac094867699ef 0x32b66568bf699f3)))) (q (q (q (w 0x138267dc0ed0ced 0x17fc2fb4cfd82ae 0x340615189d899ff 0x3382681c40f168d) (w 0xdd61ab835506ea 0x3382607cc0f0b55 0xd42682c2a10546 0x4241834d07858a)) (q (w 0x342e2568b769a13 0xb145ef8033060d 0x343e4ea89d89a1b 0x197a688c5cb1065) (w 0xf7c54c4d138c4a 0x2a6625384ab13c2 0x341c4f84d158cc2 0x129a68bc36d0486))) (q (q (w 0x17444144d1985fe 0x34762568b109a37 0x287468987570a79 0x171a68fc2eb0eaf) (w 0x136c67a4d219832 0xbe0178caa99eb 0x1572655c4a10ae5 0x9bc68947818f02)) (q (w 0xa5c3dc4d238eae 0xc240fa8ce09a4b 0x1eac6224d27860e 0x2aae55586568f57) (w 0x1572622c93f0f3e 0x2dda694c9fd0aee 0x2a3c630487190e2 0x24fc230879f1052))))) (q (q (q (q (w 0x13ec01c83590f4e 0xdbc3fc83711072 0x1914437864a9a57 0x34b6198858910df) (w 0xbda697c3310c89 0xcb466f4d318562 0x942697c6451a5e 0x34ce13685d30b42)) (q (w 0x34d602f806309c9 0x1fb400780130ea1 0x1d1a69bc7ed0012 0x23cc009800f0012) (w 0x34ee11e8c5a9a73 0x34f60098009037d 0x34fe1918cdf0bf9 0x4c00780091095))) (q (q (w 0x79c4444d4191a6 0x2e2c2934d4391aa 0x6ca293c08107ee 0x42e085830901fe) (w 0x147c5c5c12d1015 0x18543224d45832e 0x227c27785269a8f 0x22a440188a10f82)) (q (w 0x50c5c545278072 0x35261cd84a29717 0x22a26a5c37106a1 0x20446c4d4d8562) (w 0x220c11888929a9f 0x1f8425c8ad49aa3 0x13bc4274d538072 0x4c0048d558e32)))) (q (q (q (w 0x50c3fc4d57801e 0x4bc4014d598272 0x357600780169ab7 0x1c326afc4b90a49) (w 0x23bc00780130012 0x249600989249ac3 0x265e13e89970891 0x149a33ec67d0d79)) (q (w 0x149e3e0889f08c6 0x358e5668a9909bd 0xf861f083e90945 0xf741f2c3e50945) (w 0x7042068c7687bb 0x128c2fd856501a6 0x1ea424e8abb1622 0x358c27283e1076a))) (q (q (w 0x359626f8acd1502 0x359e5fb808b1279 0x129a6b4c12d1829 0x90c6834d6b92ca) (w 0x81c16e81c69adb 0x4040df42dd8a96 0x162460f4d6f81f6 0x35c60458968983f)) (q (w 0x190a6b9c12d1381 0x19022a9c5530a9e 0xea459d4d758b5e 0x9046834d77873e) (w 0x11944c94d7986da 0x35f634d87409af7 0x2f626bfc4f30e15 0x13cc3874bd988ce)))))) (q (q (q (q (q (w 0x12d457d4d8189ee 0x35fe27b8d7e95f7 0xed26c1c74d0a6d 0x940f64d85957a) (w 0xc5418886789b0f 0x362e07381949b13 0x2c6a2ddc4250b75 0x16626c6c52b024e)) (q (w 0x13b42954d8f8ef6 0x364e33b8d809b23 0x365633b87150775 0x306a6cbc13f0ccd) (w 0x20ec35e4c1b8b5e 0x183e3c6860e9077 0x2aaa3c6c43f0ab5 0x1cf45fb4aab9392))) (q (q (w 0x366e6bf81c69b33 0x36425f7c61917dd 0x13ec3d34d9188e2 0x367e07a86669b3b) (w 0x2f400f83d30e09 0x195c2118047092a 0x65c0ca85290a56 0x1cbc3cf817f02fa)) (q (w 0x1bdc4a486a50d02 0xd8c09684fb0682 0x13b45e640478a36 0x135205ec51b0286) (w 0x1ccc56844238906 0x1cce27788748d4b 0x1792309c48b0c25 0x1854330494988e2)))) (q (q (q (w 0x36861af867095a3 0x327e37b84ef193d 0x1e9a5a9c96716a5 0x16b43204da389de) (w 0xc540ef82f49b4b 0xa040c782fa9b4f 0x365e09d8d969b53 0xd840f281df0ce2)) (q (w 0x2c3419f835d1b52 0x1af434186eb138a 0x367e0798d9e9b57 0x8bc0f281df12a9) (w 0x12d42924dad8452 0x1e1611887849b5f 0x36c633886c50a69 0x184e2f786130be5))) (q (q (w 0x17ba6d9c53b14ad 0x1d340e385350c0a 0x36de27f86609b6b 0x36e604380830ce9) (w 0x36ee2e585410ae5 0x50c4db84ed1555 0x2aae0768b54936f 0x306a19fc231067d)) (q (w 0xb9c5b54dbd8a66 0xfa461c4dbf96be 0x2e4261cc9d11a8e 0x27446a38ad107d2) (w 0x16341f486469b83 0x1122602cc050c42 0xaf45d24dc38102 0xb8c17483049b8b))))) (q (q (q (q (w 0x371e045851e85d3 0x29c26e4c18309bd 0x7c463d4a7187ee 0x37363108c7a9b97) (w 0x6640ee80e70611 0x9940334dcf8502 0x3a407684270092 0x2bac0bf83430cb2)) (q (w 0x1acc35386831392 0x4b41b187490e7e 0x205430088188093 0x5fe42382b680cf) (w 0x99648984ed11d1 0x51a213c93d0a59 0x5fa0a3c66f0d42 0x2cba064c1b90192))) (q (q (w 0x11843e2417f895a 0x49c587484788e2 0x2b1e0978ac6961f 0x233a597c4710f4d) (w 0x14a429684ed08c6 0x374e00882509ba3 0x662646cc8d1041 0x3c69e4dd58116)) (q (w 0x33e43874d3d83b6 0x106404382f09baf 0x135c62f847f090e 0x27a41e986b309aa) (w 0x2c043d386bd15aa 0x2164178c12f09de 0x242440988f11182 0x2b1e2778ac688ff)))) (q (q (q (w 0x24926ecca0311ed 0x6f418248f791ee 0x11841fd8bf6924b 0x1f4c27687c687f7) (w 0x33e24f80ce9bb7 0x1c2224fcc671071 0x1a9462f4c6791be 0x13d438746a589de)) (q (w 0x1f0c4604ddd89f2 0xc226efc397116a 0x50c57949b5936a 0x1af407389b49bc3) (w 0x7d463d49b59412 0x152c2a386349bc7 0x27a420c84d69bcb 0x379e2758b010f4e))) (q (q (w 0x357600480131ab9 0xe741d3851509c5 0x2bbc44c44e38752 0x37ae0a188829bd3) (w 0x5460aa81511095 0x242a492c1c11249 0x1a5c07b4ded9466 0x1a5e15889c081ef)) (q (w 0x32c33786a10289 0x51622f8dae8197 0x235a350c2c106a5 0x1dcc43b49c18b5e) (w 0x24009871890ef 0x141c3314daf801e 0x243427688e49bdf 0x2b9657283689be3))))))) (q (q (q (q (q (q (w 0x191230cc6190c89 0x8c45984df38bea 0x26964d286529663 0x263a6fac2671a79) (w 0x79c64b4df78aea 0x37ee09681969bf3 0x37ea4c7c333131d 0x235c41988130116)) (q (w 0x22c6a24dfb9152 0x37f645088cf1056 0x37fe1c0837d19bd 0x266e277899b18bd) (w 0x32ea700c5891bfd 0x2872701c38106fa 0x231a702c1d506fa 0x65c69247558eaa))) (q (q (w 0x381e4e286b304fe 0x244c40b8c5d11d1 0x285262ec8ad1216 0x244c40b8837025a) (w 0x317c6fe4e09915a 0x1f3442987d29c17 0x8c453a4e0d8f82 0x7541524a758e92)) (q (w 0x22c4114e0f83a2 0x214c41c4e11913e 0xa5c3e24e139046 0x385e230899a9c2b) (w 0x3514705ce0b1005 0x386e27d8bf69c33 0xa5c3e0812d0f6d 0x237402388089c3b)))) (q (q (q (w 0x72270fc8b111a2 0xe42710c39d081e 0x14cc3204c7f98fe 0x1f846e387d69c47) (w 0x213a712c7e70fd2 0x4e009800f0012 0x389e4748ac7102d 0x22c230812d15d1)) (q (w 0x2ba63ea87e70fc2 0x38a63f384b911b5 0x7ba70bc08b1c2d 0x179c13f8583036a) (w 0x50c45641ef852e 0x23840094e2b91d2 0x38b625c88ac8027 0x28e47148e251b8e))) (q (q (w 0x38c625c8cba9c5f 0x118c3e884b90f69 0x38ce294852b1c52 0x45e3598691022d) (w 0x338471acd3d1a95 0x357271cc9d31c6f 0x12e448947c98f92 0x38447054d5d8fee)) (q (w 0x29e456a4e0b9046 0x38b671687e09c77 0x237271ec4fb102d 0x328a71fc80909f6) (w 0x3906296852909da 0x202446e88490091 0x1263a486b31b8e 0x20e43fc80d913b1))))) (q (q (q (q (w 0x356426a83970092 0x132c5088e251c16 0x1cc43a486b30e7e 0x13b46ae4e258e7a) (w 0x38f44894e439c66 0x39067218e409c7b 0x1f52499c933106d 0x5b42714e1b9c36)) (q (w 0x8745ef887089c7 0x390e19181d10422 0x38a2722cdbf0611 0x391e294852b08c2) (w 0x2043e34e49928a 0xa5c13f4e4b919e 0x2372726c7c71c96 0x2b4c47b4e4f9382))) (q (q (w 0x394e1748c7a9ca3 0x236c3e28a3f11a9 0x270432c4e558fce 0x1aac6c54e5791ba) (w 0x36609680d9060e 0x364a6c5c0e71acd 0x11ac04180870276 0x21244688a0915e6)) (q (w 0x292c0564e599162 0x196c42384269cb7 0x37fc05689e2884f 0x18545688a3506fa) (w 0x1b9c3ac8af2946b 0x9bc6f781b29cbb 0x1ae26f7c3910542 0xdb46b64e5f8922)))) (q (q (q (w 0x398e6828b229cc3 0x6cc2838d210cc5 0x34860e783910546 0x1cf40218c511c8d) (w 0x65422d86a90172 0x1644ba80e7179a 0x59c64982a100d2 0x49c27381850366)) (q (w 0x2cf2732c4e509ba 0xe7420781cb0222 0xb1c50180ad1cca 0x4542e58b23057a) (w 0xdc4ba4b3d84ea 0x391a732c3090956 0x49c27381951276 0x15bc2fe4e6789ba))) (q (q (w 0x37ca735cc6d1cd3 0x2d745bb4df38ac6 0x39b62b884aa96bb 0xc0c6554e6f8612) (w 0x37cc2fb8b5d0c7a 0x39a41824df39cd6 0x399e73384e49cd3 0x109c0d784970a29)) (q (w 0x15b46c24e6b895a 0x2b6473584a3077e 0x2594733840900c2 0x39c6f98d771cd2) (w 0x175c5d78a031cde 0x22c3ac4d8584ea 0x2cea735c199032a 0x126458b4e71973e)))))) (q (q (q (q (q (w 0x2cf46c24e73875a 0x127426e4b3d822a 0x17f42fd85a30c52 0x2e7c2d184dc9b0b) (w 0x324c1e084c917c6 0x358c25584a712ea 0x35dc2e58d8505fe 0x2e7c2644d859406)) (q (w 0x12ac25383bf0ada 0x39cc3144e7585fe 0xebc24e8ad89ce7 0xc9c6c2449d8c52) (w 0x1845a284c88c53 0x12ac25389dd077e 0xb1c17f8baf1ac6 0x12742fb85fb0ee2))) (q (q (w 0x2cf41938a030c52 0x5fc2514629822a 0x31440ca83c90d52 0x1374733812709ce) (w 0x4440848e2109ca 0x5fe2e58e6501ce 0x6bc3ac4b3d8646 0x6640ca808b0cb6)) (q (w 0x139c72387490d66 0x35dc4b2806109be 0x39a40738df31cce 0x9d42eb8baf1cde) (w 0x4543148b3d0646 0x11c414b88528c53 0xa8405c4b4580fa 0x247c02b80590086)))) (q (q (q (w 0x138c0b38c930366 0x138e27284dd030a 0x138c54fc39d153d 0x314462a8c6f16ee) (w 0x280c2fe80ad058e 0x114c26e44e39402 0x2ebe5cf8abb0946 0x2ebc59d832709c5)) (q (w 0x138e2e685d10ee2 0xe241c882a30365 0x13726c2c1cf03a2 0x361454f84e5030a) (w 0x1dc45d78b3b18a2 0xc8c50185cd0ba2 0x2ebe4f98964953f 0x4543148a9f09c5))) (q (q (w 0xc9c1008b5889c7 0x382c5528dfc8c53 0x14a454fc7490d66 0x12b421381af14f2) (w 0x39942c680e716ee 0x39de2e5832718a2 0x16ac138826f0721 0x2a7c7234245848a)) (q (w 0x30d46fe45ab94f2 0x1cf435987311c32 0x29e42d58e470e92 0x357405e8a38953f) (w 0x6bc42384271c5a 0x39940738c358b56 0x211c4f38e549c33 0x1246fe49e78cb6))))) (q (q (q (q (w 0xe5c3a486b31c16 0x1ac53c8a9f1c8e 0x279c05782a10172 0x12b426483af08ee) (w 0x129c1db83c115c6 0xbfc4ba81230956 0x39cc2fb85fb19be 0x35dc70c830d063e)) (q (w 0x138c08a85cb1cee 0x175c6f98e6e8093 0x28e46e8406b864e 0x38cc7208ddb11d6) (w 0x1cf457e8c5c872f 0x29e435586a91342 0x1d2408b8e0c88ef 0x211c1cb8427051e))) (q (q (w 0xdfc0d783910cb6 0x39c15e80ad0b56 0x1ac08a8e6f1cd2 0x280c13a84e30092) (w 0xc7c0568d3e822f 0x18ac24c84a293cf 0x39d42fe85fb0ada 0x1ac08a8117063e)) (q (w 0x2c5a08bc2750092 0x1dc459d83ad173e 0x1240358d77022e 0x24f41cb404984ea) (w 0x21aa035c1af0cb6 0x196c0d9896906fe 0x12b40d78426822f 0x16aa49ecc1f1b0a)))) (q (q (q (w 0x24f461a45ab835e 0xc8c0fa830901ce 0x1ae0358d84927b 0xf2425184ad084d) (w 0xc8c073811118a2 0xc8c6c281af1cca 0x6bc6c2493d927a 0xc8c073806a953f)) (q (w 0x112470a406b927a 0x89c03283f1108e 0x271438f827f0502 0x2ac1cb87490e7a) (w 0x2a7c0c481830cb6 0x277413a8d850722 0xb1c0ee81f30422 0xc8c03583070612))) (q (q (w 0x138c08a8049127a 0x14a42388dda8093 0x2cc43e6406b8a5a 0x66403e87c70f82) (w 0x1ac3a486b30d06 0x22bc0a188ea927b 0x27240ca8657186b 0x14a43a4873f0d66)) (q (w 0x6bc5f68a7906b2 0x2ddc256893d0542 0x2b42ff8c5118de 0x2c8c31482a7057a) (w 0x173407382750ba2 0x2d143e84c5d941a 0x357425c8dd19216 0x45449e8ddb9c5a)))))))))) (q (q (q (q (q (w 0x38b45758a369be7 0x29e423b8ad51c17 0xa9c6f981af08ef 0x45413a85d11646) (w 0x317402485cd09c6 0x317607384e30092 0x12e451c8d910fa1 0x28126f9c1151aba)) (q (w 0x317418485d1154e 0x12262ec04904ea 0x1dc42fe4e0d8ba2 0x11de08a84769c33) (w 0x317417f8e0d1c31 0x1aa706c0490b9a 0x138c4a2806b9be6 0x38ee0d78e3a9be7))) (q (q (w 0x12a2720ca030159 0x87e021821f07d6 0x11d42398ba10951 0x2e2228c9e108a2) (w 0x277410f809100d2 0x75c1508451154e 0x37cc70c82c71c82 0x173470685d10ee2)) (q (w 0xc9c18f8049022a 0x333c594421f98ba 0x192239c5cd08a3 0x114c22b81890306) (w 0x8741cd8bed0392 0x24f42568b770946 0x17341278473054e 0x4440738275039e)))) (q (q (q (w 0x50c3e044538212 0x6640ca807d0f8e 0x1ac3a486b308e7 0x12427180e708a6) (w 0x87c1918a9f1b0a 0x115c032406b822a 0x27345fd84050956 0x37cc00881d3039e)) (q (w 0x27741c881890306 0xc2416381f30422 0x2a7c127806b060e 0x45413a85cd1b0a) (w 0x87c19181cf0092 0x1ae1d784c88093 0x2aba10fc31f1a7d 0x1d242d286b316e2))) (q (q (w 0x39c2568529159e 0x2be43598b7088a7 0x35dc72381bd0e92 0xdbc53c845316ee) (w 0x2cf41c882170212 0x17342e58c3319ae 0xc1c0738d0d17be 0x114e1628e61043e)) (q (w 0x34422bc1110385 0x337c1b68d7906a6 0xb142298cc90bfa 0x2b3c2b7877088eb) (w 0x11d622984751546 0x2b3a22bc10908ad 0xc8c66844e38ee2 0x9d4024845308ea))))) (q (q (w 0xdec6534049822a 0x24f60ea82a50366 0x273613a85cb1645 0x237471f80d91011) (w 0x2fb41478d71113e 0x191449e82ef035e 0x2c8c2e8856910e2 0x31b40ee832704ea)) (q (w 0x13ec0968a4681b3 0x269c3a38719155f 0x45406c4b3d908a 0x18a206cc0e70092) (w 0x10245644b718b96 0xac9959a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,657604719695413264),(23,101167351849095),(28,95),(35,309515235402071392051897032733),(36,623995228795593198670543314969),(51,9298248970029465772060),(53,1117012018358452376),(54,41875428456208466523339295935941443722),(58,136905573990589),(60,11437499272096421175334),(74,6457072074813548388382),(81,986391134476787871),(85,927837191354318991),(86,1026919683100868776),(94,4612095889977903407126),(100,282270278373146871828672757766),(101,1683603422718953213516427619811334),(103,134702188167317),(108,2810232847160574794257307024034206894973509657),(109,85837127803408787347546131),(112,134706416558269),(113,29922832695026112912244742),(123,14462490561363849658374),(124,842274297670213779),(130,828762947421692051),(133,480376352582685833890307850375),(139,280423246096004443387544858609249086070806),(145,126457662849167),(153,13651113095330943262770),(162,12987052815129657335881),(163,1825580289944514897476308764278790),(164,4612167954170957660208),(168,8080601732130087682126),(181,4422065477593258662771390460035211),(182,878304192523108507),(183,65893320073950822701056135),(191,4766908536861818482412188223651871),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(241,13208413748962376736809),(244,2089335797133173826439968242941962),(246,10847144907794660253702),(247,33617905235849360112215789739138456818297665044486),(252,9187577528183787217063),(254,819750800968704134),(255,8486326532155951661190),(256,9187577553474836431016),(263,127243279689435022388150280),(265,15369625702),(268,833266548257185912),(271,1094476426558980268),(272,15638143161),(281,2170465435547780508135207559380998),(283,10994520702001000833034),(284,10994736874783114616842),(285,10994736881380184383498),(290,8670987639222298845323),(294,10067058759),(295,1053944579064430763),(296,1053937981860438154),(297,1053944578930204810),(298,1053944579064422538),(306,1135043460169924701),(325,11142297321521979711502),(346,11289920813158069854226),(347,11289920815357093109778),(357,1094498966748709010),(358,1089971177462849682),(359,1089973376486105234),(360,138553297944735),(366,14905496164052754554914),(370,136353200406678),(372,103916131229862),(376,2332724720840913540437530678386717),(384,75264192600716640591093934),(398,247605237042488134778759692312),(415,11585037196439035723823),(430,11585118260682304167978),(441,1139547610761617589),(442,68915671624569631903293594),(443,76473487157030168680571050),(450,11677712430),(451,1139539913106366621),(454,13892763791),(459,871585959134110393705593700446),(465,14794739153262386675778),(476,1468216364308684806),(477,1468229558448218118),(484,1035941177416278150),(494,1712329),(496,1908937),(498,14027399366),(499,128108541386920),(509,57180779307056),(510,12175256455500821782538),(511,12175328513094859710474),(512,12175328519691929477130),(515,1040456872946253974),(520,981897982156300426),(521,1053962723153625226),(522,1053962173263995018),(529,470969739345992489385703566724623493185554),(531,510079054068537131085829758998),(532,1026940026280878283),(537,15638012054),(538,1058470721700438229),(547,100949253964441708053258310),(551,15975727145720641536014),(552,1094503364593860777),(553,5111768930010605450545739206475807),(554,986402128183607439),(555,124806851911818),(569,708167595791243879978815971350),(570,5111768915503348000681904252370975),(571,343045836670798948895567346909063447519254),(572,14027440272),(573,1657391190574424112),(575,599233706930433093098931609631),(576,1522266157712302098),(577,34458075586179676921987090),(583,851282596369686674),(590,76171477324292764208840889),(591,1135026963468754974),(594,14496743495),(606,297135835857880420980431011864),(608,1026940025743884441),(614,468426044199010321),(615,1855549574715605080),(625,1094503367748051127),(639,9335079443522806939842),(648,138553297944732),(649,3023201),(655,1288079525166702606),(659,4746623651378161906593047882711087),(663,76473192009122789901680778),(666,194620672491619),(667,194621209362531),(668,194621209395299),(670,1117027414004367540),(671,16242229475),(672,16242262243),(681,16711983320),(683,120410080493661),(693,9187518998980884619417),(702,2454431560583041301546289728946210),(703,69520872408650641728405654),(706,2434149150677748454006948261855266),(710,128108541313192),(711,136355079848104),(724,1072111691360620170398830813226),(725,2810231491348485608868018743199853538972000278),(730,14020088509751536091181),(733,2515288693821595332952751874785324),(737,138554371817676),(738,138554371817644),(739,130307833036972),(740,138554371571884),(758,1711436585663029308),(775,15053083660431359901748),(776,13724936101522781667380),(777,921139219441970303187357696050),(780,1121529913448792245),(783,139104597409979),(786,9150688575525389566132),(787,1135041812513849524),(788,1121530463070380200),(789,1135043461982617780),(800,13355929156955920621615),(804,711647911263723535),(813,927828394320977935),(818,3473502),(819,14351864145614343323654),(820,9335151499467107565724),(821,14499438098204019736582),(822,76168193357941247314985006),(823,14647012050793696149510),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,6288294749438710112992674367979542),(830,423364756406353958),(831,9187577553475574890696),(832,3514655),(833,3547451),(834,1657381842778980369),(836,423364206314962958),(838,1121530463137759433),(839,3514641),(840,3547409),(843,4243174508307478405146),(845,3449113),(846,3514649),(847,3547417),(848,1094478076094881946),(849,1859759),(850,3948013102772724670478),(851,3547421),(852,3383583),(856,136905573728409),(857,3547423),(858,1135043460975263849),(859,14647165183078376472610),(860,511805285337479959051515661745160391819330),(861,14499591248083033849922),(862,3539038),(863,990912328437547147),(866,3187043),(867,3186987),(870,3350827),(871,3383599),(873,842274297401966763),(874,59380607942735),(876,120410416038027),(877,3186995),(878,1135006074023149614),(880,1914089222441615402),(882,423369154989801494),(883,423381798836494358),(885,3547447),(886,981863889845329936),(887,106696891032385978261798992),(888,8486326530506415587462),(889,8929066404873044705419),(892,3800452647788931833870),(895,3350845),(896,711649014735487006),(897,3187015),(898,2028448957264014187361744988487686),(899,3219787),(900,2515266406971510306941989988876316),(901,14942313105852063088706),(902,1035908187906162790),(903,15052993570294320398402),(904,1089951383434608754),(907,3187019),(908,702641815480746012),(911,3383631),(912,13245185627274198171662),(913,3481935),(914,3514703),(916,3187027),(919,3514721),(920,3383643),(921,12765570287405265018909),(922,3514715),(923,111838108835827811588194388),(925,1116972981198831736),(930,202317388111945),(931,1053922586415644778),(933,125903880405126),(936,684627416971264024),(937,48383813828622),(938,1139540460646940752),(939,76473708765685620539818156),(940,7600896314770914394139),(942,14905509701243808317480),(943,9187523484988258820246),(944,3383659),(945,3416427),(946,1585335794620104733),(947,183623744045070),(948,2974049),(952,15705358563),(954,13651153631026661179442),(955,3088753),(956,3481969),(957,3481963),(958,9335110971468977643707),(960,35063091988392191935791142),(961,3449203),(962,3948026603128125538351),(966,108202698242201285848326219),(967,130307833077937),(969,4464634535077707710520),(970,136355885326525),(972,1950085030084952078),(973,128108541313191),(974,1139513522478481561),(976,163425616307353245215308726278),(977,11585118278274758623261),(979,6308986960),(980,1026942225639629000),(981,4612231017210527318076),(982,3440734),(983,14496981139),(984,3506270),(985,16711803081),(990,3468402267055859392541),(993,481935743771099215),(996,810742502202146832),(1005,4237642504136466479389822913818292476390613026),(1006,1139547609419415733),(1022,1053937981860438171),(1023,28411823044005510452027406),(1027,8633918497494601515146),(1038,59379936788528),(1039,1139544311153000629),(1053,423371354281426970),(1054,783706608773414958),(1056,819735405792378934),(1058,837749804301860922),(1059,13825605713),(1061,927821796849270862),(1063,981864992377716826),(1065,37782879826509344557883406),(1067,486440442708492305),(1069,1139544861848600780),(1071,1053937981860438159),(1073,1139544858761240749),(1075,1135006073687965820),(1077,12617973809),(1079,9298280542513306992820),(1080,76171514204269010885206196),(1082,104575551798932480008347677),(1083,226515032342576),(1084,100953275606853005135699982),(1085,873792346357121158),(1088,1139531665762771132),(1102,396360752975921222),(1117,623997044361362754163825082568),(1119,626468390156340608628134658222),(1123,139104060407995),(1147,1089970077414260850),(1162,13429788191944845393964),(1163,1504246261309063238),(1164,183623744045126),(1165,196819561537603),(1166,196819561537571),(1167,1026942225639678146),(1168,11142049619144025038865),(1169,3383655),(1170,7158165463545855164550),(1171,1117019161626460249),(1172,1035911485299957849),(1173,6420237140058287759494),(1174,3449209),(1175,1117012018828288152),(1176,3481903),(1177,9150296698026646028313),(1178,4464575988281746325529),(1179,1693419988130259032),(1180,8486484160886587252763),(1181,2892063),(1182,55315034752442672344137872),(1183,3383390),(1184,139100771164253),(1185,544999332895195192),(1186,2891870),(1187,6308954192),(1188,202317387661329),(1189,126453501706321),(1190,86871082934302),(1191,2028448957264014187371642338213922),(1192,3481959),(1193,4243233078744483151910),(1194,16616688732438838669006218255830958086),(1195,544992735825428536),(1196,129207382008015),(1197,120407194755214),(1198,127008089890966),(1199,3022942),(1200,133605830647955),(1201,11142297321521979711530),(1202,873796744135131270),(1203,2351198),(1204,28411527860064937010446350),(1205,101167351095319),(1206,193520355442705),(1207,1026919682966675591),(1208,1425454),(1209,990912328101912715),(1210,126457662849158),(1211,11142315338119512449038),(1212,747772005199160331514836926478),(1213,8965991420966902775942),(1214,100615985512590),(1215,68915929865480813361356946),(1216,14020088512500382261301),(1217,1657391190573965353),(1218,9335079442422020194458),(1219,1364642366220353550),(1220,1288059732078305294),(1221,1103501219409182857),(1222,139104596893867),(1223,16712007833),(1224,103914385932346),(1225,563008783602286640),(1226,4612172458869559615517),(1227,232756908816962640674497576974),(1228,3449143),(1229,3468397757406032142350),(1230,707150362641645626),(1231,2892123),(1232,3416379),(1233,2580767),(1234,1562817797959811164),(1235,1134987379708313724),(1236,1139531116141191322),(1237,579413066993516285054074077322),(1238,14765744323),(1239,837768498281513018),(1240,837748699420827695),(1241,3383607),(1242,55617339633968676138639374),(1243,1032536902406527517464153514015),(1244,1292563883072208918),(1245,16980418780),(1246,2547999),(1247,986391134678106271),(1248,1053955570891857998),(1249,846779545692659851),(1250,3547439),(1251,9335079442422154461378),(1252,3416445),(1253,1139547611231355033),(1254,8670798477592186126383),(1255,14315123807345938333762),(1256,1139547611231617208),(1257,16980418748),(1258,102816686686381),(1259,139100771729562),(1260,810742502202261534),(1261,1589797059895279630),(1262,824241204979908742),(1263,842260551895662682),(1264,1597590),(1265,1139547611231699122),(1266,2892111),(1267,8966144542254990459048),(1268,3416411),(1269,1139547611231748312),(1270,86744375583969815250460686),(1271,10588854480660022738958),(1272,9335169527061300076717),(1273,120960977592459),(1274,1612355193964904486),(1275,8523422699330777702594),(1276,1103514961828012178),(1277,8633787858466026315806),(1278,8929278060856559296542),(1279,202326044966960),(1280,16309305525),(1281,1990885),(1282,1035923583082487942),(1283,8486340030308973068315),(1284,51679127060494),(1285,102816619602090),(1286,16711983288),(1287,4464575987180556722193),(1288,138548934844507),(1289,69518621698681120282239015),(1290,94905289007684416478355482),(1291,1116994424628682904),(1292,14698102859),(1293,8486484158686758821927),(1294,1139544861848338604),(1295,102816753819802),(1296,9298280542513307254996),(1297,2028404384168011861222355525255174),(1298,13872496542212319518776),(1299,1693419988129865753),(1300,9298275992726473170974),(1301,3416435),(1302,1139544861848338603),(1303,130307833036971),(1304,1139539362880913579),(1305,9150422825756194070571),(1306,9335174031210213769384),(1307,1116978479696125980),(1308,1117012564556595289),(1309,126455582474374),(1310,120960977428639),(1311,4464575988280135458833),(1312,5829855740959857762334),(1313,101167352111254),(1314,13208332681418425950255),(1315,37782879880552540019073050),(1316,1711436585663037469),(1317,15369437304),(1318,73146875104243433853862034),(1319,202317119217681),(1320,837755298839748666),(1321,13288857755),(1322,15237433987234829778958),(1323,139104933011682),(1324,282281160255261575416230772770),(1325,102265252167696),(1326,1117027414004408500),(1327,1139531664621740211),(1328,30226244894692669781499910),(1329,139100838338653),(1330,120960977428627),(1331,13651153627726985224245),(1332,96217939001479),(1333,986391685037899935),(1334,73146948904731627220058258),(1335,11585073225236054728730),(1336,109411771653779054783848495),(1337,58639506901844915670564998),(1338,13023883234188380749871),(1339,4178656753193337445729113929236614),(1340,138553096110173),(1341,9298248997517256466510),(1342,9298248963432396005392),(1343,1139544860707692732),(1344,14698438810),(1345,1139547611231781052),(1346,14020088505352482938909),(1347,14497210569),(1348,8486321992267675230262),(1349,139104597278907),(1350,202326045761616),(1351,1711436585058926652),(1352,101167351906355),(1353,1657393389530382384),(1354,3449191),(1355,1368199),(1356,125359158296726),(1357,936862535503896711),(1358,1646742),(1359,76169189653272308732854417),(1360,6715263404610951700495),(1361,1094477526070509718),(1362,1288079525166702614),(1363,13892763783),(1364,878300895263449260),(1365,1012654901588333646378166329367),(1366,5132029054579147438046885275254956),(1367,4612167936026263937053),(1368,102815948423322),(1369,139104060407869),(1370,139104060383445),(1371,1053929182612791326),(1372,4464598506277735440401),(1373,133605831188693),(1374,1094498968963555482),(1375,136905573867689),(1376,136905573990569),(1377,6715398548333900587023),(1378,972877585674600594),(1379,3468397761804078653462),(1380,66196252415023199388164118),(1381,309521583849251543470790049826),(1382,14698520730),(1383,133605830910135),(1384,1139547611231649980),(1385,4612231017210527285304),(1386,6308986968),(1387,120960977363091),(1388,1053963273782280396),(1389,1058448728715903115),(1390,986391685037965471),(1391,87421510377614),(1392,1630371791766306890),(1393,109412682498185),(1394,7018496128474099116123375454617626),(1395,396360749754302486),(1396,4178636939200573467351088395182104),(1397,10551960980964509982742),(1398,15503843478),(1399,8389353560),(1400,414381199403401242),(1401,51679127093270),(1402,1292563883072307222),(1403,202317388120143),(1404,8966176068551893532811),(1405,1585333595596775497),(1406,1585333595596881945),(1407,193520355442767),(1408,3407966),(1409,68725785690141),(1410,827042477460491789297842208840),(1411,828762948696940713),(1412,563013732344250460),(1413,1855551773738893372),(1414,423370803921633306),(1415,1589855886921424918),(1416,1769607),(1417,14765744155),(1418,3984965145965730922576),(1419,1035946675377078466),(1420,1622105),(1421,1589822347588878350),(1422,1121523865061089449),(1423,1228889),(1424,544999333499224152),(1425,8486331036855090659496),(1426,2515308503280075497729613917339700),(1427,1612355193965133894),(1428,100617260703910),(1429,6174736463),(1430,1139547611231781084),(1431,6308986897),(1432,94904624852840169098043423),(1433,12765561280205473407007),(1434,1117009269243822263),(1435,129207382008013),(1436,13356541721273846030410),(1437,1135043461848514772),(1438,5111746632279413158636035009536031),(1439,133603213631641),(1440,500916249595990120877827675837286534676546),(1441,28413151322184754028339217),(1442,4612167936026263937041),(1443,120410080764043),(1444,8043600130098720235574),(1445,102816283861146),(1446,15503917263),(1447,1612380482799722594),(1448,423381797762678801),(1449,423381797762711569),(1450,123615100291544634567647238),(1451,120410080764063),(1452,136905573990583),(1453,15503376519),(1454,136904701575351),(1455,1121530463070388391),(1456,1121529912375042229),(1457,14497136663),(1458,819754100107386934),(1459,986391685037899933),(1460,309517956149306867213540851746),(1461,623997044361362754161677336743),(1462,563008784273490000),(1463,1657393389530579024),(1464,1121530463405924520),(1465,1058466873409249419),(1466,14765744203),(1467,136904768684215),(1468,12765709898993713274909),(1469,9335169527061367455961),(1470,102816485294234),(1471,73146911988722182323912850),(1472,1228871),(1473,1171591),(1474,1765467133854670854),(1475,1769543),(1476,139104060407965),(1477,981870484633411611),(1478,139102986149997),(1479,14496817305),(1480,9335079443521531822237),(1481,6308986959),(1482,13873608934620693921833),(1483,1711436585663029340),(1484,626472924476854024459007885506),(1485,227063647297610),(1486,1094478076094660755),(1487,133605831155925),(1489,139104530219221),(1490,1139544311555596466),(1491,114861530230041754171211821),(1492,15503401095),(1493,6775141880085588885621298107613254),(1494,6308954191),(1495,66499000685060676899758214),(1496,13208841616765903233122),(1497,1630361895557636173),(1498,134705611301043),(1499,15503917257),(1500,4612208487667384123452),(1501,14020088512500852416604),(1502,1058466873409224843),(1503,12323339323644752551950),(1504,139100771778736),(1505,139100771664026),(1506,1622039),(1507,127008089751687),(1508,1089975025887764626),(1509,8929066404872709161106),(1510,3468402261005659488278),(1511,1058449279075721355),(1512,7490215850328657715346),(1513,13087727775),(1514,70729097265498520244568235),(1515,129205167038618),(1516,202318528970829),(1517,1769495),(1518,120960977158219),(1519,1094477526137757862),(1520,1585351189863317534),(1521,8412710713539151020189),(1522,127008089825415),(1523,118760544657543),(1524,4612167960768295927887),(1525,3724368744495445259213762556098501381221564482),(1526,136901815623856),(1527,136905506881717),(1528,8929061901822569136274),(1529,1139547607473193129),(1530,136905573728345),(1531,23623073871),(1532,827009234103651465859982557263),(1533,1121521666105114818),(1534,127008090022023),(1535,76171514204260216671240372),(1536,136904768684185),(1537,120960977182867),(1538,76473745605103084304244904),(1539,14563393628),(1540,1139539913106481325),(1541,1139547609687875765),(1542,8929070911221921120426),(1543,1090000867967975594),(1544,9335142501614171562171),(1545,2028384577127457100133599765872650),(1546,10551960978765486702617),(1547,1612416766616059942),(1548,15906595021),(1549,563008783870836778),(1550,85218459639830),(1551,136904701575337),(1552,76473745663674071132086466),(1553,262473514573395310948597170186),(1554,1094478076094898330),(1555,1657393389530579023),(1556,136905506644149),(1557,14831829080),(1558,626472924476854018960980017339),(1559,57180913532976),(1560,102816686669997),(1561,73450729886136926427529384),(1562,9298140900131283918875),(1563,6715326495144419672203),(1564,9335174031210347692209),(1565,13208765036330985783399),(1566,1896081971361931352),(1567,921139219441970303187357958226),(1568,1139544861915447469),(1569,1058466323519676623),(1570,8965919329282299756604),(1571,8043492043707663343646),(1572,995415378108162204),(1573,104576031423286146071388186),(1574,13577925168710481805420),(1575,517249969341432039186687935647780430217282),(1576,16711753912),(1577,14497013907),(1578,136905506963669),(1579,120410080764051),(1580,73450582312183234219262006),(1581,103366643761299),(1583,1288079523287638030),(1584,113810057543710),(1585,120960977428637),(1586,1360178899908419598),(1587,4421872330836653025046226767724572),(1588,139104060145757),(1589,1121499123834814637),(1590,136901480038566),(1591,128106997809320),(1592,711652312129151006),(1593,9298212923638247186507),(1594,1103483076057931942),(1595,1049465171511722178),(1596,139100570378413),(1597,8929061902373466046630),(1598,101167352037529),(1599,846777897297715353),(1600,1121498023584841758),(1601,842273746303697030),(1602,23623041103),(1603,1135028062846664797),(1604,138548935344221),(1605,113261912137782),(1606,7600878300365559554063),(1607,9150427333757626589336),(1608,1053963822531436699),(1609,837756402579759239),(1610,100067302817846),(1611,13208386729564038815782),(1612,100066228879376),(1613,100065222467638),(1614,100066229100598),(1615,1418685565775839261),(1616,139100503318704),(1617,1135020365459718225),(1618,927827294809628700),(1619,103366375415984),(1620,599232499111751435999570624679),(1621,8560329705974532456599),(1622,563008783468060732),(1623,68915413320611904489668742),(1624,82209907568657337390530567),(1625,9002839857170163228702),(1626,1117025763930816617),(1627,1117021365884239977),(1628,8486529193589360418918),(1629,1116991675178483832),(1630,828762948629815446),(1631,13355924648408021327914),(1632,6715326496793754263686),(1633,2170450587824128617940058913292302),(1634,1049431082355728518),(1635,846779546229465235),(1636,8633918500243850543278),(1637,164713282643592123120496281013406914592793),(1638,101167352135833),(1641,86871149625372),(1642,5829734128378366779422),(1644,1135043461781430389),(1645,76171477310752275358351477),(1646,465521978879489530049099808910),(1647,124806650757288),(1648,8412557571359201657000),(1649,564559297457987292910505246854),(1650,564557181948496944749679534214),(1651,102816686661805),(1652,1089984369185931345),(1653,9150566931049000927325),(1654,6899911046516270555303),(1655,103366442475691),(1656,9150404784419448447030),(1657,136901815558313),(1658,547230857286301562250231775387),(1659,1693419988130259000),(1660,123615100178952994481725446),(1661,1012654900665982928595003260938),(1662,990912328102273181),(1663,16309305461),(1664,6641625098238087536670),(1665,129207314636939),(1666,8412557571359201697937),(1667,1094478076094898346),(1668,101167352135827),(1669,136904768413785),(1670,1094477526137757831),(1671,56524071279548839769653278),(1672,127004197077022),(1673,9335169527061367193780),(1674,9335151504964128833686),(1675,9335169523209788121261),(1676,118759672438963),(1677,127004196847646),(1678,1106009),(1679,626472622319213121990771024044),(1680,626468390119370557086818877592),(1681,76473708765685620539818161),(1682,711647909250457630),(1683,69823878640316744065187990),(1684,886438216774206823657403367454),(1685,103916399476766),(1686,9298280542513239851177),(1687,1121530463204958380),(1688,11437499272096421175318),(1689,130307631440010),(1690,14698242187),(1691,810742502202212376),(1692,1053941280395296874),(1693,846779546028318867),(1694,1026919682631098536),(1696,927840490828922958),(1697,8486430115490425069607),(1698,86446239585475346231975950),(1699,1139547611231748280),(1700,1769667),(1701,139100771729578),(1702,8633913959255793655859),(1703,8929151935873978343439),(1704,8633913996085943459883),(1705,837753101695549498),(1706,8043483057952845250653),(1707,68916815309192502525001821),(1708,711654509138894875),(1709,6862891406993494630427),(1710,1135043455740772441),(1711,12987052815129657344025),(1712,1035926881885814886),(1713,125359023669398),(1714,1094502817858281626),(1715,3468402260456977457174),(1716,86441664356074460052430873),(1717,972884184153538694),(1718,8966176069101918019757),(1719,873792346222944394),(1721,3468258134273986650141),(1722,13356005718149585920047),(1723,138555110088899),(1724,1094477526070567051),(1725,4612167955269865046033),(1726,2892057),(1727,14942425704639981224002),(1728,15053106169082238533698),(1729,222109000056931),(1731,10847144907794660253719),(1732,123617129618052973334986786),(1733,5571340099208094277663),(1734,5718914051797837668366),(1735,1914089222441812010),(1736,1585335794620129297),(1737,2535548816574497813491397035114502),(1738,252561531298705554139634548742),(1739,117570471193471488694116358),(1740,27649605711),(1741,2535548816574497813501294384840738),(1742,68725785624605),(1743,117570471175457090184601610),(1744,960671695881713977011655163933),(1745,51683154067485),(1746,13356510121307851415599),(1747,11437526291494759424041),(1748,6288294709540321106910483858055195),(1749,170157800717126471842226497721177003540511),(1750,2028404386284037923464322595741730),(1751,8412526040113757782044),(1752,262474119626695491017844785186),(1753,1139547611231772903),(1754,549957784193497929607120731413282958934050),(1755,76473561128674390548431036),(1756,122406174417886809864421391),(1757,1089998668676251814),(1758,4612203991215320580138),(1759,623997044361362754161677328551),(1760,626472924476817976968210743453),(1761,100948774286038799349047313),(1762,1139544311555612853),(1763,10551947481162623344671),(1764,120960977445021),(1765,73146875104243433854066857),(1766,626472924550667999259517182118),(1767,6125995857622615339517438234714126),(1768,614088986959221381313115578399),(1769,1053949526866755755),(1770,10551960991960700018710),(1771,16617053857906804222867422093791944710),(1772,1876082),(1773,41875712484218714655363875912030609433),(1774,15052993575241854238749),(1775,1053962165746786371),(1776,423388396711567382),(1777,73148535320217816925634729),(1778,206716307021912),(1779,51683154042906),(1780,1135007167763120182),(1781,6863008500583537827867),(1782,9150639005139001606187),(1783,76472638611307476710310040),(1784,1135035763588415581),(1786,1026919682966642856),(1787,136901546942569),(1788,108203104088588605979025455),(1789,5801348564849305909820899254321199),(1790,5801308950768048777652101677006895),(1791,139103456174248),(1792,9335174025712857014461),(1793,1139547057851531384),(1794,139104597393589),(1795,1072103831904099753349439766542),(1796,6369300612286688061334925932847151),(1797,5801383221124669970695344217120790),(1799,99517682008208),(1800,7600896314764337471503),(1801,5111627781571352946620957666295822),(1802,927820693310414895),(1803,3468397756857350086685),(1804,133606368133298),(1805,12987210473004667101208),(1806,56220806644776541534543899),(1807,623984045235277276158919720991),(1808,8670956114573656211590),(1809,109412029912708484048576559),(1810,2164072291308820154304797987087556853150400262206984151056),(1811,614084151698642248275604004886),(1812,1117005967486820430),(1813,9150566947541339070491),(1814,1116994972370542650),(1815,47524931426696571741612642311791304735),(1816,9150395803062139297817),(1817,106394622638973023098224732),(1818,76472970648195005167272104),(1819,76472970648196654568931496),(1820,76471494908670757804802216),(1821,1135026962596347992),(1822,1135043456009175133),(1823,1135020366264770638),(1825,9298280512273448837289),(1826,5111783787408283682092460944023702),(1827,12987624833859011199068),(1828,1117005967486861404),(1829,8043708236831480209423),(1830,91281943089141334170525734),(1831,1135035762783133774),(1832,4908788834487855891948499601391672),(1833,8929075414271926919334),(1834,614087780320919642210352873528),(1835,114857251076358489888112700),(1836,34230156425422878085757410168606547990),(1837,6789212565475876470904),(1838,510087517066062494029352001558),(1839,4192708897484696696538837410317242661708824642),(1841,4665518766021869623972311095115921),(1842,1035941176342405270),(1843,614084455775140886359537082390),(1844,1094501715393568946),(1845,5801279234161443803742943219802134),(1846,15503515798),(1847,127005942538390),(1848,1135043461848514777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577457,get4 s2577457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2471286b31bf9 0x2fec5648a790a52 0x2bc0d78b3d0022 0x283413a85d1127a) (w 0x2d6425681d5064e 0xb9c5b881110c52 0x36406982cf05c6 0x3660738049022a)) (q (w 0x32ea5b8c65b1411 0x2e25d0c8671ca2 0x72c034840f12e6 0xec273845b135a) (w 0x1cf408e8e470a5a 0x45435686a90d36 0x2e8415081af1cd6 0x25ce3738e288077))) (q (q (w 0xec2d54c5d822a 0x4542e68b7118ba 0x11ce4b384728077 0x2734186831f0075) (w 0x39c02481090222 0x3824485403b81b2 0x27360d78e5c8b57 0x24f421381171c61)) (q (w 0x234a08bc11504ea 0x273408b4ccf8dce 0x17440ee80d901ce 0x45e13a83051646) (w 0x1f3c3e88ad30fa5 0x376a668c19900fa 0x259c6684cd7822a 0x2e2668c0e719ae)))) (q (q (q (w 0x251c22d845915c6 0x2cf4206809100d2 0x2e8471d82a1035e 0x242c5198dbc8123) (w 0x12e4493890f1467 0x27342e880911aba 0xc7c66881090222 0x9d401d8117061a)) (q (w 0x3640738049022a 0x24657f8e3e8077 0x1aa439e8e4718ba 0x6bc2e681151cd6) (w 0x39c08a8275127a 0x12406982cf01b2 0x2bf42d541178076 0x1aac35489a10e7a))) (q (q (w 0x49c26e819509ce 0x397423b840d00ca 0x2d40d78111167a 0x45c127893d016e) (w 0xb3c17481d5194e 0x36401d80d30606 0x12408a827501ce 0xc9c3af88708077)) (q (w 0x1942b48dbe80cb 0xc9c50683070612 0x32ec25c8ba080cb 0x244c0238816816b) (w 0x22b4464886111f2 0x172c2e68974816f 0x12401d8bf1000e 0x45e2308e3e81b3))))) (q (q (q (q (w 0x387a048c0910a51 0x9ec0458e11036e 0x211c4a3424f84fe 0x16ae045875288ef) (w 0x3642e58a971409 0x335c23b40d984ea 0x12401d806501b2 0xc2c06a84068ea7)) (q (w 0x12e471e440797e2 0x6bc4a28e470122 0x12408a803b00ca 0x32a23a9c5d10ea6) (w 0x24f61838309127a 0x2b8e4568dd11225 0x251c4a1847114f9 0x335c49e830d15c6))) (q (q (w 0x12408a803b00ca 0x24f63a9827501b2 0x18ec03384fb0d69 0x2b8e3d6892d1286) (w 0x19e03389371021 0x2bf645782311219 0x19f4496806709f6 0x251405b85290f5a)) (q (w 0x12b41c881af051e 0xdc16784a905c6 0xa9c0ee8a05000e 0x19e13a83070612) (w 0x2de2948ae31c79 0x4b471e8a471215 0x38b46ae84b9146e 0xc340d78945016e)))) (q (q (q (w 0x3643a9893d00ce 0x12408a803b00ca 0x227c72c88dc8077 0x2514294852d08c2) (w 0x243c519890480cb 0x364c46e40679226 0x11ac46888491162 0x1440cb40d988c2)) (q (w 0x2eb446d47538502 0x1a044e28752927b 0x1d4e04187b10d7a 0x22bc455830d15a5) (w 0x65c0ee813f0612 0x1a0406c80830ea6 0x251c56a80e901da 0x19649e80650f62))) (q (q (w 0x2dc249ec1d11bc5 0x388a032c06501ce 0x1f3c3e987c10b5e 0x1cbc3b1896d0f9a) (w 0x251c3d88b011296 0x2a7c5b580650b9a 0x31ec49e81d3022a 0xec191804903a2)) (q (w 0x1f45ed8a0880cb 0x31ec10b8b770fa2 0x2a7c256832303a2 0xec03284b90646) (w 0x236a01dc049022a 0xae466440658dce 0x33846828c6a9467 0x28cc2b48870948f)))))) (q (q (q (q (q (w 0x31b4571c5cb064e 0x9d40738427148e 0xc2257fc327141a 0x2bfa59ec32715c6) (w 0x2bfe13a8b3d0ba2 0x2cf66708d051861 0x2cf418289d5195d 0x9d46678a3316e3)) (q (w 0xd4c58780909743 0xbfc05a836d035e 0x4245d0830d063e 0x2bfc07384270222) (w 0x2c3e024803b0b96 0x6cc3a4836f089d 0x113e32d88470a5a 0x113c59e8bad11a5))) (q (q (w 0x2e86183830903ba 0xf1c5e382210ae5 0xb0c17e824113ba 0x49c110c35306aa) (w 0x14b43a486b3032e 0xdb42a0865b108e 0x25164a2809085fb 0xc7c05a82fd035e)) (q (w 0x172c5878ba1061a 0x454024803b15fe 0x2bfe5d68d4085fb 0xbf2587c2e50b85) (w 0x291c63642fd8ba2 0x2c8a523c327141a 0x2f1e1938a0d1c8a 0x16341d683e917fd)))) (q (q (q (w 0xc9c59182b910e2 0x336c49b88ee97ff 0x317615c8cbb19c2 0x1f444a58a7d126d) (w 0x31740eb8b3c94fb 0x2da62ecbff1646 0x1cbc62e830d035e 0x2ffc49f87910f62)) (q (w 0x2dc4b68a7c816f 0x1ec449f872f0f22 0xbf413a8bff128e 0x2b5205bc03b0092) (w 0xe441b786e71c7e 0x174417ec4270546 0x74c0e78d2701ce 0x10340374c5d8646))) (q (q (w 0x29e405c84e1085e 0x2b54038845b09ce 0x6cc4a28a09128e 0x31b41b7834901ce) (w 0x2dac5f682230612 0x73c0e88e4310e2 0x1be62e832303a6 0x10be19180e705f9)) (q (w 0x2b5407480ed01b1 0x277402282fd128e 0xc2418381f30586 0xec05b8323085e) (w 0xe441b78c8681b3 0x49c03e8a7d0546 0xc8c0738af31412 0x1e4456a84e7128e))))) (q (q (q (q (w 0x1afc53c42fd927e 0x27741c8836f0692 0xc1c0f982110586 0x2b5427382fd0612) (w 0xc8c62e806f01b2 0x454024803b016e 0x1cf42318a54816f 0x1064029870481b3)) (q (w 0x12a41db844d0896 0x39c07480ed032e 0x12b471480650116 0x232408a84b70962) (w 0x19625c88f910c2 0x13820f9c4ad16b9 0x28e44ce8723177e 0x139c2768e3d0d5e))) (q (q (w 0x357419b8d670332 0x2f6c17ec4610116 0x4540f98e2917fa 0x2dc25c84ad0076) (w 0x119c530442f8ba2 0x9e413b85610bca 0x1afe29985af0b32 0x1afc52ac5cd1215)) (q (w 0x23e40738a09010e 0x2c043b1893f0ee6 0x1afe21e87ad152a 0x1a043928065094e) (w 0x3574493890f0f62 0x45413a842f17fe 0x12c4256803b0092 0x10be05b84b9096e)))) (q (q (q (w 0x44417e85d111b5 0x12b460f8d2701ce 0xbf619181d3039e 0x243253ec4ad18ed) (w 0x195c48889070266 0x24fc580879f1456 0xa9c6448a7d0b9a 0xd641b783490752)) (q (w 0xe442ff862718da 0x390c5bb864716d6 0xc8c0e981d1095a 0x7744a98a5494fb) (w 0x1afc2548309076e 0x1ec4340872500ca 0x29f46ae8927121e 0x12e4217832305fa))) (q (q (w 0x2dc25684b1096e 0xee08a80490076 0x12605680090de1 0x3c0ed800919c5) (w 0xb3c1be8a5e80cb 0x76e07386e6816f 0x18546a385630bed 0x137c030896485fb)) (q (w 0x26b4734842f9cce 0x202235fc11101ce 0x1bc623088cf158e 0x14a429684e70d7e) (w 0x6bc73586a90e7a 0xbf42e880e7084e 0x29561fb85aa8d7f 0x2e235fc6bf1cdd))))))) (q (q (q (q (q (q (w 0x1744c2898b07ba 0x17ec150806900c2 0x337c7338ac90946 0xe7c2a6856d08ae) (w 0xf7607385d10bfa 0x198c44f8da511ad 0x14a429684e708c2 0x1aac35487630e7a)) (q (w 0x109c29881af1cd6 0x38440a188ce88af 0x297e0cc81950116 0x39c2e584570bf9) (w 0xe0c1c08d5688af 0x14a427389bb08ae 0xf7452f86a90e7a 0x174407382ff084e))) (q (q (w 0x1afc1918327063e 0x15b45d184c887bb 0x115e25384ab07be 0x45435f832707ba) (w 0x10bc59143dd8076 0x39c0bf8a35135a 0x1bc44dd81110bae 0x1cf4294852d09ce)) (q (w 0x109c0d78e6b0d52 0x37ba0bfc0e704ea 0x26b45d7442f8702 0x10bc0568d210f2a) (w 0x17f42fb8a030c2a 0x218c50e46bf8b9a 0x204456388e290c7 0x124448d86b8946b)))) (q (q (q (w 0x11ac59085771bca 0x251c3c88a9508ce 0x28d456a893f0f5a 0x295c23981af1c4e) (w 0x1dc46e281110d7e 0x17a4326817f0b9a 0x168c733417f81ce 0x167c33146b98bfa)) (q (w 0x14a427385fd1bfe 0x1ae452f86a90e7a 0x39c08a82750bae 0x1ae42e68e188d73) (w 0x5fc193832305fe 0x5fe1ee803b022a 0x205a35cc3811881 0x29f646d88e91c2e))) (q (q (w 0x2b260bf83dd1cc9 0x129c25583df0991 0x17dc5d1861516bb 0x18545af4baf8ee2) (w 0xeac20a8a9a977f 0xf1425184c9125e 0x17345d74415800a 0xec08a8ac91537)) (q (w 0xe1a564c17f07ba 0x1241ef8c9309fe 0x25d425384ab1ac6 0x13221c3c9e11406) (w 0x1241ef85bf156a 0x175c50184a70956 0xf7401d811504ea 0xc8c193831f02fe))))) (q (q (q (q (w 0x15dc4ab4ab59592 0x1dc45d18b5c975f 0xc9c55a85cd1883 0x4541ee817f1592) (w 0x2574184417f8076 0x22c50480e707bb 0x174425682fd1c52 0x28240738456956b)) (q (w 0x2ad41938e290116 0x25ca55ac1150ba2 0x25ce07384ad13a2 0x32ec6b385bf18d1) (w 0xc9c1918e291c06 0x9d42eb8973063e 0x8441c8497381ce 0xa9c1ac83051646))) (q (q (w 0x1aac4d08b310686 0x1afc51c8143154a 0x38b46f6890b0222 0x39c256827513a2) (w 0x1afe2e687711b8a 0x1dc435f82ff0bf9 0x38ba35fc9730b9a 0x22c23083b713de)) (q (w 0xc8c71483870952 0x175c732831f064e 0x2a6c1c3c4ad04ea 0x5fc25c8ab50d7e) (w 0x37320bfc03b022a 0x1afe5bb86470ad2 0x174407389cd084d 0x1cf4378852c92e7)))) (q (q (q (w 0x109c52f81af0d52 0x27364b98e6e8de3 0x35040098a551a71 0x15c41d9840693df) (w 0x29fa203c4ab16ba 0xe042538b5d14ba 0xc9c191840713de 0x5fc08a89cd063e)) (q (w 0x17444b9803b0b96 0x15c625686be880f 0x1c3c0cc8aab032d 0x265c36b83f50d02) (w 0x11841c8828f12ee 0x23e46f6890b0116 0x38a470188c910c2 0x45449e85711c5a))) (q (q (w 0x12dc25882750b96 0x27b471743f58972 0x25ce714808b1472 0x265e33185c115b1) (w 0x13fc6b383bf16c5 0x11844b9899709ce 0x380c47d88cb1216 0xc9c1918cbb1c52)) (q (w 0x172c08a83f5063e 0x101c2e884b9095a 0x2e21fac17f0076 0x3884270805900ae) (w 0x2c8c10a8211037a 0x116c4d680b7060a 0x1cf4294852d09ce 0x1bc40d78e6b0d52)))))) (q (q (q (q (q (w 0x39c0888109084e 0x175c02bce6504ea 0x189435c421584ea 0x175c203c3810b7e) (w 0xc7c193832315fe 0xb3a10ac275042a 0x85c5028b23000e 0x2ddc323862118f6)) (q (w 0x39c39288788c4b 0x22c37384610f62 0x1892378c4ad1c52 0x85425686f1064e) (w 0x5fc01d811504ea 0x1884167421587ea 0x6f2314cb230c52 0x2fea378c9f3135a))) (q (q (w 0x1c40088459080a 0x2b54504845b1aaa 0xe0c07086f1128e 0x31ec5af821117da) (w 0x424250862903a2 0x189450680e70222 0x205464f833e880b 0xcfe48488ab11ce)) (q (w 0x19dc07680871411 0xe642a284890e1e 0xcfc2f785f10376 0x2b543a98a2b08d6) (w 0xd641c18b01128e 0x28144d4821117da 0xb3c55380bb01aa 0x2fec2ff8621082e)))) (q (q (q (w 0x278415381dd16be 0x173420283070612 0xcfe13a8a0d0c4a 0xc14270840d0379) (w 0x42457980b7024e 0x10164d680e70222 0x10141838ad7016d 0x2d5467c8802816f)) (q (w 0x247448d84910e1e 0x379423585771642 0x6bc0438e27146a 0x1e442398af31412) (w 0x107c3d68a95127e 0x2282202c94715aa 0x73c556440d94a2 0x28141de83b3075e))) (q (q (w 0x2a9c25384ab16ba 0x1014073830913c2 0x173456a84e7016e 0xcfe08a833f04ea) (w 0x2bcc504808716a9 0x107438784a701ce 0x14cc3b186410b3a 0x23e46f6890b1602)) (q (w 0x249c48788c910c2 0x18941d7c5cd1c5a 0x12b425884b70972 0xcfe13a8115067e) (w 0x10160738b1315e5 0x19842f8ca5d094d 0x26ec20280490702 0x389c5d78a34880b))))) (q (q (q (q (w 0x1982239c473035e 0xbc4407462989ce 0x4c6f288511172 0xe04701804911ee) (w 0x39c2f886290706 0x1e44273840508e6 0xc3413a893f15aa 0xcfc1938323063e)) (q (w 0x12dc25c83ae8027 0xc9c00984ad0962 0x5fc1fa8215067e 0x4e01d811504ea) (w 0x6540bfc0e716b9 0x139c29487490d66 0x34cc51888c71506 0xd4c02f81270b96))) (q (q (w 0x8561b88d07058a 0x341c2eb85a5159d 0x2ff439d433f86e2 0x2a0c25684b918a6) (w 0x9d419f8d33042a 0xb141a9805f022a 0x138a10ac3711a0e 0x4c10a85cd0ba2)) (q (w 0xa8c5b842158076 0x39c0888109084e 0x39bc13a85cb1466 0xdc44e9832717da) (w 0xbfc2f88d14875f 0x2f042e0826d06a2 0xfd669187571a26 0x28cc1b889d3075e)))) (q (q (q (w 0x231a1d7c2750b96 0x99c1378375030a 0x291c1bacce10366 0x307c5bb856918da) (w 0x10161b889d317da 0x2f041368d1906a1 0x101469187571a26 0x172c51983af095a)) (q (w 0x113a1d7c37104ea 0xc1c1848d0503ba 0x34140ff8b70889f 0x109c08881090546) (w 0x2fb40ffc44f01ce 0xdc44e98275064e 0x15a61518e6288e7 0x274c13a81ff1781))) (q (q (w 0xc8c71b41ff86e2 0x175c4f881ff063e 0x11cc1b889d304ea 0x6145eb4473875e) (w 0x341467081b31812 0x2fb45bb821d1646 0x16961b889d3064e 0xc1c184821119c1)) (q (w 0x18a61b889d31782 0xc7c024c3230091 0x38a44f881db0c52 0x11cc25685d70b4a) (w 0x274c08a8275075e 0x85401d801306e2 0x2c8c5b8837483b7 0xdc45f6832713a6)))))))) (q (q (q (q (q (q (q (w 0x2e446e98bc286eb 0x11ce1b889d3030a 0x1164378c0711411 0x231c2e3878f085a) (w 0x2ddc26184a108e6 0x73c151821d0366 0x39c088810906ea 0x2fb42e68a330ba2)) (q (w 0x2e44463437586e2 0x341413781b30f66 0xdd418389e10c52 0xdc44e9832717da) (w 0x274c2e68a3307ea 0x45410a827506e2 0x4e01d81db0026 0x20e44a38cd515a9))) (q (q (w 0x20a201dc0131052 0x30ba0edc0131726 0x13ec3fc81af1a4a 0x11842ba883903b6) (w 0x12b425c883716ee 0xee00988290076 0x215c3dc41db8ba2 0x29d429442159a4a)) (q (w 0x1fe415384fb06c6 0x85454f81af1646 0x20e408a82750b5e 0x76c00983271046) (w 0x85601d801318c2 0x34943dc8471185d 0x8542568b770aea 0x31442c6442d8026)))) (q (q (q (w 0x2ddc2e8842d153e 0x4541938215095a 0xa4c0e342158076 0x1dcc18d847b1afe) (w 0x255c306864f08d6 0x2c844a38ad5127e 0x20942e888310aee 0x12e441c882d1036)) (q (w 0x4c01d8215106e 0x85619382fc8077 0x9d4692865b12f1 0xdf43108db6885b) (w 0x10bc35f89d90986 0x85449e8827105e 0x356426b442f864e 0x10bc41583f709de))) (q (q (w 0x1cc421681af0ff2 0x14b43a4873d138a 0x20cc411882908c2 0x4c08a803b0b96) (w 0xec10a85710ba2 0x35641a04215864e 0x1d245cc86831056 0x118436a852d0b5a)) (q (w 0x10b64118827105e 0x1734217c77114ad 0xe0c153842d1052 0xfa45f68c6d06b2) (w 0x30e45df8cb3095a 0xc9c30a8d4713a2 0x2acc2d4442d9062 0x8c432085ad0bba))))) (q (q (q (q (w 0x20a42e6883313fa 0x2c0423084e70ec6 0x12b44a38ad50d7a 0x854418842d0c4a) (w 0x4c4118275064e 0x12e44a342158076 0x20a42308215106e 0x346a216c0130ba2)) (q (w 0x11ac72f447388c2 0x2b54590879108ce 0x15c62bb893f128e 0x12e4326882d104a) (w 0x10b4418803b0bd2 0xee0098215106e 0x8a4149835f0b51 0x1c2c0d781c70ff2))) (q (q (w 0x180c30287b90636 0x2c844b6846b12ae 0x251c56a841f0aee 0x12e4416881b104a) (w 0x20d449f873d0d7a 0x10b441888230076 0xee0098215106e 0x20c401d830d175d)) (q (w 0x85441b84b9085a 0x34443d403b8026 0x34ac1a98351060e 0x85641382c51a1a) (w 0x4c18dc473128d 0x127c63187f8885b 0x20e43298a4909ce 0x309c68d45dd8bfe)))) (q (q (q (w 0x16bc2ee87a50ef2 0x20dc5bb86470aea 0x20cc21684ad0972 0x4c01d88390b96) (w 0x1fe40d7894c885b 0x1cbc56a852d09f6 0x34ac5f645dd8f62 0x20dc5bb8bff043a)) (q (w 0x10b42ee84ad0972 0x20e401d8275042a 0x35b4271442d8026 0x76c56988350bbb) (w 0x276441b836d0972 0xc3418f83270646 0xec0098839085a 0xc0c0fa8d0e83b7))) (q (q (w 0x18f422784a10ae6 0x15046918405095a 0x172c2e88a3310c6 0x8541b88bc1105e) (w 0x9d408a803b03b6 0x9bc68042158026 0x11c44638c0b0f72 0x2f0456a894709ce)) (q (w 0x13342b487b8880b 0x20bc20288370aee 0xec0ed8bc1051e 0x4c10a883104ea) (w 0x8746288c6e880b 0x20dc2d28b770bae 0x85420284ad0972 0x4c08a82751782)))))) (q (q (q (q (q (w 0x20c201dc1db0076 0x20dc25c831b175e 0x4c01d830d064e 0xee0d787d48027) (w 0x1fc45a287b5155e 0x1f458d896c83b7 0x22a440987cd025a 0x19142fa8caa842b)) (q (w 0x307c2c4830918da 0x172c0ed431b83ea 0x76e00987e10fee 0x1acc73580e71cdd) (w 0x17440d680910e92 0xa5c4ed409183b6 0xa92202c07d12da 0x4bc450442d84de))) (q (q (w 0x1f46e7444f9006 0x1aac4d08a14899b 0x9601281ee8b13 0x282413f822f0186) (w 0x11c414b84cd032e 0x1dcc2aa82f300fa 0x27143d88681127e 0x6bc3da41ef8d7a)) (q (w 0x383c1778bec8b4b 0x38f459787d08d7f 0x1fc45a287b48ea7 0x129a3c7c7e10fee) (w 0x12b43c787a58206 0x20bc0d881da905f 0x2462e580910026 0x1a120edc471128d)))) (q (q (q (w 0x30ba417c29712be 0x76c2568b770aea 0x4c3da8471052e 0x77470e824e83b7) (w 0xc1c1848197054e 0x1d2407389c50d66 0x6b4127c52d084e 0x14aa213c8470cb6)) (q (w 0x1aa4030873d1912 0x3fc4b28e6b048a 0xe941f6812501ce 0x2b42c68bb5019e) (w 0x191c4238a0d1646 0x12b45bb81ad16c2 0x76c13a85cd084e 0xe245f640cf8122))) (q (q (w 0x6b406781cf043a 0x109c2568b7716c2 0x31ea067c1db0b9a 0x2d6207fca0d16d6) (w 0x74435f8bc7023e 0x9d40ed80cf01fe 0x11c01d40cf8122 0x1fdc54f8b23054e)) (q (w 0x1fac3ec87e30fc2 0x4c13a80cf0362 0x15dc527403b8122 0x49649f8773019f) (w 0x1fd43da81db8fde 0x12b43d242458026 0x40c2bf8e6487db 0xec0d68244884f))))) (q (q (q (q (w 0x211c127457f8122 0xfb42bf85cd0cb6 0xee048803b048a 0x1f54023896b15d5) (w 0x9163f187d90fd6 0x1fdc3d88681035e 0x6c401d80130fc2 0x4b42c4403b8076)) (q (w 0x1692122c7d5048a 0x1af434089c5099a 0x1fc411882450f62 0xec00987e10fee) (w 0x9162d7847a8077 0x1f32127c7d30f9a 0xea2bfc7c10f0a 0x109c01d4589835a))) (q (q (w 0x31fa048c09104ea 0x2440e881cf0712 0x17b201dc5890076 0x241c48189010c02) (w 0x15ae263856a8123 0x1f5c49f873d17c1 0xee01d88390026 0x1f5c2e581af0f1d)) (q (w 0x1626009803b064a 0x83c13f801b0081 0x1a1c0e381e1052a 0x18dc35d870b0c1a) (w 0x12bc25a80cf17b2 0x255c3b98791138a 0x15dc49f86bd0f5a 0x1fac18685890fde)))) (q (q (q (w 0xc9c3fa87e30fb2 0xc8c18f8d3704ae 0x4c01d83250fee 0x4fc09d80248083) (w 0x11c4504819704fe 0x1ec4340807d052e 0x1eac62287f2804b 0x13ec1b18047054e)) (q (w 0x1fdc3fa80410faa 0x1f643f187d70fc2 0xec19283270fd6 0x7bc0ed403b8026) (w 0x3704020c7f50fc6 0x1f843eb87ed0fca 0xe0c0d681af0f6a 0x2dda0edc0130076))) (q (q (w 0x9fc25686cf10ee 0x1f463d81dd080a 0x383c0ed804108e2 0xe440d7828f0f6a) (w 0x6b43f087d704ea 0x106009803b0706 0x1dcc4e280cf0049 0x6bc3da893f0d7a)) (q (w 0x1f8402083270fea 0xbcc0d687e30fae 0x17343f840258026 0x22c1a287e70462) (w 0x1a0c1838197054e 0x1ec435e80e70d02 0x943ea812d15e6 0x10600987e10fae))))))) (q (q (q (q (q (q (w 0x198c1c384e71b15 0x17342df87e715d2 0xe0401287d70b96 0x10418f83231a6e) (w 0x1b7a0edc03b0026 0xd6c0cb82b51b72 0x2c3441d8681018a 0x1fc41188af30f62)) (q (w 0x1f6417985e903b6 0x943ea812d0fc6 0x76e00987e10fae 0xa543f781e90cf9) (w 0x36e43f381c70ba2 0x314156808b0106 0x8c43408b0d032e 0x101c3f88af30f62))) (q (q (w 0x34dc12b81db0fe6 0x10418f83270646 0x1f5c3f087d5025a 0x4c3f587d90fc6) (w 0x3992020c0250076 0x172c2e681db8206 0xc944e541e1864a 0x13340d887d083d3)) (q (w 0x1bd437b89310d02 0x37b466682a7068a 0x205c096827503c2 0x9419281e9115a) (w 0x39ba0f0c03b0082 0x2c320f7c3250206 0x7741188281031e 0xc1c1848dfb054e)))) (q (q (q (w 0x1af40738681138a 0x102107ce5d0f62 0xc940ed41ef83de 0x76e0f780410b9a) (w 0x281c09688050ae1 0x8c40d8821485e7 0x1e446f282f3161a 0x8562f4864d127e)) (q (w 0x228c44d8571114d 0xa9c3d284ad042a 0x19340f781db199a 0x17a40208325004a) (w 0x202a0edc1e10076 0x23920f0caeb154a 0x1744107421588fe 0x172c0208325004a))) (q (q (w 0xbce2638624841f 0x15e3d284ad00ad 0x63c0738a910689 0xd166a281e10462) (w 0x200c45582f11141 0xd1442188a31136 0x1a0c3d88681042a 0x12b44ae42158d7a)) (q (w 0x39c2308309128e 0x83c2e88e5d113e 0x83e0208325004a 0x83c020832500ad) (w 0x15e01d85cd03b6 0x2dc1a2c4ad1855 0x9d410a85d70f4a 0x10419280250076))))) (q (q (q (q (w 0x960ed820f00ae 0x15c202bc3250ad5 0x17a40f4883707da 0x2094020803b0c9a) (w 0x940f78831105a 0x76e19282f2816f 0x76c3b980cf106d 0x7bc05b8831127e)) (q (w 0x10401281b10f72 0x34da012c2750076 0xb1418d8a3313aa 0x215a01dc5cb064e) (w 0x6bc14787b503e6 0x16bc193836f0722 0x1fdc01285cb0fe2 0x1bc5d040418026))) (q (q (w 0x359c37780e7095a 0xc9c3f38e1b08c2 0x1fc413a803b0b5e 0x1f5427d80250b96) (w 0x174400987f70082 0x10622984e28077 0x13ec2e68a8f0fe1 0xdbc70d87d50fce)) (q (w 0x2fb439e879f06b2 0x1045ff8e43127e 0x9d43fb87f50076 0x2c2201dc0250026) (w 0x6c43a9406f8b5e 0xec02b80b7835a 0x2be40b28a7c80af 0x2ddc228873b0b9a)))) (q (q (q (w 0x3e41838217023e 0xb145ef8d0d1866 0xc940d6805704ea 0x31f20edc0250076) (w 0x28345ff81d116d6 0x2dc012832504ea 0x15e02b803b03b6 0xa3c3da807d1369)) (q (w 0x2de1b78391035e 0x28cc4ea84511a6d 0x180403741db858a 0x13ec0ed81e98fe6) (w 0x172c3f880b70faa 0x1fdc02b802504ea 0x4943da40b78026 0x7be00987ef035e))) (q (q (w 0x1fc20edc45303b5 0x1cf472385cd00de 0x76c3f98601127e 0x9d40f787d509f6) (w 0x2dc3fb862d004a 0x112a05bc0570026 0xedc1e187e708c6 0x12b439280e70952)) (q (w 0x1fcc56987b11412 0x9d43da807d08ea 0x2dc191830d00ae 0x76e00987f7004a) (w 0xc8c012827508e9 0x1f5427d81e9016e 0x172c3f881db035e 0x76e00987f700ae)))))) (q (q (q (q (q (w 0x24fc3c889290c6d 0x1043f9860115a6 0x15c012827503b6 0x4c05b830d0fee) (w 0x12b408183dc8083 0xc940d685d1128a 0x13ec40740b78082 0x1d1c27d8bba83b7)) (q (w 0x7a64d387110e32 0x7be0128b3f0081 0x350440784611b39 0x31920f9c867015a) (w 0x2494357810b1262 0x196c1ce8061032e 0xa3c1378c0f024e 0x30c41218bd7167a))) (q (q (w 0x6b42e681f303ae 0x9d459182b901f2 0x10419281ef016e 0x76c5dd40f9804a) (w 0x23dc4338d39015a 0x1f412787ca8217 0x99c5588127032e 0x75c6188b3d051e)) (q (w 0x1dcc3cf86810216 0xae407c893f0f62 0xc940d682751646 0x2dc0f780250082) (w 0x32243d340f980ae 0x6c41c888470692 0x40c18383090422 0x940208325035a)))) (q (q (q (w 0x102085c5cd01f2 0x325c3e741db8206 0x24406785770f9a 0x774108839106b2) (w 0x10419281db0612 0x24fc3cf877301f2 0x7bc08587ad152a 0x1040d88057016e)) (q (w 0x15e4c3827c8083 0x2f0a05bc80f1b5d 0x99c46380f9830a 0x6cc5e082a5085a) (w 0x1042e883ae8217 0xdd40ff41db804a 0x9d45bb8629095a 0x1fd20f7c0250082))) (q (q (w 0x76c3f781ef024a 0x73c108821d17be 0x4c13a87b50216 0x42e01280411782) (w 0x231c5e184e71b19 0x10b4423865b04ce 0x2f0413a85d1054a 0x9d421380250082)) (q (w 0x40c31441258216 0x49408581db839e 0x1f42085c041004a 0x17343f341259292) (w 0x89c09380570116 0x34dc6a583531466 0x6c415082a31a0a 0x9d45e0828f0216))))) (q (q (q (q (w 0x941b889d30026 0xa5c02b410b8082 0x341c1a98227024e 0x15e03e8371058a) (w 0x16b414b84711039 0xc9c1b880571a26 0x42c0208025063e 0x1f9c6c58aa280af)) (q (w 0x231c2e8856f09ce 0x341c567826d0ee2 0x2a9c3f341ef86e2 0x5943a881970116) (w 0x316c34082ff024e 0x1ec43f483511786 0x1fcc68982f104da 0x1ed40d787d503de))) (q (q (w 0x1f643f18d1700ae 0xc9c1918d370fd6 0xdc4085831f064a 0x10601280130082) (w 0x6b43fc84fb165d 0x1ee400987d71072 0x10b43aa40578082 0x2f040ed87b908e2)) (q (w 0x1f5c19281b100ae 0x9d400980250082 0x960878e648027 0x10665184fb1949) (w 0x28da02bcad5128e 0x15c7198d5d09f6 0x4a085c93f0e7a 0x11c43db41db834e)))) (q (q (q (w 0x12b408783dc83df 0x76c00985d100ae 0x4c2e6802480af 0x9d42eb402580ae) (w 0x251c58181ee80af 0x2bf414b867c83e7 0x2c7c0f941ff8fa6 0x43c18481dd03fe)) (q (w 0x96012801303b6 0x1de425c80cf0f69 0x76e3328753124e 0x251c0ffc4710fa5) (w 0x6ac00941f383e6 0x354c4564025804a 0x57c5018d62841f 0x2d7421a8b9e842b))) (q (q (w 0x1734085424f9622 0xbce05085d685e3 0xc9c6bb81cb13cd 0x42a0e5c74b0646) (w 0xc9419381a70ba2 0x7ca085c013004a 0x4c0d3810b03b6 0x6ac0128327064a)) (q (w 0x20446d40258026 0x353c3e7410b8fa2 0x7ce2158c9083b7 0x3592111c2231989) (w 0x6d416e431b8a9e 0xdd64778cb885bb 0x1cca1c3c51d088d 0x146c57543af8a2e))))))))) (q (q (q (q (q (q (q (q (w 0xf760ea84068787 0x331a1f6c3210ebd 0x744696440581a6 0x109e28c8afa880f) (w 0x1612216c5171b21 0x6dc60944358a8e 0x11462a485ba888f 0x319a229c1b91b59)) (q (w 0x146c5e64475916a 0x133628c8d6688ff 0x2b1a0dcc1b912a9 0x1484373451b8a2e) (w 0x15ae19388708a9f 0xd5228bc5171335 0x28345b5456f99ea 0x16265068dbe8b0b))) (q (q (w 0x512290c52116a5 0x147462541458a32 0x147618f8cec8a33 0x2ac22d2c4630891) (w 0x29222ddcc3104ce 0x219c66d80b70b5e 0x2740e040b79a72 0xc1c01785d70586)) (q (w 0x11c42d787cc8b7f 0x16fa2f6c5e70bc6 0x69c55880b703ea 0xae439f89c90612) (w 0xb0c01781bd00b6 0x2f4c0878309060e 0x155c1cb41f592fa 0x27402e81f51c8e)))) (q (q (q (w 0x2f4c4be802f037a 0xb0c18481a90356 0x320a04ec10f060e 0x17220fac19f152e) (w 0x2745eb8c0f05ca 0x6f402d805d0352 0x7d44be8bd3005e 0x43c18483070586)) (q (w 0x2745718584813b 0x43c18383090572 0x88417989dc813b 0xd4c42f805b0586) (w 0x15044be810f06aa 0x2d469b405b84ea 0xb94185834d00da 0x43c02d815d03ea))) (q (q (w 0xc340d481ab034e 0xc9c1c7831f0646 0x27419382f10716 0x9d40d381ab0352) (w 0x72a02dc0250026 0x17741a981fb02b2 0xc1c10f836d1af2 0x43c02d82c51546)) (q (w 0x1cea012c013004a 0x16e3a880171572 0x2763e384ef0f6d 0x1bb205ac26d1a79) (w 0x2b544a381ef08e2 0x87e0568e348397 0x139c270840b08ed 0x329a0e5c1cb15aa))))) (q (q (q (q (w 0x15fa110c37d1c1e 0x167c3b842e592da 0xbce133825085e3 0x344c33084371531) (w 0x274c110810f0be2 0x10542eb430b86e2 0x5840ac89dd03f6 0x341c1a9805f1462)) (q (w 0xdc418582c51546 0xc2e0d481ab021e 0xd641c58a9105c9 0x139c49f873d0cc2) (w 0x88408785f115aa 0x4c012830b0356 0x4c0878b1f04ea 0x6a40878c4085cb))) (q (q (w 0x115c01282e50026 0xb9400981a9021e 0x12431442e5804a 0x1261b889d31a2e) (w 0x72c19181051499 0x1242e681a715fe 0x4c08781ab0442 0xb942e583dd04ea)) (q (w 0x4c0878b1f004a 0x72e1278974820b 0x72c091816f12e9 0x17342e58049020a) (w 0x9413a822105ca 0x6a40d581a7021e 0x7d42dd40498026 0x41608783090c52)))) (q (q (q (w 0x3544be838d14ed 0x4141678007001a 0x43c193830717a6 0x2efa0b7c1ab0442) (w 0xc9c184816f05fa 0x43c01282750092 0x55c5a540258026 0x8c414b87cc8093)) (q (w 0x255c56986b482df 0x206403e8c5e8397 0x7d641c87d311d6 0x93e1b6836b1975) (w 0x15aa167c36f16cd 0x2962172c1d1043a 0x35d44c189810a8a 0x119442942fd8b5e))) (q (q (w 0x11ec3bb89368617 0xe9c16181c0871b 0x67c04f806d069e 0x1b611e8cdd0136) (w 0x26e4ab81cb1969 0x2c0c4a581af1021 0xc120cfc907128e 0x941c241cb969e)) (q (w 0x15740148a60882b 0x1f2a2b5cb2708ef 0x7c405b457f852e 0x339c18383090572) (w 0xe2c03680b68b77 0x16ec18f8323071e 0x1e7c08781a70356 0x330a036c415127e)))))) (q (q (q (q (q (w 0x2c3c13945bf825e 0x2ac41a8818105fe 0x34e20c0c23d0366 0xa741478375048a) (w 0x9ce6948830848b 0x9cc1b58c1d069d 0xc1407381dd0506 0x1dcc12282b9060e)) (q (w 0x339c3d68a95127e 0x91c047828c8507 0x44408481f103d2 0x339c0d985bb016e) (w 0xa0c1c8836f06d6 0xa3205bc93f0f3e 0x4440e082470de2 0xb0c15c897f01ce))) (q (q (w 0x15740ee83050612 0x241c35a88390a66 0x244447f88cd121a 0x30720f4c7ad152a) (w 0x93c183834f01ce 0xa0e47d829d19c2 0x33ac182834909c1 0x93c54781f109ce)) (q (w 0xa0c1c8835906de 0x2b842cc83f1044e 0x242c41b85330b5e 0x7a405b890f120a) (w 0x1e7c036841519ce 0x2de5808763127e 0x35820f4c29b0489 0x91666d86370aee)))) (q (q (q (w 0x6bc04c8e1b0fcd 0x1cf403681810972 0xdb411e8cdd0136 0x1e441868323048a) (w 0x1dcc05b831f03d2 0x2d8a04cc415127e 0x156c0cc8181876e 0x1ad441c80710a66)) (q (w 0x3374488890d120e 0xdb411e80990536 0x105404d84ad048a 0x1e4435e86b300da) (w 0xc343d68a95127e 0x26605b8323063e 0x66406180ed0cdd 0x8dc03886c9032e))) (q (q (w 0x2b842cc8cdd00aa 0x14cc2d78257047a 0x86441b8cbb049e 0x244c48287f51216) (w 0x26448788611192 0x1d8c05b831f0646 0x1b435e8b010d66 0x2b3c20a8275066e)) (q (w 0x15620a85cf0ee2 0x23bc2bb85330f01 0x34e447b8cdb19c2 0x105467381f11976) (w 0xc240ee82b9054e 0xc9466682c50206 0x173c20a405580aa 0x7a202ac05500db))))) (q (q (q (q (w 0x26613a86dd12be 0x17b205bc927033d 0x24fc3b980b70aee 0x843018a60833f) (w 0x2c9c2ae85b108de 0x1a142f38a090bde 0x20e43e9853308f6 0x23f448689070d6a)) (q (w 0x39c087819f1222 0x1eb454a893f0ee6 0x325a0f4cb011456 0x244448689070d6a) (w 0x7a41438bf08433 0xa7c14782a70576 0xee20f4c0550132 0x67c10c42458e2a))) (q (q (w 0xa7c0f4830503ba 0xa3c3d68a95082a 0x7a62ea88da833f 0x244c48587d11af6) (w 0x1054147829f033e 0xc0c5c0855e833f 0x8661718c7b03ba 0x34e4575837f1025)) (q (w 0x182c530424f9152 0x195420f8443079a 0x8c2d78a8f16da 0x2bac1bd88128507) (w 0x151414188a9049e 0x9cc2ae855f1412 0x39c08781dd03e2 0x15dc10c8307060a)))) (q (q (q (w 0x24fc3cf86bd0d66 0x2441ac87ad152a 0x2461ac893f0f3e 0x1eb454a82190395) (w 0x243448386b50a66 0x15e44a741cb9222 0x394c0ee855d0af6 0x18243038bb3045a)) (q (w 0x1dec32a86590b32 0x16bc299879f12a2 0x22b4485893f0cca 0x218446488f9120a) (w 0xd640e58091121e 0x24602a84150722 0x10540cf81031979 0x12e43f940918122))) (q (q (w 0x1e4431b809b0c02 0xc942bb8d5d127e 0x249c048830d0136 0x244192830d0136) (w 0x1244304894e8137 0xd8c54286551766 0x1ca43048736833f 0x2ecc6bf89cf038e)) (q (w 0x10b423884b10f4e 0x205c0d787d112da 0x21842bd8579033e 0x14cc2d788f91192) (w 0x24fc3cf873d04ae 0x2c0451586650ef6 0x156c21f81e8833f 0x1dec2cb819f16da))))))) (q (q (q (q (q (q (w 0x19942d7853312a2 0x22b448580671976 0x243c48989050fea 0xc7c19283230136) (w 0x2a3a033c0550122 0x33fc32a409194f2 0x67e1c883590137 0x72e2d7847b051e)) (q (w 0x2663b88a010131 0x6a41538d731071 0x35742b84219999a 0x246c10c824f91fa) (w 0x8662bb87ad152a 0x86440c81ad049d 0x22bc04c839106b2 0x1eb454a891b0bd2))) (q (q (w 0x12e458140998aee 0x2f8415380468433 0x1cf410c87f1199a 0x25b2023c8f1127e) (w 0x6bc3f887cd0972 0x22a40238813035a 0x941c280990396 0x1e7c54a891b123a)) (q (w 0x24fc3d6873d0ee6 0x19c02a87710aee 0xbf41b085a8808f 0x28041ba40998462) (w 0x17a41478099070a 0x1dec3cf819f10aa 0x16bc35e893f0ef2 0x241c45389010cca)))) (q (q (q (w 0x19c02a8771008e 0x12e423887b4808f 0x1e4467f86368133 0xc340338771127e) (w 0xc9405b8577008e 0x175424e4047808e 0xd8c04d40b78bee 0x139c6e4409b902e)) (q (w 0xa3c47487a70722 0x1f44092842d08e2 0x16bc49f873d035e 0x23a2092c6650ef2) (w 0xec216887f016e 0xc9448981a7106e 0x26c09281af0fa2 0x22b449f873d0f3e))) (q (q (w 0x11c489890b0b5e 0xee02a877100ce 0x372a023c5cf0709 0xa6c1c8405583a2) (w 0x1b401d406786fe 0x1b614b830a8077 0x1ee441484651c25 0x26e32d88331a4a)) (q (w 0x2de1b1812d0681 0xec092c5d30829 0x67e5db83b48077 0xfd202ac32300a9) (w 0x72e1b889d31466 0x16b40d98bcf00b5 0x4242b482211a26 0x41431481030222))))) (q (q (q (q (w 0xdc44e9828f071e 0x16e01d81cb07ba 0x2f0465383231c71 0xdc40e583dd00b6) (w 0x1734271405b8076 0x16e01d805b067e 0xdc469182851415 0x337417f8122820b)) (q (w 0xc8c68980b51a96 0x17540828bc1194e 0x16c2e7837113a6 0x2ca471c41058076) (w 0x1dc45d28289047a 0x4142e782c51a0e 0x16e01d837100b6 0x17e2082cb071645))) (q (q (w 0x197c66f8551015a 0x31d450e41098d72 0x180c2b54123850e 0x34e42bb89370a66) (w 0x253a0e5cd6111ee 0x18143018855117a 0x250c5d78583196a 0x95c63c830d12ae)) (q (w 0x107c230846b0396 0x24b46f28ad5128e 0x7a20e5c7ad152a 0x32820f4c94708c2) (w 0x7541be831f0246 0x7a402d80550396 0x10542e7803b082a 0x22c42b888d48247)))) (q (q (q (w 0x7a44968de5175a 0x17542f4864d0f5a 0x48e01d84150246 0x1fc20e5c7a50fc1) (w 0x6a425487f31876 0x39c5d841e9821e 0x1fcc3f88aeb0a66 0x8662568a370fae)) (q (w 0xc241db81dd13e9 0x88608183250952 0x2ecc0738b5114c1 0xedc01487a70952) (w 0x156c2ae80990f6a 0x1fac10c8533035e 0x8843eb87f30fe2 0x12e4256857703d2))) (q (q (w 0x1ec434084b5095e 0x1eb454a8b010ec6 0x2643d289268133 0x48c25684b90396) (w 0x26602d84150b9e 0x49c0e5c50709bd 0x12b408784a683d3 0x382c0f48a388433)) (q (w 0x39c0818aa515e6 0x1a0410c8837094e 0x16c04c88ad0f62 0x16e09184ad0076) (w 0xf8c4bf82250159 0xf241cd8c7907c2 0x280c25382ff0606 0x37142fe8b110946)))))) (q (q (q (q (q (w 0x267c28c409998a6 0x4e427781e997ee 0x16c2ea80988433 0xec20a85cf0ee2) (w 0xee0928123095a 0x16e42c88c116d1 0x2661de89a90769 0x48e0ac814b0e31)) (q (w 0x49644f8de1119d 0x17f2110c58b1639 0xedc58c4225858e 0x9ce20484dc849f) (w 0x2b620c8c9a30321 0x204036427384e6 0x16e2d7805a80db 0x129a051c0a306ad))) (q (q (w 0x57c5de4283820e 0x128c6a489f68577 0xb8e1e28be6858f 0x224c4008a151105) (w 0x185403a8ad085fb 0xe7c00a82ca80eb 0x43405081a2860f 0xc2e01c893e8143)) (q (w 0x243446e851911d5 0xc9654788e48647 0xc6018802d0951 0x3784504807f0f8d) (w 0x3bc3f6433f8072 0x1f0c4194375911e 0x4921bdc82b1052 0x1352092c039067e)))) (q (q (q (w 0x1f4a19fc0390286 0xcec547437f80fe 0x1cd43cf859b0a32 0x19943d8893f0ef6) (w 0xf361fb80390b5e 0x25921a2c0390689 0xe401d43dd821a 0xeac1d6850c87c7)) (q (w 0x20406c852a87eb 0x1f4a06cc03908c6 0xe446e8ca31b86 0xe40f38688882b) (w 0x67e501819e887f 0xdea221c3b7070d 0x174c1c2437b867e 0x17dc29887710c82))) (q (q (w 0x270446b8b090bfe 0x11be01c8b010ec6 0x11846af81a90fe1 0x1ec439783cd1216) (w 0x22c11c449d8072 0x31c3668b0d0336 0xd84241870f019a 0x26dc25783f907e6)) (q (w 0x5140a18b33067e 0x23c448588331656 0x11bc6ef849d079a 0x1acc34189e90e5e) (w 0x17a435e8b010f62 0x2db2066c4e70072 0x1184595806f0c5e 0x23a447281458072))))) (q (q (q (q (w 0x139c06688cf067f 0xf361fa8b16819b 0x391a066c0cd0b96 0x269428c43f38072) (w 0x154c33f43f98b5e 0x190c2b285f688df 0x270423080bc893b 0x39c24e85ff0ca6)) (q (w 0x1aac4e484a70946 0x6bc04d865b0a3e 0xe419b85d3070a 0x135607784cc8137) (w 0x172c28884e70135 0x10b204dc2d1019a 0x27043e288470dde 0x26e04d83cc819b))) (q (q (w 0x1e9a168c49d0945 0x157e27384e38072 0x26e04d88cf08c2 0x24341fb8b9b1b31) (w 0x237447584e70b96 0x132204dc3cd0136 0x20400b43cd835a 0x15ae2d78a708ad3)) (q (w 0x11a2c5c461119d 0x2b52009c0390026 0xd1404d40478072 0xb2c06985fc8137) (w 0x31c57545a9894e 0x234440488290906 0x351441945bb8072 0x121c2dd85190882)))) (q (q (q (w 0x14ac2948de707a6 0x1a04397837b09ae 0x356458087b113d2 0x26e40ca437b8072) (w 0xeac62444418072 0x172623088288b77 0xe419b89671bf9 0x17742f4837a8bbb)) (q (w 0xe442387a686f7 0xdea2eec4e70356 0x174c58b437b89ce 0xe42ee837b070a) (w 0x17b63b885f686f7 0x17dc0cfc19f0ee1 0xdea2f8c3ad0756 0x17c45c8437b8b76))) (q (q (w 0xdec1c1865f0aa2 0xc2c6cc45f18136 0x67e0cf85a88c07 0xdec285861b066e) (w 0xe401d85f10136 0x16ec2e58b1686f7 0x2c9c41845f186f6 0x2c9c46a4609906e)) (q (w 0x50c0cd808b11b6 0x1eb43408a950c12 0x2c9a0cdc0390f62 0x238c04584610e42) (w 0x66c46788e91056 0x39c1db8531034e 0xe1425384a30b52 0x173c2f885cb066e)))))))) (q (q (q (q (q (w 0xe401d803906f6 0x1dc42b284a28077 0x17dc1968cdf0d72 0x18544e886431582) (w 0xee1a2809b0076 0x10ba04dc0390a51 0x6ac423419b8ba6 0xe9c1d4850c86f7)) (q (w 0x10bc30a8b34885f 0xe6c1d483070bee 0xcdc01d839f074a 0x1d8c2ff8b388077) (w 0xe41fb8b0100de 0x225c0978c148a53 0xe43fa8817106e 0x1f2c0f387be8acb))) (q (q (w 0xb0411e80ac8be3 0x18262318b428583 0x32a305c7af1589 0x134c28c804b00f6) (w 0x1cf438f87310892 0xe41fb84630a56 0x32e01c860880f7 0x209440d807b0f71)) (q (w 0xb041a9407b9066 0x12b45c742c186aa 0x83e01c820f15aa 0x1132269c97b100d) (w 0x129601c83f7094a 0x7ee0fd81111545 0x309402f814f037d 0x12943e646099a0e)))) (q (q (q (w 0x153c256846301ce 0x1c8c03d8ad50f4e 0x166203dc0390cca 0x129646e88d71382) (w 0x25ec0a781bf06a1 0x182c0068806829f 0x7ec304460d958a 0x53e0a9814e83f7)) (q (w 0x227c4548529115d 0x14a60d6860c82a7 0x53c29484970799 0x54c1b78609034e) (w 0x139c01d83f50ba6 0x404264414f8a22 0xf1c58884ab092e 0x23aa0a7c14f07ea))) (q (q (w 0x139c0a788cf067e 0x38542568856829f 0x23744e087c5019a 0x196c03d40cd8072) (w 0x3360d780cc80f7 0x5c427381af00f5 0x69c4b884e7019a 0x20aa066c5d300f7)) (q (w 0x21cc44584d5034e 0x6b42e981fb0fd2 0x33446788a106de 0x144401d84e7029e) (w 0x53e0a58a68819b 0x24fc39e81ad07e5 0x14440fdc4e70072 0x54e2738152867f))))) (q (q (q (q (w 0xb02294c247037d 0xb061b78cf3030a 0x54c28683b100f6 0x1dc455d85110076) (w 0x144203dc33f019a 0x1ec45088e10582 0x3342eb833f0076 0x33624b8b1680f7)) (q (w 0x11a0a9c0391c91 0x139c58b82c1895a 0x1ee03d85cb07ea 0x227c4118e110d49) (w 0x174c1c2820f067f 0xe440188a91142 0x1c07d8974841f 0x2c5c16584c90763))) (q (q (w 0x139c1078771019a 0x67a066c5bb0076 0x142c2848039180e 0x33603d84e7019a) (w 0xb4425681ab0a4d 0x66c1c2833f0bda 0x1ec30a88a11152 0x66e01c803b1006)) (q (w 0x2e445fd868d0bd9 0x33430a819b0a16 0x33601d88a500f6 0x66e1fd81ab1361) (w 0x66c4118e110a2d 0x173c1c284610aee 0x22b444f88a109ce 0xec2e588a71006)))) (q (w 0x1f820cdc0cd0072 0x69c41184d5035a 0x227c27385cf070a 0x66c01d80cd1106) (w 0x19b8072 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,15772082334),(11,657604719695413264),(18,12281692207),(23,101167351849095),(24,14496686215),(28,95),(29,1094496220117319739),(32,9298086840444423741521),(35,753752),(36,120409074057373),(42,1089973376687399081),(43,128658297176111),(45,70726772624412777812230184),(50,1026919682631073959),(51,101166815223965),(53,1117012018358452376),(54,4612167947022185652241),(55,563013732277141596),(58,1139547611231650008),(60,11437499272096421175334),(61,9298253509369731334338),(72,114857251004273410274320444),(74,6457072074813548388382),(76,626466576730749234180510990490),(77,23623073880),(78,981870490338172944),(80,113810125045895),(81,8080516175283382116506),(85,927837191354318991),(86,1026919683100868776),(90,1067478468093370536),(91,11585118260681968443421),(94,4612095889977903407126),(100,282270278373146871828672757766),(101,414374601393692689),(102,601709589407585047968801570998),(103,1657391190238421009),(108,414374601393823761),(109,85837127803408787347546131),(112,134706416558269),(113,29922832695026112912244742),(123,14462490561363849658374),(124,1139532214310355101),(127,623997044361362731071933178036),(130,8486331036855090684078),(132,76473561196237180246589608),(133,9150512881256066572303),(139,1135020366264770641),(145,6899798441129537486876),(146,65894058065304357844541462),(153,13651113095330943262770),(162,563016481056194639),(163,1825580289944514897476308764278790),(164,4612167954170957660208),(167,842269348257308807),(168,8080601732130087682126),(169,136353267515484),(181,4422065477593258662771390460035211),(182,878304192523108507),(183,8633724777281293246507),(191,136353670168599),(192,14496096279),(200,1418650926796947470),(205,614091709883532983633435902134),(220,2028404386284037923462673126735878),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,139102919041178),(230,873797843311214726),(237,8929151952371149299727),(240,86446239585475346231975958),(241,13208413748962376736809),(244,481935743771074586),(246,10847144907794660253702),(247,85771571306524),(249,128657693171867),(250,708177872841365309530366246959),(252,9187577528183787217063),(253,136354274590877),(254,819750800968704134),(255,138548129792081),(256,9187577553474836431016),(265,15369625702),(266,1094495116645810315),(268,481935193209790493),(271,9335079424828491792552),(272,1121515067961434281),(273,128103306305670),(274,133605830877331),(281,2170465435547780508135207559380998),(283,10994520702001000833034),(284,10994736874783114616842),(285,10994736881380184383498),(290,1837511533753065478),(294,10067058759),(295,729159),(296,1053937981860438154),(297,1053944578930204810),(298,1053944579064422538),(306,1135043460169924701),(313,1053963273782280331),(321,14496817299),(325,11142297321521979711502),(346,11289920813158069854226),(347,11289920815357093109778),(349,1058466873409265803),(352,1777756),(355,1040456872745402572),(357,1094498966748709010),(358,1089971177462849682),(359,120409073991837),(360,1121530463943188696),(366,1819518574713471015),(369,118761148637319),(370,9298280542510018601129),(372,103916131229862),(376,15906685155),(377,1053939631262097546),(382,6369256027706776000641441565368346),(384,75264192600716640591093934),(387,133603750527158),(389,413),(397,133606300934298),(398,247605237042488134778759692312),(401,856730678146176996341057290266),(402,114856586921469712085499964),(418,1810649),(430,11585118260682304167978),(441,1139547610761617589),(442,1031424380426772503),(443,76473487157030168680571050),(445,13825728593),(447,9297807599670978142223),(450,11677712430),(451,12322906976431257542726),(454,4464634542775027302448),(459,871585959134110393705593700446),(465,14794739153262386675778),(471,1558295504352665629),(472,126457662873747),(476,1468216364308684806),(477,1468229558448218118),(481,1288061931101593622),(484,1035941177416278150),(486,1117012018828214429),(494,873796744672108682),(496,1908937),(497,2031799),(498,14027399366),(499,128108541386920),(502,1121523862846480534),(505,1585403422101930076),(508,37783211989518006096617498),(509,57180779307056),(510,12175256455500821782538),(511,12175328513094859710474),(512,12175328519691929477130),(514,103366643605651),(515,1135044011537260713),(518,981886983817895994),(520,981897982156300426),(521,1053962723153625226),(522,100954604024655382099607599),(529,470969739345992489385703566724623493185554),(531,193522167308361),(532,1026940026280878283),(534,193522435842065),(535,138553297944771),(537,15638012054),(538,297137347494716228791800496162),(543,463901001343385614),(544,2066283055127776673814),(545,12323321316393806856271),(547,247605539200129040543652315146),(551,8043618171433854951451),(552,307042076882487431396084695084),(553,247607957310063223079140941863),(554,986402128183607439),(555,9335169527610787168406),(567,1121530463070650568),(569,127004196872222),(570,539779337260333621221463228444),(571,59485062437019639940388342522091995207),(572,14027440272),(573,1657391190574424112),(575,414375148263784470),(576,1522266157712302098),(577,34458075586179676921987090),(583,851282596369686674),(590,9187577560622601797831),(591,1135026963468754974),(594,109417084888092659004588074),(606,297135835857880420980431011864),(608,1026940025743884441),(614,414374599581753366),(615,1855549574715605080),(617,601709588411321238805166506118),(625,753744),(639,9335079443522806939842),(649,3023201),(651,409871548636438542),(652,12765628834750780792858),(653,409875946682949654),(654,842273747780362407),(655,1288079525166702606),(656,43432789884945),(660,7158178969948368552070),(663,76473192009122789901680778),(666,194620672491619),(667,194621209362531),(668,194621209395299),(670,1117027414004367540),(671,16242229475),(672,16242262243),(679,43433863667734),(681,16711983320),(683,120410080493661),(687,1810512),(690,708176662587380121594640662619),(692,44131105699797614385815567),(693,109412398843077560908603439),(695,66800641758581733673123996),(696,307045703955139225256804941890),(702,2454431560583041301546289728946210),(703,1035907085977919535),(706,76171514204267911373553831),(708,76171514204267911373545639),(709,119860592590929),(710,128108541313192),(711,136355079848104),(722,12322848423038628798478),(724,1094498968762007734),(725,396360202884341791),(730,14020088509751536091181),(733,121510666248348),(735,2170450587824128617940059114618894),(737,138554371817676),(738,138554371817644),(739,130307833036972),(740,113260301525022),(750,14832746655),(760,8486322008206566809616),(769,753743),(773,972877587083935896),(775,15053083660431359901748),(776,13724936101522781667380),(777,921139219441970303187357696050),(780,1121529913448792245),(783,139104597409979),(787,1135041812513849524),(789,1135043461982617780),(800,13355929156955920621615),(804,711647911263723535),(813,927828394320977935),(818,3473502),(819,14351864145614343323654),(820,9335151499467107565724),(821,14499438098204019736582),(822,76168193357941247314985006),(823,14647012050793696149510),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,6288294749438710112992674367979542),(830,423364756406353958),(832,3514655),(833,3547451),(834,1657381842778980369),(839,3514641),(840,3547409),(843,4243174508307478405146),(845,3449113),(846,3514649),(847,3547417),(848,1094478076094881946),(849,1859759),(851,3547421),(852,3383583),(856,136905573728409),(857,3547423),(858,1135043460975263849),(859,14647165183078376472610),(861,14499591248083033849922),(862,3539038),(866,3187043),(867,3186987),(871,3383599),(873,842274297401966763),(874,59380607942735),(876,120410416038027),(877,3186995),(880,1914089222441615402),(882,423369154989801494),(885,3547447),(887,106696891032385978261798992),(889,8929066404873044705419),(892,3800452647788931833870),(895,3350845),(896,711649014735487006),(897,3187015),(898,2028448957264014187361744988487686),(899,3219787),(900,2515266406971510306941989988876316),(901,14942313105852063088706),(902,1035908187906162790),(903,15052993570294320398402),(907,3187019),(908,702641815480746012),(911,3383631),(913,3481935),(914,3514703),(916,3187027),(919,3514721),(920,3383643),(922,3514715),(923,111838108835827811588194388),(930,202317388111945),(931,1053922586415644778),(933,125903880405126),(939,76473708765685620539818156),(940,7600896314770914394139),(942,14905509701243808317480),(944,3383659),(945,3416427),(946,1585335794620104733),(947,183623744045070),(948,2974049),(952,15705358563),(954,13651153631026661179442),(956,3481969),(957,3481963),(958,9335110971468977643707),(961,3449203),(962,3948026603128125538351),(966,108202698242201285848326219),(969,4464634535077707710520),(970,136355885326525),(972,1950085030084952078),(973,128108541313191),(974,1139513522478481561),(976,163425616307353245215308726278),(977,11585118278274758623261),(979,6308986960),(980,1026942225639629000),(981,4612231017210527318076),(982,3440734),(984,3506270),(985,16711803081),(990,3468402267055859392541),(996,810742502202146832),(1005,4237642504136466479389822913818292476390613026),(1006,1139547609419415733),(1022,1053937981860438171),(1023,28411823044005510452027406),(1027,8633918497494601515146),(1039,1139544311153000629),(1047,468426043595022353),(1053,423371354281426970),(1054,783706608773414958),(1056,819735405792378934),(1058,837749804301860922),(1059,13825605713),(1061,927821796849270862),(1063,981864992377716826),(1067,486440442708492305),(1069,1139544861848600780),(1073,1139544861848338609),(1075,1135006073687965820),(1077,12617973809),(1079,9298280542513306992820),(1082,104575551798932480008347677),(1088,1139531665762771132),(1102,396360752975921222),(1117,623997044361362754163825082568),(1119,626468390156340608628134658222),(1123,139104060407995),(1162,13429788191944845393964),(1163,1504246261309063238),(1164,183623744045126),(1166,196819561537571),(1167,1026942225639678146),(1168,11142049619144025038865),(1169,3383655),(1170,7158165463545855164550),(1171,1117019161626460249),(1173,6420237140058287759494),(1174,3449209),(1175,1117012018828288152),(1176,3481903),(1177,9150296698026646028313),(1178,4464575988281746325529),(1179,1693419988130259032),(1180,8486484160886587252763),(1181,2892063),(1184,139100771164253),(1185,544999332895195192),(1187,6308954192),(1189,126453501706321),(1190,86871082934302),(1192,3481959),(1193,4243233078744483151910),(1195,544992735825428536),(1196,129207382008015),(1197,120407194755214),(1200,133605830647955),(1201,11142297321521979711530),(1202,873796744135131270),(1204,28411527860064937010446350),(1206,193520355442705),(1207,1026919682966675591),(1208,1425454),(1210,126457662849158),(1211,11142315338119512449038),(1213,8965991420966902775942),(1215,68915929865480813361356946),(1216,14020088512500382261301),(1217,1657391190573965353),(1218,9335079442422020194458),(1220,1288059732078305294),(1221,1103501219409182857),(1222,139104596893867),(1223,16712007833),(1224,103914385932346),(1225,563008783602286640),(1226,4612172458869559615517),(1228,3449143),(1230,707150362641645626),(1231,2892123),(1232,3416379),(1233,2580767),(1235,1134987379708313724),(1236,1139531116141191322),(1237,579413066993516285054074077322),(1238,14765744323),(1239,837768498281513018),(1240,837748699420827695),(1241,3383607),(1245,16980418780),(1246,2547999),(1247,986391134678106271),(1249,846779545692659851),(1250,3547439),(1251,9335079442422154461378),(1252,3416445),(1255,14315123807345938333762),(1256,1139547611231617208),(1257,16980418748),(1258,102816686686381),(1259,139100771729562),(1260,810742502202261534),(1263,842260551895662682),(1264,1597590),(1265,1139547611231699122),(1266,2892111),(1268,3416411),(1269,1139547611231748312),(1273,120960977592459),(1274,1612355193964904486),(1276,1103514961828012178),(1277,8633787858466026315806),(1279,202326044966960),(1280,16309305525),(1283,8486340030308973068315),(1284,51679127060494),(1286,16711983288),(1287,4464575987180556722193),(1288,138548934844507),(1289,69518621698681120282239015),(1291,1116994424628682904),(1292,14698102859),(1293,8486484158686758821927),(1294,1139544861848338604),(1295,102816753819802),(1296,9298280542513307254996),(1297,2028404384168011861222355525255174),(1298,13872496542212319518776),(1299,1693419988129865753),(1300,9298275992726473170974),(1302,1139544861848338603),(1303,130307833036971),(1305,1053945129424298158),(1307,1116978479696125980),(1308,1117012564556595289),(1309,126455582474374),(1310,120960977428639),(1311,4464575988280135458833),(1312,5829855740959857762334),(1313,101167352111254),(1314,13208332681418425950255),(1316,1711436585663037469),(1317,15369437304),(1320,837755298839748666),(1321,13288857755),(1323,139104933011682),(1325,102265252167696),(1326,1117027414004408500),(1327,5801308950768048777618013661945878),(1329,139100838338653),(1330,120960977428627),(1331,13651153627726985224245),(1332,96217939001479),(1333,986391685037899935),(1334,73146948904731627220058258),(1335,11585073225236054728730),(1337,58639506901844915670564998),(1340,138553096110173),(1341,9298248997517256466510),(1344,14698438810),(1345,1139547611231781052),(1346,14020088505352482938909),(1347,14497210569),(1348,8486321992267675230262),(1349,139104597278907),(1350,202326045761616),(1351,1711436585058926652),(1353,1657393389530382384),(1354,3449191),(1355,1368199),(1356,125359158296726),(1358,1646742),(1360,6715263404610951700495),(1362,1288079525166702614),(1363,13892763783),(1364,878300895263449260),(1368,102815948423322),(1371,1053929182612791326),(1373,133605831188693),(1374,1094498968963555482),(1375,136905573867689),(1376,136905573990569),(1377,6715398548333900587023),(1378,972877585674600594),(1381,309521583849251543470790049826),(1382,14698520730),(1383,133605830910135),(1384,1139547611231649980),(1385,4612231017210527285304),(1386,6308986968),(1388,1053963273782280396),(1389,1058448728715903115),(1390,986391685037965471),(1391,87421510377614),(1392,1630371791766306890),(1394,7018496128474099116123375454617626),(1395,396360749754302486),(1398,15503843478),(1399,8389353560),(1400,414381199403401242),(1401,51679127093270),(1402,1292563883072307222),(1403,202317388120143),(1408,3407966),(1409,68725785690141),(1410,827042477460491789297842208840),(1412,563013732344250460),(1413,1855551773738893372),(1414,423370803921633306),(1416,1769607),(1417,14765744155),(1418,3984965145965730922576),(1419,1035946675377078466),(1423,1228889),(1424,544999333499224152),(1426,2515308503280075497729613917339700),(1427,1612355193965133894),(1429,6174736463),(1430,1139547611231781084),(1432,94904624852840169098043423),(1433,12765561280205473407007),(1435,129207382008013),(1437,1135043461848514772),(1440,500916249595990120877827675837286534676546),(1443,120410080764043),(1444,8043600130098720235574),(1445,102816283861146),(1446,15503917263),(1450,123615100291544634567647238),(1451,120410080764063),(1453,15503376519),(1454,136353670168726),(1455,1121530463070388391),(1458,819754100107386934),(1460,309517956149306867213540851746),(1462,563008784273490000),(1463,1657393389530579024),(1465,1058466873409249419),(1466,14765744203),(1467,136904768684215),(1468,12765709898993713274909),(1469,9335169527061367455961),(1470,102816485294234),(1471,73146911988722182323912850),(1473,1171591),(1474,1765467133854670854),(1475,1769543),(1476,139104060407965),(1477,981870484633411611),(1478,139102986149997),(1480,9335079443521531822237),(1482,13873608934620693921833),(1483,1711436585663029340),(1486,1094478076094660755),(1487,133605831155925),(1489,139104530219221),(1491,114861530230041754171211821),(1492,15503401095),(1493,6775141880085588885621298107613254),(1494,6308954191),(1495,544992186069614648),(1496,13208841616765903233122),(1497,1630361895557636173),(1500,4612208487667384123452),(1501,14020088512500852416604),(1504,139100771778736),(1505,139100771664026),(1506,1622039),(1508,1089975025887764626),(1509,8929066404872709161106),(1511,1058449279075721355),(1512,7490215850328657715346),(1514,70729097265498520244568235),(1516,202318528970829),(1517,1769495),(1518,120960977158219),(1520,1585351189863317534),(1521,8412710713539151020189),(1522,127008089825415),(1523,118760544657543),(1524,4612167960768295927887),(1525,3724368744495445259213762556098501381221564482),(1526,136901815623856),(1527,136905506881717),(1529,1139547607473193129),(1530,136905573728345),(1531,23623073871),(1532,827009234103651465859982557263),(1533,1121521666105114818),(1535,623997044361362731621621809320),(1536,136904768684185),(1537,120960977182867),(1538,76473745605103084304244904),(1540,1139539913106481325),(1541,1139547609687875765),(1542,8929070911221921120426),(1543,1090000867967975594),(1544,9335142501614171562171),(1546,10551960978765486702617),(1547,1612416766616059942),(1548,15906595021),(1549,563008783870836778),(1551,136904701575337),(1552,76473745663674071132086466),(1553,262473514573395310948597170186),(1555,1657393389530579023),(1556,136905506644149),(1558,626472924476854018960980017339),(1560,102816686669997),(1562,9298140900131283918875),(1563,6715326495144419672203),(1564,9335174031210347692209),(1566,1896081971361931352),(1567,921139219441970303187357958226),(1569,1058466323519676623),(1571,8043492043707663343646),(1574,13577925168710481805420),(1575,517249969341432039186687935647780430217282),(1576,16711753912),(1578,136905506963669),(1579,120410080764051),(1580,73450582312183234219262006),(1581,103366643761299),(1585,120960977428637),(1589,1121499123834814637),(1590,136901480038566),(1592,711652312129151006),(1593,9298212923638247186507),(1594,1103483076057931942),(1595,1049465171511722178),(1596,139100570378413),(1597,8929061902373466046630),(1600,1121498023584841758),(1602,23623041103),(1604,138548935344221),(1605,113261912137782),(1606,7600878300365559554063),(1607,9150427333757626589336),(1610,100067302817846),(1611,13208386729564038815782),(1612,100066228879376),(1613,100065222467638),(1614,100066229100598),(1616,139100503318704),(1618,927827294809628700),(1619,103366375415984),(1622,563008783468060732),(1624,82209907568657337390530567),(1627,1117021365884239977),(1631,13355924648408021327914),(1632,6715326496793754263686),(1637,164713282643592123120496281013406914592793),(1641,86871149625372),(1644,1135043461781430389),(1650,564557181948496944749679534214),(1651,102816686661805),(1652,1089984369185931345),(1655,103366442475691),(1656,9150404784419448447030),(1657,136901815558313),(1659,1693419988130259000),(1660,123615100178952994481725446),(1661,1012654900665982928595003260938),(1662,990912328102273181),(1665,129207314636939),(1666,8412557571359201697937),(1667,1094478076094898346),(1668,101167352135827),(1669,136904768413785),(1672,127004197077022),(1673,9335169527061367193780),(1677,127004196847646),(1678,1106009),(1679,626472622319213121990771024044),(1682,711647909250457630),(1683,69823878640316744065187990),(1685,103916399476766),(1687,1121530463204958380),(1688,11437499272096421175318),(1690,14698242187),(1693,846779546028318867),(1694,1026919682631098536),(1696,927840490828922958),(1697,8486430115490425069607),(1698,86446239585475346231975950),(1699,1139547611231748280),(1700,1769667),(1701,139100771729578),(1702,8633913959255793655859),(1704,8633913996085943459883),(1706,8043483057952845250653),(1708,711654509138894875),(1709,6862891406993494630427),(1710,1135043455740772441),(1713,125359023669398),(1716,86441664356074460052430873),(1717,972884184153538694),(1719,873792346222944394),(1722,13356005718149585920047),(1723,138555110088899),(1725,4612167955269865046033),(1726,2892057),(1727,14942425704639981224002),(1728,15053106169082238533698),(1729,222109000056931),(1731,10847144907794660253719),(1732,123617129618052973334986786),(1735,1914089222441812010),(1738,252561531298705554139634548742),(1739,117570471193471488694116358),(1741,2535548816574497813501294384840738),(1743,117570471175457090184601610),(1744,960671695881713977011655163933),(1745,51683154067485),(1747,11437526291494759424041),(1748,6288294709540321106910483858055195),(1749,170157800717126471842226497721177003540511),(1752,262474119626695491017844785186),(1753,1139547611231772903),(1754,549957784193497929607120731413282958934050),(1756,122406174417886809864421391),(1757,1089998668676251814),(1760,626472924476817976968210743453),(1763,10551947481162623344671),(1770,10551960991960700018710),(1771,16617053857906804222867422093791944710),(1772,1876082),(1774,15052993575241854238749),(1776,423388396711567382),(1778,206716307021912),(1779,51683154042906),(1780,1135007167763120182),(1781,6863008500583537827867),(1784,1135035763588415581),(1786,1026919682966642856),(1787,136901546942569),(1788,108203104088588605979025455),(1791,139103456174248),(1792,9335174025712857014461),(1794,139104597393589),(1795,1072103831904099753349439766542),(1799,99517682008208),(1800,7600896314764337471503),(1802,927820693310414895),(1812,1117005967486820430),(1813,9150566947541339070491),(1814,1116994972370542650),(1817,106394622638973023098224732),(1822,1135043456009175133),(1823,1135020366264770638),(1829,8043708236831480209423),(1830,91281943089141334170525734),(1831,1135035762783133774),(1833,8929075414271926919334),(1834,614087780320919642210352873528),(1835,114857251076358489888112700),(1837,6789212565475876470904),(1838,510087517066062494029352001558),(1846,15503515798),(1848,1135043461848514777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc09b80dd02f9 0x7ac3b6876f0cce 0x1b542ae8261122a 0xcc46a3857507f6) (w 0x1a9c49180db0406 0x1d2439e83591bfe 0x149433487e1082e 0x12b424b84c717f6)) (q (w 0x139c2dd880308de 0x228442188a50c9a 0x14c430a889b1146 0x36e01c8461114e) (w 0x2afc6e0832d0211 0x36cc06d8b910706 0x16440cd861514ae 0x229444f8883019a))) (q (q (w 0x1eb201dc07b0076 0x3cc21140cd8072 0x379c1e984af13d2 0x1e9c56a8b0115e6) (w 0x2024414812f0072 0x36e46888cf11b6 0x395206ec6b30ed5 0x218c64741098072)) (q (w 0x54a09bc371143a 0x66e0d4817d89ce 0x17a430180db1111 0x36e0fd84e70336) (w 0x2b20cdcc471065 0xb44237419f853a 0x274c21b8bfb0b76 0x185401d83710c3e)))) (q (q (q (w 0x3e20f5c07b01b6 0x370455f832d016a 0xde461689d31722 0x18540f5850b0a12) (w 0xee03d803b01b6 0x173c3b840db87c6 0xe142e98a5701f3 0x1ec01d80db004a)) (q (w 0xf34287403b8072 0xe9c1d483a51a92 0xe7c21785f70c2a 0x29ec46d403b8076) (w 0x36e01c879280f7 0x6620cac0390329 0xe429641998072 0x65e01c819683d7))) (q (q (w 0x25b20c9c0390325 0xe426b41fb8072 0x83e01c852a8407 0x1362130c0390a49) (w 0xe422442d18072 0xe1601c844a867f 0x28221e6c0390899 0xe44b443f58072)) (q (w 0x10be01c8ad28847 0x1b92224c0391269 0xe458a444b8072 0x125e01c8942889b) (w 0x2c0226ac0390d79 0xe43d844d78072 0x142601c866489b3 0x2c12285c0391755))))) (q (q (q (q (w 0xe4586450d8072 0x144601c8af28a1f 0x2652292c03917f1 0xe45f545278072) (w 0x14b601c88568a57 0x1ef22ddc039128d 0xe443a45ed8072 0x182601c8b6c8c07)) (q (w 0x28fa306c03912a5 0xe459046258072 0x18be01c8c148c53 0x2c22329c03917c1) (w 0xe46a246598072 0x19fe01c87aa8ccb 0x35ea343c0391ad1 0xe460d46898072))) (q (q (w 0x1a9601c87848d1b 0x36aa353c0391325 0xe46d146b78072 0x19f601c867c8d73) (w 0x379a35ec0390df1 0xe441d46bf8072 0x1b3601c8e328d93 0x1ffa36ec0391c0d)) (q (w 0xe434b46e58072 0x15c601c85708d2f 0x2eba012c0390049 0xe403746e78072) (w 0x1bb601c882e80df 0x16922dfc0390b7d 0xe40f045a58072 0x1bc601c876483c3)))) (q (q (q (w 0x255a1cbc039072d 0xe472e46f58072 0x1be601c8a5e8def 0x2ee2388c0391605) (w 0xe45d647158072 0x1cce01c8de08e43 0x17da01cc0391ba9 0x185c560473b873e)) (q (w 0x20441b188a68ea3 0x5b60b68a808ea7 0x1d560ca8aa51ab5 0x6623afc07f0331) (w 0x6041c2476580fa 0x1dae49d820e8303 0x1db625884b70e1d 0x191a3b7c5d312e1))) (q (q (w 0x17923bbc32118ea 0x1cf43b9820f084a 0x22c1c2442588ce 0x1174275820e8f03) (w 0x10ce219858c8f0b 0x19da3c7c12d032d 0x14c33b479381d2 0x1e96107833f1b02)) (q (w 0x1e9e354873d03d5 0x1c123d5c03908c2 0x83a249c493017e 0x2fc0ca47ad93ca) (w 0x135205fc0e90236 0x64e0c987af8d66 0x135a3d8c15d15b5 0x118446c47bd9392)))))) (q (q (q (q (q (w 0x1f8e2e789708f87 0x143a021c3eb0085 0x27941c243eb8462 0x24823f2c46103d6) (w 0x97c33c47ff852e 0x15be2b78c0e903b 0x104a412c16109c1 0x17340f9482f82c6)) (q (w 0xedc3c041f388b2 0x104621584108f03 0x20ee39386b3032d 0xd0a429c5cd0ee1) (w 0xcfa131c26304ba 0x5400b483b9076 0x1f40cb48578022 0x218e4d1834290bf))) (q (q (w 0x7860f087551141 0xed23aac4e7041d 0x1de428442218442 0x21ce097862e90e3) (w 0x1422205c40b09c9 0x13b404d46e18dc2 0x20ac10c883290eb 0x21de3fc88291046)) (q (w 0x186243cc36f06a9 0x1dec2844619865a 0x1d465cf875090f7 0x21fe2d7830b1615) (w 0x19ee4e286eb0cf5 0x83a44dc4ed17ed 0x25042f248b588e2 0x34f2464c471116a)))) (q (q (q (w 0x2874173875719e6 0x1c9426c48f7847a 0x1b861fb86e091ff 0x65c0cc80f519f1) (w 0xd4c3fe8350922b 0xa040b789b08ffb 0x13c382416f84fe 0x180c59980c7090e)) (q (w 0x65c00f87350d7e 0x4b428884d90d02 0x180e271804707a6 0x288a1fec41907f9) (w 0xd0c026801f045a 0x13643408511032e 0x138a382c4d71342 0x180432c491b89f6))) (q (q (w 0x13745e884de9243 0x24d670783909253 0x2dfa43dc87b0b39 0x137a3d8c7b10496) (w 0xac4287493d8f2a 0x1ed418b87d0927f 0x2dc09681909283 0xe642cb88c0816f)) (q (w 0x8c433e4191872a 0x20ba460c8ab1212 0x1014253482f801a 0x251607787329287) (w 0xde61bc814b06a9 0x270a4a3c5d11205 0x118422449498496 0x253e20281a28893))))) (q (q (q (q (w 0xf3249dc93b0329 0x1f421149538116 0x25563b388dc8847 0x88e11183e70171) (w 0x17421d8bfb0441 0x29c2e2875108f2 0x173c35185d5005a 0x6240d3818b051a)) (q (w 0xe2463d81af12fe 0x2b40f8830901a6 0x23aa0c4c8cd141a 0x264440c85bf09ca) (w 0x23c02e87d308ca 0xb433689651072 0x34c073827500e2 0x24341a48337119a))) (q (q (w 0xa342ea88dd0b9e 0x624162886f043a 0x283405681f10612 0x212c5f4874680bb) (w 0x47c0d9808f1912 0x15d4256836f0342 0x85c184802d0b9e 0xfd4695411f90de)) (q (w 0xe4403880e70313 0x85e5bb82ff043a 0x1645e18b4d17fd 0x99c68280a50156) (w 0x85c0568c3119ce 0x283401682b9058a 0x16455840ab85fe 0x339c1338d05014a)))) (q (q (q (w 0xb415c80ad1862 0x2f0a10bc2ff141a 0x341449580a500b2 0x6241c840a597e6) (w 0x1c407380a505ca 0xb410b82ff141a 0x175408f402d858a 0x2f041a3834900ba)) (q (w 0x73c016829d19e6 0xb0c16280ab042e 0x43c016c2ff0572 0xb0c012883c80bb) (w 0x2ae23086a6814b 0x67a08fc34719dd 0x29408f828d19ce 0x1d2c18182ff0572))) (q (q (w 0x20e202ec05d0586 0x2964198829184e 0x47e4bf86d30519 0x62605c826b04a1) (w 0x239202ec11100b9 0xb0c08f41118266 0x283400883030572 0x43c016805d05fe)) (q (w 0x92c2b7402d92e2 0xb6012802c80bb 0xca41848d270b11 0xb415c82c5015a) (w 0x47e3d7851e815b 0x290a099c4650709 0x20a20cfc3e3064e 0xa3403881a1016e))))))) (q (q (q (q (q (q (w 0x17f407382a70606 0x202413485cf0ee2 0x174c1c880ff11ba 0x75414d8c7900ce) (w 0x227c0cf83e3064e 0xbbc1438ca6816f 0xc9c0f881f91a82 0x16320fcc0b707c6)) (q (w 0xb9c32283e90ba6 0x283414e897f0eee 0x31b406988b3064e 0x137c467421787c6) (w 0x62c4148847017a 0xe240d781a70306 0x1dc452b889f11ba 0xe441748e530b9e))) (q (q (w 0x2dc0fc82170ba6 0x67c07383e3064e 0x944b840b78baa 0x381205bc0b7017b) (w 0x31e46a081838c42 0xfa43cd419f864e 0xaf45f7861918da 0x28cc2e5810483f3)) (q (w 0x41665082b9063e 0x17541f18cf3033d 0x2f405b83710b9e 0x7c40fb8ce4833f) (w 0x2f467380ad060a 0x67c1f18327141a 0xb418440ad816e 0x67e19380b798da)))) (q (q (q (w 0x28a10bc1c3159d 0x7541bb40a382c2 0x99e51785c70443 0x2a62135c3ad1309) (w 0x154405a429d8a06 0x48e0ae8122816b 0x9aa139c9f304e5 0x352458b426b8766)) (q (w 0xaf66a48c768573 0x262161c18d0df1 0x99c2e140998736 0xb1600687b084cf) (w 0x172172c5531175 0x92447b405d979e 0xc0e1908c0485ff 0x2c4202ec94900b9))) (q (q (w 0xcac004431f898e 0xf1c0e14009865e 0x8546b184ab02b6 0xc8650b89d4842b) (w 0x207a194c3610b69 0x274c10f432b86fa 0x194182421f86e2 0xc9c3168a4b1cb6)) (q (w 0xdfc41c406587c6 0x1dc452b8054860b 0x31e42e785d300ca 0xc0a197c3e3064e) (w 0xcbc1f181d10ba6 0x2fb41b580648607 0x2f21bbc3e318d6 0xc9c6508bc1065e))))) (q (q (q (q (w 0xc0c05e432f87c6 0x352c0168e6c8607 0x292c14381051bea 0xc9c05b82110c5a) (w 0xb618183e3065e 0x303c02e84db0821 0x9bc463802d0bae 0x37d40328bc31a0e)) (q (w 0xdc41088287020a 0x10f41978303016e 0xc9c3168a4b015a 0x173c05e402d87c6) (w 0xb9c100877680bb 0xb419380ff00aa 0x67c63680bd0ba6 0x26ac5f6405587c6))) (q (q (w 0xbc02e896f020b 0x67c193862d1496 0x2f42e9805503f2 0x67c082402f87c6) (w 0xa6c554405d87c6 0x29c0d78718820b 0x41402e81a10a4e 0x21143a384610b5e)) (q (w 0xbc2e78925134e 0xc24069805503f2 0x2b421e8c6d033e 0x174c01683e3064e) (w 0x16bc293402f817a 0x1c6402ec46100ab 0x8944d38747108a 0x7e4032806719ce)))) (q (q (q (w 0xb41f18327015a 0x1dc401781f703e2 0xb92033c0bd0ba6 0xe942d7852d095a) (w 0x6f44d38747002e 0xe44147829f1a12 0x16142c482ef0c46 0xc9c5af802d00ce)) (q (w 0xbc0fb83e30ba6 0x5e05e85cf017a 0x2b421e810f12e9 0xfb2017c017000a) (w 0x7441fa80e70866 0xb41f1832701fe 0xed428281b280cf 0x25d462882730206))) (q (q (w 0x292c056843d18aa 0x141f183270c5a 0x19c3b880170022 0x173c056807f005e) (w 0x25d2033c02512e2 0x1c9c359875f01ce 0x25d2053c0ad087a 0x5c00280ad087a)) (q (w 0x15d461388ea8207 0x12b46f8864b07ee 0x1de439e8c85116a 0x39c0cc86af0d52) (w 0x4c05387670206 0x141f1832700ce 0x1fc016802f002e 0x15d46854013815a)))))) (q (q (q (q (q (w 0x19e1f186090b76 0x2b421e88470f9a 0x25c42e7802d0fa6 0x138a009c013004a) (w 0x29e0168025893e 0x139c3fc8b731065 0x29c271891b00ce 0x5c01680131072)) (q (w 0x2b421e8847005e 0x7c428e80648027 0x4c05b80bd19ce 0xdda009c3e3064e) (w 0x2dc05e81f1053e 0xbe00983e3064e 0x247c21484dd02d5 0x88c5bb80430172))) (q (q (w 0x19430b828900d2 0x2d7c0f882ef01fe 0x14016862d1496 0x5c047802f0022) (w 0x6c40d781ab17da 0x4c1f18327053e 0xa3411f83888087 0x2fb40d7804305d2)) (q (w 0xb41f1829f011e 0x2f40178013002e 0x4c2e980bc8027 0x20e40d587d28027) (w 0x11a00bc08b0102 0x1272016c5bb0082 0x24cc41c402f8c2e 0x222a020c7d71056)))) (q (q (q (w 0x112a021c7e901de 0xc5c24b406581de 0x233c0a1889e80cf 0x113c0cb40699052) (w 0xb242fe408f8cca 0x2de3d78196814f 0x255405ecc7311d5 0x118c27140ff91ba)) (q (w 0x41607783f48207 0x43e4188cf7106d 0x5ae3318a8d0721 0x236a0cfc4ef0c05) (w 0x1da45fb41a18e42 0x2b441388b2c837b 0x7c63d3819683a3 0x11220fbc4ed11b9))) (q (q (w 0x7dc46741f9862e 0x806093851083ef 0x179c2f184611c9d 0x12ec18c8cca8423) (w 0x70c2fe42238966 0x129c26f896501a2 0x89626e8b11081e 0xcfa11fc7bd151d)) (q (w 0x3564401426f87ee 0x9c65c588a1025e 0x222a143c2310d91 0x11dc2ad42899bd6) (w 0xc5c009880085cb 0xbbe272803a85d3 0x1f52181c00712e9 0x11c448d42e985d2))))) (q (q (q (q (w 0x22d40ba80b08613 0x5d6238868f0e5e 0xea42fe8b9f1ad5 0x22a429988a68633) (w 0xcbe5448892864f 0x124a1bbc23112c5 0x1b2c11d437f87ae 0xe261b586a08477)) (q (w 0x179a1d9c4630b75 0xbcc0c443e390e2 0x43e514810e8313 0xf9e27984af1655) (w 0x36221f6ce711621 0xf9c6c08acb174e 0x1dcc18884611656 0x1e4431a85810f3e))) (q (q (w 0x1764490440f8616 0x986185873d04c2 0x2072208c1b103dd 0x10a632a85e505b6) (w 0x16e456582d51b69 0x35fc20884290b5e 0x18d410685811b02 0x20143fd880d0c52)) (q (w 0x1dcc17484f30c02 0x1e0c185879f0f22 0x3624400420d819a 0x10a42dc84118026) (w 0x12d42918d81172a 0x1dcc3c8879f041a 0x20143fd880d0616 0xd84208420d8c02)))) (q (q (q (w 0xd863fd880d1006 0x1202208c42f102d 0x20043ba82f7018e 0x97c33c801305ae) (w 0x1cdc29a887f0d4e 0x135406686eb0f06 0x1e4431b8cf70b06 0x273c3a687290616)) (q (w 0x12d42918d811afe 0x13cc27b820d0822 0x20143fd880d1422 0x83640b86010c9a) (w 0x160c56582d71b69 0x16e4300863719ee 0xd8419b83668823 0x1c2c37f841105b6))) (q (q (w 0x1e0c2dc85b70e1e 0x2034066867f1242 0x180403788050ff6 0x12bc25a830b0f22) (w 0x133a1b0c20d102e 0x8341b0830b04c2 0x360a106c8170c02 0x8c44bb89631b72)) (q (w 0x36e421f853684c3 0xa5433881c70d8a 0x8c46ba82610526 0xd867008d2e84c3) (w 0xb2a1b3c6091071 0x358c10a815b02c2 0x17dc3ca835482b7 0x17ea208c4df0596)))))))) (q (q (q (q (q (q (q (w 0xae2214c48f0f2a 0x245a21dc3ad097e 0x70a224c73d0e3e 0x2b34086810702be) (w 0x128a0adc54d02b6 0xbe5fd83b5005e 0x216201ec03d1961 0x113e0db81bb197e)) (q (w 0x1662232c4ed09c5 0x24d223bc1b70376 0x2f2416682e10356 0x2f0c644448f8026) (w 0x9f411388b5034e 0x27140d587cf052e 0x1c426c84d50e5e 0x123c0ac80d30346))) (q (q (w 0x1af44a3448f90fa 0xa5c03e8013112a 0x139c1f880ca893b 0x145c47384df09ca) (w 0x3bc3f981ad102a 0x1f400988950a9e 0x21f424e88d919d2 0x123c3e780d5106a)) (q (w 0x11c0708bf48197 0x137c12884e706aa 0x239c0e3840b04ae 0x21740cc88731b72) (w 0x153c46c88f5118a 0x22543f980ef10fa 0xc4c48787af0026 0x1941868317061e)))) (q (q (q (w 0x6c43f981af102a 0x3405d80d50196 0x20d41538013112a 0x79c4814065891e) (w 0x13542e8867b0177 0xa3c077854f11b2 0x21f424788350722 0xb341708bc9112a)) (q (w 0x19c2065c01300ca 0xa0413e81df0522 0x4ac5e58d9f044e 0x13544e286b3032e) (w 0x23d4462885d07ea 0x1f440a8013112a 0x6c40d688350f9e 0x123c43e80cb0fe6))) (q (q (w 0x4c03282cd05a6 0x32e0d887f280cb 0x4c44a851101de 0x1ebc42f40e1824e) (w 0x20d443e80e10f9e 0x1960328127091e 0x3bc317831715e9 0x6c442f87ce81c3)) (q (w 0x1ffa095c87d0f5e 0x89c3e784d5138a 0x49c43e81b106ae 0x20d2095c0650256) (w 0x4ae09582578352 0x41600981051129 0x6ac3e742918fe6 0x136439788b50627))))) (q (q (q (q (w 0x1c2c01f875c8817 0x109405986bd0bce 0xa5c23884b7091a 0x1de4205831303f6) (w 0x142418586910e5e 0x23d446284d509b2 0x20d43f98013112a 0x16ea01fc62d0522)) (q (w 0x12e40d587cf08e2 0xa4441a803f121e 0xfe43e812b0fe6 0x239c488837115b9) (w 0x2052059c4ef09f6 0x19420580b3034e 0xd6411f89088167 0x80427d83530b9a))) (q (q (w 0x8044eb42919222 0x23640d788150522 0x1f4077808b0f9e 0x21f401f80b3106a) (w 0x1fcc0328013112a 0x6bc40a403f8256 0x22544a280ca80cb 0xfc45588350026)) (q (w 0x1f408f40b391ce 0x21f441a80b30f9e 0x2ce473803f1156 0x121c24180011845) (w 0xebc234846d008e 0x1f3c27785ed0d72 0x23d40d381ab102a 0x120a000c4d90e6a)))) (q (q (q (w 0xfac0238487055e 0x1ae41d7846908da 0x20543e7813909de 0x225447a81a70356) (w 0x426c87350026 0x22ac43e80b311ce 0x6ac6744001807e 0x10f40d388150d72)) (q (w 0xfc6e388aa8167 0x426c868111ce 0x2cc41a412b90fa 0x647380010256) (w 0xedc270819d0951 0xe141f884ad09ce 0x76c2d283b309c6 0x1c940d587cf19d2))) (q (q (w 0x443e843d09b2 0x2ce04581048003 0x1a043c781ad1029 0x22c05987f309b2) (w 0xfc4558001106a 0x173446c400190fa 0x2ec46040b38002 0x4c44a82970ba2)) (q (w 0xfc059800111b2 0x1a1c03240b390fa 0xc4a032c013112a 0x1ebc03240bb8166) (w 0x2cc3e780bb106a 0x32c032c03f1156 0x10fc03e82568167 0x240c2e689090462)))))) (q (q (q (q (q (w 0x22ac009889510fa 0x1fcc00088d9007e 0x174405987cf00ca 0xe2000c00111b2) (w 0x117c387403981de 0x1db402385bb09d2 0xfe26c872f0f0a 0x1962738bdd0ecd)) (q (w 0x4f428880c705a1 0xcfa059c4d90e6a 0x137c1f884e70f5a 0x1d5426e40bb89ca) (w 0x20ec35483f10e7a 0x2ee05d8127032e 0x2f2a065c5cf0001 0x416123800d0026))) (q (q (w 0x128a095c4611235 0x175446c81db8886 0x1c8c06589090002 0x32e2dd84ad0a12) (w 0x2462100c7930ed9 0x142439183b716ea 0x32c47384e309ce 0x23642dd84ad0946)) (q (w 0x1f0a065c0010baa 0x606580010baa 0x32e3af807f0301 0x254464b85db0cf9) (w 0x4c09b42578a12 0xb461b1867e8523 0x25c2189c8ff070d 0x13ac4e7440b8baa)))) (q (q (q (w 0x295c000444389d2 0x11b611886b688d3 0xac415482af04c1 0x142423689c50ef6) (w 0x17f4000426189aa 0xabe589893e8553 0x120e3b9873d1191 0x2222247cd1f1439)) (q (w 0x26a24ec7bf00fe 0xbca259c1fb013a 0xdc43fe44bb801a 0x133e2f48d12897f) (w 0x381226dcbd51a95 0xab41a045178c3a 0x36cc61c451d86b6 0x16f45fd87dc8a3f))) (q (q (w 0x14de2fc80008a4f 0x4c4448b651541 0x154649e85f68a9b 0xedc25184ad0b75) (w 0x23a446d890b0626 0x236c2a884610b9e 0x15be1aa85d50d46 0x1c2b780131791)) (q (w 0x259451d458586aa 0x15bc08285851196 0x22c05b410586ae 0x118c3b5875e816f) (w 0x20415187c08adf 0xdc41c0889f135e 0x211c01d816a8703 0xc2c3b981ab071e))))) (q (q (q (q (w 0x12ec16645858702 0x34d42c244bb981a 0x175a2c2c15d1786 0xec0ce8ad108ae) (w 0x16141798a6b06aa 0xe0426d84bb0352 0x87a22bc2750026 0x12ee32d82a10546)) (q (w 0x20452d445788ae 0x302226dc89f1c22 0x87c5358c0d0076 0x1c822c2c0131bea) (w 0x42c3258589895a 0x2043da87cb03f2 0x42a2c6c21d0b96 0x392c28f84ef141e))) (q (q (w 0x9ec1138a6b181a 0x20243e284830d9e 0x163446a8d430fce 0x6ac0d485cb0b0a) (w 0x15341478013034e 0x136c22b84bb071e 0x212a085c38113a6 0x6ac4ec43818ad2)) (q (w 0x3504040808b0f92 0x17c40408d42871f 0x209c04588b288af 0x197c2e489fe8977) (w 0x4ac00b837d0c42 0x1fe4414830b0ee6 0x149c1b94017835e 0x60e19681d90306)))) (q (q (q (w 0x12c425b84251bad 0xdce388830b0a22 0xdcc46e81830ded 0x212440487e701de) (w 0x22c04388b111a2 0x12ec0d781b1002e 0xa3c00981ab191a 0xdce60b864a802f)) (q (w 0x5c1bec2751c1d 0x19c5318046802f 0x12e42dd451f8972 0x149e41b87d70b92) (w 0x22a6cc71106d 0x17ec00045698bee 0x14ee29d80008b0b 0x189a29ec5e90a79))) (q (q (w 0x25ec000458d8bd2 0x15062f485408b33 0xb322d2c5f50001 0x185400042cd8bd2) (w 0x16fe30d80008b6b 0x14fa164c2c90001 0x17a452e453f8bd2 0x17162f48a208b87)) (q (w 0x22e3cabd0001 0x2cb400045d79676 0x17d65d180008bdb 0x22fbcabb0001) (w 0x308400045f998aa 0x17f62f48c108bf7 0x2301c5e916f5 0xb2c0004615973e))))))) (q (q (q (q (q (q (w 0x185e50080008597 0x1bca30cc5e91795 0x3164000461b8bd2 0x18865ce80008c3b) (w 0x2311c5e914d9 0x17a466c462793c6 0x191654180008c6b 0x1d5a332cd770001)) (q (w 0x17a4203466d8bd2 0x19ee6a38000880f 0x2343cc290001 0x2b44000431b8636) (w 0x1a864e880008d23 0x2357c9610001 0x16a4000403b8076 0x1ade2f48bc88b53))) (q (q (w 0x2183c3070001 0x17a403d44d389a6 0x1b3e2f48dba80f7 0x2369c5e91819) (w 0x27ac00046f38e76 0x1be62f489f88def 0xb1217fc5e905fd 0x17a413342c58bd2)) (q (w 0x85e10b800084cf 0x88210ac2150001 0x74400042218bd2 0x896112800083a3) (w 0x2177c2ef0001 0x29c000432b8656 0xe261c48000814f 0x2214c4290001)))) (q (q (q (w 0x1d4000402f805e 0xc6618c800080eb 0x21f6c3ed0001 0x1044000415b82b6) (w 0x123e2f4848e8823 0x228bc5170001 0x196c0b740018aa2 0x15464cc80cc82df)) (q (w 0x17540d588470b75 0xde01b84a3095a 0x53c2f4ca7909c5 0x17544238a6902c2) (w 0x87c11e828c8dff 0x60c4e98cf312de 0xdc04f800b06e2 0x4dc2f440378dfe))) (q (q (w 0x4c4238b5d0932 0x4340a781a9094e 0x175453481610b9e 0x19a201bc1ab006e) (w 0x13246a4409f8a7a 0x166418c85b5074a 0xbfc3b88a1d0352 0x275c2e9823d048e)) (q (w 0xdc5e1837113a6 0x14a41aa41378b9e 0x29e40a9414f8c42 0x174c3b8800105ff) (w 0xdc332814f0baa 0x6a40d381370b9e 0x4c30d84128003 0x175417f83198b9e))))) (q (q (q (q (w 0x40d481a7026e 0xe1e1e883868003 0x211c0d383190bd1 0x28f218cc1370356) (w 0x13940e084090a2a 0x17a401b80a31502 0x69c21d8771014e 0x6ac42383190ba6)) (q (w 0x175409b85cf0002 0x28e27881e88003 0x34f41d48cf3013d 0x4c369823d037e) (w 0x278204fc3710e96 0x27c0e68137833a 0x48c09380a3134e 0x1d1c0b0814b13be))) (q (q (w 0x5742ea884b0b9e 0x27e0008159006e 0xfe2051c1370001 0x14dc4d385ff09e2) (w 0x28c29481c11a96 0x1d1c2ea884b013e 0x57409189df0386 0x173c000812702b2)) (q (w 0xbb40724001806e 0x35c090849b030e 0x41c1648621094e 0x14242998d8e806f) (w 0x28e46a88d7013f 0x35e454860d114d 0x20c441989fb0c81 0x4862bb8c9681cb)))) (q (q (q (w 0x22a44538df91105 0x61e2068046826f 0x20020cec5d905c9 0x1c8444f41cd835e) (w 0xbb6390888883d3 0x226218cc2b107d5 0x1c8464a43f98e22 0xdc445f4409895a)) (q (w 0x302c53285fd059a 0x10ee447888717f6 0x10ec44584ef008d 0x20042048345095a) (w 0xfe640084ad07f2 0x102639085d11111 0x12b4388443b895a 0xa3c1c6449b9002))) (q (q (w 0x170c2d682eb1782 0x226454588c70bfe 0x224444b84ad0936 0xe361a283f90876) (w 0x1e32035c3ab00d5 0x8b430283fd0afa 0x27c39b8597046a 0x2a5441f8891065e)) (q (w 0x14243bd80cd0f06 0x273c38b83a30e56 0xfe62c88885111a 0xf2c25685bb0812) (w 0x224c2e682ec8877 0xbb221dc4ad0876 0x126442d84ad1886 0x16b4035843b076a)))))) (q (q (q (q (q (w 0x13e427a888b0c06 0x11c44c84e709de 0x221c44788970e22 0x4541c68883095a) (w 0x100c26e42ed9002 0x13bc44587211112 0x2004256804709ce 0x223c44382ed17f6)) (q (w 0xb4627d82d085db 0x16ec204846b07f1 0x180c2d685bd1126 0xd1404d84ef09ea) (w 0xc2c39e82d11132 0x13042638417112e 0xe3444182ed0fbe 0x20042568887111e))) (q (q (w 0xbb6153858485a3 0x1af21a2c64f09c5 0xb64339438d80fa 0xfe617a82f9018a) (w 0x102617b8d8705e9 0x220c445811f1041 0x10ee2e6803a882f 0x187c32f80d30851)) (q (w 0x1b542ff85ad0b0a 0x22444448577126e 0x140c54c85cb0b9a 0x26c3a0892d111e) (w 0x358a214c89709ce 0xb2c15486af01a6 0x25fc69a82f28937 0x36c1868bc106aa)))) (q (q (q (w 0x2fec44b87950bae 0x17fc30b8887095a 0x126c15482c90ad2 0x2b343b885c7111e) (w 0x83a06dc4df09ce 0xedc44484610892 0xfc406d84a3150e 0x139456683b509ce)) (q (w 0x1dc444385c709be 0x30f435640db911e 0xf842b98891032a 0x17fc23488970992) (w 0x128c30a84ad01ce 0x28f441081270ad2 0x59430e81010066 0x12ac447849b09be))) (q (q (w 0x226449d86f08067 0x200409388210066 0x39c63184df147a 0x126c25184ad0956) (w 0x340c06d4033911e 0x2fec58882c71082 0xaa41648887159a 0x2e21f0c88f0936)) (q (w 0x2a9c015849d16ca 0x65c07380710956 0x5843548821032a 0x2c44256809b0e7a) (w 0x145430e84310872 0xf84093815702ca 0x223c24d86170bae 0x652015c5f709ce))))) (q (q (q (q (w 0x1d2454c86b301ce 0x12b4015809b0a06 0x58430e88211622 0x139c447849b02ca) (w 0x15cc21480da8057 0x2c4454b8035095a 0x175c4478d630636 0x104201ac5f707c2)) (q (w 0xf8401a88411a6a 0x223c24d82a90592 0x49c01540358bee 0x118444e402b806a) (w 0xf1425680359112 0x5941db861d1622 0x137426f803307e2 0xae447849b0056))) (q (q (w 0x12ac55383b70069 0x2c4425684dd07e2 0x43428888208067 0x137c093803301ce) (w 0x100c2b683c88067 0x16141ef8499076a 0x34406a84ab094e 0x137c03080331082)) (q (w 0xac447888709ba 0xd042ff82ec8067 0x226444183630e2a 0xf1c07c8868806b) (w 0x22241db87e5191a 0x70c410847f178a 0xd462b816502c2 0x1ea440082ef024e)))) (q (q (q (w 0x139c0158be309fe 0x32143a4868308c2 0x2224443888f0066 0x130c0be4035895a) (w 0xd60198035098a 0xac01a85d110a5 0xac5a68852806b 0x13344104061806a)) (q (w 0xbbc068884102be 0x15b443487710b46 0x39c03088890d46 0xd458884a3094e) (w 0xae015803309ce 0x16ec16881af1935 0x18fc2e14033895a 0x200c095889e806b))) (q (q (w 0x267c1074061915e 0x3462d7809e8173 0x175447986a512e1 0x223c6ec82b10b9a) (w 0x2fda06ac8a50026 0x35446980db89ce 0x75c10f830b0e7a 0x274c1ac81d303b2)) (q (w 0xa4c1fc40d59376 0x260c0f3863108f6 0x25c403785af1776 0x84c2e685d511e6) (w 0x12b4469855311f6 0x21442a1804717ee 0x3544338013111e 0xcdc0ec81d703a6))))))))) (q (q (q (q (q (q (q (q (w 0xc2c3cf87730e7a 0x13b407cc4d50dd6 0x75c0e980d510ce 0xc5c525417d83b2) (w 0x1fb41ba844b061a 0x28f415389d9035a 0x139c27d880f0092 0x223c0be88e101f2)) (q (w 0x74c06a88670026 0x102a07cc1d903ae 0x376410985331aea 0x229443385090ef6) (w 0x7640eb80f901aa 0xca46cd417d83a6 0x18d40a289810b02 0x22e4428854311f6))) (q (q (w 0x2bdc055820b0f3e 0xc2c3b9817d11a6 0x16bc07c8dd9114a 0x75c0e980d510ce) (w 0x12b464240f983b2 0x5f446980f90aa6 0x154a07cc4d90e5e 0x173446941458b12)) (q (w 0x51607c88f3028a 0x5f607c85cd11e5 0x21442a1840f085d 0x75c433888f1172) (w 0x18d447d81d303b2 0x4c6ec80d5028a 0x2bda105c17d11a6 0x2144188863316d2)))) (q (q (q (w 0x219c1f3888f1172 0x2e540e981d903ae 0x18d418587730f22 0x11840098dd901aa) (w 0x82c25a817d11a6 0x23ba0bec14511f6 0x1e440be8cf70b96 0x51447d86350616)) (q (w 0x3546ec80f911e6 0x3e614b838c81ab 0x201c12881d50599 0x1d943e641458c32) (w 0x11c41b3417d9066 0x108a0e9c8330f72 0x1f3448081e7052e 0x144c21641d79126))) (q (q (w 0x13bc45a41d99526 0x82e3df888b1002 0x83a109c45b09c5 0x11c40ec42c98dde) (w 0x1d1c0f3860c83b3 0x44a168c8410e1a 0xbb60098005035a 0x19f426a84570f31)) (q (w 0xdd606a83b48653 0x13fa1c6c0d50981 0x35400743b581aa 0xf2606a8bfa801f) (w 0x247a1efc0d50bf5 0x3544e343e181aa 0xfe606a898487cf 0x25ba207c0d512fd))))) (q (q (q (q (w 0x3546b1441181aa 0x10a606a8d3c8847 0xb1a04cc0d50131 0x3546fa42c781aa) (w 0x85606a8214885f 0x2214ec0d50539 0x354017400981aa 0x35606a849a805f)) (q (w 0x1a94333835b1b41 0xc6415881350262 0x3132098c1df03ca 0xdfc08e41df8bfe) (w 0x1d20f2c41f0236 0xbd21adc4ad09ce 0xa9c14681dd0aa2 0x8f469d8351012a))) (q (q (w 0xa7c1c8830d1902 0x25669580131042 0x55c0c281d10049 0x6cc11e8ab10da6) (w 0x4c1c8832d1902 0x20e20c2c0951a56 0xa6c34489d90306 0x173c4198185051e)) (q (w 0x118c6958cf3104e 0x175441480950f72 0x13ec6fb83fa812b 0x276414781831072) (w 0x20a46958cf30722 0x6b42ea8ce70ff2 0x208c41380950666 0x15844a88508812b)))) (q (q (q (w 0x22f41cc839303ce 0xa6e0738422830b 0xe4c28487231231 0x17440c2429f872a) (w 0x616436829f1162 0x173c0c8429f8baa 0x1dec2ad89170bb2 0x3342848a950e46)) (q (w 0x6141cc83950726 0x64645e829f1162 0x6160c885d30309 0x6160c280131109) (w 0x65a0c8c51515b1 0x33ea14fc0850282 0x36521bfc18501d2 0x30c01383d100a6))) (q (q (w 0x16ac3d587e503e2 0x7c60c284610116 0x24e08680930345 0x11a1c9c317106d) (w 0x218c0ca43958972 0x13ac2748b248733 0x13bc2c543fb830a 0xb22218c0470b76)) (q (w 0xac44542c98b5e 0x11263b880d48873 0x115e27380751be1 0x117c14f8d9f0885) (w 0x13642dd80470d02 0xf3c1894499830a 0xc4e0c285230886 0xf34335845f1709)))))) (q (q (q (q (q (w 0xfd439280f5067e 0x6521e6c18509b2 0x211a22fc2f7137a 0x2594211449b8362) (w 0x1306003800d002a 0x21d416c83d507f5 0x1cf431c863b0136 0x117c35686a9125a)) (q (w 0x129a1fdc19515ce 0x61411944c581f6 0x13a60c2866e8467 0x19d2001c1850005) (w 0x61433b44ff830a 0x148e0c28b408a27 0xe8a29ec1850e11 0x61438543a3830a))) (q (q (w 0x15460c289ce8a87 0x1aea2a9c1850e1d 0x614333455b830a 0x15f60c2866a8ac3) (w 0x14aa2c2c185189d 0x6145b4452b830a 0x170e0c28aca8b57 0x1e822e3c18516a9)) (q (w 0x6143ed45d7830a 0x17ee0c28cf88bb3 0x36022fec1851afd 0x6146dc4603830a) (w 0x18760c28d9e8c2b 0x365a0dcc1850371 0x6142284631830a 0x114e0c2845288a3)))) (q (q (q (w 0x51a319c1851bb9 0x6140644147830a 0x15c60c285708193 0x1e9231ac1850ed9) (w 0x6142494639830a 0x193e0c287048927 0x12f232fc1851229 0x6140cf44bd830a)) (q (w 0x88e0c28222833f 0x98201fc185007d 0x6142214261830a 0x8060c282008887) (w 0x4c2236c18508d9 0x6140f24131830a 0x174c2a78970830b 0x199e0ac862083cb))) (q (q (w 0x9c201ac2eb0069 0x341764271831a 0xbb60098c9c85d7 0xc82334c0130c31) (w 0xcdc09243218026 0x19ae0438512824b 0x7ca337c45b0d4d 0x7ce1da83bd07ca)) (q (w 0xf963fc891b1071 0x2b0c3e683190f81 0x1364340819710be 0x49c00980d512e2) (w 0x17343b886d902ca 0x173422446738baa 0x112600986d902ca 0x16b41ac81f30cc5))))) (q (q (q (q (w 0x220c32083431132 0xcbc4498d5105fa 0x1640aa81270022 0x135c3b184d50d06) (w 0x173400986d902ca 0x183202cc5d512e2 0x79c2898579048a 0xc644538843026e)) (q (w 0x5540d887f082ab 0x7c02c80f301de 0x14443408a95032e 0x19cc22484d9019a) (w 0x25c40938045087a 0x1b640b285cd0baa 0xc6406a40458026 0x1dc441088331046))) (q (q (w 0x25c400985cd008a 0x57c0b281270baa 0x1542022c5d10db2 0x289415980598ac2) (w 0x29c06a415585ee 0x3fe47f80fe83e7 0x916373824d13e9 0x32fc2cb825d0bad)) (q (w 0x6c0a3424d87ee 0xbf6025811d017e 0xf5c00d84eb0925 0x47408d809b03d6) (w 0x12c374869d0e5e 0x3bc37282f708be 0x6c0a0818487af 0x6544c4809b03d6)))) (q (q (q (w 0x1a74340872f023a 0x17ac578401b81de 0xe8c15b814109d6 0x1a4c34a86db0ac2) (w 0x74060849501be 0xb6408e811b07b6 0xf540aa80c88183 0x7ac0a0802109d6)) (q (w 0x1d240ca89890136 0x30434c869f0d52 0x289c31d82f905b2 0xf5c00d87970dd2) (w 0x1f9a060c4b901de 0x19c206fc8db062e 0x18f46a441558ac2 0xbec07389e0856f))) (q (q (w 0x174c2e582548893 0x124e009888684ab 0x7542e585d304a1 0x7f42c78572892b) (w 0x163e2e98251039e 0xe6c1d281c30b96 0x80a31ec013037e 0x9a4093866309ce)) (q (w 0x944403873507ee 0x17442e984d91096 0xb342e58747145e 0x70c427863d08d2) (w 0x95400981bf074e 0x118405d4203892a 0x25c424ac08b04d3 0x1c042e885d31096))))))) (q (q (q (q (q (q (w 0x6fc1ce820316ae 0x39c17d420384aa 0x26740c888b68c7b 0xe9c1d481450dc2) (w 0x1d1c2d7884b066e 0xadc2b44145934e 0x73c0fe8573028a 0x172c2e9858f04a2)) (q (w 0x95400982030ba2 0xe6c1d281c3044e 0x79c2244145837e 0x1b820fec0cd1332) (w 0x17543a3884b0b5e 0x213c0fe89710b9e 0xec33142559502 0xe9c2e785d5145e))) (q (q (w 0x9544668a81068e 0x210415482a7069a 0x89c0a2870d042e 0x25c212ac1bf0386) (w 0x2104153825503fa 0x6fc0e182170552 0xe0210bc1450e1a 0x9562e684bb0356)) (q (w 0x1d1c15bc257013d 0x25c40f3843f04aa 0x85c0a282270e1a 0x9560df8493037e) (w 0xfdc45b80db1359 0x14cc26c887b0e5e 0x173c2ea87471096 0x6fc113821704aa)))) (q (q (q (w 0x124a06dc1450e1a 0x26342ff85ef0562 0x34406688cd0f06 0x51438682270a66) (w 0x94c0df8747108a 0xc1a10bc0db0b9e 0x6fc10b82538026 0xac40fe421781b6)) (q (w 0x25c412980131082 0x6fc06d8845042e 0x2bda06dc1450e1a 0x139c26e41458aee) (w 0x26b4283816c83fb 0x139c331849e82db 0x94e30e8442842f 0x1a04397829f084e))) (q (q (w 0x956276886511fa 0x13c23e84b500b1 0xebc04d820f0832 0x1cd439781971666) (w 0xfa02cc4ef0d02 0x3a441f888d0a26 0xa7c2a7803901da 0x144a074c4d90d02)) (q (w 0xfd42888089027a 0x20fc446803f06fe 0x3b626c8681053e 0x117419f841b09c5) (w 0x15821c0c4d90e4a 0xfd42888089027a 0x1364340829f06fe 0xf3c2b0844286ff))))) (q (q (q (q (w 0x134448b833f0046 0x3da011c29f027a 0x13b449040f78afa 0x15442578046867f) (w 0x12642578550874b 0x1364340829f0c3a 0xea6077854e874f 0x1f444a084b90de9)) (q (w 0x15842a58670875f 0xac4114822f0bde 0xf7220cc0e3036e 0x79c2bf43dd9502) (w 0x19fc278820c8837 0x15f438944498c5a 0x836106881888fb 0xbe2249c3650cfd))) (q (q (w 0x9160f3824501ce 0x12ee6d38db10bdd 0x13462538c190719 0x13c60e181c10551) (w 0x163e4f08a9d06e9 0x25c2339c4c700e9 0x49c49f428d851a 0x19de33c85528ceb)) (q (w 0x17b21eec3dd137d 0x1ae4472467f8b7a 0x16e46c486368d13 0x148c2f083450c06) (w 0x21644858cb7096a 0xd16246890111e2 0x6c43e6807f0175 0x235c230846511ca)))) (q (q (q (w 0x24340d48833169a 0x1fe26383330d42 0x3540f981650e8d 0x204a05dc31f0636) (w 0x121c5bc831b835a 0xf4c2108735097a 0x2bbc23284d90cb2 0x6a4419811511e2)) (q (w 0x1dc405d88e508ae 0x4c350890d00fe 0x17fc2638c010c5a 0x144203fc3330d62) (w 0x175410840bb97b6 0x163414781b11c1e 0x12f41ac84850722 0x13ec1e984210cae))) (q (q (w 0x2434388891b1492 0x15d42ff811511e2 0x456185879f0ee6 0x2f04369821d085d) (w 0x204c08a87dd06e2 0x1ac43168013035a 0x1fc2638c010666 0x1d1c175881280ff)) (q (w 0x2c4407380fb0786 0x1a0403f88a9094e 0x6a441984c709b2 0x3ec175874680ff) (w 0x8e208ac4a71622 0x13fc33886cb1b4e 0x1474026835f0c3a 0x3d4079893f0d2e)))))) (q (q (q (q (q (w 0xac41e1878f025a 0x23c442c88a90636 0x6a441980131126 0x135434186eb0d66) (w 0x18da11cc07f1216 0x12bc02d85c3062a 0x18043888a49096a 0xc2c3cf879110b2)) (q (w 0x17c6b784a680b7 0x1be202fcd4b13ae 0x10dc133431b9286 0x17c18d861f1516) (w 0x16a02fc01306e2 0x17c48684fb0926 0x230c11c81ad1026 0x1fc48580131126))) (q (q (w 0x17e39088d680b7 0x6c43e642398ba2 0x12b42dd847104cf 0x318c06a405b80b6) (w 0x1c442738df11026 0x2a9a18dc90d008e 0x3e4133435f8202 0x6a441980131126)) (q (w 0xd145fb42679202 0x1b1429c82e508c2 0x2f6425a84af0aa2 0x224c478890d0636) (w 0x1cf465b87711216 0x2a5418587910ee6 0x2fda18dc901019a 0x12bc46b84610a46)))) (q (q (q (w 0x19342b885d5096a 0xc2c39e87730636 0x2404485801311e2 0x1fc02d826712e2) (w 0x1ccc3c283a680b7 0x59a133c30b0e7a 0x137c139811501f6 0x139c13388e5094e)) (q (w 0x12d45a688d717ee 0x224c4788859095a 0x242c0d488330026 0x1cf4454805b00fe) (w 0x45602d82390616 0x2f0c46b812b1219 0xbac0b280451026 0x40407d87471a6a))) (q (q (w 0x17a07dc1150352 0x3ec2538aed095a 0xe9c28840fb80b6 0x1a0439284eb0046) (w 0x118426c84b509c6 0x23c442c88d70e42 0x3ec47285d1022b 0x224c03f890b00b6)) (q (w 0x16e0d488330026 0x204c1db84f90a55 0x29a4086814d0952 0x1d1a03fc4cb11e2) (w 0x1c94139807f0506 0x118427184e709b2 0x3bc589851080ff 0x138c273807f1066))))) (q (q (q (q (w 0x224c2ea88d708c2 0x12dc25884ad0026 0x17a03fc05b0fe2 0x6bc409405f8baa) (w 0x1fe03f805e81f7 0x110c1bf81a71065 0xfc34484e31026 0x23c442c88d708c2)) (q (w 0x16c3f884b711ca 0x17e2ea807f00be 0x128c18683b706e5 0x1fe25380e705f2) (w 0x79c577814d895a 0x224c02f89711202 0x33454a84d50dd6 0x75a0b3c0130ba2))) (q (q (w 0x224c077887301f6 0x75e00984d90d02 0x1794454822908a1 0x120c25884b70cfa) (w 0x11c40fd88b5052e 0x75c41981ab0f9a 0x16c3f88167121a 0x17c4b8890103ce)) (q (w 0xc2c3b9873d1126 0x3520b3c0130ba2 0x49c153852f1a9a 0x20cc077851105f6) (w 0x1143b887f10356 0x23940a681fb0f9a 0x1bac0668a9502ce 0x17c4b881e709aa)))) (q (q (q (w 0x1cf4449805b1202 0x59e00985d10616 0x59c486871101f5 0x2a540a681fb0f9a) (w 0x1354066873d0dd6 0x174448081e70616 0x4c449805f12e2 0x1aa439e86f081f7)) (q (w 0x59e27384de829b 0x584185873d17ee 0x136434080391066 0x3ec46b80131126) (w 0x17c4b8805b0fe2 0x118c0d587cc83af 0xbec08c87208473 0x3540f382b100f2))) (q (q (w 0x4c44987711202 0x22a446b805b0fe2 0x3ec26a86eb03ae 0x137a08cc05f12e2) (w 0xa0c5f2874702be 0x32145fb84ad09ce 0x1a0401c88330232 0x224c18584d90e7a)) (q (w 0x235c02d87f10026 0x46602f897101f6 0x69c40982390d11 0x46447280e91066) (w 0x235c02d87f10026 0x3a602f897101f6 0xf5c0a182b107f5 0x69c41980ef0182)))))))) (q (q (q (q (q (q (q (w 0x224c18b88f110b2 0x3a448584b90026 0x306409805b0fe2 0xf5420f86510a79) (w 0x289c31d809b0922 0x1aa41cc892d0e7a 0x11040ca84530d5a 0x12e418b8ae708be)) (q (w 0x740c240fb81de 0x47417c81eb0136 0x1aa434d89990e7a 0x7625c83170d5a) (w 0x4fc00e81af02f9 0x25c4478885901f6 0x204c074890b00be 0x224c41980ef0182))) (q (q (w 0x7602d87f10026 0x1a7434080bf028d 0x1b94374804b010e 0x12415380e105ee) (w 0x20cc077801d1152 0xc5c02f897110b2 0x242c25c80131126 0x204c02d87f101d2)) (q (w 0x204c0d380c111ca 0x4d41178342803b 0x2a2c28f88a906b2 0x18cc48689a10a26) (w 0x135c1ea85ff09ce 0x19c37a80470e22 0x25c447888590b76 0x242c25c831700be)))) (q (q (q (w 0x3ac078801d01d2 0x16c3f880131126 0x184416c844a8093 0x47202fc5430f16) (w 0xf541ed81eb1afa 0x12e418b86f500be 0x1fc4074890b0092 0x23c4009889300b6)) (q (w 0x7427d84f909ea 0x3a448584b900ce 0x4c449805b0fe2 0x3a448584b9008e) (w 0x242a02fc05b0fe2 0x16c3f880e9072a 0x5cc0bc8a6e80cf 0x1b8c34e89a10236))) (q (q (w 0x147a05fcd310dd2 0x243405f88a906e2 0x12402f806709f6 0x242c18b84b9003a) (w 0x224c02d87f101d2 0x4f4288401d8026 0x144029887a8093 0x824103827a80b7)) (q (w 0x19e11e897080bf 0x1d437b85870769 0x3062228ae0817f 0x1b0a070caef0fed) (w 0x64a075c1ed09fe 0x1b042be8085027e 0x34c417d831503da 0x3c626a86eb0562))))) (q (q (q (q (w 0x16ea07dc72111a9 0x6d4140411988d6 0x174449411b836e 0x17644488831002) (w 0x47629c85130e9d 0x222a09acde511f1 0x20fc4418801033e 0x109c1d3413d911a)) (q (w 0x228c456888302e7 0x5e626c872f0f0a 0x1b7a065c4ad0195 0xb5c06282b50c2a) (w 0x117427b820e82fb 0x1acc39280ca830b 0x118c26a84d90b76 0x151c2a48af68197))) (q (q (w 0x14442738b128327 0xa1c4b841d7808e 0x300c13984f083db 0x3d40cc422f8a0e) (w 0x8f60b686648473 0x50c31888df0ce1 0x12bc25a852284cf 0x8c5fb427b8ee6)) (q (w 0x9cc0e042b588c2 0x139c11242d78552 0xb666428bf7095a 0xbae57784ad0175) (w 0xc2c390827b09c5 0x16c420f85e084f7 0xd1643881928637 0x19ca1b9c461113d)))) (q (q (q (w 0x2dbc285437f8076 0x1c1c2ad83cf07b2 0x22604482388733 0x1d2435981810331) (w 0x1d20c0c73d0e3e 0x237211cc67f0792 0xdfe3f3837f05d6 0x2fa180c4c30601)) (q (w 0xe9e0b680bf87be 0xeac1d684c3058d 0xf562c48d488757 0x139c3b88b1105ad) (w 0x1c845fb82d9095a 0xf6e15e864287af 0x19721efc5b507be 0x17bc2ff885b1832))) (q (q (w 0x2164346886487f7 0x3aa217c1b70376 0x162a075c207036a 0x1f1a0f5c1eb10ea) (w 0x2a940f08441835e 0x1a440e8836083c3 0xb221b0c5b508d2 0x6bc40142c986e6)) (q (w 0x3a416484ad0a36 0x13b444f856f0f82 0xec1b088af1142 0x131c16444538b96) (w 0x172c07780e90fc2 0x228445784ed08a6 0x782164c03b06c2 0x13643408125015e)))))) (q (q (q (q (q (w 0x131c0708042815f 0x39c07784a7095a 0xec1b082c9015e 0x79446740e18026) (w 0x79444f41258e66 0x11040474125824a 0x174c4b8808b1b8e 0x23e26c86810196)) (q (w 0x25c432086151b05 0xe0c33185d30b5a 0x47c175880911ba 0x212403488d7033e) (w 0x63404788cf11a2 0x3cc2e5803b0aaa 0x23e09284d70ec6 0x210c4508179113d))) (q (q (w 0x3840098125011e 0x1f7c0d8849c811f 0x222444180ed023e 0x4c04780e19116) (w 0x1a046e3876e811f 0x1e044b8412589b2 0x162c26385d30952 0x1c9400981250086)) (q (w 0x2022164c0e709b2 0x1f9c0cf8361835a 0xb2446788d11092 0x1f82057c0af01de) (w 0x1f0401f82c98362 0x228c024875f0a26 0x1364340829f1086 0x39c58f8498807f)))) (q (q (q (w 0x228444f8089007e 0x1a0405788a31086 0x84078403f89b2 0x38ac034813b109a) (w 0x144439982c305f6 0x1364340818d07ea 0x1a615880cd1332 0xc446da83190811)) (q (w 0x67c1758369038a 0x1b0409288db11a2 0x18742be84ff0df6 0x1a5c0db825b009a) (w 0x15540a1811f127e 0xac406687831332 0x1f1a057c0f501e6 0x233c02180cb0362))) (q (q (w 0x15540098069015e 0xe92034c03f011e 0x5e402485610886 0x109c3c28089053e) (w 0x210c45688a1113e 0x1a0401f80691146 0x4c18584d90e7a 0xfc00980e0807f)) (q (w 0x2fdc24684fc807f 0x10041a282610e42 0x4fc38e8739079a 0x2dc1c0878f0b8e) (w 0x1263b7808b0236 0x135439e8681138a 0x132c2aa830b09b2 0x18e2034c0f501e6))))) (q (q (q (q (w 0x109c42188a306e6 0x254c1da8bdc811f 0x7a2057c3b7077e 0x22bc05784a9095a) (w 0x384405b8127011e 0x1cf439285d312e2 0x3cc0c6830b09b2 0x22b407389e101ea)) (q (w 0x794034c03f00d2 0x8a430a8db4811f 0x1a0449f81970632 0x26646d3878309b2) (w 0x1d62070c2b1019a 0x174c4b880e1035a 0x63407980ef0fce 0x227c46888db0aaa))) (q (q (w 0x37a070c08f1092 0x14442258759035a 0x23c44f82b101c2 0xd640f640e1831a) (w 0x139c71f86630ba6 0x1f9c0a8804709a2 0xf1c034889f11ae 0x129c2558127095a)) (q (w 0x39c2e580ef0846 0x63401f80e1047a 0x12b428082c680d3 0x1d640eb84df159a) (w 0x23c0c68511024e 0x129a034c03f00d2 0x1554024408f898e 0x2714185873d0996)))) (q (q (q (w 0x1364340808909aa 0x3860d887c08093 0x3bc06580490fc2 0xbea024c03f01e6) (w 0xac4698813b01d6 0x12602481e481d7 0x3bc047c08f0fcd 0x6bc32d40f181ce)) (q (w 0x12c3ac802101d6 0x3c41fa851105f6 0x2664024889f0562 0x1a42aa818d019a) (w 0x65406e84a4823f 0x2b3407481270462 0xeac01785310a76 0xc1c0c680d5074e))) (q (q (w 0x227c2e989710026 0x1a408f804901e2 0x1e3c0e6403f807e 0x1efc2e98971191a) (w 0x1a04444818d0196 0x4c441801309b2 0x129a01fc5d1007e 0xedc3674049871a)) (q (w 0x1a1409981dd0aea 0x1a64d887c104fe 0x224c6a8868d1131 0x11b448340dd865e) (w 0x36a40da81e711da 0x8c406e82b10632 0x13544e280cd1332 0x47e2838b8881bb))))))) (q (w 0x13741e180e70539 0x16b41f8811f1002 0x2244197809f0b3a 0x1d8c26c86810462) (w 0x4c01f80dd09ae 0x11f803a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12550791327),(1,1805962143481282566),(4,101716369547399),(7,98967590600843),(9,183),(11,9187406389748275994639),(13,8701401335480732963349955216662553),(14,1917034),(17,454664764135694342648345186766440924176411),(18,1135026963468648478),(21,120408737988662),(22,1135020366265188440),(23,9187518992384888684658),(24,14496686215),(25,119309226369078),(26,134704738541683),(27,842260551828660338),(28,10551893424772149927961),(29,121510666289266),(30,82209907568657337927475207),(31,15503671327),(32,9298276025714573770782),(33,8043600154838469697559),(34,14698537099),(35,753752),(36,112163206406294),(42,563008782662590493),(43,128658297176111),(44,4783674560860089303767178743124442092834799622),(45,58830448975883),(46,70729761343783771774623798),(47,1360118426701742121),(48,1135020368278552634),(50,12323411414225011728398),(51,102815948431406),(52,500951145502305123277099262134279519723534),(53,136354006147224),(54,4612167947022185652241),(55,68727262240860),(58,1139547609688113266),(60,11437499272096421175334),(61,9298276019114752237646),(63,108210298958350072441921574),(68,1288072927828500487),(71,1121509566979883032),(72,114857251004273410274320444),(73,87421510361223),(74,1121492525086359582),(76,9335038906177552965786),(77,23623073880),(78,981870490338172944),(79,517973337956999210),(80,113810125045895),(81,70730646877534465519370282),(82,111230473617514606793392158),(83,124257364500594),(85,68726658031664),(86,1499214),(87,55500400845644455747498715703799046175),(89,50032745373715),(90,130304208887976),(91,43433863667738),(92,23287529552),(93,14495768602),(94,9298212975317508284491),(95,9335174024612539809906),(96,109412398843081409199398927),(100,34456525915544701768908806),(101,5301854225),(102,420),(103,1657391190238421009),(104,563013182521401386),(106,1017933924792713330),(107,70730646787462470421659686),(108,414374601393823761),(109,94018043199622),(110,41875428520580744324368948381109051423),(111,9150512885651294593079),(112,102264849514512),(113,29922832695026112912244742),(114,7342811701979354568379362254905374),(116,16712024170),(117,421969244703354975981790823339307602886662),(118,6715024713830700933145),(120,9187406333115239751703),(123,16321753051493542756696070),(124,463901001343295505),(125,126457662455896),(127,9298212975323011579918),(129,6174662673),(130,74961887160650264221007992),(132,74961887246206011011874872),(133,76472158959928907233878031),(135,931007081019862663705517293598),(136,916146359274931756155043266610),(138,70729761051008010191036447),(139,1135020366264770641),(140,720969),(141,166029410197518),(142,34458297014635613919461382),(143,579422133936888611416423391263),(144,13208413755560050876454),(145,842260551895662620),(149,8389255197),(152,2332742053813671624023010051375133),(153,1504245710948802574),(154,206724829847640),(155,7261682063565781206096727329161263),(158,8043618185734082969631),(162,1657391190574424143),(163,222846737750257574251306500102),(164,4612167954170957660208),(166,157788307914781),(167,58639839069350577686233202),(169,136353267515484),(170,247603725516224686323537100806),(173,69823841890955329526816882),(179,14698102877),(181,13577943169914851754064),(182,1139531115335729310),(183,747786513489713456615900176422),(185,58488486233713854094288963519931211799),(186,15827522603969639751694),(190,2312345739823463589104412837208079),(191,136353670168599),(192,13024374137544222433294),(193,1139547607943045301),(194,193522435743821),(195,981886983817855034),(196,579418808948415062281202778248),(200,76170960698353014529425564),(201,24696889423),(202,157232243359766),(203,157232243359758),(204,157232243326990),(205,8634058098081557733406),(206,59485163849067658198740463907750117448),(207,3689758674745876013085),(208,136353267253336),(220,247605841542286926641138581510),(222,24361271375),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,139102919041178),(232,1139547609687761010),(233,9298212942333501833246),(236,563008783400697873),(237,12323397877587472154703),(239,13577925137923887243372),(240,86446239720564091720482832),(241,13208413748962376736809),(244,113262180630586),(245,1585386929427292248),(247,85771571306524),(248,31738066297035253656862751),(249,1017933924523991154),(250,708177872841365309530366246959),(251,1135026966689980494),(252,544992185062711321),(253,23623041041),(254,14698496093),(255,138548129792081),(256,2028461336663004930983957629059078),(257,9335092926828998901894),(261,12987489712676319395894),(262,1135043456009134108),(263,23623073872),(264,13577938674013013082160),(265,1712220),(266,8523418199576420728946),(267,8707845090874372104222),(268,481935193209790493),(271,1139513522142937256),(272,9334894774494520754291),(273,299611715936415142285970522137),(274,8670960626972531114098),(279,76473192153246772929544306),(281,264949393471234821048244518918),(283,10994520702001000833034),(284,9335174026811630174322),(285,14905446625006609326090),(287,68726658138172),(290,108210298381827194577412143),(294,60149737269758787654810196241998233606),(295,729159),(296,1053937981860438154),(297,2028471244718193098221957549318154),(298,8701777678319803991143162963025943),(299,34760639186070445586989094),(305,1414190210337841178),(306,1135043460169924701),(307,4421711386238358975924283461820422),(308,120401825095694),(309,1139531116543754394),(311,12322906976431257542670),(312,981886983817388059),(313,128657626194059),(317,37481164997557534189027407),(321,14496817299),(323,481918149437284378),(324,8043618185727237677083),(325,11142297321521979711502),(326,792727004046802990),(328,9335169528160744595608),(333,14698102807),(335,1288079526508879883),(340,15168061554),(343,8117553743976475320362),(346,58492806847475847040125277220897021979),(347,4243233078741328805926),(348,126458334396616),(349,1058466873409265803),(350,128108541444302),(352,1777756),(354,71031291804385585078034547),(356,102264312643608),(357,1017915782582124658),(358,819754100241612915),(359,120409073991837),(360,4746653354684074017435684610555951),(363,579424250811919982614184771698),(364,12987566294213499699279),(366,1819518574713471015),(369,118761148637319),(370,7261360160768999016160686343028808),(372,702645112874147868),(373,68725583896602),(374,10670972982),(375,995408780903792754),(376,15906685155),(377,1053939631262097546),(382,26127463994133958726140578879988668452342176333839),(383,9298276025717795029144),(384,9187523510829667917998),(385,126457662849171),(386,9297870661063897899023),(387,107214867447922),(388,8388845585),(389,413),(393,117269752556261899925921871),(396,4243233054552609906714),(397,1657383493724512333),(398,247605237042488134778759692312),(399,16711360647),(400,1116995523871875224),(401,856730678146176996341057290266),(402,114856586921469712085499964),(403,8634112156672665083962),(404,69520835506133846121111594),(405,139102986346610),(407,8634112154473641828406),(415,563016481593196635),(418,827471),(429,1139547602573566041),(430,11585118260682304167978),(431,13892788359),(432,113259965956124),(435,9297870640721590616094),(441,113262180573242),(442,116561924391106),(443,91277847448039477437923375),(444,1139513521471742109),(445,13825728593),(446,99517681762351),(447,5050859795430280339035378988302360),(448,5302231054),(450,1504246261309030414),(451,100949254013981303954333769),(452,102816485163122),(454,119310703411353),(455,7600869300870536617999),(457,9150296660640834764825),(458,8120926233),(459,106394770402113085169139856),(460,534985032062155693550524029840168015487052),(465,1805998431794724936),(468,355814610286403609),(469,16711999689),(471,74959009274880941172662288),(472,126457662873747),(473,5906227217),(474,1139532216458084546),(476,1468216364308684806),(477,1468229558448218118),(484,136903761952962),(490,1597519),(491,106393958614756254588747855),(493,1121530463070650574),(494,66195588471883872850862218),(495,76473745605122327301341298),(496,121510599205058),(497,6979977264),(498,1134993977985597470),(499,1139531115805606082),(501,481917599077490714),(502,1135043460706918514),(505,1585403422101930076),(506,2080555022),(508,1139531115671339162),(509,916152102263339167538985320498),(510,12175256457150223441930),(511,12175328513094859710474),(512,12175328519691929477130),(514,103366643605651),(515,1135044010798555251),(517,1695790),(518,981886983817895994),(519,7158147446950403104914),(520,98967926202503),(521,1053962723153625226),(522,100954604024655382099607599),(523,8043618185734217187342),(524,4125794401421121043079227024865435404541706246),(525,8486150822492593578023),(529,14698102934),(530,27649482800),(532,98967590625448),(534,193522435842065),(535,16913350691),(536,119860592574493),(537,128108541051030),(538,297137347494716228791800496162),(540,100063209275446),(541,129207449108594),(543,463901001343385614),(547,247605539200129040543652315146),(548,5755947167478973161532),(550,486445940535394384),(551,1630431714076123171),(552,37480722275694266527842348),(554,986402128183607439),(562,8389353552),(564,139104932872306),(567,1121530463070650568),(569,127004196872222),(570,539779337260333621221463228444),(571,199018853261347),(572,14027440272),(573,1657391190574424112),(574,1472695771055865862),(575,414375148263784470),(576,1522266157712302098),(583,76473708729631534552023155),(586,120401825226783),(587,66528238829624),(588,247615514166455059375844483095),(589,13825679441),(590,7600878292668978028559),(591,1135026963468754974),(594,109417084888092659004588074),(601,1585386926072004696),(605,276895188119542529707702894009510433681369394770706466),(607,9335106446426121814188),(608,120408536989843),(610,14496768147),(614,414374599581753366),(615,9335169523759611019379),(617,579414578187675272741955616882),(618,432),(619,416),(620,428),(621,927843781712404495),(625,753744),(628,1787947744971800582),(632,873778601320824946),(639,1823976541990764550),(644,424),(646,100957333674368742474727496),(647,32438948806682),(648,2080587798),(649,1841990940500246534),(651,139103925870706),(652,12765628834750780792858),(653,409875946682949654),(654,11585073224685896048666),(655,1139514067938369561),(656,43432789884945),(658,100953275647418391828496463),(659,1117005967889989662),(660,7158178969948368552070),(661,55497419007053436558229603100800909382),(662,59379533873169),(666,194620672491619),(667,134155586650226),(668,194621209395299),(670,307039356319764441765379637276),(671,15436898419),(672,15705333875),(673,1824012830304206920),(678,1116979579207753758),(679,43433863667734),(680,1747451636638908488),(681,1837523629186318408),(683,120410080493661),(685,1769969634775760968),(687,1810512),(688,1751918947952836614),(690,708176662587380121594640662619),(692,16376414322),(693,109412398843077560908603439),(696,4575337528513956446296),(703,1035907085977919535),(706,63140865398124028221031242144504447048),(711,14228750486),(716,7158178972145177116786),(722,134705409581170),(724,1017932275525271666),(725,37782953631507184999530530),(730,139104933027954),(733,720976),(735,139104664330354),(738,9298280537014675341427),(739,15089702383366206349318),(740,113260301525022),(747,17531121683048928624328710),(748,517290344743221005784890492409459530735650),(750,14832746655),(756,138553096110160),(758,1139547610761887858),(760,8486322008206566809616),(762,139103389261938),(763,124259646742642),(764,136904366006386),(765,15089589791726120427526),(766,1824026575273435208),(769,1837537374155546696),(772,68726658236496),(773,972877587083935896),(774,517972787932479526),(775,15053083660431359901748),(777,921139219441970303187357696050),(779,15168086130),(780,6899902032168378056819),(781,6899902034917157068915),(782,14351814606019314769930),(783,139104597409979),(784,846779544618819698),(785,56826413437437135541125235),(786,544992183518961681),(787,1139547610090455154),(788,66528238952536),(789,1135043461982617780),(791,1288059732078313497),(793,1837523629790265373),(794,1837523629521862681),(798,1396198901304148006),(800,13355929156955920621615),(802,1139547610761625714),(804,711647911263723535),(807,17780452833154253255857309269266481170),(809,193524315168798),(812,68727262249052),(813,927828394320977935),(815,123623216840922668260892686),(819,846779544954364018),(820,842266599142604915),(821,123614399202678192780468234),(822,76473708729631534216478835),(823,114907354587184),(824,14315123789751604543522),(826,698121168120897578),(827,247613398103517349159771635746),(828,15089887040847405711394),(829,1139547610493157490),(830,26391433527334),(832,3514655),(833,3547451),(835,136901748498546),(839,3514641),(840,1139547609687883890),(843,517946946456313882),(850,481918149437308975),(857,3547423),(858,1135043460975263849),(859,851280397144834163),(860,6107562013),(862,463901001410535438),(863,6107537434),(867,3186987),(868,32989308600346),(870,12987624833859011608668),(873,6936818044912748806259),(874,59380607942735),(878,130872049792955087795208206),(880,486447589735653418),(885,3547447),(886,57179906629649),(888,193522435817501),(889,16376160370),(891,1139547610493419634),(892,1103481976277581939),(896,711649014735487006),(897,3187015),(904,8389328925),(908,702641815480746012),(911,3383631),(912,720975),(914,3514703),(916,3187027),(919,3514721),(920,3383643),(921,50031738740758),(922,3514715),(923,111838108835827811588194388),(930,202317388111945),(937,8486340029207381065789),(944,3383659),(945,3416427),(947,183623744045070),(951,1892398),(952,15705358563),(954,13651153631026661179442),(956,3481969),(957,3481963),(958,9335110971468977643707),(961,3449203),(974,1139513522478481561),(977,11585118278274758623261),(985,16711803081),(1009,1925166),(1023,1360112928807968785),(1027,8633918497494601515146),(1042,990912328102273183),(1047,1053962723153895571),(1058,837749804301860922),(1059,13825605713),(1061,927821796849270862),(1067,107212048482320),(1071,1288055334031802385),(1077,12617973809),(1081,10551947467966604615705),(1082,193522435842136),(1083,70730204155715732508999710),(1084,102815746990234),(1085,58830449360938),(1088,1139531665762771132),(1101,193522435842127),(1114,23623073809),(1123,139104060407995),(1165,8389263389),(1166,196819561537571),(1168,563016481593196636),(1169,3383655),(1171,1117019161626460249),(1172,8117553783015782711442),(1175,1117012018828288152),(1176,3481903),(1179,1693419988130259032),(1180,8486484160886587252763),(1183,517946396431958042),(1188,1058449279075737739),(1189,126453501706321),(1190,86871082934302),(1191,6936818032266620067982),(1192,3481959),(1193,12322780866295170981919),(1196,129207382008015),(1197,120407194755214),(1201,11142297321521979711530),(1202,873796744135131270),(1208,1425454),(1210,126457662849158),(1211,11142315338119512449038),(1220,1288059732078305294),(1221,1103501219409182857),(1223,16712007833),(1228,3449143),(1232,3416379),(1235,1134987379708313724),(1236,1139531116141191322),(1241,3383607),(1250,3547439),(1252,3416445),(1259,139100771729562),(1260,810742502202261534),(1274,1612355193964904486),(1277,8633787858466026315806),(1283,8486340030308973068315),(1289,69518621698681120282239015),(1292,14698102859),(1293,8486484158686758821927),(1294,1139544861848338604),(1295,102816753819802),(1299,1693419988129865753),(1300,9298275992726473170974),(1302,1139544861848338603),(1307,1116978479696125980),(1308,1117012564556595289),(1312,5829855740959857762334),(1314,13208332681418425950255),(1320,837755298839748666),(1321,13288857755),(1331,13651153627726985224245),(1333,986391685037899935),(1337,58639506901844915670564998),(1340,138553096110173),(1344,14698438810),(1346,14020088505352482938909),(1349,139104597278907),(1351,1711436585058926652),(1353,1657393389530382384),(1354,3449191),(1355,1368199),(1358,1646742),(1363,13892763783),(1368,102815948423322),(1371,1053929182612791326),(1378,972877585674600594),(1382,14698520730),(1388,1053963273782280396),(1391,87421510377614),(1392,1630371791766306890),(1394,7018496128474099116123375454617626),(1399,8389353560),(1403,202317388120143),(1416,1769607),(1423,1228889),(1427,1612355193965133894),(1432,94904624852840169098043423),(1435,129207382008013),(1443,120410080764043),(1444,8043600130098720235574),(1445,102816283861146),(1446,15503917263),(1451,120410080764063),(1453,15503376519),(1454,136353670168726),(1463,1657393389530579024),(1466,14765744203),(1470,102816485294234),(1473,1171591),(1475,1769543),(1478,139102986149997),(1483,1711436585663029340),(1492,15503401095),(1496,13208841616765903233122),(1497,1630361895557636173),(1501,14020088512500852416604),(1504,139100771778736),(1505,139100771664026),(1506,1622039),(1512,7490215850328657715346),(1522,127008089825415),(1523,118760544657543),(1529,1139547607473193129),(1531,23623073871),(1536,136904768684185),(1540,1139539913106481325),(1551,136904701575337),(1562,9298140900131283918875),(1563,6715326495144419672203),(1567,921139219441970303187357958226),(1581,103366643761299),(1602,23623041103),(1604,138548935344221),(1605,113261912137782),(1606,7600878300365559554063),(1611,13208386729564038815782),(1612,100066228879376),(1618,927827294809628700),(1622,563008783468060732),(1632,6715326496793754263686),(1641,86871149625372),(1656,9150404784419448447030),(1657,136901815558313),(1659,1693419988130259000),(1662,990912328102273181),(1665,129207314636939),(1672,127004197077022),(1677,127004196847646),(1678,1106009),(1682,711647909250457630),(1685,103916399476766),(1687,1121530463204958380),(1688,11437499272096421175318),(1690,14698242187),(1697,8486430115490425069607),(1700,1769667),(1701,139100771729578),(1704,8633913996085943459883),(1706,8043483057952845250653),(1710,1135043455740772441),(1747,11437526291494759424041),(1748,6288294709540321106910483858055195),(1780,1135007167763120182),(1788,108203104088588605979025455),(1794,139104597393589),(1800,7600896314764337471503),(1802,927820693310414895),(1812,1117005967486820430),(1813,9150566947541339070491),(1814,1116994972370542650),(1822,1135043456009175133),(1823,1135020366264770638),(1830,91281943089141334170525734),(1831,1135035762783133774),(1835,114857251076358489888112700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20443ff81af0f95 0xc646d4812d03ce 0x74118811f0562 0x13544e280cd1332) (w 0x13fc37e411f807e 0x20c06282ad06d2 0x2cc41438263010e 0x105c04f81710e66)) (q (w 0x20fc09e888b0512 0x1a0c118818d1122 0x49601f801309aa 0xc645988a1b1b51) (w 0x193408f81250562 0x26644e2868301ba 0xfc00980cd09aa 0x6e206ec01d0462))) (q (q (w 0x35208fc2950526 0x37401f87710026 0x5f4143412592e2 0x63420b873307d6) (w 0x4c144888b107e 0x4944b880dd003a 0x36a4043811e82a3 0xddc0f3843f11be)) (q (w 0x8c449c8143027e 0x13544e280cd1332 0xfac15382a882f3 0xfc3b8815102f2) (w 0x4944b880dd003a 0xfc42ab8a8e81bb 0xcbc0688ae10676 0x7406a81271122)))) (q (q (q (w 0x135c3b1830b0f3e 0x4c44c803f0ee2 0x12740d7805c824b 0x65c00980dd0baa) (w 0x13643408899024a 0x72c400405d8026 0x4960098127025a 0x3dc2738201008d)) (q (w 0x3141ac804f0cc6 0x1b242ce85ad083a 0x20fc446809f0a1e 0x7c26b87630026) (w 0x144426c8681032e 0xb7c2bd815481ef 0x17cc2f78bb1018e 0x3343c18a950682))) (q (q (w 0x54607384d50d06 0xce4327857b1761 0x8b40a880c5055a 0xcbc01980f7046a) (w 0x20fc446803f1122 0x39c0668a950026 0x13643408197003e 0x17409280d50a22)) (q (w 0x4c01f801d0ee2 0x8040d687de80bb 0x6bc3df81fb00e6 0x1ccc35f873d003e) (w 0x634185813d082e 0xa24445883f111a 0x1fba02ec01300ba 0x6345038073835a))))) (q (q (q (q (w 0x122c24040f7807e 0x14cc092c5f30bde 0x3bc2e3872d01ee 0x50c066878301ea) (w 0x3de21782b10276 0xb742d9822d013d 0x13fc07585330bde 0xfd469882fb0042)) (q (w 0x266413a842f01ee 0x4ec09f80cd0f06 0x119c2c240218562 0x4c01080d481d7) (w 0x17406e801d0ee2 0xff42cd4021807e 0xc942718bf70676 0x1e7c39e871d0c06))) (q (q (w 0x237c26b87630616 0x1dc0f040f78b5e 0x3dc2e380f507ea 0x30d442685af0e8a) (w 0x50c09f80211272 0x1a041858773003a 0x8601f805d09b2 0x1de4828433131d)) (q (w 0x14cc48380730ea5 0x8d4001872b024a 0x1a5c158893f036e 0x1e0c00984cb01aa) (w 0xbac4834073819a 0x22d404640f791c6 0x144c345860317ee 0x1342cd408d89d2)))) (q (q (q (w 0x1d1446f808d009e 0x1dcc39e85af05d6 0x65c26b87630616 0x206209ec4d90d02) (w 0x23f43fb819f035a 0x74217813d11d6 0x3bc07a80f304ea 0x3bc03980f70a22)) (q (w 0x8428880f301ea 0x17406e801d0ee2 0x72c5034021807e 0x1ce093803f031a) (w 0x138c5fb84210339 0xf2c1f884e70b2e 0x122c1fc84e509be 0x14cc2f985ef0a96))) (q (q (w 0x2a54185873d0562 0x135c3b180cd0f06 0x6340b6801301aa 0xfc3b88073024e) (w 0x2ecc299807480e7 0x1d1467b847511d2 0x5ac2ff85ad061a 0x123425686610cc6)) (q (w 0x11c445a81fb09ce 0x9c41c181af0f8e 0x4b40a180731272 0xc2c3c887730e7a) (w 0x193401f84d70ec6 0x2414679807680e7 0x1e410285e280ef 0x147433883150b06)))))) (q (q (q (q (q (w 0x1fbc03b81ad1022 0x4942a285330b26 0x8d42b080030e56 0x24fc1ac825b036e) (w 0x132c06a86970562 0x266418587730026 0x135434180cd0f06 0x67c0d6881080ef)) (q (w 0x23b442a88e30fde 0xda402c8124825b 0x1bec3c3872b0c26 0x1874001854b05be) (w 0x96c0db82350bde 0x1a5c158893f0a66 0x3cc26c80cd0f06 0xb2a02cc51101ea))) (q (q (w 0x4b402c85d50606 0x3cc07a80ef00ee 0x1934039851101ce 0x1dc4009805d0042) (w 0x8606e801d007e 0x10043b340598b9e 0x46c1c085c70e3a 0x1c940c780f501e2)) (q (w 0x4fc26a89c509b2 0x153c6a182fa80bb 0xc4413488da80e7 0x1e4114820901c6) (w 0x14d40f3843f0d7a 0x1743a7872d024a 0x4ec0c7811b0b8e 0x27143c18591027e)))) (q (q (q (w 0x1cc07a84cb09aa 0x266415880210b9a 0xfc02c8971019a 0x6c43e2405d8026) (w 0x2dc42f80778fce 0x173403980ef00ba 0x1a044b880210026 0x164066899909b2)) (q (w 0x10a02ec2b1007e 0x3e417d87c70362 0x4c0a189391436 0xfc066899912e2) (w 0x173407840dd8562 0xffc57240e38042 0x23e44748425033e 0x3c46d3841881e3))) (q (q (w 0x1bec38d82db01c6 0x9dc2b084e900f2 0x20c0db822904f2 0x1a5c49f80f301ea) (w 0x37405b8511032e 0x842c882b100ba 0x1cd4340830b12e2 0x3343c1899909b2)) (q (w 0x47c4b1405d80b2 0x23544688079867a 0x153c04385cd00e6 0x49c09f829b07ea) (w 0x13544e280cd1332 0x2cdc1c687e680e7 0xe7c02384e712b2 0x3bc25380d5095a))))) (q (q (q (q (w 0x1cc05b851101ce 0x38ac2ba898e80e7 0x99c29c83110aba 0x8a414a874f05ea) (w 0x10fc35e85c7067a 0x26640c780f50086 0x286c49c80cd152a 0x50c4268013007e)) (q (w 0xbec043807881bb 0x286c46f80dd07ea 0x4c0a1813f1272 0x13544e280cd1332) (w 0xdfc4674079807e 0x38e0dd811c81bb 0x3742ae857711b5 0x33454a88d51a86))) (q (q (w 0x20c07185cd016e 0x65c07980f501de 0x17403980790a22 0x25c401085910026) (w 0xfc02c84d90d02 0x32340328bf680bb 0x49c14485cd1112 0x462032c971031a)) (q (w 0x17344444073896a 0x19406ec0b700f3 0xc2c26c873d0e4a 0x8402c801312e2) (w 0xf441dc402180ba 0x22a445380d7192e 0xad40b388a080b3 0x228c44f872117ee)))) (q (q (q (w 0x1a04185873d1086 0x175409384d90e4a 0x1484070405d8042 0x144407787e1113e) (w 0x84009888300ba 0x11f41dc405d8baa 0x8ca032c0f501e6 0xbec04382b30556)) (q (w 0x35e066899907ea 0x35c077898f0fc1 0x15d42bd88ad056e 0x22a445181370242) (w 0x220c0f380cd152a 0x35e01f88a70026 0x3e43e080ef0591 0x4c441803f114e))) (q (q (w 0x386010805d12e2 0x20c064c2d50191 0xfd417d82f9010e 0x79c06b80e10a22) (w 0x220c453805d12e2 0xfc00980cd1332 0x32417c403f8042 0x12c0f3808705f6)) (q (w 0x96427f823a80bb 0x63c21f86bd00a2 0x1d9a028c0f301ea 0x14e042819700a6) (w 0x1f8a042c5cd007d 0x3841fa80851c22 0x86010803f031a 0xdd41de838d0945))))))) (q (q (q (q (q (q (w 0x65402e8198807f 0x20e202ec6b30dd6 0x16b410b4085956e 0x1fe42738b8c8193) (w 0x349435c84e30bca 0x35e1858773129a 0x20c407281e704ad 0x38611884d70ec6)) (q (w 0x38e01080d71055 0x79c2f8842d120d 0x1f0421688ae81cb 0x10b441c40f19142) (w 0x76208cc82b0f72 0x211c2af411d852e 0x49671681e8823f 0x1c62096c5c90049))) (q (q (w 0x4de4d3884b0256 0x154c30285b30cf1 0x2ecc2f7848d15ee 0x2fdc2bb807303c6) (w 0x20dc15889fb0e42 0x206c41188291062 0x1dcc26c872f105a 0x3343c18a950616)) (q (w 0xf6a09dc4d70ec6 0x50e2f7813f8bfe 0xac439089fb095a 0x1e0c41188291062) (w 0x76c39b4151819a 0x154439483db0bfe 0x12345d982b90796 0x7a41b98bf7095a)))) (q (q (q (w 0x1cbc39288a3064e 0x1d8c066878309b2 0x54409d415589ae 0x546381850c8277) (w 0x1c94415819b0626 0x20aa0b3c82d09b2 0x9ec39784ed05b2 0x20c441684d909c6)) (q (w 0x20a40b5c5911a22 0x4b20b6c0210b92 0x12b4273807505b2 0x136439084e30e5e) (w 0x20a42e4816d106e 0x8bc2628bd080eb 0x347427384df09ba 0x1c8427184ad0a9a))) (q (q (w 0x2b6427383f282db 0x1dc410a815b01fa 0x38b40c340fd81aa 0x1d6010807482b7) (w 0x5e6390835b09c5 0x19da0b6c02102da 0xf6414a829306ba 0x2ac34184f7091a)) (q (w 0x135439084e306ce 0x20e4118881b105a 0x5b6010882302da 0x20ac27180c90dc1) (w 0x32601088290706 0x20e424f81bd0ad5 0x5b441588770192 0x7411888290b92))))) (q (q (q (q (w 0x222a064c0211046 0x9ec44b416d88ca 0x5e6326888d02f2 0x1f1a0bec4ad1a91) (w 0xac423887d30f46 0x1cbc34181ef01e2 0x29e426c84d509c6 0x12b45a6892681e3)) (q (w 0x102c2e880e0830f 0x17340108823003a 0x63627d8a8481c3 0x63e3e08e2d03f5) (w 0x19046fc85db06ed 0x271429985d512e2 0x1d8c0668a9509aa 0x252c2dd419989ae))) (q (q (w 0x742e88199030e 0x173426c872f031e 0x63e07081a90356 0x1642f5802705f5) (w 0x30fc39b81e7148a 0x102c39587890e26 0xe8c2ad88a7064e 0x13e425684b7169a)) (q (w 0x200c45a81fb091a 0x10f445187e10f82 0x1bac26c872f0c9a 0x3343c18a9509aa) (w 0x128a013c62d0996 0x2a0413583c90132 0x102c18c81271352 0x6a400e818f004e)))) (q (q (q (w 0x173407081a70356 0x4e418c840a804f 0x1660ad8a39146e 0x26620688b50f81) (w 0x238c408894b0d71 0x11bc2ff85ef0a66 0x3343c187b3169a 0x12b402c80990562)) (q (w 0x136439780270966 0x6ac0d485cd003a 0x632013c0e1034e 0xc2440140598b5e) (w 0x1c6204cc8af0f82 0xa0c17189a700b2 0x13ec3e9415b808a 0x16ec02381fb03de))) (q (q (w 0x1364397815b095a 0x1f4a0adc30b0f3e 0x2620c6c47100b2 0x7401380f102b6) (w 0x3840d381ab0b9a 0x20ac2628928804f 0x12b40d687f90d72 0x1c842e484e309ce)) (q (w 0x1092070c0211052 0x5c40d7853d1a4a 0x2e1c295415b905a 0x20b40ad87f909f2) (w 0x136439284ad0616 0x56e39084e3091a 0x56c35c8cd301ad 0x1f5c25b85cf12e2)))))) (q (q (q (q (q (w 0x1c842e4864d01c2 0x35e2c880211052 0x192401e86bd0775 0x1c4c29589711a4a) (w 0xe643dc84b70b9e 0x119427b81af0fae 0x35c41c83e50ca6 0x1c94347882d0b22)) (q (w 0xc2c3b984d90e5e 0x1c842e484e3091a 0xf601380211052 0x1fe43b7813102dd) (w 0x206c41681b1035a 0x4ec26a89c51046 0x84013803d003a 0x25c411882ae81af))) (q (q (w 0x12dc0b380e18ba6 0x4ec2aa80d70fae 0x139c41487211046 0x8401385c909c6) (w 0x211201ec03d003a 0x14ac14183b717ce 0x294415d84b709f2 0x227c20687e11006)) (q (w 0x123427385911146 0xa5c14540d7895a 0x20243db88110102 0xca412e84508277) (w 0x1f9c70a84b70bca 0x56e246830b0ee6 0x39c0868a1305f5 0x173c1418971094e)))) (q (q (q (w 0x172c26a86eb02cf 0xac425684e70576 0x16ec26c872501ae 0x69c0d5884709c6) (w 0x35e013803d0352 0x56c1db80810709 0x4c2e789710946 0x1364392864d0b22)) (q (w 0x172c06b809d095a 0x69c0d484e30b76 0x9c01e81ab108e 0x8340958d5c81af) (w 0xaec2e5816682b7 0x138c25686eb09ce 0xac401680f109aa 0x211c0d380d700c2))) (q (q (w 0x35e013803d0356 0x25c418c81770d49 0x14cc49381678ba6 0xac410c8a3907f6) (w 0x6a40928a371c52 0x3343c1801d034e 0x35c27184e70b76 0x9c01e81ab108e)) (q (w 0x14cc0b388d4824b 0xac435c88cf07f6 0x740d3889f1012 0x138c27380cd0f06) (w 0xf40d5884701ae 0x19d42704167804e 0x1c4c28683f10b2a 0x1fbc27c84b70ab6))))) (q (q (q (q (w 0x1c941fd85331022 0x139c066878309b2 0x202a0b7c2b1091a 0x4420b8c4ad03b6) (w 0x5c410c88e3027e 0x1c940aa82b102de 0x138c066878309b2 0x1dcc0c985bb095a)) (q (w 0x136c03441118616 0x136439285d312e2 0xc2c3b984d5138a 0xc4c25b815080d3) (w 0x1c9440587d507ee 0x4fe2dd84e309b2 0x174c4b881311c99 0x38409f8219109a))) (q (q (w 0x64c088855500d2 0x271400e81a70352 0x139c185877309aa 0x6ac42380d709c6) (w 0x59c0928027007a 0xae41d685c480d3 0x38640c86090aea 0x246c48385330285)) (q (w 0x12b4066878301c2 0x138c71f85bb02b6 0x18d4187867881c3 0xc6c3fb87d30532) (w 0x192c2ba860907c6 0x34c417d830d040e 0x4dc0af852501ce 0x56c14180e117ca)))) (q (q (q (w 0x38fc1588345085e 0x12b4034806101e2 0x69c0d484e30b76 0x7401e81ab108e) (w 0x135437584d90e4a 0x35c013830b0ee6 0x205c1748624804f 0xf63db87d51022)) (q (w 0x20a42e4816b106d 0x9c2e68021104e 0x28e418382d880c3 0x13642dd872f1c52) (w 0x6a4009803d0d72 0x1840d58847034e 0x17b2030c0270b9a 0x1d417881ab023e))) (q (q (w 0x172c0308469060e 0x18601380130b9a 0x1a62dd891b1ab9 0x1f443da8577075d) (w 0xf4034894b08e2 0xc1c2e68074807b 0x29e203ac0270026 0x138c25684e7044a)) (q (w 0x69c2e68847005a 0xc1c03080750356 0x102a030c0270026 0x6c40d6887701c6) (w 0x19342b8854d01aa 0x20b43b880270026 0x84418883700c2 0x74c02c8cd280eb)))))))) (q (q (q (q (q (q (q (w 0x15dc3cf80751072 0x208c41b88310616 0x1d60308021003a 0x1f4206bc4ad0b51) (w 0x7ec09a894b0ae2 0x1cbc3c880d70b76 0x1dc400984d90616 0x193403a81ab00c2)) (q (w 0x6ac0d3803d004e 0x32201ec0750352 0x4c18380610ba2 0x9c01e85d312e2) (w 0x86407e8a3880eb 0x1cbc7148e2d146e 0x174442384d90b76 0x1d40d481ab034e))) (q (q (w 0x18400e80270026 0x10dc1e4403d807a 0x34bc1c581d10c8a 0x1dc42b1867b0dee) (w 0x4c2da830708d2 0xf6013803d00c2 0x1fe40d780d50231 0x4c411883900b2)) (q (w 0x35440540758042 0x32640c87b7085a 0x1ae402c80d511d5 0x324185879f031a) (w 0x26402cc4d90e5e 0x1e7c03a81ab034e 0x1dc426c830b0e5e 0x11cc02a40758026)))) (q (q (q (w 0x20a4036876e80ab 0x1b63dc8839169a 0x1dba064c3a10c1d 0x1b4256852d1a4a) (w 0x1543fc81af0f72 0x844118839156e 0xfc40fe880a80ab 0x1edc570842d116a)) (q (w 0x1d8c26c872f1032 0x15b4251406d89ae 0x6342dd84ad01ab 0x4c02c853100da) (w 0x69c185879f0132 0xf403a80550356 0x9e030801d004e 0x202201eca1910f5))) (q (q (w 0x1563db8a370766 0x1546ae84fb0d99 0x9244b84055805a 0x18613a80a880b3) (w 0x25c2036c27504a1 0xa144b84075848e 0x2a613a82a48133 0x25c206bc61b12e1)) (q (w 0x10444b840e1881e 0x3c6679897081c7 0x134a07ec275100d 0x9d4179411184ea) (w 0x47e13a81888233 0x12fa082c10512e1 0x14a44b8412584ea 0x4d60a789708263))))) (q (q (q (q (w 0x25c2000c00112e1 0x9d41804095812a 0x1a0c28e8678826f 0x5e431a81750452) (w 0xe0426c832909aa 0x1bb42bd82970b76 0x118c04085cb1122 0x220c3f185cd1112)) (q (w 0x69c400888d107e 0x6a43ef81ab0f7e 0x4c44980211042 0x40c444413f804e) (w 0x4fc44c84fb0b9a 0x6ac3df81a71002 0x4c44980211042 0xb8c1684103804e))) (q (q (w 0x19f423485590506 0xa5c44b84ad0bce 0x354417680cf03f6 0xc2c39e87730816) (w 0x20840d587bf008a 0x4c01388910042 0x33e08185910ee2 0x33c44584710d71)) (q (w 0x6ac3df81a71002 0x4c01380211042 0x8fc08140cf8ba2 0x33c44c84fb06c6) (w 0x8441081a71002 0x33e00980271106 0x30fc1fd85eb0e6d 0xac3c58729065e)))) (q (q (q (w 0x139c27c85430aa2 0x1e0c25884b70972 0x223406683b309c6 0x6a43ef81a71002) (w 0x222423181030b22 0x20840d587bf019e 0x132c00980270042 0x5ec1a1413f8c9a)) (q (w 0x1cbc0ba80b117ee 0x1b4436b89a10d1e 0x3544040829712ee 0x69c400813f0ede) (w 0x118c08185911106 0x6ac3df80cf1112 0x4c01380211042 0x20448d88988103))) (q (q (w 0x222423181a71002 0x20840d587bf019e 0x20600980270042 0x4e427780b90a31) (w 0x222423180811116 0x20043df8103019e 0x220c41081a70356 0x860108013004e)) (q (w 0xbe452283b71789 0x9e0f389b31246 0x20611c83df0075 0x2c62a585450bdd) (w 0x16ea05cc4c70989 0x70429b40cf82fa 0x4da081c6f30386 0x7c436a41378b0e)))))) (q (q (q (q (q (w 0x4fe0b688988273 0x50e404871111b9 0x2f020a7c3370041 0xdc4033848f0132) (w 0x1be450e41518042 0x8846a58c5b02ab 0x546010837102a2 0x2fdc222865f0c65)) (q (w 0x840ab81ca82b7 0x59e3f1815082bf 0x166c27383f119f9 0x241448385af1242) (w 0x1dec0ab803d0a66 0x244a0b5c0210a12 0x56a0b6c90501a2 0x152444c883910ca))) (q (q (w 0x344252887b164e 0xc2c39e8533013e 0x1dec4a884d50d66 0x2352039c0730a12) (w 0x1cc04fc9070256 0x5ac106816d00e7 0x56e2058227003a 0x175a0b5c2cf0041)) (q (w 0x65c1fa80c300b6 0xa3c12c828d00e2 0x29410881dd0052 0x14cc2bb8121164e) (w 0x1354359830b0ee6 0x27c0a7850912a2 0x38f45fb402980e6 0x5ac106802911b6)))) (q (q (q (w 0xc2c39e801d0816 0x16e3f1816702b6 0x60c1b880f1043d 0x55c209409f8042) (w 0x1fda052c02100ea 0x18bc061c3050362 0xfc42708127032e 0x2fdc29984e710f6)) (q (w 0x1cf444c88dd120e 0x89c26a86b30616 0x2354095881081e3 0x89c078815b81a2) (w 0x74033809f014a 0x102c02d80950fc6 0x27a052c14f0042 0x21ea078c0210442))) (q (q (w 0x2fdc29984e716ea 0xc2c39e88dd120e 0x35c209415b82b6 0x3bc06140d78042) (w 0x232061c89911ba 0x2004406808d81e6 0x2344046416f803e 0x7c0b7812b1112)) (q (w 0x11ac48d8810811b 0x1342d7808d0e8a 0x1dcc39e815b036e 0x65c28880c30616) (w 0x5ac07880d7024e 0x25400e840b014a 0x16c3f184d50d66 0x34441c404d829e))))) (q (q (q (q (w 0x23615f802080b7 0x82052c36b0041 0x92c01040c38486 0x16602c802081af) (w 0x82078c5990041 0x58c010415b82ca 0x55e0ab802082c7 0x820b0c1610041)) (q (w 0xd34010415d82ba 0x5ae1a4802082cb 0x820a5c14b0041 0xdbc010415982b2) (w 0x5c61a8802082df 0x820bac3550041 0xd5c010417986a6 0x5f61a7802082f7))) (q (q (w 0x820c4c14f046d 0x1d4010406780ce 0x6361b8802080eb 0x820c7c36d0041) (w 0x9040104199868e 0x67e1a58020833b 0x820dac79d0041 0x302401041b78efa)) (q (w 0x6ee62d80208373 0x820dec8c70041 0x19a401041c5968e 0x7365e180208397) (w 0x820e8ca6b0041 0x188401041d39782 0x766311802083af 0x820edcab10041)))) (q (q (q (w 0x287c01041dd97e6 0x78e681802083c3 0x820f2c14f088d 0x1a1c01041e98c3e) (w 0x7be695802083db 0x51a0f8cd4b0041 0x48c0104147829e 0x7ee14880208247)) (q (w 0x8207ec0fd0041 0x33f401041118222 0x806369802083fb 0x82102ca8b0041) (w 0x20940104207905e 0x8461bc80208413 0x8210ac8790041 0x101401042179696))) (q (q (w 0x8a616280208433 0x82116c9490041 0xc84010422f96ae 0x8ce4a780208463) (w 0x8211ac6190041 0x884010421f843e 0x29e05380208443 0x8211bc3890041)) (q (w 0x53c085423993ae 0x41608280208217 0x8211dcb7d0041 0x49401041838306) (w 0x4c60988020824b 0x8209ac1350041 0x40104037806e 0x2560a780948003))))))) (q (q (q (q (q (q (w 0x8211ec14f0499 0x53c17e423f8cce 0x861ee80208483 0x172028c14f00a1) (w 0xcbc2f9405d829e 0x31607980c5018e 0x102c15481650825 0x1343f1877100ea)) (q (w 0x7cc1f684f0818f 0xc3407081d2829f 0x38646a88db19ee 0xc2c39e879107ae) (w 0x15a430b83df0bfe 0x1f8c3b881f30552 0x3820b2c40b009a 0x38639e8791190a))) (q (q (w 0x163c1da888107cd 0x17dc13941f3953a 0x185c2b4814f0c56 0x2b340c581908487) (w 0x50a123c17509be 0x3c458884ad0e42 0x17e4123815702b6 0x1f8c3b882a90486)) (q (w 0x59420580c7009a 0x34444c404d8026 0x6bc1cb40c79122 0x91e1068165835a) (w 0x1f8c185873d00e6 0x102c3f1801d02da 0x1ce0268167044e 0xc2c39e8029048d)))) (q (q (q (w 0x7408287e30053 0x59c039840b0fc6 0x34740704105809a 0x75c50e830b0bfe) (w 0x63411c8237026a 0x102c082806700b2 0x2417f4135839a 0xaa40cc839102ca)) (q (w 0x1dc4033823701c6 0x2602c830b0e7a 0x4fa071c19311a1 0x24098413f9916) (w 0x1643b88105014e 0x26205804d026a 0x29e40a9849b09c5 0x102c09a804d042a))) (q (q (w 0x9945fb40098012 0x740a8802911b6 0x1f8c039830b0e7a 0x5c2014c04d0816) (w 0x125a02cc1bb02aa 0x4240a980430626 0x6b4186849d0c3a 0x5a40e981af009e)) (q (w 0x89c03a80990b36 0x1444284877b08ee 0x49c26a86b3032e 0x7c458f80e0809f) (w 0x49c28880e7009e 0x29c00e85170012 0xc2c3b980e30ee2 0x16b410285ff0fc6))))) (q (q (q (q (w 0xa4026803b037a 0x514418404f8816 0xc2c3b9804f1052 0x13401d81bd0b5a) (w 0x94a027c40b0052 0x14443a28bf700a6 0x241444b88db11d2 0x16b423b804f106e)) (q (w 0x1c943bd81bd01c6 0xec359873d0ee6 0x135418584d90a12 0x24093804d003a) (w 0xa63f180290816 0x23ac46e82550645 0x1cd42bb891d027a 0x3cc284895109b2))) (q (q (w 0x244a027c51101ea 0x3cc0278861027a 0x2392027c51101ea 0x3dc027890b022a) (w 0x1f8c014812d027e 0x102c0048127009a 0x734033809e8013 0x2fdc22780228053)) (q (w 0x135435984610e42 0x1364392830b0e7a 0x1dcc07185090ef6 0x120461f40238616) (w 0x14cc3c3872b091a 0x1874001872117ee 0x213447188e500a6 0x1354359888b119e)))) (q (q (q (w 0x1364392830b0e7a 0xe0668783018a 0x13e07780ed1111 0x1f9a014c0290011) (w 0x12b426385bb08c2 0x7c001804f094e 0x18b40ca819701ce 0x135435981270c9a)) (q (w 0xe20587e3012a 0x189c0b5803b0d21 0x1f8c3b880290006 0xe004804d0816) (w 0x224c23385af0b09 0x2cc11e401f911a 0x2f429980530112 0x23ac483890d11ba))) (q (q (w 0x1c9426a86b30fc6 0xa6284877b09b2 0x9642a886c70311 0x16bc05584f30e8a) (w 0x6145fb805301a2 0x233c46f88e311ca 0x1dcc39e84d50d66 0x13e26c87250616)) (q (w 0x19e2308e4f0145 0x181c0f2857b05c9 0x1964299825b05be 0x235472788d71cae) (w 0x1f8c071802308ce 0x2544185879f0ee6 0x50427684650a12 0x11941e9806705d6)))))) (q (q (q (q (q (w 0x1cf401481eb009e 0x4b43f1830b027e 0x1f1c0d7880a8053 0x233c47580cb0256) (w 0x2cc2b08312809f 0x1c8414f808917ee 0x219448688dd017a 0x38c39e84d50d66)) (q (w 0x1612033c30b0ee6 0xf4c23084671c9e 0x19c43a846509da 0x1cf431680e3009e) (w 0x4fc185879f0ee6 0x102c014812d0fc6 0x4c004804d0006 0x16c41940018002))) (q (q (w 0x34447240039062 0xe42004c8e311d6 0xa635b82cd05c2 0x1f2a026c0c71125) (w 0x204a027c7cd01a2 0x202dc819172e 0xcb41c840018ede 0x12b409780ba80cf)) (q (w 0x28dc2778a3880e7 0x17c203ac4e30b76 0xca41408d250ffe 0x22628489310cb6) (w 0x464516803503a5 0x3425389750b9a 0x63416680d3000e 0x23a201ac0010472)))) (q (q (q (w 0x39450d40958aca 0x27e2d585d88133 0x1a60a9811700d1 0x1c0b7821912e9) (w 0x1a6034820c8147 0x2240d882cd042e 0x411380350b9a 0x2ac05180688157)) (q (w 0x42e680890362 0x1fda034c035044e 0x7d204ac0950892 0x217c04a81b1009e) (w 0x114004812f10e6 0x85c07e8359041a 0x1a04001804d02f2 0x6c42f8404f89b2))) (q (q (w 0x73c186833505ea 0x1ffc08c806d0722 0xa9c0cc82cd001a 0x3344988999009e) (w 0x15c02680030a12 0xd4113800100d2 0xb0415e864a809f 0x6bc2d384e514f2)) (q (w 0x10a419885cd0112 0xd411380010186 0x17fc02d4069809e 0x1ecc05d846f025e) (w 0x11c256830b0f3e 0x16e00481af14f2 0x1f42bf80d10fa5 0x3a404c82810cfa))))) (q (q (q (q (w 0x13643978003009a 0xb32044c5091262 0x25602280fd0982 0x202dc22700b5) (w 0x13c04a805b0112 0x1a401a82270006 0x403480570002 0x13e048801c806b)) (q (w 0x20dc48280f90fa1 0x243435a8df880b7 0x129a034c899120e 0x5ec0698c890582) (w 0xd40e68215046a 0xcc41518390806b 0x16bc0ef8b968113 0x24619980e914f2))) (q (q (w 0x256267826d0cd9 0x46c1fa8051032d 0x142449884d90d02 0x28e0c7817880a3) (w 0x258a055c5a103d1 0x142449880b390d6 0x122420f85428177 0x178c490874d0b02)) (q (w 0xa4c2dc85350bca 0x18043ba84bb0bde 0x2c44cc830b0ee6 0x18d2062c0cd0f06) (w 0x18bc38884250bf6 0x6bc14787ef1022 0x31448280670362 0x215448387ff0f96)))) (q (q (q (w 0x1a0418582d30176 0x294284893109b2 0x6406687830162 0x6405988308033) (w 0x23417381c10156 0x5e411380d7054e 0xd4052823b03c2 0x164400085091262)) (q (w 0x16e4111831c8033 0x17c24385d90b6e 0x15dc3ba8cf70c52 0x223441f889719e2) (w 0xb9c05588990c8e 0x7840bc8227054e 0x1dcc16980a50476 0x24c4185879f0f22))) (q (q (w 0xcc06687830a12 0x401a80191122 0x4941738e048033 0x34400e405f83aa) (w 0x6c409087f48157 0x3bc1be80b3803a 0xa9c04682fb0052 0x1a4055822702fa)) (q (w 0x3344cc850912a2 0x1a60f3805f014a 0xfc4270833f0011 0x16bc284877b0b36) (w 0x241c4808bbb09ce 0x8ea004c30b0f3e 0x2414004808d844e 0x258a004c05f00d2))))))))) (q (q (q (q (q (q (q (q (w 0x294033828f011a 0x4a4335863480d3 0x1c4421289890096 0x241c3f788110c5e) (w 0x6bc034885511da 0x19c147837d0362 0xc2c052805f0012 0x142449884d90d02)) (q (w 0x48403488368013 0x24418883303ce 0x2628489511262 0xb842f7864719e1) (w 0x89c0be82a705ce 0x29402f8899009a 0xcbc01980cd0f06 0xd400080190012))) (q (q (w 0x660f3867c8013 0xd6284893104f9 0x1fba025c0a500cd 0x5a026c7cb0362) (w 0x29403380178b9a 0x27d41e7806480d3 0x236c4248629011b 0x79c03485cd00f6)) (q (w 0x14244a880ef009a 0x20c288885f016e 0x49c26c8681032e 0x2dc03c80010012) (w 0x1a60008009024e 0x19c14780170d79 0x12bc04f4017814a 0x27d418a8629079e)))) (q (q (q (w 0x20dc514810f0aee 0x208441c81e7002e 0x1a440d882d1062 0x1dcc3c8879f12a2) (w 0xb4c000830b0a12 0x19e0d887e6802f 0x2dc07785cd00ed 0x1364340885f0a22)) (q (w 0x1a60008009024e 0x2409380b700f2 0x290408740778002 0x349404481b1106e) (w 0x67c06180190852 0xc2c3c88831044e 0x640f782008033 0x400b80771042))) (q (q (w 0x1c401a40178012 0x89c01481f08033 0x1de13f8281051e 0x10fc03b82270375) (w 0x276203bc18d03ce 0x139c0c180890372 0x1f5c28f8bf7106e 0x173432d88290362)) (q (w 0x1424397893100ee 0x4034883109b2 0x37200bc017031a 0x240008821024e) (w 0x217c0264017802e 0x1364340851101de 0x192034c1270002 0x1eec6fc860d0af2))))) (q (q (q (q (w 0x1f6203bc1e70f9a 0xedc03284a9098e 0x746fc860d0af2 0x2cc0f380ef01ce) (w 0x2dc284895100ee 0x20c28880ef10be 0x49c26c8681032e 0x2400b806903ce)) (q (w 0x17f410740658002 0x136439786bd0bbe 0x71c0f3860d07a2 0x299c41680030456) (w 0x3343c1883913f6 0x20cc6fc857b1036 0x20c400b850912a2 0x1162034c00100ca))) (q (q (w 0x1a403882770cde 0x1dec0018ae107e2 0xedc41c89fb0a12 0x79c00b88330c1a) (w 0xe00080651062 0xc41480c100d1 0x20e44fd85090ef6 0x79c00b88330c1a)) (q (w 0xe00080651062 0x6c411382b70fe1 0x63402f80770402 0x20c077850912a2) (w 0x65c077804d03ce 0x49c288885f016e 0x13600084d50d66 0x89c0c6822100b1)))) (q (q (q (w 0x20c441981e7056e 0x40048003009a 0xcc2534003802e 0xc410851101ce) (w 0x8e2001c009024e 0xbdc0ca82a7024e 0xe443f3830d01de 0x1acc375810b0362)) (q (w 0x174426a805f0cb6 0xc000808b031a 0x10c24c87e68013 0x129c1fc84ad098e) (w 0x25415381370162 0x63402f81cd0472 0x46c0cb81270ba2 0x1acc3c180e701de))) (q (q (w 0x135406683f5138a 0xc00485410002 0x2d41da81bc8013 0xa3c13781dd1056) (w 0x25401a8461026e 0x63402f8201044e 0x136439285410006 0x346c00480011066)) (q (w 0x6f200bc0090006 0x2fdc0ee84e7016a 0x17c100810b012a 0xc2c39e8829031a) (w 0x174400480170002 0x2d244a940098006 0x425483b7015e 0x2dc39280e7024e)))))) (q (q (q (q (q (w 0x222400084d907ea 0xc2e888930066 0x323200bc0091042 0x240198017169a) (w 0xc2e580030002 0x5e2e580028013 0x131c60085670951 0x28c214404d8fee)) (q (w 0xd4147804b0052 0xa610381cb044e 0x13a01ac0230fd1 0xd40d6809106b2) (w 0xa4185879f0ee6 0x1340cb8127080e 0x39c07784d90d02 0xc004801707ea))) (q (q (w 0x39c077808f0002 0x119c31a404d87ea 0x50c31785fb1236 0x6c40d787e71012) (w 0x22c468884911ba 0x24026865b010e 0x13600084d90d02 0x3fc0738acd0091)) (q (w 0x51a024c0ef0fee 0x1a04095802300a6 0x271408d84d90e4a 0xfd407a80f309aa) (w 0x426c8681032e 0x65c09383f50092 0xd82011c4d90d02 0x1f9c490865502ee)))) (q (q (q (w 0x2374727807b11b6 0xfd40cb80ef0046 0xc2c3cf84d90d02 0x5dc0d788088047) (w 0x19a024c0010cb6 0x196c024851101de 0xc2c3cf807b0caa 0x237446d8e4f1242)) (q (w 0x2402680230116 0x1d9a011c001002e 0x55c1f240498336 0x1c9402480290b92) (w 0x101c000882909b2 0x7f2014c0030012 0x17243b383e507e2 0x20a426c87250092))) (q (q (w 0xa4514806f09ce 0x2441c80171066 0x6bc1f240178046 0x5c32d80090b92) (w 0xc2e880010046 0x8e1348888802f 0x322c014c1811135 0x226401980231116)) (q (w 0x20840008c8d1112 0xcc5a68009002e 0xe0098003002e 0x29ca004c1bf0469) (w 0x6200bc00100c2 0x660ba8233044e 0x8d416681d500d9 0x2b7c004402381fa))))) (q (q (q (q (w 0xc114800100c2 0x400b80fc8067 0x4ac42540178006 0x5640ae8123134e) (w 0x13e0868aa6809b 0x3f2029c45512b5 0x166000804512ca 0xca032c10d16b5)) (q (w 0xce00980030356 0x4c02f82cd0471 0x2a4025842880bf 0x17741044067880e) (w 0xc0e5800900c6 0x67403340098026 0x2a4025800e80cf 0x12e203806703b6))) (q (q (w 0x12c26c872f072d 0x17c00481ab002e 0xc0d480330002 0x5e02b80008013) (w 0x5a025c8470bd1 0x182004c0090066 0x3408381a30356 0x2600180010012)) (q (w 0x12b41e481b70059 0xdf4166400d8062 0x63411c81d90722 0x3402a40178026) (w 0x5c26c804b0e5e 0x172c29f81a70126 0x14011810d0346 0x240d48001000e)))) (q (q (q (w 0x132002c0130006 0x5740e081bf03e2 0x1e001800502b2 0x43425384ad0861) (w 0x1364397820b0276 0x4c26a89c50356 0x1940b0814b0002 0x160018005000e)) (q (w 0x14cc2bf40078b9a 0x11406d803d0032 0x6ac0e682270002 0x82a004c003031a) (w 0x6403882810836 0x6ac004805f0466 0x69c0c681cd044e 0x136439780050006))) (q (q (w 0x400e84d5138a 0x14c0e040098026 0x4022805901fa 0x1fc4a5400d8142) (w 0x1cbc25984e3095a 0x2a5426a86eb09b2 0x82c04c8a79019a 0x5e00984d90e5e)) (q (w 0x61c45a81210fa1 0x82c04c80170966 0x2a5426c872f14f2 0x34009801d019a) (w 0x6a400085d10012 0x2840d381ab000e 0x11a004c003000a 0x5746aa82d1049e))))))) (q (q (q (q (q (q (w 0x17440b081590296 0x40048007009e 0xe00280130006 0x16077854f0001) (w 0x30da003c003017d 0x262118413040e 0x5e2cd82771525 0x78c08680db0041)) (q (w 0x660b080370846 0x18c0c8818b03a1 0x139426f8413159a 0x34d4209402182c2) (w 0x1372011c16103a2 0x2e0c201845907c2 0x2b1407883c9078a 0x10f405680a70552))) (q (q (w 0x2352016c0450006 0xc60008831092a 0xce0f4859f0ad1 0x17417c83930fad) (w 0x16fc0f38b5d01ce 0x401580330062 0x172c04084d50dd6 0x682019c0030026)) (q (w 0x182c25680fb126e 0x8142d085ff03e2 0x1e44019803b037a 0x4c2e580810616) (w 0x1c01d40338006 0x7c2003c0030d22 0x2a5c08f85730b4a 0x262c1f481131706)))) (q (q (q (w 0x1ac264892f0942 0x56c56281b316ba 0x4c004820702be 0x1c0fd85bf0002) (w 0x236a01bc003031a 0xe641b87f50072 0x1f5c3f38035016d 0x1e443598039144e)) (q (w 0x4e201ac30b09aa 0x22243ef88970972 0x16b401a8821107e 0x17fc01b803b037a) (w 0x42aa800703f6 0xcc001818d0026 0xce019800100ae 0x330417785a3014d))) (q (q (w 0x129c5888225158a 0x26a01ac0030026 0xc077805d0e92 0xe3c13f40378002) (w 0x6cc14782a30542 0x14c42b440398722 0xe4186863f004e 0xb643a4873d138a)) (q (w 0x79c0f6882903de 0x141400085cb0062 0xc01a83c9166e 0xdc24a87e6804f) (w 0xf2459b84e7004e 0x172c0188035095a 0x17446a40278002 0x400184d50a9e))))) (q (q (q (q (w 0x4b407785cb006b 0x14201bc033004e 0xe63f387ef0116 0xcc013812d006e) (w 0x9e00085cb0b22 0x9c01bc02b027d 0x9e00180330026 0xe401ec0ef0069)) (q (w 0xe62e580010b22 0x20a441881f9106d 0x9c2e580390fae 0xcc0098003006e) (w 0x2024256814c804f 0x49c0ab8ac5032a 0x9c0098009040e 0x3aa01bc03311ba))) (q (q (w 0x1aac25b847f1392 0x2024439851b025e 0x7dc08e87c5035e 0x18b40018001119e) (w 0xdc46e88d101de 0x9c01988d701de 0x9c01980051c9e 0x226c13487e8800b)) (q (w 0x1f6409c84ad0302 0x16bc23080010116 0x1f9c3fb87f1006f 0x15540138033000a) (w 0x19e40648b96800b 0xd9414a89c9086a 0x32b40a4873f04be 0x12b427d8c85089a)))) (q (q (q (w 0x240ab8ac50ff2 0x18b40008013040e 0x20cc416881b0006 0x118401380331072) (w 0x5c02440099052 0x1d0c38f87610ef2 0x20ac0cd889b0e7a 0x20e441980010012)) (q (w 0x20a423080270066 0x15540138033010a 0x12b4014888a8013 0x423081390056) (w 0x224c2d7883f0006 0x5e64688891132 0x4c2aa8009000a 0x1600080270066))) (q (q (w 0x4c21c801301d9 0x1402b40098fbe 0x1fda002c001004e 0x742aa83a9006e) (w 0xa601380330002 0x1c4434c86810481 0x12e400d83f50a22 0x2374077830b09b2)) (q (w 0x21243f388db01be 0x14019802911a2 0x9c0198013002e 0x1429385550002) (w 0x10c1c08172802f 0x46c12187eb0fea 0xd439e893101de 0x1dc4001830b0a12)))))) (q (q (q (q (q (w 0x24000808b0026 0x5c01380330006 0x2222004c013000a 0x5c00487e7007a) (w 0x90c02040098026 0x1400b87710012 0x4c0018033004e 0x266f48438800b)) (q (w 0x11a200bc5d10009 0x6e00185cd0ee2 0x9e3f7851f1209 0x1dc42fa817f00b9) (w 0x9c26a80010b9a 0x5c0c680050036 0x147c41b40298006 0x6c0c680290fae))) (q (q (w 0x492014c005002e 0x225a019c0010462 0x12b401488910c52 0x6c0fd85ff158a) (w 0xc2e68771014e 0x6e00b80050026 0x1bc448d84b701d5 0x6bc2d7881109f6)) (q (w 0x1f447689070f96 0x407783f500ba 0x1e7c39e84d50006 0x3ac23240298616) (w 0xb43f484ed15de 0x1fdc3f785af0e8a 0x18b400d80290fd6 0x173407480170ee2)))) (q (q (q (w 0xc2c3cf8773000a 0x3ac02340298006 0x1d14016849f004a 0x20b44188839156e) (w 0xc2c3b9879f0052 0x17343b8862d0036 0xa600b80050006 0x222c276801f08c9)) (q (w 0x18b400484b7005a 0x22643ef80170ee2 0x4c014830b0f3e 0xc00d80050b9a) (w 0x7e2e680048013 0x241c0c38aef11c5 0x6c00182428053 0x5c004801f0ee2))) (q (q (w 0x504046401f8026 0x1fdc3fa82eb15de 0x17407780430fb2 0x2a5400f802903ce) (w 0xc00080cd09aa 0x2400d8005087a 0x912002c013002e 0x33418b8999152a)) (q (w 0x143eb8831106e 0x1600b80090002 0x226425c8aef0871 0x2400287df112e) (w 0x1600980030036 0xc1d58acd005d 0xf04529400982c2 0x87c1ba81cd0392))))) (q (q (q (q (w 0x6e42de85a10b7e 0x198c11682050656 0x640c6843b047e 0x6ac02540178006) (w 0x69c00c80170b9a 0x1a00bc0050006 0x76a003c5d1031a 0x2f94088800f033a)) (q (w 0xc11b8001183e 0x237405e8414801f 0x10d41c387c68033 0x97c14a8e15052e) (w 0x2a4c5b7847705be 0x642d78a8f172e 0x1de44e481ab108e 0x1d0c39f871f0ec2))) (q (q (w 0x3c256809b0e7a 0x15543168001003a 0x69c0048a790ba2 0xdec107400f800e) (w 0x17fc03281028033 0x1cc44e48323172e 0x56400c873d0e7e 0x74007812702ba)) (q (w 0x69c0048a790ba2 0x5c00280070006 0x5840068020800f 0x138c03781fe8013) (w 0x740d585690bfe 0xc0d38a790ee2 0x17e42348009001b 0x1c3b88003000a)))) (q (q (q (w 0x32241f94007802e 0x260b08023031a 0x240d5884700e9 0xc2c39e8005034e) (w 0x79c31e40098ba2 0x17d401382a716ba 0x3344cc818d0066 0x1c00487710002)) (q (w 0x32007c003002e 0x243b8800f0486 0x1400380130006 0x36464c4007802e) (w 0x174400e888907ee 0x222c27780010b96 0xc0d388010056 0x4743df40098026))) (q (q (w 0x423488990356 0x4c001802b1116 0x341ca8896801b 0x2400b801d0ee2) (w 0x1f7c015888b09de 0xc00281a71002 0x212a002c0070026 0x39c2738701099a)) (q (w 0x2e40f184f0800f 0x260018005063e 0x129c58880070449 0x1e00181e30002) (w 0x1c1c68503166d 0x1452006c0050762 0x3c416b81c50856 0x1418f80b90552)))))))) (q (q (q (q (w 0x11a2007c0030bf2 0x3c40b840178006 0x73200cc0030406 0x6200dc15b1a6a) (w 0x14103801b1752 0x138a00cc5cb031a 0x1de42f28297013a 0x16b40d6801d8a12)) (q (w 0x211c00c803b037a 0xc00281b10002 0x350c09985f08033 0x1dfc3b986dd0e3e) (w 0xa3c1f785e5076e 0x74c10e821b024e 0x87c1c68375039a 0x16b42de85a1036a))) (q (q (w 0x6f40dc832b0b7e 0x11e4006843b040a 0x196c0018013108e 0x6400281b10002) (w 0x7cc08080f0801b 0x634002801b0552 0x15a00dc0030bea 0x6a40008019001a)) (q (w 0x11ec4a5400d800a 0x740da81d3051e 0x17d401f85ad0b82 0x82c02d85090ef2) (w 0x4c185873d035a 0x17443b8801b002e 0x6c4001800d0b9a 0x11a00bc001000a)))) (q (q (q (w 0x1ee43e387b700e6 0x6f427388b50033 0x140d881ad002e 0x1dc400d830b0e7a) (w 0x6a400685cd0ba2 0x354007400d800a 0x3400281ad098e 0x6e0d88004802f)) (q (w 0x9ca00bc5cb002d 0x90c5d481c30abe 0x81c0068013000a 0xc00d88470b96) (w 0x1d6c5224017802e 0x12ac09383b70dba 0xe342988101159a 0x1c0a784f103ce))) (w 0xac1d881e30062 0x196c00680050006 0x5c00480010036 0x78026)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(1,1589363),(2,1589400),(3,1058466322781323422),(6,2072770),(7,76171514168236917680259228),(9,183),(11,127008291537090),(12,8043492070650060439568),(13,1589393),(18,1135026963468648478),(34,14698537099),(57,50033752006685),(101,5301854225),(103,1597520),(109,94018043199622),(120,873796743262683250),(136,70729318477786623937232943),(161,1135020366264729678),(177,14698111123),(225,124804368777350),(264,139099630723229),(265,1712220),(279,14698496159),(289,623996741834741925979390132338),(340,15168061554),(431,13892788359),(490,1597519),(506,2080555022),(562,8389353552),(620,428),(625,753744),(756,138553096110160),(919,3514721),(952,15705358563),(1067,107212048482320),(1114,23623073809),(1340,138553096110173),(1506,1622039),(1618,927827294809628700),(1706,8043483057952845250653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x3400281ad001d 0x90c00380170ee2 0x1c00180170ee2 0x233a003c013001a) (w 0x3294065814300e6 0x6b453c85e90032 0x1400680070036 0x20a423180248013)) (q (w 0x3400380090f72 0x6a400240078036 0x58c0e14007800e 0x407881110552) (w 0x142e6835f0006 0x22d2000c007008a 0x6c26c80190e5e 0x6b4006800114f2))) (q (q (w 0x600281a9000a 0xe6c00040038016 0x1e0088000800b 0x2004c0150001) (w 0x2406d400b873a 0x2006c0070006 0x3e00088b307aa 0x144138bc507e9)) (q (w 0x84446640118002 0x33c00040139aaa 0x44038845908b6 0x460058005001e) (w 0x69422c8d550425 0xc003822f012e 0x2c002800f0012 0x119400984e2800b)))) (q (w 0x1c006822f116e 0x2c00080090006 0x4002885708e2 0x110006) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h31 h48 h55 h56 h59 h61 h80 h95 h96 h105 h107 h111 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577457 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3944,(R u1 Z12 1),(R u1 Z12 1)⟩,Z967,Z1877,Z2966⟩,⟨⟨Z310,Z4033,Z310,Z310⟩,(R (R Z1155 u31 31) u55 55),(R Z2086 u43 43),Z3337⟩,⟨⟨(R u107 Z547 107),Z4153,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1375,Z2362,Z3613⟩,⟨(R u80 Z699 80),(R u96 Z1541 96),(R u56 Z2664 56),Z3835⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3964,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),(R u34 Z1917 34),Z3004⟩,⟨⟨Z344,Z4055,Z344,Z344⟩,(R u96 Z1222 96),(R u107 Z2205 107),Z3445⟩,⟨(R u80 Z604 80),Z1424,(R u63 Z2402 63),Z3683⟩,⟨(R u80 Z755 80),(R u34 Z1720 34),(R u119 Z2730 119),Z3874⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3984,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1057,Z1962,Z3117⟩,⟨⟨(R u1 Z414 1),Z4093,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1268,(R u107 Z2253 107),Z3500⟩,⟨Z633,(R (R Z1470 u31 31) u61 61),Z2539,Z3760⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z1781 107),Z2799,Z3902⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4013,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1089 18),(R u56 (R u48 Z2019 48) 56),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z507 u66 66),Z4126,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨Z660,Z1509,(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨Z924,(R u98 Z1828 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),Z1887,Z2972⟩,⟨⟨Z318,Z4038,Z318,Z318⟩,(R u119 Z1168 119),(R u34 Z2122 34),Z3375⟩,⟨⟨(R u107 Z554 107),Z4159,(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R Z1392 u95 95) u123 123),Z2374,Z3635⟩,⟨(R u80 Z711 80),Z1551,Z2682,Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3969,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1025,(R u98 Z1932 98),Z3016⟩,⟨⟨Z349,Z4060,Z349,Z349⟩,Z1236,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3460⟩,⟨Z619,Z1429,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3697⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z1732 98),Z2745,Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3993,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1064,(R Z1982 u55 55),(R Z3121 u123 123)⟩,⟨⟨(R u1 Z423 1),Z4099,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1280,(R Z2275 u112 112),Z3521⟩,⟨Z646,Z1479,(R u34 (R u18 Z2560 18) 34),Z3764⟩,⟨(R u82 Z901 82),Z1795,(R Z2805 u120 120),Z3911⟩⟩,⟨⟨⟨Z276,Z4017,Z276,Z276⟩,(R u82 Z1107 82),(R u48 Z2026 48),Z3318⟩,⟨⟨Z513,Z4131,Z513,Z513⟩,(R u82 Z1325 82),(R u48 Z2330 48),Z3578⟩,⟨Z666,(R Z1526 u32 32),(R u119 Z2627 119),Z3808⟩,⟨Z936,(R u98 Z1839 98),Z2912,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3955,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z997 82),Z1900,Z2990⟩,⟨⟨Z330,Z4044,Z330,Z330⟩,Z1185,(R u34 Z2134 34),Z3399⟩,⟨⟨(R u107 Z558 107),Z4166,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1398,(R Z2378 u112 112),Z3642⟩,⟨(R (R Z745 u16 16) u31 31),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2700,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3975,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,(R u98 Z1942 98),Z3087⟩,⟨⟨(R Z377 u16 16),Z4079,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1248,(R u48 Z2236 48),Z3465⟩,⟨Z624,(R u96 Z1438 96),Z2488,Z3733⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z1740 98),(R u56 Z2756 56),Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4002,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1072,(R u119 Z1990 119),Z3196⟩,⟨⟨(R u65 Z443 65),Z4106,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1287,Z2285,Z3538⟩,⟨Z651,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3784⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R u127 (R u119 Z2849 119) 127),Z3916⟩⟩,⟨⟨⟨Z300,Z4022,Z300,Z300⟩,(R u82 Z1120 82),(R u56 (R u48 Z2031 48) 56),Z3323⟩,⟨⟨Z520,Z4143,Z520,Z520⟩,Z1337,Z2339,Z3591⟩,⟨Z671,(R u96 Z1530 96),(R u119 Z2639 119),Z3823⟩,⟨Z948,Z1852,(R (R Z2935 u59 59) u61 61),Z3935⟩⟩⟩,⟨⟨⟨⟨Z88,Z3960,Z88,Z88⟩,(R u82 Z1007 82),(R u34 Z1906 34),Z2995⟩,⟨⟨Z336,Z4049,Z336,Z336⟩,(R u56 Z1198 56),(R u98 Z2157 98),Z3432⟩,⟨Z575,Z1410,(R u63 (R u48 Z2390 48) 63),Z3663⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨Z139,Z3980,Z139,Z139⟩,Z1046,(R u98 Z1949 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z402,Z4088,Z402,Z402⟩,Z1262,(R u48 Z2242 48),Z3491⟩,⟨Z628,Z1452,Z2513,Z3749⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1768 u43 43),(R u56 Z2768 56),Z3897⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4007,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1077 18),(R Z2006 u111 111),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,(R u18 Z1297 18),(R Z2302 u61 61),Z3543⟩,⟨Z656,Z1500,Z2604,Z3791⟩,⟨(R u82 Z914 82),(R u34 Z1813 34),(R u56 Z2871 56),Z3920⟩⟩,⟨⟨⟨Z306,Z4028,Z306,Z306⟩,Z1141,(R (R Z2061 u112 112) u120 120),Z3328⟩,⟨⟨Z541,Z4149,Z541,Z541⟩,(R (R Z1366 u31 31) u59 59),(R u48 Z2344 48),Z3596⟩,⟨Z690,Z1536,(R u56 Z2653 56),Z3829⟩,⟨Z961,Z1867,(R (R Z2960 u123 123) u125 125),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3945,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,Z1880,Z2968⟩,⟨⟨Z314,Z4034,Z314,Z314⟩,Z1156,(R Z2088 u43 43),Z3339⟩,⟨⟨(R u107 Z548 107),Z4155,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1381,Z2363,Z3620⟩,⟨(R u80 Z700 80),(R u96 Z1542 96),(R u56 Z2665 56),Z3837⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3965,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),(R u34 Z1918 34),Z3007⟩,⟨⟨Z346,Z4057,Z346,Z346⟩,(R u96 Z1225 96),(R (R (R u107 (R Z2217 u105 105) 107) u111 111) u123 123),Z3452⟩,⟨(R u80 Z610 80),(R u96 Z1425 96),(R u48 Z2446 48),Z3684⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R u119 Z2738 119),Z3875⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3985,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1058,Z1965,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4094,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1273,(R u107 Z2257 107),Z3505⟩,⟨Z634,(R (R Z1471 u31 31) u61 61),Z2541,Z3761⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z1789 107),(R Z2800 u120 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4014,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),(R u48 Z2020 48),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4127,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1319 82),(R (R Z2327 u105 105) u125 125),Z3574⟩,⟨Z663,Z1510,(R u119 Z2621 119),Z3803⟩,⟨Z926,(R u98 Z1829 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z983 18),Z1892,Z2977⟩,⟨⟨Z320,Z4040,Z320,Z320⟩,(R u119 Z1174 119),(R u34 Z2125 34),Z3385⟩,⟨⟨Z555,Z4160,Z555,Z555⟩,(R (R Z1393 u95 95) u123 123),Z2375,Z3637⟩,⟨(R u80 Z713 80),(R u96 (R u80 Z1644 80) 96),Z2693,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,(R u98 Z1936 98),Z3017⟩,⟨⟨Z350,Z4062,Z350,Z350⟩,Z1239,(R (R (R u107 (R Z2222 u105 105) 107) u111 111) u123 123),Z3462⟩,⟨Z620,(R u96 Z1432 96),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3703⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z1735 98),(R Z2751 u125 125),Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3994,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1069,(R Z1983 u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4100,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1282,Z2276,Z3524⟩,⟨Z647,Z1481,(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R u82 Z902 82),Z1799,(R u127 (R u119 Z2843 119) 127),Z3912⟩⟩,⟨⟨⟨Z287,Z4018,Z287,Z287⟩,(R u82 Z1108 82),(R u56 (R u48 Z2028 48) 56),Z3319⟩,⟨⟨Z515,Z4132,Z515,Z515⟩,(R u82 Z1329 82),(R u48 Z2331 48),Z3579⟩,⟨Z667,(R u96 Z1527 96),Z2630,Z3809⟩,⟨Z937,(R u98 Z1840 98),Z2922,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),Z1901,Z2991⟩,⟨⟨Z331,Z4045,Z331,Z331⟩,(R u56 Z1186 56),(R u34 Z2135 34),Z3412⟩,⟨⟨Z559,Z4167,Z559,Z559⟩,Z1402,(R Z2379 u112 112),Z3644⟩,⟨(R Z746 u16 16),(R u34 (R u1 Z1663 1) 34),Z2707,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3976,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1039,(R u98 Z1943 98),Z3091⟩,⟨⟨(R Z378 u16 16),Z4080,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1251,Z2239,Z3467⟩,⟨Z625,(R u96 Z1439 96),Z2499,Z3735⟩,⟨(R (R u80 Z825 80) u112 112),(R u98 Z1742 98),(R u56 Z2757 56),Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4004,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1074,(R u119 Z1996 119),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4107,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R Z2297 u61 61),Z3539⟩,⟨Z652,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3786⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),(R u127 (R u119 Z2850 119) 127),Z3917⟩⟩,⟨⟨⟨Z302,Z4024,Z302,Z302⟩,Z1126,Z2041,Z3324⟩,⟨⟨Z524,Z4144,Z524,Z524⟩,Z1341,(R u48 Z2341 48),Z3593⟩,⟨Z678,Z1533,(R Z2644 u123 123),Z3826⟩,⟨Z951,Z1854,(R (R Z2938 u59 59) u61 61),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3961,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1008 82),(R u34 Z1910 34),Z2997⟩,⟨⟨Z340,Z4051,Z340,Z340⟩,(R u96 Z1210 96),(R u98 Z2158 98),Z3434⟩,⟨(R Z588 u16 16),Z1414,(R u63 (R u48 Z2392 48) 63),Z3665⟩,⟨(R Z750 u31 31),(R u98 (R u65 Z1689 65) 98),(R (R Z2724 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,Z1048,Z1955,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z406,Z4090,Z406,Z406⟩,Z1264,Z2243,Z3493⟩,⟨Z630,Z1455,Z2525,Z3756⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1770 u43 43),Z2778,Z3898⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4008,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1081 18),Z2011,Z3222⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,(R u18 Z1299 18),Z2311,Z3553⟩,⟨Z657,Z1506,(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1815 34),(R u56 Z2872 56),Z3921⟩⟩,⟨⟨⟨Z307,Z4029,Z307,Z307⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2062 u112 112) u120 120),Z3331⟩,⟨⟨(R u107 Z542 107),Z4150,(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2345 48),Z3598⟩,⟨Z691,(R u96 Z1538 96),(R u56 Z2654 56),Z3830⟩,⟨Z963,Z1872,(R (R (R Z2961 u105 105) u123 123) u125 125),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),Z1882,Z2969⟩,⟨⟨Z315,Z4036,Z315,Z315⟩,(R u119 Z1159 119),Z2117,Z3341⟩,⟨⟨Z550,Z4156,Z550,Z550⟩,(R (R Z1389 u95 95) u123 123),Z2364,Z3632⟩,⟨(R u80 Z701 80),Z1545,Z2671,Z3839⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3967,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,(R u34 Z1922 34),Z3013⟩,⟨⟨Z347,Z4058,Z347,Z347⟩,(R Z1231 u120 120),(R (R u107 (R Z2218 u105 105) 107) u111 111),Z3456⟩,⟨Z615,(R u96 Z1426 96),(R (R u48 Z2456 48) u64 64),Z3686⟩,⟨(R u80 Z805 80),(R u98 Z1730 98),(R u119 Z2739 119),Z3877⟩⟩,⟨⟨⟨Z194,Z3986,Z194,Z194⟩,Z1059,Z1971,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1274,(R u107 Z2258 107),Z3510⟩,⟨Z639,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3762⟩,⟨(R u18 Z891 18),(R u107 Z1790 107),(R Z2801 u120 120),Z3906⟩⟩,⟨⟨⟨Z244,Z4015,Z244,Z244⟩,(R u18 Z1095 18),(R u56 Z2021 56),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z511 u66 66),Z4128,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1322 82),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3575⟩,⟨Z664,Z1519,Z2623,Z3805⟩,⟨Z934,(R u98 Z1836 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3953,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),Z1893,Z2978⟩,⟨⟨Z323,Z4042,Z323,Z323⟩,(R Z1176 u95 95),(R u34 Z2128 34),Z3390⟩,⟨⟨(R u107 Z556 107),Z4161,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1394,(R Z2376 u112 112),Z3639⟩,⟨Z724,(R u96 (R u80 Z1646 80) 96),(R Z2696 u120 120),Z3849⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3973,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1032,(R u98 Z1937 98),Z3071⟩,⟨⟨Z351,Z4063,Z351,Z351⟩,Z1242,Z2223,Z3463⟩,⟨Z621,(R u96 Z1433 96),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3706⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1736 98),Z2753,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3997,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1070,(R Z1984 u55 55),Z3177⟩,⟨⟨(R u1 Z426 1),Z4102,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1285,Z2281,Z3525⟩,⟨Z648,Z1490,(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),(R u127 (R u119 Z2846 119) 127),Z3913⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4020,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1109 82),(R u48 Z2029 48),Z3320⟩,⟨⟨Z517,Z4141,Z517,Z517⟩,(R u82 Z1331 82),(R u48 Z2332 48),Z3582⟩,⟨Z668,(R u96 Z1528 96),(R u119 Z2632 119),Z3810⟩,⟨Z940,(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z999 82),Z1903,Z2992⟩,⟨⟨Z332,Z4047,Z332,Z332⟩,(R u56 Z1189 56),(R u34 Z2137 34),Z3417⟩,⟨Z565,Z1403,(R Z2381 u112 112),Z3651⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 (R u1 Z1666 1) 34),Z2719,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1043,(R u98 Z1944 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u80 Z387 80),Z4083,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1259,(R u48 Z2240 48),Z3488⟩,⟨Z626,Z1444,Z2511,Z3739⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R Z1745 u66 66) 98),Z2762,Z3895⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4005,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1075,Z1997,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1290 18),(R Z2299 u61 61),Z3540⟩,⟨Z653,(R (R Z1497 u95 95) u125 125),Z2594,Z3787⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R u127 (R u119 Z2852 119) 127),Z3918⟩⟩,⟨⟨⟨Z303,Z4026,Z303,Z303⟩,Z1129,Z2044,Z3325⟩,⟨⟨Z529,Z4147,Z529,Z529⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2342 48),Z3594⟩,⟨Z680,Z1534,Z2647,Z3827⟩,⟨Z952,Z1855,Z2947,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3962,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1009 82),(R u34 Z1911 34),Z2998⟩,⟨⟨Z341,Z4052,Z341,Z341⟩,(R u96 Z1213 96),(R u98 Z2160 98),Z3437⟩,⟨(R Z590 u16 16),(R Z1415 u32 32),(R u63 Z2396 63),Z3670⟩,⟨(R u80 Z751 80),(R u98 (R u65 Z1692 65) 98),(R (R Z2726 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z146,Z3982,Z146,Z146⟩,Z1051,Z1958,Z3111⟩,⟨⟨(R u1 Z408 1),Z4091,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1265,(R Z2247 u43 43),Z3495⟩,⟨Z631,Z1464,Z2537,Z3758⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z1777 107),Z2787,Z3899⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4011,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1083 18),(R u48 Z2013 48),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z471,Z4113,Z471,Z471⟩,(R u18 Z1303 18),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3559⟩,⟨Z658,Z1507,(R (R Z2616 u55 55) u59 59),Z3799⟩,⟨Z917,(R u98 Z1826 98),(R u56 Z2875 56),Z3922⟩⟩,⟨⟨⟨Z308,Z4031,Z308,Z308⟩,(R (R Z1153 u31 31) u55 55),Z2070,Z3333⟩,⟨⟨(R u107 Z545 107),Z4151,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1369,Z2354,Z3603⟩,⟨(R Z694 u16 16),(R u96 Z1539 96),Z2655,Z3831⟩,⟨Z964,Z1874,(R (R (R Z2964 u105 105) u123 123) u125 125),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),Z1886,Z2971⟩,⟨⟨Z317,Z4037,Z317,Z317⟩,(R u119 Z1162 119),(R u34 Z2119 34),Z3352⟩,⟨⟨(R u107 Z551 107),Z4157,(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R Z1390 u95 95) u123 123),Z2365,Z3633⟩,⟨(R u80 Z709 80),Z1546,Z2681,Z3842⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3968,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u34 Z1924 34),Z3015⟩,⟨⟨Z348,Z4059,Z348,Z348⟩,Z1235,(R (R (R u107 (R Z2219 u105 105) 107) u111 111) u123 123),Z3458⟩,⟨Z618,(R u96 Z1427 96),(R u48 (R Z2457 u16 16) 48),Z3688⟩,⟨(R u96 (R u80 Z806 80) 96),(R u98 Z1731 98),(R u119 Z2742 119),Z3880⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3992,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1063,(R Z1979 u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4098,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1277,(R u107 Z2259 107),Z3517⟩,⟨Z643,Z1478,(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1792 107),(R Z2802 u120 120),Z3908⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4016,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1103 82),(R u56 (R u48 Z2025 48) 56),Z3317⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,(R u82 Z1323 82),Z2329,Z3577⟩,⟨Z665,(R Z1521 u32 32),(R u119 Z2626 119),Z3806⟩,⟨Z935,(R u98 Z1837 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3954,(R u65 Z29 65),(R u65 Z29 65)⟩,Z995,Z1898,Z2989⟩,⟨⟨Z329,Z4043,Z329,Z329⟩,Z1182,(R u34 Z2131 34),Z3397⟩,⟨⟨(R u107 Z557 107),Z4165,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1397,(R Z2377 u112 112),Z3641⟩,⟨Z735,(R u96 (R u80 Z1649 80) 96),(R Z2699 u120 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3974,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1037,(R u98 Z1938 98),Z3085⟩,⟨⟨Z353,Z4064,Z353,Z353⟩,Z1247,(R u48 Z2235 48),Z3464⟩,⟨Z622,(R u96 Z1437 96),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3726⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1739 98),(R u56 Z2755 56),Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3998,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1071,Z1985,Z3194⟩,⟨⟨(R u65 Z440 65),Z4104,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1286,Z2283,Z3536⟩,⟨Z650,(R Z1494 u95 95),(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R u127 (R u119 Z2847 119) 127),Z3915⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4021,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),(R u56 Z2030 56),Z3321⟩,⟨⟨Z518,Z4142,Z518,Z518⟩,(R u82 Z1332 82),(R u48 Z2333 48),Z3589⟩,⟨Z669,(R u96 Z1529 96),(R u119 Z2633 119),Z3813⟩,⟨Z941,Z1850,(R (R Z2934 u59 59) u61 61),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3959,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1000 82),Z1905,Z2994⟩,⟨⟨Z335,Z4048,Z335,Z335⟩,(R u56 Z1192 56),(R u98 Z2154 98),Z3424⟩,⟨Z574,Z1404,(R u63 (R u48 Z2385 48) 63),Z3661⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1044,(R u98 Z1948 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u80 Z393 80),Z4084,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1260,(R u48 Z2241 48),Z3489⟩,⟨Z627,Z1447,Z2512,Z3745⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,(R u56 Z2767 56),Z3896⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4006,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1076,(R u119 Z2003 119),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z455 u105 105),Z4109,(R Z455 u105 105),(R Z455 u105 105)⟩,(R u18 Z1293 18),(R Z2300 u61 61),Z3542⟩,⟨Z654,(R (R Z1499 u95 95) u125 125),Z2598,Z3789⟩,⟨(R u82 Z912 82),(R u34 Z1812 34),(R (R u119 Z2855 119) u120 120),Z3919⟩⟩,⟨⟨⟨Z305,Z4027,Z305,Z305⟩,Z1132,(R (R Z2058 u112 112) u120 120),Z3327⟩,⟨⟨(R Z536 u43 43),Z4148,(R Z536 u43 43),(R Z536 u43 43)⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2343 48),Z3595⟩,⟨Z681,Z1535,(R u56 Z2652 56),Z3828⟩,⟨Z960,Z1866,(R (R (R Z2959 u105 105) u123 123) u125 125),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3963,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),(R u34 Z1916 34),Z3003⟩,⟨⟨Z343,Z4053,Z343,Z343⟩,(R u96 Z1216 96),(R u98 Z2163 98),Z3439⟩,⟨(R u80 Z598 80),(R u96 Z1421 96),(R u63 Z2398 63),Z3680⟩,⟨(R u80 Z752 80),(R u98 (R u65 Z1695 65) 98),(R u119 Z2727 119),Z3873⟩⟩,⟨⟨⟨Z158,Z3983,Z158,Z158⟩,Z1052,Z1959,Z3113⟩,⟨⟨(R u1 Z411 1),Z4092,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1267,(R u107 Z2252 107),Z3496⟩,⟨Z632,(R (R Z1469 u31 31) u61 61),Z2538,Z3759⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z1780 107),Z2788,Z3901⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1087 18),(R u48 Z2016 48),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4125,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1306 18),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3560⟩,⟨Z659,Z1508,(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨Z922,(R u98 Z1827 98),(R u56 Z2878 56),Z3923⟩⟩,⟨⟨⟨Z309,Z4032,Z309,Z309⟩,(R (R Z1154 u31 31) u55 55),Z2083,Z3335⟩,⟨⟨Z546,Z4152,Z546,Z546⟩,Z1370,Z2361,Z3604⟩,⟨(R Z695 u16 16),(R u96 Z1540 96),Z2656,Z3832⟩,⟨Z966,Z1875,Z2965,Z3943⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
