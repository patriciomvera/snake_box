import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15436636262) (lf 155655) (lf 155655)) (lf 102815948431499) (lf 102158438002440724053245970) (lf 3162371)) (node (lf 122887) (lf 133602810945683) (lf 1558295504352788506) (lf 3539279)) (node (lf 10330573028832560988180) (lf 9150418326558640242840) (lf 893029) (lf 119856431841296)) (node (lf 417827) (lf 4899528713) (lf 15839592624) (lf 16241680498))) (node (node (node (lf 79187223900077411688054791) (lf 138552827412566) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11611234445) (lf 14832836821) (lf 3424531)) (node (lf 114910844690577) (lf 12416622741) (lf 68725718605853) (lf 3375457)) (node (lf 6107144219) (lf 33539064438813) (lf 127008828350631) (lf 117657945423896)) (node (lf 1876149) (lf 7181393995) (lf 1099011914909499570) (lf 133052584837166))) (node (node (node (lf 110511187435657) (lf 15436914790) (lf 110511187435657) (lf 110511187435657)) (lf 96768768655502) (lf 14430134471) (lf 3326251)) (node (lf 12013756563) (lf 101167352135846) (lf 8265136760400524181660) (lf 3441003)) (node (lf 10478164980977407000588) (lf 811075) (lf 9150634525732254580904) (lf 10469531676)) (node (lf 127005338427527) (lf 13758980237) (lf 9298262528114529304756) (lf 12482797626))) (node (node (node (lf 13624500363) (lf 136355683172466) (lf 13624500363) (lf 13624500363)) (lf 12953460909) (lf 136903762043081) (lf 3506491)) (node (lf 3691175955) (lf 136901614297269) (lf 15101272225) (lf 3449251)) (node (lf 88521223381137) (lf 1630279) (lf 16980484331) (lf 12885426211)) (node (lf 12416589993) (lf 6510223377) (lf 2072701) (lf 123158187999296)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 129205167022219) (lf 133605361377491) (lf 3449251)) (node (lf 783705509597364358) (lf 133603213598867) (lf 121510733439131) (lf 3424599)) (node (lf 119307817394327) (lf 33539064487963) (lf 1941733) (lf 128652524994576)) (node (lf 1466531) (lf 14027399367) (lf 1990771) (lf 16912769148))) (node (node (node (lf 11208351879) (lf 126458467762266) (lf 11208351879) (lf 11208351879)) (lf 1062946280693907596) (lf 14832803989) (lf 3359007)) (node (lf 1204243) (lf 1499191) (lf 139103322218715) (lf 3309923)) (node (lf 102814874558611) (lf 1441187618913452080) (lf 127008761233574) (lf 15369175064)) (node (lf 30239724199943) (lf 129207314784459) (lf 112434676557187076642734132) (lf 105565330604086))) (node (node (node (lf 900812294115631238) (lf 16242221170) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189333009) (lf 1777753) (lf 3506479)) (node (lf 15944596496403) (lf 100617260679318) (lf 1843419) (lf 3309933)) (node (lf 720662262378037388) (lf 1859779) (lf 1630362445917470762) (lf 123155772080156)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 8121032793) (lf 123157785346106))) (node (node (lf 112710479093899) (lf 11879653521) (lf 123709622493337) (lf 3375425)) (node (lf 118207768879251) (lf 101717107875993) (lf 1013430876934635680) (lf 3383707)) (node (lf 123705863938193) (lf 5839052807) (lf 139104127639725) (lf 14362001443)) (node (lf 15637881001) (lf 15101206729) (lf 139104597410012) (lf 128655746220096)))) (node (node (node (node (lf 1597579) (lf 119861129461846) (lf 1597579) (lf 1597579)) (lf 8633913991695749628042) (lf 8929188018558074372242) (lf 3424519)) (node (lf 1187857) (lf 8929061900174174208146) (lf 990912328639266970) (lf 3211609)) (node (lf 7969714099905612644488) (lf 102816351084699) (lf 56631493189671) (lf 85772107743256)) (node (lf 1384611) (lf 15638077641) (lf 1666395090623021106) (lf 13087653934))) (node (node (node (lf 13356032135) (lf 138553095848026) (lf 13356032135) (lf 13356032135)) (lf 11142049619144025096206) (lf 1540279456911474758) (lf 3490079)) (node (lf 82814444134824463330082835) (lf 1396146674501828646) (lf 139103322218709) (lf 3457383)) (node (lf 120409073885339) (lf 12953518240) (lf 15638257865) (lf 136349643374616)) (node (lf 100617059377319) (lf 1053954476615417994) (lf 139104664576213) (lf 123157516910646))) (node (node (node (lf 10403029131) (lf 16913309820) (lf 10403029131) (lf 10403029131)) (lf 97318524526737) (lf 48934106505241) (lf 3424567)) (node (lf 117108525703317) (lf 66524816023607) (lf 1843297) (lf 3391859)) (node (lf 990878240020267148) (lf 1745091) (lf 130307900334251) (lf 128653330300956)) (node (lf 7046766631) (lf 5033746447) (lf 136905641238713) (lf 128655343566906))) (node (node (lf 918828891648401546) (lf 32439284441139) (lf 136904298930329) (lf 3195205)) (node (lf 118209782145159) (lf 136902151184565) (lf 106994141352965631956762658) (lf 85771570872336)) (node (lf 123708011454617) (lf 127008023060679) (lf 15906480301) (lf 15033172003)) (node (lf 58827026571307) (lf 1728595) (lf 139104597410012) (lf 14362001475)))) (node (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 3020251149) (lf 7852433491) (lf 3244301)) (node (lf 10035389090457605750796) (lf 3557187605) (lf 68725987057755) (lf 3490139)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 1482921) (lf 1663051) (lf 133605898215603) (lf 11677769774))) (node (node (node (lf 40133852274697) (lf 128657893703776) (lf 40133852274697) (lf 40133852274697)) (lf 1360112928808026126) (lf 14564384979) (lf 3227941)) (node (lf 14161191059) (lf 101717107957927) (lf 139103322218653) (lf 3211625)) (node (lf 981886983818403986) (lf 1597507) (lf 16712016073) (lf 95667980976156)) (node (lf 127005875314855) (lf 7315529805) (lf 136905641074869) (lf 133053121708086))) (node (node (node (lf 11476787339) (lf 138553901154406) (lf 11476787339) (lf 11476787339)) (lf 106114751783057) (lf 136903762043093) (lf 3359035)) (node (lf 1237015) (lf 66524279119897) (lf 15101305049) (lf 3539315)) (node (lf 19193348118) (lf 1745101) (lf 129758144315562) (lf 11677319203)) (node (lf 11879653543) (lf 183623408467982) (lf 136905574121656) (lf 12885450816))) (node (node (lf 3154255887) (lf 63225610002451) (lf 1794139) (lf 3162439)) (node (lf 963870386017198214) (lf 136902151184537) (lf 8929260084949279064226) (lf 102264245534736)) (node (lf 1008911880453062800) (lf 1035937878814244998) (lf 15906709681) (lf 15436374118)) (node (lf 90068884478223274941366282) (lf 63228026216531) (lf 991329) (lf 15033172035))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15705071722) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 133605092925651) (lf 3187075)) (node (lf 385039) (lf 102816619585683) (lf 14832853203) (lf 3244369)) (node (lf 10330573028832560988168) (lf 9150449853405299277976) (lf 958565) (lf 123154966773776)) (node (lf 811043) (lf 7047094345) (lf 15839396016) (lf 16643981347))) (node (node (node (lf 9597689991) (lf 123159932829786) (lf 9597689991) (lf 9597689991)) (lf 15906218155) (lf 16443449557) (lf 3424537)) (node (lf 7674638247921714299016) (lf 16443187381) (lf 68725987057693) (lf 3514795)) (node (lf 50031738724379) (lf 68723570860061) (lf 127558852821190) (lf 119856968712216)) (node (lf 1026919682631073954) (lf 6107521035) (lf 133605831098546) (lf 136351119769646))) (node (node (node (lf 110512261177481) (lf 15704342629) (lf 110512261177481) (lf 110512261177481)) (lf 96218677297294) (lf 14430134423) (lf 3408175)) (node (lf 14161240211) (lf 101167352135830) (lf 9298167940976811344028) (lf 3457387)) (node (lf 121506840682651) (lf 1630403) (lf 1925227) (lf 13087506460)) (node (lf 127005875298439) (lf 14832771277) (lf 9298276040562678857908) (lf 13087752250))) (node (node (node (lf 15944059559947) (lf 138554706460786) (lf 15944059559947) (lf 15944059559947)) (lf 11879686289) (lf 119311441666201) (lf 3522875)) (node (lf 3691175943) (lf 106115288719529) (lf 15101206689) (lf 3187075)) (node (lf 106113677893785) (lf 5839069255) (lf 15906726093) (lf 12886237248)) (node (lf 11879653513) (lf 12396644407632368042000) (lf 8389566573) (lf 12885729344)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (lf 6862972516324592599178) (lf 133605092909203) (lf 3482023)) (node (lf 79174434898054) (lf 6863008549520194945170) (lf 121510733373595) (lf 3473751)) (node (lf 119307817394325) (lf 1414163272303001626) (lf 2007269) (lf 133050571571216)) (node (lf 1859747) (lf 14564270279) (lf 1666395641519816786) (lf 100067235512366))) (node (node (node (lf 13355835527) (lf 128657491050586) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 16443416725) (lf 3408159)) (node (lf 3422724115) (lf 31339772796967) (lf 139103053766869) (lf 3342691)) (node (lf 120407060603027) (lf 106115288670369) (lf 1908841) (lf 126454038577176)) (node (lf 56628540203047) (lf 120410282221707) (lf 139104933028083) (lf 13087719478))) (node (node (node (lf 900812294652502150) (lf 16643981413) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737416622097) (lf 48934106603545) (lf 3522863)) (node (lf 46731190542357) (lf 1515577) (lf 1843415) (lf 3342701)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 10469810204)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 66527500640313) (lf 12483076154))) (node (node (lf 95118293082253) (lf 12953460881) (lf 136903762026649) (lf 3522881)) (node (lf 100615582834823) (lf 136901614297257) (lf 1859683) (lf 3277185)) (node (lf 123708011454621) (lf 6912794631) (lf 130307900154029) (lf 14362632278)) (node (lf 15637749897) (lf 14027399313) (lf 16980541676) (lf 133053792796736)))) (node (node (node (node (lf 1335443) (lf 123159664394326) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 8929206032956583854226) (lf 3522823)) (node (lf 44531361882121) (lf 1482805) (lf 1810525) (lf 3391835)) (node (lf 7969822190145161576596) (lf 12550815914) (lf 1612345848116297798) (lf 10200834072)) (node (lf 1417379) (lf 15638143177) (lf 134706483716307) (lf 117659421818926))) (node (node (node (lf 7305658333200028598407) (lf 15033213024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899417126) (lf 1540279456911474710) (lf 3522847)) (node (lf 10134659219) (lf 1396146674501828630) (lf 123709890928797) (lf 3506535)) (node (lf 120409073868939) (lf 12953452704) (lf 15638257833) (lf 138548666662936)) (node (lf 96218610196615) (lf 1053962173196812426) (lf 139104664576181) (lf 15369420854))) (node (node (node (lf 11476770955) (lf 128658296356966) (lf 11476770955) (lf 11476770955)) (lf 11879702701) (lf 66526426882073) (lf 3473719)) (node (lf 954848893111279762) (lf 31339772715033) (lf 6510321745) (lf 3424627)) (node (lf 990879889489035404) (lf 1679561) (lf 130307900137643) (lf 133051376877596)) (node (lf 3825606697) (lf 183623811153990) (lf 136905641107641) (lf 133053390143546))) (node (node (lf 918828892453707914) (lf 63225610018867) (lf 136903761928345) (lf 3227973)) (node (lf 819738705199775878) (lf 136901614280857) (lf 106994141370980030466244642) (lf 10939924496)) (node (lf 123708011454609) (lf 127008023044231) (lf 139104127393965) (lf 15033720928)) (node (lf 32438747488267) (lf 50033618231379) (lf 1024121) (lf 14362894422)))) (node (node (node (node (lf 2617319431) (lf 128657222615126) (lf 2617319431) (lf 2617319431)) (lf 7315234859) (lf 14564368595) (lf 3326221)) (node (lf 10035389090457605750792) (lf 12416622771) (lf 53332555816989) (lf 3539291)) (node (lf 1269787) (lf 35738222026805) (lf 128108608643271) (lf 102264782405656)) (node (lf 1876137) (lf 6107537483) (lf 134156727894226) (lf 15369355310))) (node (node (node (lf 9740205152083657170950) (lf 133055940280416) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 97318524510375) (lf 119311441748119) (lf 3260709)) (node (lf 10403111059) (lf 101717107957911) (lf 139103053717661) (lf 3309929)) (node (lf 981886983818403978) (lf 581699) (lf 16712016041) (lf 100066027552796)) (node (lf 127004935774343) (lf 14027432139) (lf 139104664330421) (lf 136351656640566))) (node (node (node (lf 13624270987) (lf 133056611369066) (lf 13624270987) (lf 13624270987)) (lf 12953460911) (lf 119311441764505) (lf 3391803)) (node (lf 3691192343) (lf 66524279021593) (lf 15101305041) (lf 3342709)) (node (lf 19193348110) (lf 1876173) (lf 129207784521898) (lf 11678277678)) (node (lf 12416524455) (lf 1712209) (lf 136905573990584) (lf 13087801408))) (node (node (lf 139279) (lf 102816619602099) (lf 1558296054712647754) (lf 3440975)) (node (lf 963870385950048390) (lf 136901614182553) (lf 8929278099347788546210) (lf 105562780467216)) (node (lf 1008911880453030032) (lf 1035945575395639430) (lf 15906513073) (lf 15704342563)) (node (lf 102816082665643) (lf 50033618214931) (lf 991297) (lf 15033983072))))) (node (node (node (node (node (lf 1138823) (lf 16241279043) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 133605361361107) (lf 3293443)) (node (lf 96216999387275) (lf 133603213631667) (lf 14832853195) (lf 3162451)) (node (lf 119307280507029) (lf 1531963) (lf 1876195) (lf 15369109520)) (node (lf 1368227) (lf 5436416009) (lf 15570960560) (lf 16644333688))) (node (node (node (lf 11208302727) (lf 14630559834) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 14564368533) (lf 3522841)) (node (lf 7674638256168252850316) (lf 16443154581) (lf 105181121531399715726983244) (lf 3539297)) (node (lf 6107127819) (lf 95509714830349899516968988) (lf 127558852821158) (lf 123155503644696)) (node (lf 1368103) (lf 7181262859) (lf 2007157) (lf 138550143057966))) (node (node (node (lf 110512261243017) (lf 15705350250) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 14430036119) (lf 3440943)) (node (lf 14161436819) (lf 828762948696850582) (lf 9298167940976811278492) (lf 3506539)) (node (lf 121506840682645) (lf 1663171) (lf 59930565173323) (lf 117658213859356)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 2039929) (lf 117660227125306))) (node (node (node (lf 24740957921293) (lf 138555109113976) (lf 24740957921293) (lf 24740957921293)) (lf 106114751733905) (lf 136903762043033) (lf 3326269)) (node (lf 5838921751) (lf 106115288719513) (lf 123709890896033) (lf 3219847)) (node (lf 123705863938201) (lf 6912811079) (lf 15906726061) (lf 1335363)) (node (lf 15637815465) (lf 15101206733) (lf 8389501021) (lf 15369502784)))) (node (node (node (node (lf 1204363) (lf 16912449603) (lf 1204363) (lf 1204363)) (lf 8633859947400709554314) (lf 8929206034056162730178) (lf 3514795)) (node (lf 95667176464522) (lf 8929061901273753084066) (lf 14698569931) (lf 3490135)) (node (lf 119309428072601) (lf 1414163272302936090) (lf 1892455) (lf 136349106503696)) (node (lf 434217) (lf 15638012103) (lf 1666395641519816754) (lf 102266258800686))) (node (node (node (lf 11208417415) (lf 133055537627226) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 1761367) (lf 3440927)) (node (lf 5570207763) (lf 30239992635415) (lf 139103053766861) (lf 3408231)) (node (lf 102814874558603) (lf 106115221553312) (lf 13282196222757233557544) (lf 128653061865496)) (node (lf 56628003266567) (lf 129206375243915) (lf 136905641320661) (lf 117659958689846))) (node (node (node (lf 900812294652559497) (lf 16644874360) (lf 900812294652559497) (lf 900812294652559497)) (lf 11215908654132547092496) (lf 66526963769431) (lf 3244337)) (node (lf 86321931657363) (lf 31339772813337) (lf 1794263) (lf 3285391)) (node (lf 990879889489084564) (lf 1646787) (lf 1630361895557480490) (lf 15369207836)) (node (lf 1384489) (lf 8707854109071898132620) (lf 13872496542763149099064) (lf 15369453626))) (node (node (lf 112710479126669) (lf 7084346957107568115856) (lf 136904298930377) (lf 3547567)) (node (lf 118209782161559) (lf 136901614297241) (lf 63229100089443) (lf 3309953)) (node (lf 106113677861009) (lf 56630687883271) (lf 16980484301) (lf 14630469667)) (node (lf 1400875) (lf 15101206673) (lf 16980541660) (lf 136352327729216)))) (node (node (node (node (lf 1597587) (lf 14362124374) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 5973385299) (lf 3293449)) (node (lf 10035244958226898321416) (lf 3825639475) (lf 53332555817045) (lf 3440987)) (node (lf 7969822186296669536392) (lf 12550815898) (lf 1612345848116297766) (lf 10939990040)) (node (lf 1482915) (lf 15638012041) (lf 134706483716275) (lf 119858445107246))) (node (node (node (lf 13745036271623) (lf 15369764960) (lf 13745036271623) (lf 13745036271623)) (lf 1360113478899417102) (lf 1540279456911376406) (lf 3178789)) (node (lf 10403094675) (lf 1396146674501730326) (lf 139103322218701) (lf 3539303)) (node (lf 837755303000948874) (lf 106115221553312) (lf 136904835915977) (lf 10469269532)) (node (lf 127005338443943) (lf 1679437) (lf 139104933028053) (lf 126456051843126))) (node (node (node (lf 13624254603) (lf 133056342933606) (lf 13624254603) (lf 13624254603)) (lf 106114751783081) (lf 66526963769369) (lf 3506487)) (node (lf 954862087250813074) (lf 66524279136297) (lf 6510288977) (lf 3473779)) (node (lf 1812127759) (lf 1745097) (lf 129758144512202) (lf 136349911810076)) (node (lf 7046832169) (lf 183623811153934) (lf 136904835801273) (lf 136351925076026))) (node (node (lf 1171471) (lf 32439284424723) (lf 8265118743802991411352) (lf 3293509)) (node (lf 963853893275631750) (lf 106115288604825) (lf 133606435250403) (lf 95667175669776)) (node (lf 1008894837687255184) (lf 1035945575462789314) (lf 9298226494919463764140) (lf 1335397)) (node (lf 58827831894059) (lf 47834460741651) (lf 1024097) (lf 14630469699)))) (node (node (node (node (lf 1543626759) (lf 133055269191766) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 14832804051) (lf 3457297)) (node (lf 114909770817679) (lf 12148170901) (lf 51133398294557) (lf 3244381)) (node (lf 1946378259) (lf 35738222026781) (lf 128108608643239) (lf 105563317338136)) (node (lf 1482925) (lf 7181279307) (lf 134156727894194) (lf 126455514972206))) (node (node (node (lf 84122371432583) (lf 136354475212896) (lf 84122371432583) (lf 84122371432583)) (lf 96768768688294) (lf 14564384967) (lf 3309861)) (node (lf 12013723795) (lf 101717107859607) (lf 139103053652125) (lf 3342697)) (node (lf 981886983751221386) (lf 614467) (lf 15638012073) (lf 102265050841116)) (node (lf 100617059360903) (lf 14832738507) (lf 9298276040563618513076) (lf 138550679928886))) (node (node (node (lf 11476885643) (lf 136355146301546) (lf 11476885643) (lf 11476885643)) (lf 11879702673) (lf 123709622509769) (lf 3440955)) (node (lf 5838675991) (lf 106115288719541) (lf 15101304993) (lf 3252619)) (node (lf 19193315342) (lf 1876181) (lf 1941613) (lf 12215148598)) (node (lf 11342766217) (lf 5436448785) (lf 136904768684216) (lf 117660629778496))) (node (node (lf 3154255887) (lf 133602945179827) (lf 1558296054712647706) (lf 3457359)) (node (lf 1253401) (lf 7084382990303170461848) (lf 827491) (lf 13087408144)) (node (lf 8265006124671490523280) (lf 1646665) (lf 15638077617) (lf 15704809578)) (node (lf 96218878664843) (lf 63227757748243) (lf 794689) (lf 1597541))))) (node (node (node (node (node (lf 1204359) (lf 16241942642) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 133604958691475) (lf 3350935)) (node (lf 96216999387271) (lf 133602945163411) (lf 14832853147) (lf 3408215)) (node (lf 101715631349911) (lf 33539064487979) (lf 1908965) (lf 126453501706256)) (node (lf 1400995) (lf 7047159881) (lf 129757943038128) (lf 16912449571))) (node (node (node (lf 10134610055) (lf 15369715802) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 16443482325) (lf 3391773)) (node (lf 7674638256168252833928) (lf 1098979476296319124) (lf 105181121531399715324264476) (lf 3162467)) (node (lf 6107389979) (lf 1581121) (lf 127558852591782) (lf 10201374744)) (node (lf 30239724216359) (lf 58829979607051) (lf 68727597867123) (lf 102266795671606))) (node (node (node (lf 756688309946753158) (lf 16241279077) (lf 756688309946753158) (lf 756688309946753158)) (lf 26941189365777) (lf 972895731106496662) (lf 3457327)) (node (lf 7748434236364146507923) (lf 101167352037526) (lf 9298154428528259072156) (lf 3539307)) (node (lf 121506840682637) (lf 1728707) (lf 1630362445917470794) (lf 119857237147676)) (node (lf 8486322024707362447522) (lf 15906611405) (lf 66528305946681) (lf 119859250413626))) (node (node (lf 9887797121271134789642) (lf 12953460905) (lf 136904298930389) (lf 3350935)) (node (lf 100615582834835) (lf 136902151184567) (lf 123709622460577) (lf 3416479)) (node (lf 106113677893777) (lf 6912925767) (lf 139104127639757) (lf 1597603)) (node (lf 12416524425) (lf 14027432081) (lf 139104664527069) (lf 126456722931776)))) (node (node (node (node (lf 1335435) (lf 16913031292) (lf 1335435) (lf 1335435)) (lf 8633913990596238000266) (lf 8043744303020015894674) (lf 3547567)) (node (lf 95667176464518) (lf 8929043885775664726162) (lf 14698504347) (lf 3539287)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 57731273252903) (lf 138548129792016)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 1666395641519685682) (lf 105564793733166))) (node (node (node (lf 13355901063) (lf 136354072559706) (lf 13355901063) (lf 13355901063)) (lf 25841409253391) (lf 48934106587207) (lf 3473695)) (node (lf 5570453523) (lf 11437233557518980268054) (lf 139103053766813) (lf 3424615)) (node (lf 120407060603019) (lf 12953518256) (lf 16712016103) (lf 133051108442136)) (node (lf 56628540137479) (lf 981896882577490058) (lf 136905641320629) (lf 119858981978166))) (node (node (node (lf 80396297311661228071944203) (lf 16912449637) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 106114751783085) (lf 53332287348761) (lf 3408183)) (node (lf 99516339658901) (lf 35737953558553) (lf 15034171606) (lf 3482023)) (node (lf 990879889489084556) (lf 1679555) (lf 130307900334283) (lf 126454307012636)) (node (lf 2751782921) (lf 5436432455) (lf 136905641238745) (lf 126456320278586))) (node (node (lf 918820095555379338) (lf 1466419) (lf 123709622395033) (lf 3178821)) (node (lf 118209782145171) (lf 106115288703129) (lf 106993846205060452603936802) (lf 83572547584016)) (node (lf 123705863905425) (lf 98531217821732469624815622) (lf 16980484269) (lf 14631067738)) (node (lf 32438747504683) (lf 1008921229187940496) (lf 16980476124) (lf 138551351017536)))) (node (node (node (node (lf 873787397950750854) (lf 15369683030) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094009387) (lf 6241820755) (lf 3457291)) (node (lf 10035389073414974177288) (lf 4094074931) (lf 53332555817037) (lf 3473755)) (node (lf 7969822190145161576584) (lf 12550750362) (lf 1612345848116068390) (lf 95667712540696)) (node (lf 1417385) (lf 8560262142083443769480) (lf 134706483585203) (lf 123156980039726))) (node (node (node (lf 22541666230281) (lf 126458870415456) (lf 22541666230281) (lf 22541666230281)) (lf 1360113478899384334) (lf 1540278906820018198) (lf 3195173)) (node (lf 12013707411) (lf 1396146124410372118) (lf 123709890863261) (lf 3178857)) (node (lf 981870491076804746) (lf 106115221553312) (lf 136904835915945) (lf 10940022812)) (node (lf 100616656707719) (lf 7315497035) (lf 139104933028021) (lf 128655075131446))) (node (node (node (lf 10403045515) (lf 136354877866086) (lf 10403045515) (lf 10403045515)) (lf 11879702697) (lf 103972048137830297449857048) (lf 3522871)) (node (lf 954862087519248530) (lf 66524279136281) (lf 1585320401323098192) (lf 3506547)) (node (lf 157231907782670) (lf 1876169) (lf 129758144512170) (lf 138548935098396)) (node (lf 7046897705) (lf 183623811121166) (lf 136905574121688) (lf 138550948364346))) (node (node (lf 25839664226311) (lf 63225878470707) (lf 9150593986187708924056) (lf 3342661)) (node (lf 963870386017198226) (lf 136902151184553) (lf 8634112179769926238370) (lf 100065222246416)) (node (lf 1008911880453062808) (lf 963880284776317062) (lf 15906709713) (lf 1876131)) (node (lf 58827026554891) (lf 63228026200147) (lf 1024065) (lf 14631329882)))) (node (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 16443416787) (lf 3522833)) (node (lf 114909770817677) (lf 16443154611) (lf 51133398229021) (lf 3318163)) (node (lf 3959660571) (lf 33539064504349) (lf 128108608413863) (lf 13087473688)) (node (lf 1876141) (lf 58829979623499) (lf 134156727763122) (lf 128654538260526))) (node (node (node (lf 92919001391241) (lf 138553498501216) (lf 92919001391241) (lf 92919001391241)) (lf 96768768688270) (lf 14564384919) (lf 3326245)) (node (lf 14161207443) (lf 100617327796375) (lf 9298167940976811344076) (lf 3391851)) (node (lf 1286173) (lf 680003) (lf 136904835670185) (lf 105563585773596)) (node (lf 127005875364007) (lf 15906480331) (lf 9150688575524852891828) (lf 105565599039546))) (node (node (node (lf 13624369291) (lf 138554169589866) (lf 13624369291) (lf 13624369291)) (lf 106114751766673) (lf 136904298930391) (lf 3473723)) (node (lf 47832447000599) (lf 101717107974297) (lf 15101272273) (lf 3424633)) (node (lf 157231907782670) (lf 1026937276964864194) (lf 13429788191944442740780) (lf 12483584058)) (node (lf 15637749927) (lf 5436416017) (lf 1121530463204868280) (lf 119859653066816))) (node (node (lf 122891) (lf 133603213615283) (lf 1558296054712582170) (lf 3490127)) (node (lf 10330573011789929414664) (lf 9150449853405433594024) (lf 860261) (lf 117657408552976)) (node (lf 352291) (lf 7047028807) (lf 15839592656) (lf 16241279011)) (node (lf 129204361732267) (lf 63228026183699) (lf 1729450434685042752) (lf 1876163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18a2433c38f06bd 0x1b8432246298dd2 0x562435c6af10d3 0x164044486d824e) (w 0x19ae307866a90df 0xd7a36fc6e10dbd 0x1ba432c446388c6 0x1ba630586b08cb3)) (q (w 0x18ca438c1db0585 0x6ac11946338c1e 0x21d608d831690e7 0x18ba43bc2850625) (w 0xb0a43cc6470d9e 0xd242aa487b81b2 0x49c0ad487d868a 0x22060fa823490ff))) (q (q (w 0x220e0c48289002d 0xde2442c2a30b85 0x94c2c048878712 0x8fc02d85589113) (w 0x222e0ff82530aca 0x572446c87902b5 0xa6c145488f81b6 0x224e11185ea9123)) (q (w 0x1f8232cc6590cd1 0x15fa44ac16302ca 0x11942ee48978ac2 0x226e2d5859e9133) (w 0x68a44ec5610aa9 0x14e42eb489f85de 0x228e367867c9143 0x192433fc6a30cfd)))) (q (q (q (w 0x18263048650914b 0x18ac453c6e70cb5 0x1efc2fe87c89153 0x22b62fb883e9157) (w 0x22be41185fd0fbd 0x1dbe3fb876f002d 0x22c63c4880f002d 0x1d8e3ed8763002d)) (q (w 0x1dce3b987fb002d 0x1d7e3e1875f002d 0x18fc1a586070ced 0x12d4258835e9167) (w 0x17bc1138332916b 0x227e17a889e916f 0x8f222dc45b08c5 0x182c3234463837e))) (q (q (w 0x22ee28585ea9173 0x3409c48bd8a12 0x1ddc00b41398276 0x1a4437286708277) (w 0x14042a346918696 0x183432a477789fa 0x230631882b5117f 0x230e284850b0bd1)) (q (w 0x18b4344c6e10d11 0x18b2463c435118b 0x22fc15b48c98c12 0x233613b88cb8c62) (w 0x5a467c60f0d1d 0x192a3aec7ab0eba 0x1a3c11b864b8c1e 0x234e344867a91a3))))) (q (q (q (q (w 0x207a46ac24f0665 0x235e3ee87ad05a2 0x18c246cc4ad06bd 0x11942ed460d8c1a) (w 0x1f84168883c8c63 0x231c0ab48db8f62 0x205c3b581a291bb 0x237e337834a8ed7)) (q (w 0x23860c381890625 0x227e47088bd113d 0x1e2642887890345 0x238617782f5113e) (w 0x181e0c786070c7d 0x176a31fc0570485 0x239623888e38b56 0x239e197821f0625))) (q (q (w 0x23a618a805d0625 0xcba475c2070ab1 0x229c32748ed84b6 0x23c62d5859c91df) (w 0x1a4a479c4f50aad 0x23de34388f58dce 0x23e62fb85f30fd9 0x1e9247dc52f10b1)) (q (w 0x228c31748fd84b6 0x2062480c3d711ff 0x17cc41e49038a5e 0x15b42c149058bea) (w 0x1f842fc87ec920f 0x17f42fd883c9213 0x14cc29349099212 0x233c21a490b836a)))) (q (q (q (w 0x17e43dd48cf8cae 0x1ba4345490d8f62 0x19464348650921f 0xcc2434c2610665) (w 0x24040ae491182e2 0x182c317815c9227 0x231c0ae46478c8e 0x245e370867a922b)) (q (w 0x246642a83f91051 0x246e1a183490a51 0x18fe102863f062d 0x24763ad8791002d) (w 0x208a48fc29d01ad 0x215a490c7490242 0x166a491c8370bf2 0x8da492c5050a16))) (q (q (w 0x221c2c249278c8e 0x24a62b8857e910f 0x15020e4c1850391 0x24ae2c185810722) (w 0x24b60d882550481 0x1762497c27b0625 0xb0a498c5070a16 0x1612499c0e70506)) (q (w 0x13ea49ac38f0726 0x24de008805f0ab2 0x1d2441f84a11045 0xc8c0fa830c9273) (w 0x65c0ce83009277 0x24fe37086d2927b 0x16142c083c50ae9 0x9b24a0c19b03d2)))))) (q (q (q (q (q (w 0x76c0e3426d83c2 0x2516373864e9287 0x15d24a3c26f0625 0xa6c18a49498a12) (w 0x196632c830a9297 0x18024a6c6510471 0xc31a894f8dc6 0x7c40fb8951831e)) (q (w 0x255637386d092a7 0x255e36886e70d59 0x180630186010005 0x190a301c21f041d) (w 0x196e32d89598dce 0xb4616782d10e61 0xcba0e3c185038d 0x7d43d1495b84ce))) (q (q (w 0x183c331495d8faa 0x198e0d585188c1f 0x13e60c5850509f1 0x1f22305c60b0ca5) (w 0x257e13782770632 0x258602e805f0ab5 0x16e02c805b0ab5 0x16324b1c5610aad)) (q (w 0x16942f649658b4a 0x25a62b085e892cf 0x17b246cc4ab11b1 0x2564368496b853e) (w 0x25b636786c28da3 0x76411f496f8cbe 0x182e30586b092e3 0x152a4b9c2770615)))) (q (q (q (w 0x1b9c35f497583ea 0x10424bcc64f12ef 0xb8c197497b883e 0x1b4c37086c092fb) (w 0x25fe2c585470da7 0x1afa4c0c5310afd 0x109c2f746bf92b2 0x19bc371868492b3)) (q (w 0x260e16b87ec8d0b 0x1aba4c2c5ef0fdd 0x196c18749878dc2 0x2626210835e8cb7) (w 0x262e3f384ed0a31 0x16942d385d70fd9 0x160c0f28540931b 0x1944119498f8afe))) (q (q (w 0x2646236835e8ca3 0x1a4a4c9c38b06bd 0x65c1814945928a 0x177415185c0932b) (w 0xc543df49978bae 0x145c30582b49333 0x266e14d82fc8c17 0x7224cec1e50bb9)) (q (w 0xb244cfc2c303b6 0x1c7c38a80169343 0xc4a7866e8e2b 0xe401a866f8696) (w 0x40408180cb0192 0x9c413a8950929f 0x6460c880169347 0xccc19881e10601))))) (q (q (q (q (w 0x269e1f4835e934b 0x17624d4c2850591 0xa1418c49ab8a56 0x26be1718330935b) (w 0x17a2459c8b3031d 0x194415b49b18846 0x13de28284f69367 0x10e0cd804306bd)) (q (w 0x26d62fa85fd0fdd 0x130e26183590989 0x166a262c2850629 0x12a42f649b7884e) (w 0x175c0f485da9373 0x26f62f687a49377 0x26fe1e183c90145 0x168a4e0c0dd02b1))) (q (q (w 0x1b9c31549c3850a 0xc2c454815a938b 0xdc16d8102938f 0x11f44a282b2806f) (w 0x19ba16dc3f904ee 0x149a4a2c39b0746 0xc324e4c3910712 0x272e08f89c11152)) (q (w 0x273615988c902b9 0x273e14f85970b7d 0x16022bac3c70ae9 0x14bc2c249d184ce) (w 0x27560b1833093a7 0x21b4349c9c50d25 0x19ba4e2c12708fe 0xd7a337c3fb07e6)))) (q (q (q (w 0x1612234c46f08d2 0x119c4c8446f8a56 0x269e1f289a69323 0x275e1d0812108fd) (w 0x16142bf82270ae9 0x1b0c367869693b3 0xe842a6847b0d87 0x16042b8835e93b7)) (q (w 0xa7c18949dd926a 0x278608f815893bf 0x270406e844f118d 0x294011804a93c7) (w 0x25c41214023814e 0x162c35186d692e3 0xa142ce49e58d32 0x27a62b281a293cf))) (q (q (w 0xacc45fc8bf0d19 0xf5447f815c93d7 0x27be1ed858493db 0x564464c8c90565) (w 0x27ce2b087a493e3 0x176c4dd829b13d1 0x27de2f989f293eb 0x10cc4fcc8c502b9)) (q (w 0x27ce2fa89f293f7 0x394463c8c702b1 0x26b610489ac93fb 0x6e44ffc5330a49) (w 0x280e0ec81c89403 0x27d44c889f30f2d 0x27dc3d185ad0b3e 0xd643c8879b0eb6))))))) (q (q (q (q (q (q (w 0x6dc17482c693e7 0x19de33b834a93eb 0x27a2502c4eb0ab5 0x15dc2eb49e99376) (w 0x1a36351868c940f 0x195a504c4a10e71 0xc8c18546578cda 0x10d4367868a9417)) (q (w 0x283e1658334941b 0x1772508c657056d 0xb40e44a1385d6 0x1ac250ac2c10586) (w 0x158c1af46b1941a 0x1e6c3c889f3141b 0x285e1b3843093e7 0x10ca50cc0e502b1))) (q (q (w 0xbc44f44a1b8d12 0x17dc3d1878f0bb6 0xd7c20d841f13ee 0x1d6c2b085630f4a) (w 0x27a64f987910f36 0x27ce294802f0591 0x14dc29281db0bb9 0x16bc13e859c943b)) (q (w 0x19ce339834a943f 0xdda510c0e50565 0x288e29185250062 0x17a2512c52f0bad) (w 0xe642ac4a278b56 0x49c1874a2983da 0x28b617682c69457 0x144a517c07b0de9)))) (q (q (q (w 0x37438b4a3189d6 0x28ce2248471086a 0xd2a51ac12708fd 0xa7c2e146758cea) (w 0x14b251bc59b0b46 0x746289851903a2 0x1e9251cc5ab0bd5 0x1e5c4f48a390bea)) (q (w 0x28f627083309477 0x68c2d782f10bb6 0x17dc3c74a3f84c2 0x15fc2c1853b147e) (w 0x28e43d28a3b07ca 0x1e441af89e90eb6 0x17e43d14a3b8f36 0x28ec4c789a70f2e))) (q (q (w 0x28ee3cd879113d2 0x19f4367862f02b5 0x290603d83d70cfb 0x1a62342c6850695) (w 0x138c19946998d46 0x28fc521c5830d47 0x1e5c3c789911376 0x1e6c3ad85f50bee)) (q (w 0x1d6e2d683590f22 0x16b43ad85eb0f49 0xeba3adca3b13d2 0x28fe2ab855500c2) (w 0x17a2357c9170d5d 0x29162d889178962 0x17cc2fc87a50f2e 0x27a451d875b0f46))))) (q (q (q (q (w 0x28ee45a85e88eb7 0x1843c884c9075d 0x14bc5114a4786b2 0x17bc51b84cb1493) (w 0x1e6c523835f077a 0x14bc2bf4a478f22 0x1e8c2d587a49497 0x291c3cb85f90bea)) (q (w 0x13d4479859b0aaa 0x17ba3adc9e90eb6 0x1ec0ad4a47916a 0xb0c01682c0949b) (w 0xfb451783d6949f 0xb9c2ed4a5187b6 0x13e61a484f894a7 0x13da48fc0b7123d))) (q (q (w 0x62414844f78316 0x7160c281c48523 0x16fa207c347081d 0x142c2e045bf8a16) (w 0x13ee0c584fa8b83 0xdd21bdc34306f5 0xd0c1bb43758686 0xa3e0c4828e86ef)) (q (w 0x82a209c3470825 0x61c107420b830e 0x8360c3820c841f 0x10321d7c345075d) (w 0xd1c208440d868e 0x72e0c281ca8823 0x16f21bcc34306f1 0x62414645bd8a16)))) (q (q (q (w 0xa2e0c4828a851b 0x170a442c50b1109 0x61c10845c38a16 0xec61a283b08423) (w 0x15021d9c3450765 0x62444845418a0e 0x250e0c289429123 0x180a4bdc34712f5)) (q (w 0x142c4e74603830e 0x7e60bf81f8939f 0x14b21b7c33b06dd 0x140c2d444ff89fe) (w 0x14b6280855e8a07 0x13c2200c33f0801 0x60c27744f18306 0x60e0c184f289df))) (q (q (w 0x24da279c0eb13e9 0x5fc4a9455f8316 0x24de19e89448b53 0x221a337c33f0cdd) (w 0x181400148878686 0x181630880208007 0x13a010c6130041 0x1884058404f8c2e)) (q (w 0x184631a818e8163 0x63a309c637031d 0x18ec0c746178c72 0x63e31e818e8c43) (w 0x17fa1a5c6710695 0x1bb42ff46358dd6 0x189e37386268bff 0x1812311c6e10c45)))))) (q (q (q (q (q (w 0x1b8405846058dc2 0x1876367861c8163 0x187a027c6cf009d 0x19b4312461f8cda) (w 0x8633680208c4b 0x19e231bc6e30d4d 0x1b9430946398dc6 0xd2e372834a8c27)) (q (w 0x19ca30bc6dd0c2d 0x1b34310463b8dba 0x185634f86148c43 0x19d2001c69f0005) (w 0x199c30d463d8d3e 0x190633386408c37 0x5a332c6670cc9 0x65400b4185830a))) (q (q (w 0x62e0c58016832b 0x5a0c3c187002d 0x64c00b41898312 0x199e3b280168327) (w 0x5a336c775002d 0x1e0400b46718ef2 0x19d639b80168ce7 0x5a33cc785002d)) (q (w 0x1bcc00b469f8efa 0x2600481a2802f 0x68a007c00f0345 0x1d9c0d140138026) (w 0x13c61a084f08347 0x60a277c34109dd 0x13f427841838682 0x13be27e84ee8683)))) (q (q (q (w 0x4ea0c1c4fd0305 0xd2427b413b8ffe 0x13ee28284fa89e3 0x62a27ec41f139d) (w 0xce4333418b8692 0x199e3fe866c8673 0x19c20d1c7ff0345 0x201c339466d9002)) (q (w 0x19ce3a186748ce3 0x1a7a33ac80b0cf1 0x1bf400b46799006 0x157e02e855e802f) (w 0x10dc34fc90f0a25 0x1e2c1b384eb01be 0xbe41738a3f0e2e 0x1e3c2eb85db0a56))) (q (q (w 0xfc42f985f70f46 0x100c3c984050836 0x107c51d87a50f3a 0x1e444f4875b06be) (w 0x5541ec46a78f36 0x4a0aac481086e 0x155c2ce821f0b5e 0x1a2c374851309d6)) (q (w 0xb243c580e5086e 0x15fc29581e50392 0xd9c1f28583131e 0x103c00380bf018a) (w 0x27a43cd84cb0f26 0xd643ce875b07e2 0x2212353c4c90d4e 0x71416185d10bde))))) (q (q (q (q (w 0xddc2ce852903be 0x103c00380bf018a 0x288c1d78359077a 0x155403084cb0992) (w 0x1d6c35384f511e6 0xc2a353c79113d2 0xb9c3c546cd914e 0x1b760918a0a8d9f)) (q (w 0x622370c2bb1121 0x1202371c00f0012 0x1b9e09386e58742 0x2732375c3c70b05) (w 0xe844e246ed80f6 0x103c062859c8de7 0x1cde2b685ee8dfb 0x8323adc5d1065d))) (q (q (w 0x2fc4d0476580ba 0x4dc18a4767800e 0x1de606183148eeb 0x1ec3bec69302b5) (w 0x1e160d282c68f03 0x3743fec07b02b9 0x1b36366862a8fff 0x2862442c8d307b1)) (q (w 0x15b44c748d38242 0x251620e89b6921f 0x254e2ce841f0b45 0x124c25b89d70e71) (w 0x1e8a4dbc4c90f2a 0x16c42d687a50be6 0x26f62f989bc939f 0x10dc3c780e50d9d)))) (q (q (q (w 0x19ec3d286890bee 0x176c5038a51122e 0x39437646cf939e 0xb9c0b9878b0dea) (w 0x15bc37146ed8596 0x1e3c2fb87a5122e 0xa6c36784e90dda 0x26f43d189bb0bb6)) (q (w 0x166c1f884070836 0x25144a9826f139e 0x1e4427b879b06be 0x1e74265879306ce) (w 0x9ac51744078d4e 0x160c3c786cf87b2 0x1e9434b85f71146 0x1e441e388b5136e))) (q (q (w 0x13243ca83a10f36 0x1e4c1b386a70f3e 0x101c1f2879d0996 0x17144878a368ddb) (w 0xf624dbc3590f36 0x1ec09089bd8cfa 0x5cc0b586f50e72 0x161445186ce93d3)) (q (w 0x13a451985cf0d16 0x1e942fb878f13d2 0x166c4db87a30b56 0x1e541d0879109ee) (w 0xd9c353879f0992 0xf943ce84cb0f26 0x120227bc6ed080e 0x394093843711ee)))))))) (q (q (q (q (q (q (q (w 0x1d9c3bc878b0f1a 0x13dc1f8840f018a 0xe841b3840706b2 0x132c26487930f2a) (w 0x101e353879f0f3a 0x15fc2c282271291 0x1b3e349848089ef 0xf52376c5ad1449)) (q (w 0x1d9e1ed83ed145e 0x17b23bcc4a113ad 0x2fc207478b8b62 0x1e360e182c6817f) (w 0x24724dbc2cb0661 0x27d600780130012 0x1ec363863302b9 0x149a517c5471417))) (q (q (w 0xd8c3374a33834a 0x10cc21a808100fe 0x16ac2f64a5182ba 0x19f633e83d494ab) (w 0x12d42f74a5780f6 0x296e09089c094b3 0x5c40b587170e72 0x276629789d894bb)) (q (w 0x286e31684531435 0xb0252fc2cb065d 0x1bb43d14a6183b2 0x108425887a50be6) (w 0x299623386ec94c7 0x17b2533c5f30f46 0x299c3d289cf14c6 0x101c3c8879b06be)))) (q (q (q (w 0x17cc4ec87a2939f 0x1e6c3c888b50f4a 0x273c1f284070d4e 0x17cc39b87a494c7) (w 0x2942533ca63139e 0x1124238871701ba 0x18cc3448a5d09d2 0x17dc36386c10f1e)) (q (w 0x15b427587a50a8e 0x14bc2bf8a230aba 0x1e541d08a670f46 0x1e4426584c90f26) (w 0x1a9c3cf87590f32 0x273c1f283b5080e 0xffc49b46a794c6 0x11ec34c86b287ff))) (q (q (w 0x1d661d083670a26 0x1e6c17882f713e9 0x273e349847c8f33 0x5c438b81211382) (w 0x283e1228a0e94a3 0x532531c5650b05 0x4842f687390856 0x23140ab4a678236)) (q (w 0x27c613b89f094d3 0x297450dc0dd1435 0x29760b8871707f2 0x24da535c0290309) (w 0x16942c54a6d86c6 0x18f435d4a6f89d6 0x114c06e89fa94e3 0x29d606e843294e7))))) (q (q (q (q (w 0x1a2a3b3c8a30ecd 0x13b4218854712da 0x29de1fc83a106ce 0x23761b3807b11b9) (w 0x1bd452687670c5d 0x47c526476787da 0x1b7630786dc94f3 0x11f253dc5650b01)) (q (w 0x275a53ec1210942 0x24fc34a4a7f91ea 0x27964f2847a9503 0x10024fac79b13e9) (w 0x12f41af44018d0a 0x181c36546858976 0x26c621089b08d97 0x2a0e1b885310a45))) (q (q (w 0xcca542c29f0629 0x14cc2bf4a8784d6 0x2a2e1b885229513 0x2a361c683890afd) (w 0x2a3e2c183910b01 0x28da548c26b0b09 0x741ec4a9389ea 0x155200ec369086a)) (q (w 0x100c2cd4a9589ea 0x9ac19b4a978b62 0x2a662d9859c866f 0xec254dc3d102bd) (w 0xea42aa4a9d877e 0x15842f743a98ac6 0x14a41c68524953f 0x2a541de8a3e871b)))) (q (q (q (w 0xe4c44b4aa189ea 0x4b418b4aa3871e 0xd02553c209154b 0x80c18b4aa98c6e) (w 0x18ac47a8a7c9557 0x28fc29884f8955b 0xb02557c561112e 0x2cc06b4ab1850a)) (q (w 0xf52059c1170232 0xb9c1974ab391fe 0x148c01881c4956b 0x14e41af4ab78a4a) (w 0x118422c835e9573 0x2a2e29a8a8a9577 0xe2e291838b1445 0x2af6239846b06bd))) (q (q (w 0x265a55fc2f90669 0xf0c4334ac1884e 0x14e44cb48678842 0x158c2bf4ac386aa) (w 0x2b1e2b485ee958b 0x17ba564c2f90bb9 0x16dc2f64acb8ae6 0x2b3e2b385ee959b)) (q (w 0x2b4618b80c1051d 0xe444cb4ad38626 0xa0c1644ad586aa 0x107c28f844695af) (w 0x3b42ee85db058e 0xb842ed4ad985da 0x16040f085dc95b7 0x27d256ec5610a76)))))) (q (q (q (q (q (w 0x25a410f8adf8b6e 0x155c1dd83bd0b06 0x158456e8555147e 0x269c44b49698f22) (w 0x2b8656689f4947f 0x148a1fbc3f707fd 0xfe450b43ff887a 0x2b164d38ac495c7)) (q (w 0x2b6a572c3db0b05 0x80c1894adb8b5e 0x2ada574c28515cf 0x23645134aeb943a) (w 0x2bbe06d815895db 0x54a3c6c0eb0f19 0x9fc2cf4af1844a 0x1ba42894af38b5e))) (q (q (w 0x17aa57ac68b09d6 0x15842f54af78ade 0xd7c2b68a2695f3 0x166a57dc40511b2) (w 0xa1450a46fd8dfa 0x2bfe195858695fb 0x144a580c2230415 0x16e42ed4b0389da)) (q (w 0x14ec29781c8960b 0x2c262da835e960f 0x160a585c5690bd5 0x2c3e2b28b0d84c6) (w 0x2bae2ee82ed15d5 0x572588c3550981 0xb9c1984b1381ca 0x26261de8988962b)))) (q (q (q (w 0x2c5e20185ad0b35 0x158455189b106bd 0x2c6629989d09363 0x2baa58dc69302bd) (w 0x1a3436b4aeb8a5e 0x2c7e2b789f4963b 0x2c8629b82fb0bb9 0x10c2591c3f90865)) (q (w 0x220c18a4b2587f2 0x3741fc89fa964f 0x11ec47b843693f7 0x2cae06f82b49653) (w 0x17b2596c26f0581 0x99c5704b2f8b9e 0x2cbc2bf85850ade 0xd7c1e385ea95c3))) (q (q (w 0x1e6c3c883930b9e 0x1e642ec4b2f8842 0x2cbc2bf85e70ade 0x1e8c2fe878f15c2) (w 0x2b862fa87a50bf2 0x2cbe2f6856d1611 0x1e6c3c885390bde 0x177e2db85de9663)) (q (w 0x15bc133879913ea 0x2b7a599c57f0b0a 0x160c56fc5eb04c2 0x2cde3cc832e966b) (w 0x14ec59a856f0af2 0x1e3c5708b339666 0x1e942fc87a30bfa 0x36c4e24ae18bea))))) (q (q (q (q (w 0x1e6421185d8966b 0x17bc2b6856f06be 0x1e441c788671662 0x1e8c2fe878f0f36) (w 0x2b842fa87a50bf2 0x17ac213835e9673 0xe442bb8b310786 0x17aa598c79b0f22)) (q (w 0x274456f4b3b8b6e 0x15bc59b49d18b02 0x274659889d10af6 0x1e8c2fe878f15c2) (w 0x1e5c2fa87a50bf2 0x27d42db85d895bf 0x2b8613082670f32 0x2cc62f488670bad))) (q (q (w 0x1e7a528c3f914a1 0x117c2b1879314ee 0x1e6c3c884491322 0x2cde2ae85f30f46) (w 0x273259ec5670bd1 0x179c2eb4b3f81b6 0x2d0e2d985ec9683 0x1b125a2c5b30bd5)) (q (w 0x1df43bc4b478cfe 0x1df44eb4b498242 0x1e7c03d877d8242 0x12c42f74b4b8dea) (w 0x2d3e19585dc969b 0x29460b58a510e71 0x244a5a8c52f0a45 0x2d5606e8b5386ce)))) (q (q (q (w 0xcc25abc2f70bb9 0xe2c3ce4b598baa 0x15fc5628b3709f6 0x137c2fb878f16b2) (w 0x119c3c8879b1322 0x132c23686a70f42 0x15fa59bcadf09c2 0x2d662b685e90b9e)) (q (w 0x1e444c88b370f4a 0x2b7c26f84d90f36 0x17bc2bc8332966f 0x17b4151833096b7) (w 0x2d6c2c2826713ea 0x17ec3d2878f116e 0x137c59b87a30be6 0x2b7e56f84d909c2))) (q (q (w 0x1e542648b390f2d 0x1ec5aa4adf95be 0x2afc37a8717166f 0x13a41ed857d07da) (w 0x294259cc52f0f3a 0x1e8459c816b1412 0x2b7c2978539080e 0x132c3c985f70f1e)) (q (w 0x17d43cb84c90f2a 0x98435185849413 0x1e62528c5dd0f32 0x282426e833110d2) (w 0x17dc3cb878f14a2 0x282656f87a50bea 0x5524e8c9d11665 0x1acc33f868d0d32))))))) (q (q (q (q (q (q (w 0x1e7c1d084ed0a26 0xd9c3d0896907f2 0x14e43ce840709f2 0x132c3c9852b0a5e) (w 0x17f43cb84c90f2a 0x2b7c50489d10f1e 0x15fc0f08b1e82ab 0x16d42db89a70b0a)) (q (w 0x1e5c0aa85d70bba 0x28244e8878f0bfa 0x55656f879b0f22 0x101e274857d0665) (w 0x1a9c46e85310f39 0x1e8406e84530242 0x297438b86f50e72 0x1e3c0b8817302d6))) (q (q (w 0x1e5426587930bf6 0x1e8c2fc87970992 0xa8c2f5471782aa 0x9842bc89f512d3) (w 0x22d429e83330662 0x1e6c3c88717080e 0x1e942fc879715be 0x1e8c2fd878f0be6)) (q (w 0x299c3b3440782aa 0x1e6c3c884e9134e 0x27dc3cf83a115be 0x1e542f987a50bde) (w 0x1e8c2fc87970992 0x94293471782aa 0x1a9c1cb879d008e 0x1e841b0836704ce)))) (q (q (q (w 0x5cc52e89e90b0a 0xe8438b84e302e2 0x2b7c2f789f70f3e 0x17ec3c785f30f4a) (w 0x13243ca84cb0f26 0x5543d185f90f2e 0x1e044eb4717880e 0x2a445a587388ecf)) (q (w 0x124c26d84b9112e 0x13243ca84070e2e 0x17ec3cb87a50f1e 0x5543d185f90be6) (w 0x101e122832e82ab 0x176438bc4230b81 0x1e060c185128e73 0xc5a3c8c1ed0a91))) (q (q (w 0x7b411a4795840a 0x1e7627a855a8f37 0x1e7e1fd83f314d9 0xd7a3d0c3a108fd) (w 0x14b2259c4b70966 0xf9c48343b98772 0x4c007875c896f 0x4c418b47a38f66)) (q (w 0x1e8e00487a28f4b 0x241e211841b0b35 0x8fa043c0870481 0x81c18b49d184ba) (w 0x27de129823e93d3 0x180e12086030485 0x264248ac0dd1229 0x902504c467158a))))) (q (q (q (q (w 0x6d42924a5184ba 0x2fe20d80be94bb 0x2b8a20dc3a10a99 0xc4a442c367110a) (w 0xefc1d74a6784fe 0x1e8a536c55b0aae 0xbd419a47a38f66 0xbbc19847b384ca)) (q (w 0x2c7e12f833295bf 0x8a599c2890629 0x8e05381eb072a 0x72a053c2270bdd) (w 0xe4c1af41eb83be 0x9fc2d7859c9673 0x2d560da823c9697 0x2d6e18b80c10625))) (q (q (w 0x1e8a5aec3c7131d 0x56a5afc2ef05ea 0x11943924b618242 0x14a246dc2cf11b6) (w 0x261c28a4b63834a 0x2b0656085d696cb 0x162a5b3c55d0a91 0xa7c147495792ae)) (q (w 0x65c129892a96d3 0x2db6325823496d7 0x6225b7c3bb07dd 0xa7c1454b71817a) (w 0x168a5b9c5a30b36 0x6fc16344098812 0x61c0c2824296eb 0x2de6111858096ef)))) (q (q (q (w 0x7120bec25b02f9 0x2dee291852903be 0x155246dc8db0f61 0x152a580c55b1602) (w 0xf1c2604b7d8d7e 0x163a5bfc5ed0bd6 0x24c44264b8184ee 0x2e1613b82b09707)) (q (w 0xcba5c3c29f0bd5 0xac2944b8984c2 0x173c2f44b8b8052 0x7bc0f98950971b) (w 0x2cb60d28b2c971f 0x14925c8c1ab106d 0xf6c2374b938a5e 0x283649a8a0c88df))) (q (q (w 0x1bf25cac51f0391 0x254248bc5ab122e 0x279a4a8c06300ca 0x14e42bf4b978b56) (w 0x68459c85d89733 0x17aa59cc28b1122 0x120c2f64b9b8ace 0x2e6c1a38abb0dfa)) (q (w 0x2e6e48385ab0b36 0x16ac5cd85090bd5 0x141c58586e29737 0x176c4dd85d70536) (w 0x166c1a380c51736 0x156a5cdc5ab0b3a 0x8e21dfc557077e 0xd9c1eb4b9d8c8e)))))) (q (q (q (q (q (w 0x2e865c887b0973f 0x24525d1c3170515 0x3942194ba586ce 0x2ea60f085d8974f) (w 0x1b8c1af853f126a 0x156c5a582030a12 0xea42468b390aaa 0xd1c48384390dfa)) (q (w 0x12362ce859b018a 0x273259cc5650aad 0x18cc0ad4bab81ca 0x2ebe1018b38975b) (w 0x224414d85070dc6 0x12342ed89bb0bae 0x16742cd80c5068e 0x3c0048670891b))) (q (q (w 0x93c0044bb19092 0x243af4bb384aa 0x8f25dac7cd001e 0x3c0048187030a) (w 0x15c5354bb78346 0x2ed2535c23f047a 0x2d6c5354bb58026 0x2ede0098bb694d7)) (q (w 0x7ec535ca6b062d 0x122420e84129773 0x17ac21385be9777 0x4c3b14bbd8bde) (w 0x2efe3f28009001e 0x16042c283c51291 0xa6c15c82fe9783 0xe341bb42ff83b6)))) (q (q (q (w 0x1f9c1b387dc9787 0x2f1e061859e978b 0x2f260f081db0479 0x103a5e5c3610a51) (w 0x25642df4bcd883a 0x90c0ff860292b3 0x2dae2b78b6a979f 0xc5a5e8c5690aad)) (q (w 0xa6c1894bd383f6 0x16f64ac85bc97ab 0x126624c849b0ead 0xfba4acc1850591) (w 0x269c2c24bd786b2 0x2f6e2b0858097b3 0xf521e9c3a107a5 0xd841ec4bdd8742))) (q (q (w 0x6f60de82c897bf 0x2f8617882f70011 0x2f8e4a5828f0629 0x12643a384a31061) (w 0x128e1f0870c8933 0x19ba5f2c21f062d 0x9025f3c3a30736 0x81c5364be983b6)) (q (w 0x2fb65ea833097d7 0xcd224cc4991271 0x2f1c599493985ee 0x12262448bcc9667) (w 0x2f1e26484cb081d 0x2f36013802d0481 0xb1c1608b7196e2 0x2d365a689a697df))))) (q (q (q (q (w 0xf0c45a88d90981 0x224c5f8c4270d0a 0x2ce2449c2230bde 0x18540c74b3983fe) (w 0x2f5e1aa8bd68c2b 0xa7c4ef805d0629 0x88c113823c97e7 0x90402c820e97eb)) (q (w 0x76c0cb8bc917ef 0x1040884bf983c2 0xf0c260411182da 0x17ac5f885ee97f7) (w 0x2ff6297858097e3 0x17625ffc2f7065d 0xfac1af4c0185ee 0x118e0f684629807))) (q (q (w 0x144a357c6af0a25 0x7d42a4495792ae 0x301e29b8524980b 0x158c604c53106bd) (w 0x3036325869a9817 0x241441f85f910c9 0x26d445687e0981f 0x304617382c0936b)) (q (w 0x1c6a594c3f91651 0x1c62609c7d508a6 0x19d260ac7bb08a6 0x177260bc71508a6) (w 0x114c3924c1985ce 0x113c41e444d889a 0x1c82226c44d0e62 0xa4222ac81308aa)))) (q (q (q (w 0x306e14f8597018a 0x207a60ec3670a2d 0x217a226c44d08aa 0x93c19744558742) (w 0x16602c823c983f 0xb1c16080bd0521 0xde61bc84469843 0x1c202cc0590481)) (q (w 0x54c2f780510796 0x108c5064c23829a 0x28362ee8bc10bb2 0x2442612c53b1781) (w 0x4c33c4c2785f2 0xbc44228be1001e 0xbe41984c2985ee 0x99c13087a29857))) (q (q (w 0x30be2dc835e985b 0x572618c0cf0231 0x20c0ad4c338106 0x30de2dd835e986b) (w 0x30c655e82f31861 0x2fa27dc34909f5 0x30c5dd40bf8876 0x15d628485748877)) (q (w 0x2b7a5afc2e516bd 0x5b43d94bbb82c6 0x26261a289888f67 0x1b8a61cc1631855) (w 0x67c5b546e38026 0x6f607881bc96d7 0x2b0a2afc5050abd 0xc9c46d4ac386ae))))))))) (q (q (q (q (q (q (q (q (w 0x302e2848c0a91b7 0x100251bc925146d 0xd1c57d4401867e 0x30960cb8c2495f7) (w 0x2772618c1a11861 0x116456c49dd833e 0x2abe1a68aae95b3 0x2360468005011d)) (q (w 0x23e07b800701f1 0x15542ab8061075d 0x3e60d186e281ef 0x2aba371c2891665) (w 0x96c5704aaf86a6 0xf8403e83d695c3 0x24f41974b3386ce 0x2ed63e68bb49877))) (q (q (w 0x30f64a985c30b39 0x4d600280070269 0x149a61fc5d50b01 0xbc41984c4183b6) (w 0x311627685149887 0x1c3a623c2dd065d 0x88c1074c4987c2 0x2522625c23d00b2)) (q (w 0x694120494986a6 0x313e1dd83ae989b 0x3da628cc4b0b01 0x31561ad8c538a12) (w 0x1c0e44c578a0a 0x14242c04c598522 0xd9c42c4c5b8a0e 0x164045824098bb)))) (q (q (q (w 0xfde1fb858a98bf 0x168a2a0c9490a81 0x18410549498186 0x82a630c5570aaa) (w 0x23cc54a8061043e 0x1844554854891e7 0x2aa629785d8952b 0x318e2ec829f0585)) (q (w 0x2dda632c27d0581 0x68c5d9800f0026 0x19d25bbc24f04aa 0x2134004800f0026) (w 0x2f0e5e185289767 0x169e40e85a71041 0x13da633c36710a9 0x4da1e5c57f0796))) (q (q (w 0xe845594c698176 0x50c0ba4ab382ae 0x31b61308ab498d7 0xc5205dc0bb0629) (w 0x6744978c6f8eca 0x25f6133897c98e3 0x2fea639c0ed0585 0x15325fdc5830b62)) (q (w 0x15bc2f74c758d86 0x15bc2de8af698ef 0x31ee111831298f3 0x62a63ec1730661) (w 0x1414004800f0026 0x320613d80f898ff 0x20ba641c0130309 0xcba642c7550942))))) (q (q (q (q (w 0x322617b8c8784aa 0x2d6c18b805f026d 0x32361038a6a9917 0x10da647cc8118e1) (w 0x9946404c918d1a 0xb4161425f84be 0xb0a649c2851562 0x325601681b71902)) (q (w 0x2c8a64bc447099d 0xdcc2934c9988a6 0xe3c2ee4c9b89e2 0x11c407a4c9d8722) (w 0xa1413d85c0993f 0x328e1138bbc9943 0x2f02652c3f90eb1 0x3bc16145418a82))) (q (q (w 0x32a60df82c0994f 0xb0c16381b91901 0x32b61ed83d69957 0x14ec657c7391831) (w 0x32ce02d808a9963 0x32d62ec87170bb9 0xcd265bc2f70a6e 0xaca65cc2f502e2)) (q (w 0xbc463f4cbb84ee 0x31fa600c5d91802 0xdda65ec2e105d6 0xbf42ed4cbf899a) (w 0x3c00987149983 0x1ca639480090e52 0x4c00780090cf1 0x240c34845908a)))) (q (q (q (w 0x31fc61e4cc38026 0x99c0d9823c998b 0x16142b683ee998f 0x27c0374cc98b02) (w 0x160c2f78229028e 0x68c580856f0422 0x1be0088345069e 0xd7c2b68bf10b05)) (q (w 0x16dc2da84f900de 0x21ac11b406f8b56 0x17ac2bc85d8813f 0x84603e8880828f) (w 0x21fc665c11f0e8d 0x13b46524ccd82b6 0x7d45be8880994b 0x51e0a3832e96fb))) (q (q (w 0x13b460286d30b19 0x333e1608c2c8da7 0x2ada369c2770da5 0x1b441194cd18a5e) (w 0x13b40d586d18b1a 0xaa413b8cd10cda 0x61463f8245199e 0x9844fa81f50346)) (q (w 0x258c42283130ebe 0x3c0048bb1030e 0x31fc07c81a30026 0x169428585ab0b6e) (w 0x9844ad88ed028e 0x16ac2ec4147865e 0x1d7e53884fe8553 0x332a667c3a11045)))))) (q (q (q (q (q (w 0x14e451d4ccb824e 0x17bc26d857e99a7 0x51c2e885ec99ab 0x30144bc82b099af) (w 0x25bc18749798356 0x2edc3cc81f5180a 0x1a143b786730246 0x2ed413b8cd711b2)) (q (w 0x14bc33684ed0626 0x1e8c2ae85790a72 0x21140d1818705ce 0x4c00486710ac2) (w 0x142407c88f1001e 0xbc417b856f18fe 0x2b8411e4123828e 0x240c3818513ea))) (q (q (w 0x15bc00981a3001e 0x51c17b82f10a12 0x13b44bc47998246 0xc4c5da496f84ee) (w 0x8ac55b866d12de 0x19c40c381230f32 0x4c004884511e2 0x31fc0d1800f01f2)) (q (w 0x15742b0856f0f46 0xb9c17882cb0a12 0x29c2091c14705ee 0x75427f83b70832) (w 0x15342c8858d06fe 0x25bc11985150a32 0x1ba445c84ed03ea 0x193c4aa865312da)))) (q (q (q (w 0x7560d582770562 0x2ed40ea89631851 0x19b44788bb10626 0x6240c386670672) (w 0xb9c3d182cb0b8a 0xbc417b81a318fe 0x22ec0044339828e 0x51c17b82f10672)) (q (w 0x22ec00743398246 0xbc417b81230672 0x22ec0094339828e 0xbdc17881230672) (w 0xb9c1158cd1028e 0x51c17882f718fe 0x96c62d8bb68673 0xbdc178833913ea))) (q (q (w 0x174457b4339828e 0xce413081470b02 0x2cfc3d641238246 0x36c39041478e42) (w 0x6ac305433981ca 0xacc477830e876f 0x1e9c0fa87b68c17 0x1e661e183ee8ccf)) (q (w 0x1dca45dc5f90f91 0x23be00780130012 0x54c0a6805100e1 0xa4107823e92df) (w 0x48439e4979800a 0x29c64bc81ca93eb 0x1f124a1c1db1286 0x1eb2570c71b01ba))))) (q (q (q (q (w 0x335e19c871901ba 0x33660d580db0e55 0x20ba5eecbdd0f6d 0x33764118cdb8bf2) (w 0x8d466fc87910fd 0x338e007801699c3 0x19b2477c83511dd 0x210400780130012)) (q (w 0x2ec60098bb09083 0x1e4672c1ab124d 0x8d445283d499cf 0x33ae041888099d3) (w 0x3382676c45313f5 0x6ac42b4cef80f2 0x20c1ec4cf18f76 0xad267ac36719e7))) (q (q (w 0x47c5774cf781ca 0x194632882b099f3 0x2f4267dc27f1531 0x6ac3284bd18406) (w 0x26d42db89088ca3 0x2fcc05d818499fb 0xa8c16082c3005a 0x20c4934cff853e)) (q (w 0xcbc681c2451a03 0xb040d2879719fa 0xa8c14f82c301b2 0x7b44b188389a0b) (w 0x163411a888109d6 0x18ac31789551172 0x33f4197824502ba 0x16942d9883b04ee)))) (q (q (q (w 0x34143d887970546 0x20dc2758cd09a0f 0x340413b81ab0b1a 0xcbc2d782451076) (w 0x16940cc89b5181e 0x255468287b10546 0x20c6838c330c56 0x22e43cd4d078f2e)) (q (w 0x5743e4862f13be 0x9143cb80831a0e 0x1f22683c2a3065e 0x69c0f68313171e) (w 0x18bc45c8237046a 0x13343a4882316c2 0x38c392881313aa 0x341c06d80e101ca))) (q (q (w 0x1dc441987f900f2 0x1ec43cb829f0526 0x9ac38182451a0a 0x33f45c7c2a3065e) (w 0x133407288129a0b 0x2e061fc8b809a0f 0x20443a284af0bd9 0x141c2eb4d099042)) (q (w 0x9641994d0b8a16 0x8f2686c17304b3 0x28da687c3130572 0x34461a4834706a2) (w 0x2652689c2850b3d 0x335c4f84995833a 0x6fc5fa49f18f5a 0x6ce0d982409a2b))))))) (q (q (q (q (q (q (w 0x49c68bc07902b5 0x346e0fa8cee9a33 0xdda68ec1ab0a29 0x347e1c685291716) (w 0x6ac40c84f513fd 0x17dc3ee49ff834a 0x348e23885da9a43 0x1daa603c1b5180d)) (q (w 0x204a692c25704a6 0x11243764d278bea 0x168c4a9840e9a53 0x34ae12d8332881f) (w 0x29944d34d2d82d6 0x343437f4d2f93a6 0x335a698c127149a 0xa415a81cb1972))) (q (q (w 0x8fc11e8d2f034a 0x7b42f9881f04b6 0x18b44538609061a 0x17d44098d310c56) (w 0x49c3d687f3102e 0x17d469688129a5f 0x204469783230e8a 0x34be0b183329a5b)) (q (w 0x34b4698c4c91a4d 0x25ba696c7c51a42 0x69411e42a18542 0xb2c4768d209a67) (w 0x5c455f4d2d9a5a 0x183412d886d19ae 0x17cc3308813103e 0x2044093830b0bea)))) (q (q (q (w 0x954127876a9a6b 0x23b269bcd2f1776 0x1d1469b89f10596 0x20440938d350646) (w 0x207469887ad04ee 0x27c66908d2d0f8a 0xc34696c8a902bd 0x49c26488109a63)) (q (w 0x16bc17885da9a6b 0x34e607186009a6f 0x2f6a69dc29b11d9 0x2a3c3424d3d8a66) (w 0x1f7269fc56f0bde 0x5946a0c8130bfa 0x17b425c8d409a87 0x94c12b876b0b66))) (q (q (w 0x3ea6a2c9f11042 0x25e408b8119019a 0x312c5fc8935008a 0x15b42b0835f0ed6) (w 0x17b42f785b10b66 0x1fcc4f888211a7e 0x12e42674119902e 0x27c44108119095e)) (q (w 0x204a08ccd431a8a 0x1d9c40849798bfa 0x158440d89791372 0x16cc2f685eb0926) (w 0x94c12b86ff0ed6 0x27c4410811f04ba 0x1f1408c87450fba 0x1d9e54788d88233))))) (q (q (q (q (w 0x167a0f5c02903d5 0x28944a149b98906 0x176c57b85611896 0x207c2d58a3908e2) (w 0x27c441087dd0bf6 0x1daa08cc1191a82 0x17b411385b304ae 0x20844bc84b90bde)) (q (w 0x19a43148aee9287 0x1d1418e811f0652 0x1eb416782451286 0x1dac0ef8c4a9287) (w 0x205c69f856117b2 0x350e25c85ef0fe6 0x17b42d585fb103d 0x1f744108d410972))) (q (q (w 0x7b46994d4593e2 0x229c304830d056a 0x2bbc167862b0c5a 0x35143a2831d023e) (w 0x4643908cd71286 0x1f744f887ad0f8a 0x13a42bd8b4c8233 0x5942fd881f08e2)) (q (w 0x1f743f988171a82 0x106620c85029287 0x350a281c9431041 0x204c40f85b70b6a) (w 0x140c2f685fd0bf6 0x140e4f888210fba 0x15b429d8abd0bb9 0x15bc3b5894385f6)))) (q (q (q (w 0x1daa5a6c7f3102e 0xfb42744d338ade 0x293437f816f1a87 0x17ec409881f08e2) (w 0xc2c330860d0bfa 0x140c3a2831d023e 0x46440e82770fba 0x2072281c7c50f5a)) (q (w 0x1eb43e282770232 0x17f426488129a8b 0x1954306886d1022 0xb3c08c881d1976) (w 0x1f14281872119ae 0x25e208cc7dd0f5a 0x47c32c45038972 0x14e42ef876a8cb3))) (q (q (w 0x22d4238825304ae 0x17f416588d71026 0x1fcc40b82450652 0x14e45ec45df8fba) (w 0x207c45a84b112f3 0x177c2fe85fb1026 0x205c28187450cb2 0x1d122efc7dd0fe6)) (q (w 0x1f742ef831d0a06 0x47c3668cf88bbf 0x1c842818745063a 0x1f146a281190bbe) (w 0x1f744f888210f5a 0xb2c47288d68233 0x177e21185ec8a07 0x14e449a8b41151d)))))) (q (q (q (q (q (w 0xcc40b887208cb3 0x244246bc2cb05ae 0x96c08c48e585de 0x2d0615185ec9223) (w 0x35160f48bdb17f1 0x34ca6a3cb41065d 0x20846a385ef1a8a 0x244408c832f13e2)) (q (w 0x34ce2fc88129223 0x13741994d47903e 0x464488825b1a8e 0x3526566876a9223) (w 0x27c441081231221 0x348441041198232 0x240c5328bd89223 0x27c640c87f3102e))) (q (q (w 0x145428c837f09fd 0x34861e3835e86ff 0x2ada6a5c583126a 0x13d44798d4d8af2) (w 0xb540d382b091e7 0xb56696830e8563 0x2082696c18306fd 0x28242ee4d279a4e)) (q (w 0x3860708d389a9f 0x208469cc5f3103d 0x9140d589f09aa3 0x20c6a9c2350472) (w 0x1daa6aac65f1172 0x16bc0f28d5784c2 0xbe46918ac9065a 0x18340af8cd708e2)))) (q (q (q (w 0x20c3d68d530c92 0xc34191874502d6 0x354e69a87ad1aaa 0x355635481830a29) (w 0x181c35586bd1a59 0x8dc122824913e2 0x17142c48769102a 0x6a40d389a28d57)) (q (w 0x57a35ec1ef03e6 0x1ad4308863301c2 0x20543f886ab0492 0xcca355c2370ed2) (w 0x91435586ff02e6 0x1fc413886bd046e 0x34d43d68769102a 0x9c60fa81ef03e6))) (q (q (w 0x1dac4d3826114c5 0x2b242d785ad0a76 0x335c23882f91a46 0xc2c330860d02be) (w 0x198669a87f3102e 0xc2958d551205 0x335c07184711592 0x19244c3860d02be)) (q (w 0x9d435e82710c8a 0x1da440a87f10cc2 0x7cc69a85890f5a 0x335a071c1f51036) (w 0x27fc4794271984e 0xadc0d5881913e2 0x9c40af862d0c12 0x34d43d680e3060e))))) (q (q (q (q (w 0x35446a981f51036 0x1f1441089111a4e 0x1e4c04181190f26 0x17cc41040e38232) (w 0x9c44db8cba860f 0xc8c3a2816b0f5a 0x18b445386090616 0x208469a815b0c56)) (q (w 0x207c041881d04ee 0x38c3c987ad060e 0x244408c87c51a4e 0x9c6621876a81c7) (w 0x198611b8a0f0569 0x11cc55e856715d9 0x23ce1c58a248d57 0x13bc2c684190b21))) (q (q (w 0x184430386370db6 0x13be27a8b9a8833 0x8da303ca5f0569 0x91411b46db880e) (w 0x38c0918d46936f 0x31414549f19a82 0x283e2b0858293ff 0x1f72070c0e10c21)) (q (w 0x34b640f86118bf6 0x190c4538d350619 0x283c52289a69aa3 0x2d143b54d538ac2) (w 0x15846a9826104ce 0x8e26a9c7f3102e 0x7d46a88d558106 0x352e2108d4a9aa3)))) (q (q (q (w 0xab469a80831a61 0x354c40d81f51aa2 0x35463d68277103a 0x2bba6accd531039) (w 0x335c15a86550c1a 0x355a6adc7ad0e42 0xcc4472833305ea 0x356e6ad8d5782e2)) (q (w 0xc844d183a71389 0x12e425487451022 0x1da440a87f10926 0x14c413385849abb) (w 0x16cc4d3835f0ed6 0x17b42b7856d0b62 0x35743f988170bde 0x6a40d382ad1032))) (q (q (w 0x356440d8d5b0356 0x9dc40e8d510612 0x1eb43e288d70f5a 0x27c407181190f26) (w 0x182a156cd2d103e 0x7d43d68d3519ae 0x235c6a98d571036 0x4643c987ad0f8a)) (q (w 0x34b440f89f101c6 0x5c41994309855a 0x7bc14980e08c17 0x98411a876b03e6) (w 0x20c305824504ce 0x2592070c2b319ae 0x15844b185eb09d6 0xc3c0f681f51036)))))))) (q (q (q (q (q (q (q (w 0x3824b2c8a712aa 0x2594321864f0562 0x1da440a87f11a6a 0x1e4c40e881f0f5a) (w 0x38446b881e81c3 0x1f1469682ad0612 0x27c407181190f5a 0x47c0938d0881c3)) (q (w 0x1d12156c5ab0bc2 0xac618e8a550972 0xbcc2eb8b4d19a5 0x1fcc40b84711a46) (w 0x195415a43098b56 0x564698860d0d7a 0x1fc4041830919ae 0xab43d68769102a))) (q (q (w 0x140c39047698562 0x140e3ee87ad059e 0x1824159830919ad 0x140c3b4830b0cba) (w 0x1f743d682ad0562 0x25943158c34855b 0x20743d682771a6a 0x4643c987c5055a)) (q (w 0x46607089f101c6 0x462156c2f91a45 0x38607180e10246 0x2f0a08cc8790469) (w 0xbac3b542b189ea 0x89c2ac430985c2 0x15c455c4503843e 0x300a32ec5830b0a)))) (q (q (q (w 0x235e32e876987ce 0x2dd4160805916e1 0x95c6a24965837e 0x2dc602c8bee969b) (w 0x2fc25f7c4ed0b21 0x30d62c18c03951e 0x283a4f7c24513dd 0xe4c3424cd39806)) (q (w 0x342647182a914aa 0x14b26a2c07d0dfd 0xfac2c2452d8d96 0x158451c46cb8a62) (w 0x14d423985dc9aa3 0x20c43f4d5385da 0xd7a6acc6331aaf 0xfa44c04d5b8a7a))) (q (q (w 0x16ac48b8a3b09e2 0x274248bc7f3102e 0xe844ba4d5d83da 0x245c29c8a3e92eb) (w 0x205c2d58a3b148a 0x16d455c49178fe6 0x264418485db0bba 0x1fcc40b856d0ade)) (q (w 0x22d426c88a08613 0x34942c14a3b8bd2 0x28ec2da85b7134e 0x3843f988170612) (w 0x2ae669689111a82 0x174411b81a51841 0x269c2c1857f048a 0x245c51d85b50b6e))))) (q (q (q (q (w 0x132407087f3102e 0x18bc45c89111a5a 0x2ae43c9808302b6 0xc243e28d411a6a) (w 0x24446a080e11a5a 0x245e50685808613 0xb9c297825b1429 0x28ee0128114941b)) (q (w 0x133a55ccb130f51 0x8145524d2d885a 0x34d61b08526954b 0x2562687c1fb1a1d) (w 0x68c0098009001e 0x8840a849599902 0x56c6afc11b062e 0x358e0418b129ac3))) (q (q (w 0xc5a6b2c1ed1739 0x1e44934d678446 0xcec19f84369ad3 0x35ae1208154867f) (w 0x2862208c4110921 0xefa464c0e51192 0x15ac2ac4d6d89ea 0x198e1b386628ad7)) (q (w 0x5526b7c53b122d 0x12326b8c08317a6 0x15aa6b9c5970b32 0x16542924d758406) (w 0x23ec2934d779552 0x2e7c0d2836118ba 0x182445182b707ae 0x1ec589862d0c5e)))) (q (q (q (w 0x1ef438780e51892 0x303c137816d0bea 0x35be1338d6e9af3 0xd244938245122d) (w 0xd842938523034a 0x2ccc1eb885911f6 0x2c4c31788a31892 0x239c2e28b8300f2)) (q (w 0x5526bdc0e50e1e 0x1ef46bd8d7d91da 0x35e417c816d0bea 0x14ec6404d79981e) (w 0x2f941974d7b98da 0x35fe5f9800e97cb 0xa1413d8d7b195d 0x22c2657c2e51262))) (q (q (w 0x294c0ef8d7f0bea 0x239c08480eb1592 0x24cc65782c30582 0x26d46bc82e51262) (w 0x14bc6bb48b1981e 0x2b245c78716995f 0x20dc657852f1552 0x69447687970356)) (q (w 0x2c4c3168609056e 0x1ec4072870300f6 0x35c23cbcc0f04de 0x23245d588ef0236) (w 0x1e5c16582f505de 0x28123cbc7b104de 0x8e428c839903da 0x28160d5836719ea)))))) (q (q (q (q (q (w 0x10dc20a869108ad 0xd9c1ef83dd086a 0x42c1534457973e 0x23b45c7810b8bb6) (w 0x239c4828d6f11de 0x1e5c41f87fb106a 0x1a464da816d1162 0x26d434882f9181d)) (q (w 0x31b46b78c808d23 0xcba3cbc7fb106a 0x1e5c6074caf83b2 0x23a43b9479785ca) (w 0xb9449982c301d6 0x26d445886910f2e 0x1e5e04181548d23 0xc52458c1430629))) (q (q (w 0xe4c23a4d71890e 0x35de2ed85d90842 0x9460fd8251047d 0xadc32988b91aa9) (w 0x35e60418baa9aab 0x1c726bdcbab0e31 0x30ca168c2d11306 0x3c661498381ba)) (q (w 0xbcc2ed4cc38346 0x159c0384d818b6e 0x34066820d02a2 0x29542f7828f0446) (w 0x247c05e811480e3 0x26ec47185b5051e 0x3e46c0803f05f6 0x4526c1cd0b1b02)))) (q (q (q (w 0x31fa01fc03f05f6 0x3c09b4d859376 0x23145914d878026 0x362e39b835e9b13) (w 0x17742da85390d0a 0x9a407c4d8d8bb6 0x158442e4d8f84c6 0xba416f89589b23)) (q (w 0x256667f85ea85d3 0xc4a174c2e90585 0x1c418a479b8f36 0x12bc0988acd00e3) (w 0x2b4267fc1790f4a 0x2d6a568c19d0446 0x2d6e147800d041a 0xc4a5a9c0e516a5))) (q (q (w 0x35c42f74c6f98de 0x16ac4dc8a269ae3 0x14ec13485809373 0x2ec64248bb09b27) (w 0x365663f8cc30aad 0x19726cbc5671579 0x2bdc10f85b51806 0x364a6cccd67062e)) (q (w 0x121c63b4d939286 0x11cc46c4d9b9b32 0x2efc6cecacd1b02 0x1f943ed8d931b36) (w 0x36744774d9f8bfa 0x20d43fd8d931b36 0x1a446968cff1b3e 0x34b62998a2299ff))))) (q (q (q (q (w 0x124403085530419 0xc542f784fd1ace 0x1e9425781310bda 0x36866b187ba89fb) (w 0x368e137811b1191 0x2a7267fccff1211 0x25ec24880610aa6 0x4c42f68a550bde)) (q (w 0xb02030c7a5095e 0x240078553830a 0x32042db810a8f4b 0x1fec6c98d9b11de) (w 0x133c03081791b3e 0x24cc4988691085a 0x1bea085ccff05da 0x13044614a9d80fa))) (q (q (w 0x242267fc35b06ba 0x20c1eb410b8216 0x3696215891e9b3f 0x1e6654787990b05) (w 0x369e07c8cc30631 0x3e46d4ccc30625 0x3a406183789b57 0x369a6d6c137000e)) (q (w 0x1c418b4d879b0e 0x369e446823480e3 0x2b742ac8203177d 0xe641d087e90ac2) (w 0xbec02281149b5f 0x1c45df81450d0a 0x57408d80d91b32 0xf54340863302b6)))) (q (q (q (w 0x36040bc88af1b5e 0x119426683e100fa 0x1f943ee86fb0fb6 0x55408589090bfa) (w 0x15bc4774071936a 0x5163fd88351286 0x3664547826d0bb9 0x17bc0a186850a72)) (q (w 0x20d42328d81028a 0x1c440981790ff6 0x1c648489b50216 0x36746c98d9b0ed5) (w 0x9b626788170fe6 0xfa457c26317f9 0x4dc66180e9016a 0x360c4748313062a))) (q (q (w 0xfe2328d81099a 0x2d62c183e70981 0x2bdc2b782630b6a 0x126c3be40e998ee) (w 0x33fc074803e87cf 0xfe0b0826d099a 0x2d2074c7670bdd 0x2bdc2b78c77084e)) (q (w 0xfc48440b584c6 0xfe08589b500e2 0x2b640688a3b0391 0x3b416381df08ca) (w 0x3632038c2ed1132 0x1c420984470686 0x11940768179050a 0x26d46a084cd18e6))))))) (q (q (q (q (q (q (w 0xbb449889330216 0x42c6a0426d807e 0x147c20984468217 0x45401e81c915b2) (w 0x176c16381df1b4a 0x11940768899050a 0x58408584cd18e6 0xfc176893304da)) (q (w 0xd84656403d9212 0x14bc2938839112e 0x22e445188371102 0x249c31781a50356) (w 0x1c0c6838b130496 0x20c45585fd0f62 0x5544da8309099e 0x9bc4dc403f807a))) (q (q (w 0x25cc18585611076 0x18ac0fa88a71072 0xc7408f89e11a62 0x1ec43a48d070106) (w 0x133c4da88ab0bfa 0xf40aa803f02c2 0x7cc4d1403f9212 0x8e412382490217)) (q (w 0x149c0d28d01056e 0x1f9c1b083690a5e 0x22e44518b3307ae 0x2c4c316862f0c12) (w 0x1f643b087e301ca 0x2efa136c07d07c2 0xf1c4a18abd1b02 0x1f942f685eb15ee)))) (q (q (q (w 0x9b448447678fb6 0x1f8418481550df6 0xf401f87bf0f52 0x2f142b788ae84db) (w 0x13546c083d7177e 0x1f943ed8d930892 0x8540e9810a915f 0x340467b82b70472)) (q (w 0x2f142978527034a 0x22bc4fe836106d2 0x228c4da89090106 0x18b431786091172) (w 0x1cfc08f80e51432 0x1ea43df826d02c2 0x1f8c3b087d90fc2 0xf41848155007e))) (q (q (w 0x14ec297806e807f 0x24c42ee85db0a72 0x6e4610406f85da 0x51458688ee8217) (w 0x17bc67e814483a7 0x85648489b50bda 0x852136c1d90b01 0x1772457c9b5095e)) (q (w 0xb045278109160e 0x271a084c2ed0586 0x22bc3a4831d023e 0x22ac0aa84cf0106) (w 0x17f4084826f007a 0x238a457c03f1212 0x9f427c46ab8d56 0x292c1318bbf18c2))))) (q (q (q (q (w 0x12424dcc561141e 0xc3c08d85ed1836 0x33a43218399114e 0x271e0fa826f1102) (w 0x2af4664856d1719 0x271c122806f08e6 0xf842578a9f0fd2 0x1f6c3f286fb02f2)) (q (w 0x1f8408489b50f7e 0x22bc041803f1212 0x1be267803d02aa 0x15844dc80a101d1) (w 0x229c18781f50fd2 0x1cfc08f815b0c56 0x133c03781611b26 0x1f6c3f281550106))) (q (q (w 0x9bc4da803d0f7e 0xfc48488af0212 0x283c5478b6e807f 0x20ea037c5610ab2) (w 0xc2c277831b0832 0x6ac0d386bd106e 0x1fe43b888330f62 0x171441f81ef1072)) (q (w 0x2840768a2c8143 0x8dc2fb8909034a 0x338445389551172 0x92c315862f1a36) (w 0x208c38181271aae 0x55404185fd0f92 0x28601f84cd007a 0x74c1cc83db07a9)))) (q (q (q (w 0x36040a28add0ab2 0x20e44da890908ca 0x228c18681ed03ea 0xc74315862f114e) (w 0x1d2449080831aae 0x5842fe87c91046 0x133401e81550142 0x140c69f40a1807e)) (q (w 0x11946c08add177e 0xe843f489b51212 0x5e41f083d50732 0x1f6c3f087e50df6) (w 0x334a0f7c4cd0fbe 0x11946c08bbf04c6 0x26d44848d930ac2 0x1cfc24d89d70fd2))) (q (q (w 0x23d445181ef02c2 0x1f7c43f862b0c5e 0x1f843ed87bf0106 0xfc26680a10fca) (w 0x177201ec03d02aa 0x31ec661403f8a5e 0x2b4407c40a18626 0x148a0b0c8bd0142)) (q (w 0x2b4a0f7c3490686 0x13bc0b08d950406 0x13be13f8c6e8637 0x2852457c201062d) (w 0x1c09b49b99902 0x80c2ab49c7800a 0x109448f4a2d9ace 0x522212c117021e)))))) (q (q (q (q (q (w 0x338a51dc3170442 0x3e256ec0090026 0x942124b0d853e 0x10960758a4f058e) (w 0x31fc0078cd10cd9 0x176a5c6c0090026 0x30c455e8041185e 0x30be1318a7a8083)) (q (w 0x16dc02084bd0bd9 0x14e42ee404185e6 0x1772618cabd06be 0x9dc3384cad8a76) (w 0x14fc07c8a148ce3 0x14fe17689311aa6 0x45a664c0cf021d 0x354c1ca8a15057e))) (q (q (w 0x17742ed85b506be 0xe561768931157a 0x2c22669c4bd1595 0x36042ee85db0a7e) (w 0x14fe1768931157a 0x177447181df1841 0x308e0678c229613 0x308400780090309)) (q (w 0x2c2649888e31612 0xaa23d2c0f90f49 0xb0c163829103be 0x644034814b020a) (w 0x24c458487a509e6 0x43a034c4bd05da 0x39c00982c703ba 0x3082034c069019a)))) (q (q (q (w 0x65c66983951a12 0x3361768931033a 0xb1c00480251991 0x154a073c0eb09e6) (w 0x416097812b0312 0x1a6176893100d1 0x41403480411845 0x24c4066853f01ce)) (q (w 0x3082020c4af05da 0x2a3c5fe8aed0392 0x24c40ce81970ade 0x14fc256873680d3) (w 0x17b2034c2ed00d2 0x257442e40cd961a 0x416299858481cf 0xba205acd3f0169))) (q (q (w 0x2e54223410f850a 0x45c60d81df004a 0x226463985db058e 0x4ae076846505da) (w 0x4be19d833d1379 0x18bc13788b90f35 0x52e0728b13139a 0x115c21a8d35106d)) (q (w 0x1604381844903b2 0xbec29d8d930bba 0x228c0a28d9b11de 0x18b43178d9d0d12) (w 0x133c0418b13136a 0x55407e87b101ca 0x1fec41a87f91066 0x7762fe883d1026))))) (q (q (q (q (w 0x12b41d58aed0821 0x14fc099835306b2 0x10946cd81450ee6 0x133c4da8d9d00c2) (w 0xf40ee82ed1266 0x17f441e87fb106a 0x253415b41dd8bf6 0xe5668285bc8523)) (q (w 0xc7416582450651 0x23643a48c310cb2 0x20d425784ad0956 0x18a433482150ff6) (w 0x20c58989b51212 0x2cb411b42158f62 0x229c45c82450616 0x56c315862f00d2))) (q (q (w 0x1d24212831d023e 0x26d4484804105da 0x133c10a80830ff6 0x17f440981dd0f92) (w 0xf8a0eec03d02aa 0x57a10ac63b0d06 0x13ac5e5431d8236 0xf8e667854d07b2)) (q (w 0x12ec25e82fb1861 0x46c6cc85ef11de 0x20d45b0815b0e92 0x115e0a287c90ff6) (w 0x20dc52589c917e1 0x8dc25dc1a50356 0x51422b862f1172 0x20d448484651b02)))) (q (q (q (w 0x20c26688230ff6 0x2d447744578f62 0x1fec41a8d931b02 0x1c0c25b845b1212) (w 0x26d422b82450496 0x77426687fb106a 0x31ca05ac5fd02aa 0xbb403885db1942)) (q (w 0x94583407188ca 0x45e44c8117058e 0x3b4484846505da 0xf40ee80b508af) (w 0xb1c2128b06816b 0x3b4176889900e2 0x7a40ed852480e3 0x19662fe88ac8aa7))) (q (q (w 0x51425d8cdf046d 0x20d448484651b02 0x20c26688230ff6 0x2a842f744bb8f62) (w 0xf422b84ba8cd3 0x17f40ee80b502aa 0x300c0e940b58cb2 0x20d46c08d93028a)) (q (w 0x12dc22d89090ff6 0x1fec1258703048a 0x333c41c4145906a 0x19640a280b483a7) (w 0x2d60aa85fd03ba 0x36020a2c38b15d5 0x2ef20eecb3b1b2e 0x36046c2424b970e)))))))))) (q (q (q (w 0x2e6c2b48567157a 0x43a22bc5ab1472 0xbec656410f95d2 0x12de2d785da88b7) (w 0x19b225dc1ab1839 0x19ca2b3c011002a 0x196600780090026 0x1a0e23580d10225)) (q (w 0x16423cdc1f50835 0x22ca2c8c27707f2 0x20f6412876d0fea 0x166c2ce80c51121) (w 0x166c4ff859c915b 0x441a28b009167 0xef42f7494d8692 0x5124ffc0f70aaa))) (q (q (w 0x32745f841458a5e 0xe561ca85ea95db 0xe52580c4eb1445 0x1d9a334c7fb0cd2) (w 0x2cc444b47678b56 0x2dba583c52f0ac2 0x69461785031392 0xb2c17d8b85171a)) (q (w 0x2ff4297850d15da 0x195217dc5611496 0x166c15b83f11922 0x195647885ab04de) (w 0x228c37480831409 0x23c6347868b0c96 0x4fc09f0a29 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048975366),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,12619077197077225750535),(16,130868802688602808906743815),(17,70427603630808318149271692),(27,84629271881429188815798289),(30,1008911881325519001),(31,136904701575352),(32,42041886228965650718779380887738097817),(33,7822338328240803946633),(39,128451098641342737766514699),(44,96768768655499),(45,129207784038539),(48,76473745555579981345824914),(52,42041886228965650718779381988189216902),(55,9335110970366580048016),(56,623997043365044894657701740697),(67,792729752825897095),(70,11678122127),(71,117659959230615),(79,31435871780638697625796622),(80,8744783614469786189992),(83,139102986313901),(88,127242468005662085500534803),(89,534854176828936409132123234440),(90,1008911881325453377),(93,102816283811987),(95,119861331779735),(102,9335079442970366541992),(112,117660227911766),(113,1135024766325276758),(115,9150639005139001606187),(116,9335115476168116551856),(123,1062978719844090060),(124,1026919683100868776),(130,127007553093801),(132,9187302805307378639001),(133,73148535320217816925634729),(135,73450914538226897512505494),(136,65289410719586457463455889),(139,5050854846392789250201465306423446),(140,1292559484488859662),(145,16980582593),(149,75263565208732508915761305),(151,4496506894),(154,102265051635847),(156,119859250954395),(157,125903880405126),(162,75264155684703896488755353),(163,64684246648819917242384398),(165,56520492052684558303617038),(170,1425454),(176,76473487382212898962440360),(190,67706376834039782910918800),(193,194621209395299),(194,873790146729820294),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(199,14905419600110310195234),(200,873791246241448070),(201,873793445264703622),(202,873797843311214726),(209,107214464712872),(217,792729753027199111),(222,968374537145409671),(226,819750800968704134),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981128999046),(232,891425031574011810672575840326),(233,1053965472737525835),(234,19940752678828459972228400124432670767),(238,76473745627645272435105945),(245,1049465169229701263),(247,15571148995),(252,10994736874783114616842),(261,837765199746654346),(262,1053937981860438154),(263,1053944578930204810),(264,11142315338119512449041),(266,247617025176164643819313709072),(293,1139547061408858291),(296,842269349196734606),(300,106114617442449),(303,68915893003520062491336849),(310,129757942718631),(312,75263528346763511171645526),(325,837769598330101906),(326,1089973376620331187),(327,1089971177462849682),(328,16624574905800796888285198),(336,544755279328478220417351524496),(340,1139547611231748280),(342,1121530462734917785),(344,8966176092743229816966),(360,1116998270905163831),(362,2176941003770584809486),(365,2332704912893443004169322554933270),(372,68915671624574030218207382),(381,1900483810497035363186561335515987088687863659893329715255),(383,1116998273120755879),(387,138552827387990),(388,117660630597718),(397,5132066194896352061680603759018152),(398,157240564826126),(411,106115221422225),(412,117657945169943),(415,188022327369750),(416,194621209362531),(421,14499591248083033849922),(439,12027736550504451858438),(442,126458200129735),(443,117661167575174),(444,69521204589670402100478086),(445,126458200121478),(447,108816532174561988472799270),(453,8560329705974532849858),(454,127008761258150),(458,76473708765686722467315808),(468,129207784661197),(471,119860459298954),(472,128656552321162),(473,128657491845258),(475,31435871654542306642878486),(476,1639378441399312428),(479,129207784546474),(485,1135035764528775309),(489,1504261105521393734),(497,60154341706071068946091046602616946702),(499,481938492549734414),(507,61479147849322818512669790624962330630),(511,1044962122311344343),(512,282280555275775397087943393298),(515,12953518129),(516,1094498968963571890),(518,1089990970954121427),(519,8966135553199758000274),(520,599229478014840648822615654546),(521,1089990970819895442),(524,4125806661722910743014263376384913609589063714),(525,1630361895557619754),(530,6789226065828324253831),(541,133055739748507),(550,1117015867252736089),(554,1135035757280059467),(555,76473745663677920026575001),(557,136903694557337),(561,1040432131049119787),(564,8412728726838417309849),(567,11812020305),(580,995413179554291858),(582,9187577560622870315190),(588,1135030266030686301),(593,1116971880478941265),(601,8412728729037172129949),(603,1121529912375050421),(605,13208337187767973240879),(609,1135030266232520860),(610,133603213631642),(631,8966171564952132108460),(632,15705358563),(633,100616656593031),(635,1135035764528775372),(636,16242229475),(637,16242262243),(638,9335169514413695025309),(639,1621361843598065704),(641,129206173704365),(662,307042076661049923723839471650),(671,626472923037818810783281545369),(672,623996741945458425264772317352),(681,127008761127081),(687,1090000867430719627),(691,126456924520550),(693,1058458625931321514),(698,1135037413930541228),(712,111829881506892948957519927),(723,9298249001915302977622),(724,2170465435547780508135207559380998),(734,1117027414004564148),(735,1117027414004367540),(736,1135041812513849524),(737,1135043461982617780),(751,139102986641621),(767,1819522427232452672),(768,14351864145614343323654),(769,8633913992245169733770),(770,127242025229758921382625287),(771,11437850617188719050774),(772,3449143),(773,123708011577497),(774,3514655),(775,3547451),(776,117660630065238),(777,14499591230488700059682),(778,9777224747619054845986),(779,14647165183078376472610),(781,3350797),(782,3481873),(783,3547409),(784,14794739135668052885538),(785,3449113),(786,3547417),(787,3416349),(788,3383583),(792,1121530462063755417),(793,3547423),(794,1801508028722970688),(795,3187043),(796,3187015),(797,14647165200672710262850),(798,14942313105852063088706),(799,102816082608267),(800,3350827),(803,20334166030),(805,3547439),(808,31131906138138427236147242),(810,5132066197314018598397247599460374),(811,3547447),(812,8412526040113757782044),(813,1364623126042066970),(814,75264044941185760913391789),(816,6288294751252320203342952284733454),(817,13208332681419566800943),(818,3350845),(819,8633913996085943459883),(820,5132063719318652533307443193954400),(821,3547457),(822,1035908187906162790),(823,2028466291749516060052333485178886),(824,73145399157525008074858547),(825,702641815480746012),(826,1116972981198831736),(827,15052993570294320398402),(828,1053922586415644778),(830,43985431379982),(831,3514703),(833,75263491412736369298186390),(834,9335079443521531822237),(836,3449175),(838,3514711),(840,9298167922281287983191),(841,2842911),(844,3514715),(847,1544791853705740358),(849,123709085458608),(851,1094498417932353582),(853,5132066197314351274880044776226969),(855,1508763056686776390),(856,1616840650576674838),(862,2028404386284037923464322595741730),(863,2973999),(865,2974043),(869,127007083331729),(870,1292566082363998234),(871,1292583126337929242),(872,287236849347309189185243791398),(873,287236849716500806075570118703),(877,11142702716406875865102),(878,15975443367817631907869),(879,3449209),(880,837771247530205330),(881,134156727574675),(882,1558304301049856026),(883,1558304301049856059),(884,3481959),(885,121509995192496),(886,1121529913381945557),(889,481935743770910742),(894,9003105606939157643476),(906,684627416971264024),(907,1135041812513890484),(916,810742502202212376),(923,16980345037),(924,76171514204269013099806900),(940,264950604278852041718247383122),(941,1121531013027602608),(942,819735405792378934),(943,297137347420983308888509530152),(945,864771402066083904),(946,1053937981860438171),(947,9335174031207797301312),(948,1026937277300359313),(949,963869287847886934),(951,981864992377716826),(953,1008886590141939808),(954,8043622687134687838346),(955,199018786103370),(956,1558314197728321565),(958,481935743770664974),(960,108211921663782136115421254),(962,101167351906343),(964,1135006073687965820),(965,139104530170069),(966,1040432681274515591),(968,1630397080600928354),(970,102816082509963),(971,1425423),(972,1062972672194248848),(973,13355924648408021164079),(974,1094503917571096746),(975,247615514129579596624534192134),(976,1558304301117038618),(977,819754099772031030),(978,564559297605610791693488291986),(985,106114214731921),(1022,19193315345),(1023,157236001447953),(1054,539769061058762446553242501160),(1056,1035926881885814886),(1058,1053941280395296874),(1075,1026942225639678146),(1076,12953428128),(1077,2941231),(1078,157236270161942),(1079,783720353071489158),(1080,824256599686439062),(1081,11142297321521979711530),(1082,12550750235),(1083,133603213631658),(1084,2482463),(1085,101167352135703),(1086,15839617219),(1087,157236270161934),(1088,11142315338119512449038),(1089,8965991420966902775942),(1090,34760417753075723381850126),(1091,1044961570743255174),(1092,129757942767789),(1093,129204361732235),(1094,20334198798),(1095,157233853964302),(1096,837771247731761298),(1097,76472970747285193159450795),(1098,725165861937872960),(1099,139103993397456),(1100,1121523864993988761),(1101,1139547611231568050),(1102,139103993348298),(1103,9334921798841869369497),(1104,136905573990601),(1105,3481935),(1106,2744623),(1107,3416379),(1108,2580767),(1109,123158188736570),(1110,9003105606937009922230),(1111,102815948292235),(1112,995398333932773533),(1113,9003105606937009897652),(1114,9335079445721964413122),(1115,1139531664957218976),(1116,3481903),(1117,123157785550906),(1118,2072805),(1119,2810167),(1120,1292563883072208918),(1121,16980418780),(1122,2810143),(1123,396364600662245398),(1124,391843957598208026),(1125,1292563332980850710),(1126,10588949044705714552854),(1127,1400667868462891030),(1128,1544761063621574670),(1129,1288079527045947421),(1130,106114617548960),(1131,75264044941178063124013201),(1132,9335079443522806939842),(1133,67707852753721205614714937),(1134,3800425643781877055505),(1135,14315123807345938333762),(1136,7121285487298574753916),(1137,1139547611231617208),(1138,123708011618457),(1139,869297544769192109),(1140,12550815883),(1141,1062978718233223343),(1142,12953518255),(1143,1008905284121591904),(1144,12655524837107872227375),(1145,75264635327080758697967810),(1146,3416411),(1147,2842967),(1148,16644571261),(1149,1135044010932404326),(1150,1135013220848730158),(1151,2744607),(1152,157785287868430),(1153,1121524414682021974),(1154,16644833405),(1155,133605831155925),(1156,16644833472),(1157,127006881996969),(1158,136354475720758),(1159,76473708711639127818870984),(1160,138552827969622),(1161,43985162911758),(1162,396364600662237198),(1163,623997043992418846796533858476),(1164,8929260079443331440723),(1165,15503745190),(1166,783706608773414958),(1167,116560246309013),(1168,1008926173768187931),(1169,136354878718054),(1170,16309330130),(1171,216198623187353614),(1172,127557309145261),(1173,9150648036531136495784),(1174,869295345141883022),(1175,102816619602090),(1176,16711983288),(1177,842274297670213779),(1178,14564270256),(1179,247615514018863101733507317766),(1180,1121502421899878560),(1181,94905289007684416478355482),(1182,1116994424628682904),(1183,3449203),(1184,9298212957179056849065),(1185,76473745636652471689748633),(1186,133605831188693),(1187,12550750259),(1188,1094498966211616915),(1189,102816753819802),(1190,129205704016046),(1191,3122240455364105195389349438561857214248787978),(1192,16616688715103144019930474951534026758),(1193,133605831123122),(1194,3416435),(1195,35063091988392191936053318),(1196,9335115457474271305909),(1197,12953518249),(1198,9150422825756194070571),(1199,67706118485021866007650355),(1200,129207784136843),(1201,139103993348266),(1202,8523269561548874842287),(1203,16980344949),(1204,139104060121269),(1205,139102986346675),(1206,3481963),(1207,66498447125093785481150608),(1208,96218677321870),(1209,11585073225236054728730),(1210,13355929156955450859567),(1211,3416427),(1212,75264044999734755562373296),(1213,1103514963975757970),(1214,12953510057),(1215,35063092006408789468790858),(1216,129757875929289),(1217,157236001628185),(1218,1062970471224410176),(1219,3449191),(1220,1026942225639629000),(1221,886434588447027815095504207910),(1222,70125667395848190443806784),(1223,9150648036531136757960),(1224,9187505493132019597506),(1225,8412692695292619317442),(1226,1116998273120706712),(1227,76171514204269013838266580),(1228,864788995325296698),(1229,7084382990303103352984),(1230,1121515066820534441),(1231,69519986937908557633470598),(1232,8486326530506415587462),(1233,16616688732438838669006218255830958086),(1234,9150454355355659141272),(1235,1026944424327389378),(1236,1094477526070509718),(1237,136905573728361),(1238,8966176068551893532811),(1239,106115154387104),(1240,9335110972568355045570),(1241,16624574910307145563291670),(1242,16913268928),(1243,1360184397399375886),(1244,569521333742904006832356163752),(1245,136905573990569),(1246,40686628061198),(1247,8154384215269987958920),(1248,157236001456153),(1249,1094498968359362743),(1250,414381198463688726),(1251,119857237680263),(1252,127007620407462),(1253,3210003717241516040217),(1254,252231819058135054),(1255,1292583676697788442),(1256,96218677125262),(1257,136904701509808),(1258,106115221397657),(1259,1558304301117038621),(1260,76171514168239667063529680),(1261,3948044635120968810538),(1262,8560266647881624453293),(1263,134702725243050),(1264,157234122432534),(1265,436896997308579865),(1266,35063091961364546388115530),(1267,1099011914909311159),(1268,129205167055002),(1269,1544765462205054998),(1270,43985431347214),(1271,15569920049),(1272,1008923976758902870),(1273,8523413676186859257991),(1274,837755298705260571),(1275,96218878656654),(1276,23018520590),(1277,4243161012903637884942),(1278,396364600662482970),(1279,1139540463869247706),(1280,127008761110697),(1281,1035925232752582790),(1283,1121530463540412625),(1284,75264303285685782591512770),(1285,24360697873),(1286,75264229323044360119787688),(1287,139103993200816),(1288,1950088878576943126),(1289,1121523865061089449),(1290,8486331036855090659496),(1291,1540287703315832914),(1292,157236001693722),(1293,1292599619347955737),(1294,1121523315976634537),(1295,1121529913046130869),(1296,1396163716999209010),(1297,8560329705974331408578),(1298,136905574113496),(1299,1139547611231781084),(1300,129758143275051),(1301,1414180314733232170),(1302,1058470169796780186),(1303,3984978658962427789329),(1304,1612413468148555846),(1305,127558852591655),(1306,1558296054712582203),(1307,9298276039463033012434),(1308,139104933011692),(1309,6899861494274374975636),(1310,123709622329528),(1311,76473229105300411766177986),(1312,43985162944529),(1313,129757473153200),(1314,1139544312227045589),(1315,9335115476168519254210),(1316,9187519004480456163522),(1317,136905037242576),(1318,19193348113),(1319,101167352135815),(1320,96218408689806),(1321,1121530462130938039),(1322,139104933011676),(1323,43985431379985),(1324,139104060448973),(1325,1288079527045734425),(1326,1044962122311000233),(1327,12953452601),(1328,828762948696940713),(1329,129206576349357),(1330,1121529913382019285),(1331,133603213615274),(1332,188567989174286),(1333,873801143859667114),(1334,1058470171877130378),(1335,1666466567536140370),(1336,4746653355894328173782950527434919),(1337,544983389170769934),(1338,1540279456911474713),(1339,34760602292582301121052759),(1340,157234122432529),(1341,129208186962093),(1342,1558314196654506013),(1343,1878059874660343837),(1344,3039579),(1345,127008761372873),(1346,134702725243034),(1347,12953321617),(1348,129757875929257),(1349,1121523315976626377),(1350,15839338695),(1351,15839338672),(1352,127557309046929),(1353,623996742166823858302160109778),(1354,492747810991224017340240771176099479879714),(1355,1139544311555875029),(1356,1139544311555596466),(1357,1288070729878945814),(1358,864770297587687439),(1359,16980467932),(1360,73450951463264434129682626),(1361,139103993274569),(1362,102816082534539),(1363,129205166907531),(1364,136905574113464),(1365,129205167038618),(1366,1292601818639646749),(1367,9335142501614104477897),(1368,1094477526137757862),(1369,3948013103322144882702),(1370,136902151168176),(1371,8560329705972183711912),(1372,10552402401351715782670),(1373,9187505488733838868674),(1374,9187505488733100589209),(1375,1121502421899804825),(1376,76171514204269013838307544),(1377,1135044011537137865),(1378,71032952218554089573294274),(1379,139103993299117),(1380,1121523865061171353),(1381,139102986543277),(1382,139104932823221),(1383,139103993299149),(1384,8929291587603662266541),(1385,1089973926376145066),(1386,76171514204266814009647305),(1387,842273746773524627),(1388,9187518998433074962585),(1389,1121529912375042229),(1390,8412526040113757683728),(1391,106115020095641),(1392,963872585039691799),(1393,12618090917005437370455),(1394,15839133777),(1395,129205167079597),(1396,1094503914618151085),(1397,9187519004480590168217),(1399,157233853972505),(1400,8117364624684741795988),(1401,1121529911972421813),(1402,1544859473737998406),(1403,16980541613),(1404,16980541675),(1405,76473745663674071132037320),(1406,73450729886136926427529384),(1407,8707908152266621132961),(1408,8560329699376322068579),(1409,13208386729564038815814),(1410,1121515068766748853),(1411,76473745668181519855550658),(1413,139104597401773),(1414,1103507265045233832),(1415,129206576324753),(1416,8265136760399987286172),(1417,157236001693710),(1418,136902151168160),(1419,1121529913046393045),(1420,129757875806377),(1421,190767012429838),(1422,3039575),(1423,106114483224721),(1424,1121523315305160857),(1425,12618090910408166268950),(1426,12618090910408166268998),(1427,8965991420965225054342),(1428,34760011924705551143452694),(1429,11437373169657520111641),(1431,76473745636652473434833090),(1432,626472924513747514806054297794),(1433,12322888965331752443921),(1434,3394610777814538313753),(1435,463918595743883281),(1436,129207784300717),(1438,1139544861915709645),(1439,252231819058159630),(1440,139102986379445),(1441,139104530170037),(1442,139104530301109),(1443,2974031),(1444,563008783400542222),(1445,1121529913046163637),(1446,1139512972722692265),(1447,9187523502581115920545),(1448,136904701657286),(1449,463918595744129038),(1450,1040428282691272873),(1451,1121523865061171369),(1452,9335174018565091754189),(1453,599233708074473546525510582444),(1454,74961887345323140261191880),(1455,869296444452053046),(1456,157236269916174),(1457,127008761233447),(1458,1896072624640639014),(1459,1630433364417462314),(1460,1103514961828012178),(1461,1139547060603052205),(1462,1950085030084952078),(1464,7158165463547868733606),(1465,8966135548799832473746),(1466,1040432681274695830),(1467,8412584591307564245134),(1468,127555161399467),(1469,8523413684433464967302),(1470,32644945066125572801159182),(1471,9335151502766045298844),(1472,111829918476942290041921591),(1473,15369437304),(1474,11437499272096421175334),(1476,12953518253),(1477,127008760782983),(1479,9039913508549231493216),(1480,8486511133003174240295),(1481,136904701657254),(1483,9335174031210079281335),(1484,136905037054153),(1486,211692274780913678),(1487,1504258906229702670),(1488,8486511180284925698087),(1489,6715425589180903932050),(1490,463919145969459214),(1491,1540279456911474743),(1492,1121530463204548777),(1493,391843957598208014),(1494,29058351118),(1495,129207784399021),(1496,1089970077414260850),(1497,1116991675178483832),(1498,837768498281513018),(1499,8412526042313250930856),(1500,873801143859667117),(1501,106115020071065),(1502,1139547061408858292),(1503,864790096045736000),(1504,1135035764528513196),(1505,1040455773099180166),(1506,1035945574924869696),(1507,123709286932626),(1508,101716571013289),(1509,127008760971335),(1510,96768768532615),(1511,6862977020473640075402),(1512,1139539913509134509),(1513,102816082665626),(1514,102816753819818),(1515,123159598211216),(1516,8560316194625559216304),(1517,139103993397424),(1518,100953939833753197487767566),(1519,183631797108750),(1520,9187505475537685807239),(1521,8929066406522781909138),(1522,869297544769151130),(1523,247615514129579596624601300998),(1524,833262699832221838),(1525,8670987648018593210506),(1526,869297544567799968),(1527,13651108587333000773682),(1528,9335115476167445512386),(1529,134702725243019),(1530,130303873360038),(1531,70729023428980979902275750),(1532,1053944579802652841),(1533,5132056293794073867312695615029404),(1534,136905037242544),(1535,136902151110825),(1536,9187577554575019221164),(1537,9335115476167445463216),(1538,13355929156955920621615),(1539,1121523315976298665),(1540,8597223195221127954626),(1541,8744815164959368052930),(1542,2842927),(1543,16913465568),(1544,1121502422369714342),(1545,9150422813659485626426),(1546,9150404799260976144438),(1547,74959009283906837427200087),(1548,1121523865061171383),(1551,106115221545133),(1552,8929061902373466046630),(1554,1135044010999939241),(1555,136904298733721),(1556,9187532497135450030186),(1557,136902150979737),(1558,869294795721678902),(1561,19193520150),(1562,1139540463399223472),(1563,76473598022154291630325941),(1564,136902150955161),(1565,9150454355355390812312),(1566,9298276039463032750258),(1567,1121526064151470256),(1568,1044962120432033961),(1569,136902151151776),(1570,13208386729564038815782),(1571,106115154485424),(1572,1134986279256858705),(1573,8744810635517526139046),(1574,96768768458791),(1575,119860794843274),(1576,8634121163876014088358),(1577,1058471821681836236),(1578,129207986045146),(1579,15772459226),(1580,599232499111751435999570624679),(1581,1876144),(1582,1135033558256771143),(1583,792729752825888902),(1584,8707921672960638042284),(1585,9187523484988258820246),(1586,1094475876803190950),(1587,1089997561311977543),(1588,981870491076845706),(1589,8265136729060617158800),(1590,136902151168173),(1591,1053945129088696492),(1592,8633918500243850543278),(1593,968375087236792473),(1594,1562807901146923050),(1595,16980345005),(1596,1139547061408399533),(1597,130304678707373),(1598,123708011643025),(1599,124806650757288),(1600,8412557571359201657000),(1601,564559297457987292910505246854),(1602,9150566931049000927325),(1603,106115221545129),(1604,136902151102633),(1605,981896331747737756),(1606,1058452577610760367),(1607,579424854057182544332410159272),(1609,1094477526137757831),(1610,68915671629080378624761991),(1611,8265123248501996175510),(1612,103367622207080622914215958),(1613,8634121186418619629703),(1614,136903225057464),(1615,75263934283242612441890950),(1616,9298262511619103187123),(1617,9335169527057609007277),(1618,34760565385583354886971479),(1619,968375087236792467),(1620,1040432681274720431),(1621,69823878640316744065187990),(1623,106115221495975),(1624,623997044361196096786141708457),(1625,1058470166910853254),(1626,9298280542513306992820),(1627,76171514204268461733347497),(1628,1013416030842986649),(1629,11437499272096421175318),(1630,1121521114201645228),(1631,120409946644614),(1632,616567892008974100318041473176),(1633,1026919682631098536),(1634,76171477315255875388407976),(1635,869290946759827591),(1637,119857236893723),(1638,1288149350664855566),(1639,1008926170479853643),(1640,9187519004478308466856),(1641,139101979648157),(1642,139104060506337),(1643,117659959230487),(1644,8486186851289478258711),(1645,136354072371290),(1646,136354476015706),(1648,3357573160184586780686),(1650,3800277003555106373646),(1651,3800277003555106373649),(1652,2951812344557387202574),(1653,1360145915297792047),(1654,4464630029828476837902),(1655,3357573160184586780689),(1656,9150620988537844391975),(1657,183623408468015),(1658,1504258906229653551),(1659,1396163716999208998),(1660,1288061932712206361),(1661,1139544311555645621),(1662,134705208361141),(1663,1139536614840287388),(1664,26391433494550),(1665,97309933486102),(1666,1103505066156212320),(1667,1008926719497134103),(1669,16711983320),(1670,123708011569297),(1671,6899915550115562381485),(1672,138555110088899),(1673,1099011913835569335),(1674,1067480117562171565),(1675,157233317101585),(1676,1288079525166833681),(1677,3948013091778749390865),(1678,13208337187768711438383),(1679,1040455773099180175),(1680,8744783633163631526082),(1681,1121530462734844057),(1682,963869288183488598),(1683,138553499238486),(1684,1121529913381920857),(1685,12953444512),(1686,8523413693230766112937),(1687,106114684526745),(1689,123159664599126),(1691,1121529912375124149),(1692,136353804165206),(1693,106115020251311),(1694,1139539913844588713),(1695,9335079428676514062493),(1697,1013430876934242449),(1698,963849490866233359),(1699,136354475982934),(1700,76473745560083579966652502),(1701,8412710712440176263344),(1702,71637378225842415637741736),(1703,75264303285685782591324344),(1704,139104933011691),(1705,1121523314298642585),(1706,2029367053930761338902),(1707,157236270161967),(1708,238050374803503),(1709,8597209675625615868073),(1710,96216999378987),(1711,8117409660680814100507),(1712,86446313512106666805592078),(1713,157236001693743),(1714,770141377353924622),(1715,130304678666394),(1716,216198623187353617),(1717,96768164479022),(1718,1094503917571121322),(1719,623997043844691771269771002025),(1720,1139540462795186354),(1721,9187573052623585460403),(1722,1058458625931436205),(1723,75264635291046463315312792),(1724,391843957598208047),(1725,55011732994507992415272974),(1726,12953518126),(1727,9039931519648602062987),(1728,1139547609419391129),(1730,9187577551825501847724),(1731,68916815340722098231640220),(1732,10588949062300115591190),(1733,9335079442972581363906),(1735,1026919683100909713),(1736,1139547061072363626),(1738,8707921674059747000488),(1740,76473745596101382876012698),(1741,76473745596115127241236653),(1743,183623811121199),(1744,10552654602933063311407),(1745,806229551289401399),(1746,134702188167317),(1747,216198623455821838),(1748,8412557569709867106472),(1749,1026923531458674856),(1750,4665494015986939883255092139466890)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640691,get4 s1640691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf842c182630df5 0x91461a4a0587b6 0xf54340864b046e 0x116c5df856f140a) (w 0x1f7c23283a11b02 0x1f6c3f087e5099e 0x18cc5894a058106 0x1fac27686630d6a)) (q (w 0x1f745e280e50caa 0x6ac0418a05099a 0x1fa448489b50fce 0x13e232ac7a909e2) (w 0x1f9423c89ff08ae 0x2d4a22bc5610fb6 0x394478843509aa 0x1f7c26687dd178a))) (q (q (w 0x1ea43f3808308ae 0x19543f08909136a 0x2baa22bc0b50f1e 0x9bc15b44d588ca) (w 0x23c62d785d88cab 0x2efa32ac6550625 0xd844894aeb97a2 0x225c0ec83db0a4e)) (q (w 0x774297831b17b6 0x244e0d28bca83bb 0x2ff20a2c4d50289 0x3344292894303b2) (w 0x195c17d44d58a5e 0x13ac13b858d0db2 0xbee58385a509aa 0x11943ee80e503b9)))) (q (q (q (w 0xbec3df831b1642 0x13ec5838cfd0106 0x24243b387eb09aa 0x1f943d48457136a) (w 0x77605a87db0f1e 0x258a17dc7851409 0x12142f7431b83da 0x220226ac55508af)) (q (w 0x56c122862f1172 0x1cfc212811f00d2 0x1f6c3c783050082 0x4cc208404185da) (w 0x1d8c1ac84ad0756 0x1846cd84250a7e 0x133c02087bf1266 0x1f6c3f2803d0106))) (q (q (w 0x242417689b50f1e 0x1bf2020c0b503ba 0x11cc235859b15f6 0x1f9402088e30b56) (w 0x77448482ed136a 0x10627880b50fd2 0x10426680ed05f5 0xbb44da878f0fd2)) (q (w 0x10605a81dd1212 0xbb435584f909a9 0x3b408b40618ac2 0x133a034c2ed08ca) (w 0x1f6c3f2804100c2 0x242405a8069136a 0x28aa020c03d03ba 0x334c06b406183ea))))) (q (q (q (q (w 0x36040898cab1266 0x1194076812b06be 0x1a66a982ed15b2 0x1f6c3f2803d099e) (w 0x45e0ee8041016a 0x45c26780710255 0x51208bc1dd007a 0x340a099c7db09f6)) (q (w 0xb0c4ee82fb81b2 0x16540d281b9177e 0x177429385ad0b5e 0x1e3c2978aa9028a) (w 0x77417680410fb6 0x45c65f8133016a 0x104176878d1aa6 0x1cfa08bc0b503ba))) (q (q (w 0x1a403841338936 0x2b3c29f40698256 0x1f946a988d9158e 0x45c4da84cf0fb6) (w 0x1f6c0ee804100d2 0xf601e80b50fca 0x2422020c49b13ad 0x31d451a403d807a)) (q (w 0x13544ff406983ea 0x4c338806080e3 0x2ed4004800f108a 0x87c66140b58f46) (w 0x3112095c1e5022f 0x183c03041dd8356 0x13b41d0854d0d8e 0x35521d5c27703ea)))) (q (q (q (w 0x133466e441181ca 0x39447a881f0082 0x20c11b89270c86 0xcbc4ea82450eaa) (w 0x48c4868cf110ba 0x10960aa803d0bf2 0x11ae4118d071aa9 0x23d4411849313ad)) (q (w 0x2e3c3218d070bda 0x20c4778237124e 0x91413082670e92 0x20dc0d5832f13aa) (w 0xf421288390f62 0x5845de442582aa 0x21840ea87d482c3 0x11ce404884b10ba))) (q (q (w 0x11cc2fc8c7911dd 0xbbc0b0890d1246 0x109416582f905ea 0x31ba0b0c155007a) (w 0x176438b819d053e 0xeac3eb44259592 0x104407144738f7a 0x9dc2398831099a)) (q (w 0x1ef40d587d703ea 0x13346b1882081c7 0x18cc34c80411062 0x14ac28a86b50d66) (w 0x38c61c84250eae 0x218c42f81ab09da 0xbe42fa87bd10b2 0xeac23540e3981e)))))) (q (q (q (q (q (w 0xeae0d581f504ee 0x178c08d895f0b19 0x15342a387a103da 0xcd2208c3a10942) (w 0x204c3488083136e 0x25542088823099a 0x1ab4325869912ee 0x14ac28a86b50d66)) (q (w 0x1f2461c84250e92 0x20fc0d584ed0756 0x20e43d8883b106e 0x58460782f901c6) (w 0x2d2071c155007a 0xbd455b85071946 0x58c4ea833305f2 0x56a05ac4fb1776))) (q (q (w 0x31e44704161823e 0x178419882f905de 0x8d444f84068757 0xc540f6824b15a2) (w 0x141c08b424b862e 0xbd41778ab715a6 0x10460b183330662 0x2172212cb630471)) (q (w 0x1f52235c85f0246 0x22e417c824519d6 0x2d432f83310666 0x17e42fa846b02c6) (w 0x1a6c307830e816b 0x2574093804104ee 0x48c3dd87d50eaa 0x17d42358155016a)))) (q (q (q (w 0x2d6071803d0bf2 0x303c47d82f91131 0x143423c84cf016a 0x2d601e85f501c6) (w 0x11ce5dd8c790011 0x4d4248897b0bd9 0x1c39b83b108e6 0x2f0c29988d9000a)) (q (w 0xa440d28525071a 0x9dc26689f101ca 0x202c426895d0106 0x48c3dd87d5105e) (w 0x17e42fa846b02aa 0xf427d80e3016a 0x4d60a28c0e816b 0x21820a2c5f5101e))) (q (q (w 0x51405a83b18246 0x38c27d803d0bf2 0xb5608f82d4816b 0x25b411c81a507c5) (w 0x18432f88b91146 0xf8e0fa84790106 0x14cc23982d50e91 0xa440d285251786)) (q (w 0x208c2668d070106 0x7d441a812307c6 0x1f2409a883b04ee 0x2d43fd88390f62) (w 0x38c27d8155007a 0x15e444f832e816b 0xd842f78c770a46 0x228c12583d7090e))))) (q (q (q (q (w 0x207c6d0862f1172 0xf841f3882f099a 0x20c09187550e1a 0x51423583ab02da) (w 0x10440aa85f90bea 0xf427d80e3016a 0xcbc1338d4c828b 0x48c1ca856f113e)) (q (w 0x5143fd813509f6 0xf427d80e3016a 0x3e4009840e816b 0x1f1c0418ccc81c7) (w 0x5161308bb2826b 0x58c4ea833305ea 0x5843aa424b9776 0x8e4324860d0496))) (q (q (w 0x1f5442e895d0106 0x248c2fc890d0356 0x92e0aa803d0246 0x31fa16ac26118fd) (w 0xcc417a82ef10d2 0x7940ec8524872b 0x5121d5c2f5066a 0x48c198833305de)) (q (w 0x10921d5c3950756 0x290431783611172 0x1c341f0811f02b6 0x17e43ea875512ba) (w 0x11ac09181550106 0x14b21f1c5e10bf2 0xc7c190839d0492 0xc34602854d046a)))) (q (q (q (w 0x18bc45389771172 0x1c3408f815b0c56 0x212c3c1875512ba 0x48c0aa80830faa) (w 0x58c0b683e309d6 0x92c2fc846b0756 0x2382125c5e1007a 0xc862f0833110d2)) (q (w 0x99c13080f918dd 0xf8e13084ef0757 0x23842b7879918ed 0x22f42f083e3065e) (w 0x22f40508d708823 0xc840b684108143 0xf41258321816a 0x104607c840e8497))) (q (q (w 0x109622184390225 0x24ea239c3310079 0x1f544328755023e 0x8e42978a3288f3) (w 0x18bc4f888b918ba 0x20c40ad8361099a 0x20c1f3811f1482 0x5b43ab870f1892)) (q (w 0x217c0fa8c2b02c6 0xf42fa8c0f0fae 0x1f5a24dc24b02aa 0xfbc27b44ad90fe) (w 0x13561ab835b0a0e 0xccc1f1c1a107c5 0x178e07c8cc48a7f 0x197e62d833505ea))))))) (q (q (q (q (q (q (w 0x31fc61e84d501f1 0x30ac32f826704d6 0x197e01e88690a7e 0xf8e17783e3065d) (w 0x19c66c384cd0ed5 0x1aae60782f9065d 0xf8c35584d50755 0x2d401e865f02da)) (q (w 0x23ba05ac49b0496 0xccc133826115be 0x268c1d2804e8497 0x9d412481a912a2) (w 0x8d411c821d063e 0x229c45c830d061e 0x47c0ad862b0c5e 0x5b43a487030106))) (q (q (w 0x1fe43b8883302c6 0xf43e4824b03ea 0x2d43d8883902aa 0x2d4125803c843b) (w 0xf4190821c8497 0x13345a4882284eb 0x9d441f86911026 0x92c0b187490106)) (q (w 0xf405a8839043a 0x17e442e40b582aa 0x68c00987a4843b 0x9d6172832e8497) (w 0x223218fc0b5007a 0x1f543aa8881023e 0x87418f82450bf2 0x20c17289d50246)))) (q (q (q (w 0xc8601e8155016a 0x340219bc16d066d 0x196a1f1c1a501b2 0x7d4440811f04de) (w 0x11ac3eb87570212 0x20c2fc85f5181e 0x13541258bbb0662 0xc7c122826104ce)) (q (w 0x2d41728155066e 0x31ba084c321007a 0x22f413083ab04f6 0x31c4125431f865e) (w 0x9d413082671902 0xb9419b831f09aa 0x426084803d016a 0x18bc45c84071101))) (q (q (w 0x58c53c8748863f 0x1f418f83310643 0xeae17283370e06 0x9841338c8f11dd) (w 0x5541d587c904ea 0x42441c8835007a 0xe5403840b5816a 0x7144e441098ac2)) (q (w 0x13e41058981000a 0x121446c85b30ab2 0x9842f785eb18fe 0x14144a6832f04ce) (w 0x1c3213ac56100e2 0x4d42fc87d51a32 0x7b411a86490c1a 0x16ec26083bd0ab2))))) (q (q (q (q (w 0x9842f785eb18fe 0x9d4197824504ce 0x20c091856100e2 0xa4c30a439582aa) (w 0x6c0e783810076 0x8d411b87890432 0x99c13080990136 0x187445c832f048a)) (q (w 0x47c0ad8a410c5e 0x213c3878c490eae 0xe542fa87d70f0e 0x20c0b180b501fa) (w 0xf40aa847302da 0x8dc3348b908077 0x158413a832f048a 0x1b6a0e7c7b10246))) (q (q (w 0xc8c186830b0d7a 0x1dc441981cf107e 0x1d243e487b10ff2 0x18ac31788a71172) (w 0x1d243818321023e 0x5b4041803b0f92 0x55405a847302c6 0x2a3c449403b807a)) (q (w 0x141463f806f141e 0x424038816d0656 0x253417782f50ac2 0x5b60b68a868213) (w 0xbe405a8109181d 0x1ba01dc03d0076 0x5b4197889f0406 0x4263ce892a80df)))) (q (q (q (w 0x80c2b28ad31916 0x2b4a0e7cc5b1b0e 0x80c2b2848f0212 0xccc348876b1556) (w 0xbbc0e784cd18b6 0x1bc19782f905ea 0x36b418a406f9a5e 0xa7c5f9852f0a72)) (q (w 0x361c318889908ca 0x42649889d5099e 0x133419886911a4d 0x99c13081230212) (w 0x17e4251410980de 0x11245b686a509ae 0xd4c05d8049022a 0x35c44e384c1026e))) (q (q (w 0xa9414f81ed062a 0x2e3c4ef8bf30b76 0x17ac45e8d950926 0x20c12285610bde) (w 0x5b4037826704c2 0x55401d810913aa 0x361a024c03d016a 0x303a08acc7f18aa)) (q (w 0x2d401d81090092 0x31546614049807a 0x1daa084cc7f14da 0x4240a5c4cd0296) (w 0x52c08a416d954e 0xb2c1778b5f02da 0x99c13080830092 0x55405a806f048a)))))) (q (q (q (q (q (w 0x57a01dc03b007a 0x2c342f5404990f2 0x12b2037c56119fe 0x192430681350bea) (w 0x4d604182370106 0x1d2419186cd1999 0x4d43e48921107e 0x98403741358106)) (q (w 0xb1c13781a5026a 0x55426780ed18e6 0xcbc12289d5016a 0x1be01e803b05ca) (w 0x3640d286470461 0x156416182c103da 0x17ac63f8485053e 0x5542b080710bde))) (q (q (w 0x1c61978261048a 0x3b616183e30581 0xb940aa832f048a 0xea209ac03d0076) (w 0x2aa45298abd09f2 0x3e414f827d05ca 0x4d460782e51262 0xcbc4a6826100e2)) (q (w 0x2d401d82e50106 0x1be0378155007a 0x4541018c8b0a05 0x1c62678c7304f6) (w 0x3640d28d011239 0xb0c1608a4f11d2 0x1dac45e8690822b 0x140a09ac27b1902)))) (q (q (q (w 0x45409a8aab091e 0xcbc1228071099a 0x1bc49989d50662 0xf401d82e5016a) (w 0x1bc172895a80df 0x301201dc03d0076 0x23a409b403d89da 0x35dc2f6406f862a)) (q (w 0x2d61ff8a1c80e3 0x4560098c7f0821 0x4c00780090edd 0x4de2b08b18826b) (w 0xcc4197826b02e9 0x5b60a188688297 0x1f520e7c167163d 0x4d210cc82f024e))) (q (q (w 0x2fec2f74135904e 0x22f46408da88463 0xc363828adc84eb 0x2852190c07902b9) (w 0xe0650f827d09ea 0x3b21cac1a518c9 0x113c41040ed853e 0x37419043ab8e66)) (q (w 0xf8e68b86fe8643 0xffe0ad86930f41 0x3e2203c53b1425 0x1e44fd44119706) (w 0x12160ce8c7888e7 0x20c2247c56118c1 0x49c418449b895a 0xf0c25f44a38fae))))) (q (q (q (q (w 0x3bc078818a895b 0x11e623c885c89ab 0x18563eb81f510bd 0x26e2085c1990215) (w 0x191e173893118da 0x32c232dc27b18e1 0x268232fc2e30332 0x1c32334c0f90012)) (q (w 0x24641469199de 0x2852352c00f0346 0x3202355c2c1195e 0xcbc16182c703b2) (w 0xb8c33446ad917a 0x1af62998bc08cd3 0x1f1a366c19704ce 0x306236dc73d0242))) (q (q (w 0x316461047638a5e 0x21b43a34767942a 0x1d3432c476f93c2 0x4b609688ae8cb3) (w 0x2d23a6c50b1afd 0x48c24240b58a6e 0x14de1ad8ac4890b 0x2ea3c6c2e118c5)) (q (w 0x66465b40bb817a 0x1e7629d8a0c8f33 0x24aa32fc1230cbd 0xd5c56a47a598b6) (w 0x21e61aa897886af 0x14b2446c19f1b31 0x67c32e45018a02 0x19760cf88d68a5b)))) (q (q (q (w 0x35ba449c19f1a7d 0x316c48b48af8246 0x14de1a7853691af 0x21e21abc38f06ad) (w 0x316c6a5438f869a 0x98e131865c90f3 0xf5232ec19b115d 0x88c66148af87c2)) (q (w 0x17b439b8c36922f 0xcc248ec1a111b2 0x19a4356492b85ba 0x25f44774669917a) (w 0x24ce04189148d5b 0x25604a89ef012d 0x215a04bc4a90df9 0x3744f0494386ce))) (q (q (w 0x257e1a3859a92bb 0x1d5c4bcc07916c1 0x1fc24bdc70f1062 0x87c13a433f867e) (w 0x9d649588770666 0x142c1ae80971185 0x1fc60908a68812f 0x26860df891b12c9)) (q (w 0x24522a0c5410f49 0x1c3c3998c5d00f6 0x1ccc22989a39042 0x34ac0aa49b79042) (w 0x27be0908ab29373 0x5524f8c07b0e1d 0xb8c08542118422 0xc8c08f830a8217)))))))) (q (q (q (q (q (q (q (w 0x28161d08b7c93ff 0x283619982451a35 0x2596171825512c9 0x1be250fc4a114fd) (w 0x25e63e3873d12f2 0x285234cc6990f41 0x9bc0304a2b94c2 0x29a65fb823c94c3)) (q (w 0xcd23f8c7f11931 0xb8c6434a7984aa 0x2a9e619815494ff 0xc4a559c283194d) (w 0x330a11dc2c10476 0x320411d4ac583f6 0x2b3e1438ca68477 0x2b46142899f1351))) (q (q (w 0x167a56ac63302b1 0x267c56b4ad9884e 0xa0c0c3499f8506 0x167a56ec317062a) (w 0x4cc3ef44038806 0x1fa437287de8267 0x2bb61fc8bee95bf 0x2bee5918c670869)) (q (w 0x8f2487c90f06bd 0xe5a583c2570362 0x25ba021c53d0086 0xef407b496f82f6) (w 0x1efc01e87ea9613 0x21da01ec7e90fce 0x3044a44b1380ba 0x1fa4276841a8183)))) (q (q (q (w 0x12fa4a4c7eb0fbe 0x7845624b1f928a 0x100a562c2410486 0x3540a844038b62) (w 0x2cb620585a29643 0x14242bf4287850e 0x15d42c14b3b8a0e 0x2d2632582388aeb)) (q (w 0x330a5a9c4ed12ad 0x78c0234b5f84c2 0x24c2023c585072e 0x2db60d0819b05fa) (w 0x30925b7c52f0715 0x3344297852503b2 0x17c650385f0970f 0xd241a3801516e5))) (q (q (w 0x2e3e2b080f6971b 0x20c2168c2d10f51 0x160a5c8c85f0f42 0x49c23e4b959896) (w 0x27c64f883d49737 0x2f2e43686931735 0x15d6434826b0ae9 0x20e43928ccf1669)) (q (w 0x97437d4b358f62 0x22a46664bef82aa 0x24ee66580831276 0x12fa5f9c50518a5) (w 0x28925fbc35306aa 0x99c49c4bfb8b5e 0x306e526870c980b 0x2a8427a83c7163d))))) (q (q (q (q (w 0x30761b28400963f 0x26d2375c3c30dd5 0x1bb42564c218996 0x59c2ba44ad93b2) (w 0x1a6c3198a4d0e06 0x49c24988390f42 0x96c10887028aeb 0x15d2108c24504d6)) (q (w 0x13c44a284bf0786 0x17d44828835095a 0x15d661084cb0986 0x1baa5aec3c316b9) (w 0x23bc611c3bd0a06 0x3064213853b097e 0x31fa56dca5315b6 0x99c130832b096e))) (q (q (w 0x30661e386eb0aaa 0xb2c617c26f167d 0x12fc21385db0b3e 0x2f2c1cc83f11832) (w 0x1c9403d80db138a 0x124c0b381630e06 0x2b6e56d87b10986 0x30144348c4311dd)) (q (w 0x24142658adb1863 0x308426585750bea 0x1c05e83788aeb 0x161c55f8022920b) (w 0xf1c1e1826b02ce 0x17d441140238792 0x15d626585750793 0x303a448c9051121)))) (q (q (q (w 0x31244f84abf8996 0x228c4a284bf0046 0x12b41d0869709e2 0x130c249885f1722) (w 0x27c64188851107e 0x63404c822d06fd 0x85c192806703f2 0x2bc0c1830f0616)) (q (w 0x190433286370d76 0x237c31e89370c36 0xe8c1cd84150cee 0x1a8451a8b9b09ae) (w 0x229c47a89870c3a 0x18ac316862f0c52 0x1ec526836b06ca 0x1e1c624870f1482))) (q (q (w 0x266093884f101a 0x167c52988910bb5 0x2620c6c41d084e 0x63425f80998046) (w 0x27c42a18b1f10b2 0x30841938abf0b8a 0x15d441f8831024e 0x132c261813f17ee)) (q (w 0x63618285890926 0x1b820fcc40b0515 0x146c2cd422d817a 0x29842ce43258bae) (w 0x1a434d84eb0c1e 0x1a609383a10f42 0x166c2ce82f103f1 0x24e20fcca530bb6)))))) (q (q (q (q (q (w 0x26d21b2c2f7133a 0x29e21b5c18d09b2 0x2eec46a8c7f05ea 0x28dc01d836b02c6) (w 0x2fdc21c84c308ee 0x15d60c6842109b2 0x15fc27885cf0b35 0x219c307c92513b2)) (q (w 0x12fc1e38439124a 0x15d40c6842109b2 0x186e6ab88228aeb 0x8d4324860d0bea) (w 0x91412d81550106 0x15640f6836b10f2 0x219c4c483c70aea 0x13644928bf7097e))) (q (q (w 0x15d60c684210872 0x183e1e384390c1d 0x150c58f809910b1 0xc9c55f85c50c1e) (w 0x20fc25f813f06d6 0x20c443384cb0986 0x634210857510a2 0x2ada04cc5890926)) (q (w 0x4fe282819b0a0e 0x63641c8ccf1469 0x1b2a1b5c8c102b1 0x1104291457584ba) (w 0x183e2828507124a 0x2422320c25d151d 0x158454746658996 0xf1c54b84c08cef)))) (q (q (q (w 0x2c4235dcaa109ea 0x2fc44c746cb86a6 0x31fa3c3c5610dc3 0x10745bf47a18b66) (w 0x13c454b8b7e9123 0x342c29c88b4926f 0x14e434249398bae 0x110c116889a9313)) (q (w 0x22441928446845b 0xc14471822d0b56 0x132c2d589370996 0x20e40348822864b) (w 0x342c4c483249123 0x26433285ab0bae 0xc9604c86651aa2 0x20bc2fc806908d5))) (q (q (w 0x2eca034c8910bf2 0x984448c8ef0bf2 0xf9c477489b84ce 0x20c32c8135108a) (w 0xf9e58c86eb04c2 0x20e249bc0db1739 0x5540fa80e70bf2 0x9842c34989860a)) (q (w 0x2e6c0938b1a8b0f 0x146c2908c50933b 0x34ec14580bd088e 0x1bac26089450806) (w 0x13024f8c4cb04b6 0x16c42f385b307ce 0x29860aa806907cf 0x132c2f0849313e2))))) (q (q (q (q (w 0x24142d149f1860a 0xc144f884f116e6 0x2982482c4cb0d96 0xf0c375890f04b6) (w 0x124c482841d0982 0x26467f83250bc2 0x1e1a482c4cb0d96 0x33fc48289f18d76)) (q (w 0x241626586cb0132 0x2f458c85e70b3d 0x149c01680f3038a 0xec2988371088e) (w 0x2a34223402d8996 0x2dcc2d185e7017a 0x1a1401684f10b36 0x36c1b54a61924a))) (q (q (w 0x312c2fc81a50e62 0x1a140b18a8f166a 0x23b462d83330596 0x2434182849304b6) (w 0x33645a44a79824e 0x26743428a830d36 0xfc428585931736 0x29844c480690106)) (q (w 0x243453c81550076 0xc9404c85e10926 0x337418289050996 0x9843d0499d8996) (w 0x19dc07b85eb04ce 0x1e865f986850ac2 0x26448284bd133a 0x2fc45ca4905864a)))) (q (q (q (w 0x25940df80f917ea 0x13044a2840309e2 0x33fc12d8c470dd6 0x1b824b2c4cb0d96) (w 0x1a436585e707ce 0xc14249896502aa 0x132c04c8cff0bc2 0x1b2c04c8cff13e2)) (q (w 0xf9e48283250996 0x311c62d8893176d 0x3382370c97d04b6 0x179c3428a8f048a) (w 0x262403480830a16 0x55426585e10926 0xc941f389050dc2 0x12f43d046e18132))) (q (q (w 0x1e843708cdc8f43 0xf9c26583250132 0x9660b3825887cf 0xd7c20e822d088d) (w 0x13c41e385350a36 0xbc463f8b0b1472 0x342c2eb89bb03f2 0xc941f385ab11c6)) (q (w 0x22d20fcc099060a 0x1aec5ae422d88ba 0x2fcc4d843058d96 0x7e426c8908864b) (w 0x1bac12d803a87cf 0x136436584c108ee 0x11761f381f90842 0x84228dc56f0b0d))))))) (q (q (q (q (q (q (w 0xd7c49a818d181a 0x12e425e88351072 0x7e4210849308ba 0xc920c6c09907ce) (w 0x12f41824211896a 0x63410888351362 0x5120c6c09903f2 0x2dfc2c185b304ce)) (q (w 0xf0c04c83e70bf2 0x7e421084c1078e 0x5520a2c18d09a2 0x15fc12d85e700d2) (w 0x13442f08493126a 0x1a141c98867031a 0x51404c83e7117a 0x12f4192406983f2))) (q (q (w 0x7e404c8069028a 0x209c1168cdc80d3 0x1a604c81f900d2 0x2642d5842116fd) (w 0x5160fc806908be 0x2640a288bd0d09 0x1a60fc806908c2 0xd3c1a884cb0981)) (q (w 0xd4426584be8133 0x17e43fd4145869e 0x16ac25c818d9016 0xd1c2cd8099028a) (w 0x1a603480998692 0x23e443285fb0fdd 0x7e606d8926828b 0x8463ab89d710bd)))) (q (q (q (w 0x1d543dd812115dd 0x2b5434d422d8e62 0x1f41ec430588fa 0xc963f486fb0742) (w 0xf9e41885f70fbd 0x1f5c39e8aad12f1 0x20c3be445d8f8e 0x130e26584c28a6b)) (q (w 0x11dc25f835b13b1 0x3e22c3cbf70842 0x1af2370c27f03f6 0x2a9459346bd832e) (w 0x12b668584ac904f 0x23e61af841d15b1 0x1b8618b86e10629 0x26a2043c1c1010d))) (q (q (w 0x61a482c1c301e2 0x21dc262805d0252 0x161a4bcc90512cb 0x108423284bf0786) (w 0x1bb460744ad895a 0x12fc4a2842109e2 0x161e12d84cb0dd6 0x1f22256c4cb0959)) (q (w 0x1f5c26586ed8bea 0x36c6b28316933b 0x1ec439281430356 0x26c661c8c31106e) (w 0xe841ea88ff111d 0x217c3de8c490e66 0x55404189b10bea 0x132c25f80231872))))) (q (q (q (q (w 0x12b42788945133a 0x130c55f80690b0e 0x25f432340239842 0x2afc256899d0046) (w 0x8e61080690b0e 0x12b641885f3105d 0x8c41884cb0791 0xdcc0e085288047)) (q (w 0x4a40c383128793 0x4a655288271106 0x30ca096c12d001d 0x17cc3ea458781b6) (w 0x22ec3ea48278fae 0x26762658069111f 0x23ae1e383bd11d5 0xd6e1ad835d097d))) (q (q (w 0x26c620e84271a25 0x109c57989bb1981 0x1bb43eb49d9883a 0x27c626580690ddb) (w 0x30641338c4318fd 0xef437585551aea 0x5b45554a61878e 0x25145798d8482db)) (q (w 0x298425f841d084e 0x2bcc1338d94897f 0x219c21c8879078e 0xd6c0b684bf1576) (w 0x2afc2618c2113e2 0x1be2011c0230996 0x132c455416d80f6 0x48c4ce435b80d2)))) (q (q (q (w 0x228225fc02306b6 0x30ca261c6851576 0x1df43f448c19182 0x16444149f18e7e) (w 0x8c26586ba94c3 0x230606d88c094f3 0x8c67f86cb0f0d 0x14c464d478794f2)) (q (w 0x70609481c10792 0x230253cc8c10e49 0x214c3968aa18356 0x2ab64e38314954b) (w 0x2b56205859700dd 0x29e456cc5f90e61 0x248c48681ab167e 0x2cfc56c892094f3))) (q (q (w 0x18cc486808302b6 0x9040aa8d9f0d02 0x149c1ed809d06c2 0x3e429981db1522) (w 0x1304201826f04fe 0x22f40ba832b0dd6 0x2a460a5893d0596 0xccc4d2825b09dd)) (q (w 0x132c0a5893d1522 0x52e01184bf0cca 0x2a5c26083c3121d 0x8c45e814b09e2) (w 0x227a0a5c4cb0d96 0x13be476825b1772 0x12fc332814b0076 0x1c920a5c4cb0046)))))) (q (q (q (q (q (w 0x1d44868b3f15b2 0x2edc45881b304de 0x2dac165833319f6 0x704476825b09e2) (w 0x52c34284cb0252 0x8c25f8665117a 0x245c13389348253 0x16542cc85eb005a)) (q (w 0x50c458831704fe 0x2692016ca83117a 0x99c5af41b38a7e 0xcbc1658a788383) (w 0x20c137827f0382 0x50c458802d062e 0x132c09481550366 0x199445e814b0d0a))) (q (q (w 0x227a016c023097e 0x58c4ea803b11aa 0x199425f814b005a 0x1552016c4cb0046) (w 0x2a5c26083bd078e 0xb426587868253 0x33ec2a889688297 0xb43d0814a8367)) (q (w 0x2762016c0230cca 0x132c2d58b7f0842 0x28e41138a6a8297 0xec4dd8d8703f6) (w 0x33fc0a584651b02 0xb42d584bf0996 0x14ec2bf414b8046 0xb4091814a8843)))) (q (q (q (w 0x22f4261414b8046 0xb42d5814b097a 0x17ec3ea402d8046 0x13120a5c0690f7e) (w 0x25a433844c39626 0x64a29fc2531952 0x19c44748303159e 0x14cc29f803b12b2)) (q (w 0x1bac487857f120a 0x132c4d88285085a 0x1b2c26083c70786 0x26c401184cb19fe) (w 0x26520c9c02d0296 0x6f4649820d0076 0x12e44b288770986 0x8c0a582850326))) (q (q (w 0x6dc568414b805a 0x82433884d51352 0xef4475855912b2 0x4a435d84c1078e) (w 0x2ba44d8842d19fe 0x4a62658023005a 0x43c0db81b30605 0x21dc0788c931352)) (q (w 0x4a425e8bf312ca 0xb4011814b133a 0x148423b8446821f 0xa1c56b82e509e2) (w 0x1bc56a8ab301de 0x26c41428b7f0d96 0x22c44d7827481df 0x8c08784cb01de))))) (q (q (q (q (w 0x3be01684bf050a 0x259449580f10cd1 0x81c09488b112f2 0xa1418980ef15d2) (w 0xb4011810f097e 0x43e45088b481df 0x2e5c48284c30315 0x4a62d58d130816)) (q (w 0x32f447180bf0585 0x344c09484f115d2 0x2fe2d58b97050a 0x294c55d83c71471) (w 0x16ac05f87cd06b6 0x1a4011802d01de 0x48c43140238132 0x2d644c8402d8bea))) (q (q (w 0x16dc0f08bb080d3 0x14e411385d70bba 0x2124236838f1732 0x201c4248b2e8133) (w 0x212440388b50bde 0x3be06e88c6817f 0x353a04cc099017d 0x148c2c284fb0656)) (q (w 0x23741b088550a5e 0x1ec4038849122a 0x1cbc06e81730e16 0x218c2fb87eb02e2) (w 0x132441640bf8132 0x218c2178a7d0253 0x2b0c1bb85268297 0x181442a81a50a5e)))) (q (q (q (w 0x60c00c803503a2 0x211c2e2877917ce 0x10b403d88630efe 0x1a2406e8437130e) (w 0x237c35c86370252 0xf641eb83dd0696 0x1124228844b0296 0x1c2c03d8805108e)) (q (w 0x1fac0b8872f02e6 0x6604c88630bee 0x6405f81210251 0x18b431788f51146) (w 0x1cbc06e815d0c56 0x5cc385807b02e2 0x26443185f70fd6 0x64265881c8033))) (q (q (w 0xbc44348bb08033 0x1fac05fcc050662 0x6404c88630bee 0x1d4c0b580be8033) (w 0x218c2fb87eb0032 0x2b140aa40198132 0x22d42da85f08133 0x21244d3846707d2)) (q (w 0x2d5a05fc019100e 0xbc458241298a76 0x64e13086a28297 0x119c094814b1762) (w 0x1fac4038849134e 0x6405f88630bee 0xbdc39c81288033 0x2fe09181990a76))))))))) (q (q (q (q (q (q (q (q (w 0xd7c0d9c34912bd 0x230c51385ab0ada 0x32f40f0899a837b 0x14bc55485851802) (w 0x7462b8856309e2 0x6ac06f8a110d69 0x1f743d487e70a26 0xeda13acbc50e3a)) (q (w 0x1ef442c80df059e 0x17dc410873318ba 0x245438e427584ea 0x20c4d185f7178a) (w 0x1a9c13a8afd0612 0x112463f8d8f04a6 0x11b40de847108be 0x1ac21a5c4eb04de))) (q (q (w 0x1ea43f3851301be 0x268a1adcbc50e3a 0x55412e835b0bee 0x9fc13e80e104ea) (w 0x11c422f84490696 0x13ac137846d037a 0xf34029855884eb 0x23c019818b075a)) (q (w 0x9f414081c7011a 0x96c130804d01f2 0x17541ba827504d6 0x15fc278852b0a76) (w 0x26440e885831496 0x24942cf859b134e 0x6cc238846d08be 0xd9c4c1872a809b)))) (q (q (q (w 0x7b42ac839907b2 0x192c31988a3046a 0x20c219868f0d16 0x1eb4672890280a7) (w 0x1a9c0418cd700a6 0x117c224825b0f3a 0x14e122847108da 0x21640e8c69f0861)) (q (w 0x7443f3427598ba 0x244413a85f7178a 0x158c295858300a6 0x117c22484f11412) (w 0x14144c889a709d6 0xe8426483e680a7 0x10cc345896d0a8e 0x1fa43d481d181be))) (q (q (w 0x7443de42758e3a 0x9d42fb885f0e66 0x300465e891103a3 0x2aa427a855d0ae2) (w 0x26440298a4b0a5e 0x13ac2828599134e 0x6f4238845f0892 0x1341f881b308da)) (q (w 0x14e22f8b6e809b 0x117c02684c90df9 0x142457f8b6c809b 0x1ef42fb87a884eb) (w 0xd2e4f584328503 0xd6e38e85f70e65 0xdd642c85f70fcd 0x214a1bbc6331305))))) (q (q (q (q (w 0x96c0aa43ad86ce 0xd2428289a6876f 0x21442fb87e4885f 0x203c2fb87da8897) (w 0x1efc50283e6897b 0x99c35380830fd2 0x13241c58c7f04ae 0x2f0412285af08be)) (q (w 0x15fc2ae846d037a 0x1342e7850b134e 0x37c16287bc897f 0x1b04344843501b2) (w 0x13ac2ca83610a92 0x1a9c292852703ea 0x1f5c3c4825703b2 0x17dc488885f0e66))) (q (q (w 0x117c22484bf064e 0x2f042e985af08e2 0x15fc2ae846d037a 0x1342e7850b134e) (w 0x12fe05585a8858b 0xacc2a48297006a 0x25b419481030202 0x1a2c33586250cae)) (q (w 0x37c16784350d1e 0x1c3c27583610502 0x1a9c29285271562 0x73412b81d904d2) (w 0x213c42f87330f12 0xc9c2fb8911101a 0x12fa14bcbc1048a 0x40415980350532)))) (q (q (q (w 0xfd40e841018206 0xd401c80030c7a 0xadc11780948073 0x19e06480ab00ce) (w 0x16a403b81a90041 0x186401c80ff00ce 0x4041668617031e 0x1a3c32b86250c3e)) (q (w 0x25b42a481f103ee 0x157406f84350d16 0xd843d489a70afe 0x1c743f486fb09d6) (w 0x24443f187610fb2 0x1a9c29285271562 0x95c0ec826704d2 0x31fc0294039839a))) (q (q (w 0x157416282970072 0x269c4c8857f076a 0x142c238845f0892 0x173c5e085d30b5e) (w 0x24a423681bd009a 0x142c0f789a71322 0x10d201cc04d0b9e 0x14e06f81ab11a2)) (q (w 0x2f1437d807d1229 0x9a435389110e3a 0x1d72033c25704ce 0x1a9c608807d00a6) (w 0x96c00b818506ce 0x4c00780f904d6 0x1dac00488410e52 0x19e1228067177e)))))) (q (q (q (q (q (w 0x17dc3c482691345 0x2f642bf857100ce 0x117c22489a71322 0x13da033c47108da) (w 0x19e033834f09be 0x19a04acc5d1265 0x142c23681bd0072 0xe602685cf0b5e)) (q (w 0x7042c284e70659 0xd241a284bd0ab6 0x173c2e980391412 0x6f4026850b0b5e) (w 0x16bc084403988da 0x3dc37e80110aca 0x13241f2842f134e 0x13668584e90996))) (q (q (w 0x168c2d7856501f1 0xd1c1a781b301ee 0x14e45a740678692 0x3652055cd0b071e) (w 0x160c130832b096e 0x19c055835f0ac6 0x342c02684e30992 0x984296404d8252)) (q (w 0x1bf42d780e280cf 0x13c45fd8c7e8157 0x132c26480670156 0x1d6c27b40e3934e) (w 0x68c0c982610246 0xd3c09481b30b5e 0x1340948d0b01c6 0x6f425e404d8072)))) (q (q (q (w 0x342c1f489a701c7 0x38a080c04d0072 0x22840de40e3869a 0x78408a418f8b56) (w 0x89c2eb85dd0b5e 0x342c1c78b990a72 0x15c463f80aa837b 0x2f642ee857f03c2)) (q (w 0x132c26481bd06be 0x6ac04f41c19a16 0x55451580830502 0x1654296824504a6) (w 0xdd42d784eb18fe 0x30cc47f8cf4813f 0x2f1c5b982c701b2 0x1400683171406))) (q (q (w 0xf341cc83b300be 0x94c11283bf02aa 0x2ac2b8852d043e 0x14bc2e88375013e) (w 0x16bc0e0852b0a76 0x6f41af818f1222 0x38c08084cb0992 0x17e01c8d0b009a)) (q (w 0x27e1b386af07b1 0x167c66b83f1086d 0x70665e829b05e6 0x20c04f41d19b2a) (w 0x94c28181550732 0x144c359868d03a2 0x13c42b1858306ce 0x1bf41ba852b09d6))))) (q (q (q (q (w 0x28942eb89bb0bb6 0x342c0de835f00be 0x132c48880e30992 0xe4026818f0202) (w 0x74444587968073 0xe642a783af013e 0x13ac28986b30d1a 0x140c2c1404d86ce)) (q (w 0x70463f405f8aca 0x1acc346804d00be 0xd9c27584f10a26 0xa04176835a809b) (w 0x2e5204fc0e501ba 0x6941298bd31672 0x30cc28b811b02aa 0x1a2c31986e902b2))) (q (q (w 0x3e404f84370d1e 0x16742cd829b07e2 0x24441ba8367009a 0x1ef450f87b681c7) (w 0x2324315873b0f5e 0x554041814702b2 0x9bc18b8a6b0236 0x1594278859d115a)) (q (w 0x335c2c18917022a 0xab4529832b02d6 0x132452a80e30296 0x29941ac835d09d2) (w 0xb2c2eb852b1376 0x119c26585ad0bb6 0x1a8a071c03906a2 0x16b407185d70afa)))) (q (q (q (w 0x5b2080c03908ce 0x1ad4319815d10da 0x14ac2cd84eb0a26 0x35aa0a3c5ad0bae) (w 0x145c03a8083034a 0xf6c45186e9173e 0x2884140416d86ce 0x167c0a3826f1a26)) (q (w 0x194c345843707e2 0x13241f3809f02da 0x404488837506ce 0xfb4503857d144e) (w 0x14ac16584cb01c6 0x299423385d70bb6 0xe600c80390b5a 0x25142d6804d0bb5))) (q (q (w 0x308c0e8404d898e 0xd642ed86fd09e2 0x275c39f4101878e 0x51e10885f70fd2) (w 0x155463f85af0201 0xf1c1de8c230842 0x1342d689ba8203 0x17dc4bd404d898e)) (q (w 0x18cc4518155064a 0x1a6c34b826304a6 0x12f427881470156 0xdd41b383e70896) (w 0x2bd408040ab9222 0x15fc29d80ab0aaa 0xd641e383bd0dd6 0xd9c2258493009a))))))) (q (q (q (q (q (q (w 0x3482026c91106ea 0x2ae2eb857f0b5a 0x2ac295852f0099 0x136c26c81bd0966) (w 0xe400c84cb0992 0x28c2026c44b097a 0x231421b40ab930e 0x6f20a3cc330203)) (q (w 0x141421788b51322 0x12c425a84a90dfa 0x24e20b6c5ab0366 0x16ac0d9816d08be) (w 0x20645d587b482db 0x6f60b58868831f 0x21a20e0c0230229 0x4a469b81c109ba))) (q (q (w 0x640b6804d1a16 0x1cf200cc4c90072 0x5b63e387d10efa 0x6601c84d90031) (w 0x14a0e0c0290395 0x1d7400b836700fa 0x4400a871f0ace 0xa7c3b340178016)) (q (w 0xb9c3b18a53142a 0x7460e58c5e80a7 0x26440a58193176d 0x7bc2c283c517b2) (w 0x48c297879917fa 0x138c2c1419398b6 0x8be1118a428423 0x8fc1178be111d9)))) (q (q (q (w 0x64c62d81cb0052 0x23b2140c123184a 0x8f41178bb705e2 0x316c0918c250502) (w 0xf942bb80f6845f 0xa5e27085da8503 0xa6617b82f1176d 0xb1662d82ad91da)) (q (w 0x7ae11e81eb047d 0xb142b281ff0b02 0x642c48193045e 0x160427c82808327) (w 0x572117c58317fa 0x1dac1b383f90202 0x2e2466b8841026a 0xa062c480bf0c8e))) (q (q (w 0xb1606e84a11795 0x19643948bb507f2 0x14a192c1350f12 0x10dc2188cd70892) (w 0xca45d6868e8653 0x48c1fc845d024e 0xca61158589017e 0x7b41cc85650ab1)) (q (w 0x47c4e589bd1056 0x1c8c3e383231276 0x48c19487471062 0x1d3c48c82c48653) (w 0xd9c39588290f9e 0x48c2c4832918ba 0x2fc09183250106 0x1d9c07042c58b12))))) (q (q (q (q (w 0x8ac0418281058a 0x5ac6be8589017e 0xa06264817302e2 0x642c488ed00a5) (w 0xb16270897d05ce 0x18ac45389730f5e 0x20c4391895d0646 0x6466581230e8e)) (q (w 0xc96264816b02e2 0xca60ac886d13e9 0xd845128a6f0a45 0x1a2459184370892) (w 0xca4315862d12aa 0x10b429782c519ae 0x641fc816b02e2 0xd9c53e874e865b))) (q (q (w 0x10dc1a7c3f918ba 0x18b447a868906b7 0xfe419683290c56 0xcb60b580190246) (w 0xc9626483250f8d 0x29f413786dd0d35 0xb9c38887330586 0x36466b8ae101ba)) (q (w 0x10b419283f9065a 0x48c00c817102d6 0xc9416280e0864b 0xc9645183d6858b) (w 0x1eda162c4cb0589 0xcb64f683a1154a 0x304464a80bb01e9 0x197c4988c810586)))) (q (q (q (w 0x369a07ac2e718da 0x554041831303da 0xa9420680c70236 0x23c26485db0296) (w 0x914265817101ea 0x162405f8013065e 0x24c41628b890032 0x282427d408f89c2)) (q (w 0x14bc668891b0bba 0x23a40ca40c79262 0x112400b87f286bb 0x17641ae8716802f) (w 0xa021aec0190b12 0x5c1ae85cf054e 0x5cc0b5846701a6 0xcbc12281550246))) (q (q (w 0x2fc0e280c7011e 0x5c416284cb01ea 0x1dd200bc0190b12 0x23c00b85db0e9a) (w 0x2fc5c484c902d6 0x2ab416280190b12 0x5e16284c902d6 0x5c208829f052d)) (q (w 0x162405f8b890b8a 0xd3c41440178032 0x23d44518325173e 0x23e0ae862b0c5e) (w 0x141c68584e704e9 0x23c1968810817f 0x2ff40418ae519ae 0x6466189170406)))))) (q (q (q (q (q (w 0xcac05f8ad30596 0x55400b82f705e2 0x3d4264812302d6 0x642c482c50996) (w 0x96c0c9401782e2 0xb1426580f5002e 0x5e0b880190b12 0x249a047c19d15a5)) (q (w 0xa8c17e40bf834a 0xbf40f08bd8818f 0x34e15181230b6a 0x1e408cc11902b9) (w 0x292c11389d28327 0xa061e2855884eb 0x13a2153c20712e1 0x2182162c16f08d2))) (q (q (w 0x140a016c5f9005a 0xf62192c56908ae 0x214128432d80f6 0x48458d8778810b) (w 0x296407b435d80f6 0xb445d543758992 0x12cc0a68895052e 0x6940d587e7071a)) (q (w 0xa3c1488be3053a 0x1f94137831116d2 0x55404184d10fb6 0x1f743d480e503da) (w 0x2d8c5e242918996 0x22e421b823906c2 0x57c316862f0d12 0x39414883150236)))) (q (q (q (w 0x132c3ee83f90f52 0x20c26487df0fd6 0x27ca148c1ed02aa 0x4040af42978386) (w 0x88c10f87a48203 0x1c740ed82e905da 0x40406c80dd0592 0x293c14b811b178a)) (q (w 0x1f741fc87e5062a 0x13243ef87eb0996 0x13b424989da852f 0x80c11087e9029e) (w 0xfe40b284f3177e 0x13243ef84cb0fba 0x3740a3429d83da 0x1f9c5e2829d0e3a))) (q (q (w 0x1f7c26587dd07f2 0x9ec18887eb0992 0xa440aa8083052e 0x274c1814147800e) (w 0x87c0a7889509c6 0xb1c0f48bbf0442 0xe34292802f0966 0x9ec0a381c30a52)) (q (w 0x1f9414882970622 0x20c26880070fb6 0x244c21b402f82aa 0x51e3048689056e) (w 0x1f9c2c084ed16cd 0x13ec1068c0704ae 0x14ec0f687eb0fd2 0x158433b8a46829f))))) (q (q (q (q (w 0x70e12287db0fca 0x1f9a117c4c9045d 0x2b745e187a90356 0x1cfc1178551005e) (w 0x70c3f7814514fa 0x8d411c8245034a 0x27a410481550106 0x7b434a86450fb6)) (q (w 0x13243ef83f9062e 0xbe26587dd0fd6 0x157424985e51309 0x1fa41d0854b08f6) (w 0x1f743ef83f9005e 0x1b043f584cb0992 0xbe18b81ed0d2a 0x17445df82530ecd))) (q (q (w 0x160c525857f0a76 0x2a7444041c38b6e 0x9145df825302aa 0x2fc44338a8f080e) (w 0x1f6c3f281c30ed2 0x17ac2da85b70bde 0xa463df8909136a 0x2efc17e82530075)) (q (w 0x2fc45478c9d03c2 0x17ac2db87db0fca 0xb341698500852f 0x75401e829d8e3a) (w 0x94c3f481550076 0x2efc1da8c230426 0x2e643f3853b06be 0xa5c2c18a4b0afe)))) (q (q (q (w 0x1f942f085c50f52 0x1f643b087e30fb6 0x16d42db85ef0fd6 0x1efc48489b50bd6) (w 0x133459987dc807b 0x1f9c32489490cfe 0x1fa4291829103ea 0x1bec1c487bf09f6)) (q (w 0x5542da83910ed2 0x219c2038bbf04a6 0x2fc454785b70bde 0x24242f5803d0386) (w 0x1f843ed87e5136a 0xfe422387dc8593 0x149c4f282bd07e2 0x13ac27c87df0732))) (q (q (w 0xb244b183250a06 0x32742038bbf043e 0xe244338a8f0722 0x1f9401e81c317e2) (w 0x16dc2d287eb0fb6 0x17bc24989090bd6 0x2a741ea403d936a 0x94c28181550732)) (q (w 0x101c1488bbf0fd2 0x219c325867f151e 0x1b141ed876917e2 0x1f9401e81c30d8e) (w 0x16dc2f78a390fb6 0x24244da85eb0b6a 0x140c2af83ae807b 0x2efc5558bd1064a)))))))) (q (q (q (q (q (w 0xf0c4338a8f080e 0x28e43ed87e517e2 0x70e2f585b70bde 0x292c21084f915d5) (w 0x17ac2db8a390386 0x163434c86d68387 0x2234189811b04de 0x13b45df87df043e)) (q (w 0x2e643f3853b11b2 0x1f942c18a4b0afe 0x169451c87eb0fb6 0x17bc24985eb0b6e) (w 0x26d401e81c30fd2 0xaec64b41c39212 0x2234189843b090e 0x32742038bbf043e))) (q (q (w 0x2fc41c48867151e 0x1f6c3f2803d0386 0x17ac2db85ef1472 0x1b4a01ec909136a) (w 0x1fa43df81d5053a 0x308c56981550076 0xed4109821f04a6 0x1f9c29d835f177e)) (q (w 0x160c525857f1732 0x16d401e87a9052e 0x17bc3f585a50b6e 0x24242e28a390bd6) (w 0x1f6c3f289b50bc2 0xf63ec87610fc6 0x208a0e1c5eb1369 0x20e424988d90a6a)))) (q (q (q (w 0xefc2f781550e92 0x13e410f825319a6 0x16d42d588ef06be 0x2e6429d81c30b6e) (w 0x24242c18a4b0afe 0x17f43fd8835136a 0x327423a41c3807a 0x95c0f0803b0bba)) (q (w 0x2fc20eac53b0b02 0x20d44da89090a72 0xf42fe81c30ff6 0x22ac0fa81188427) (w 0x121c392888d01ba 0x17bc0aa803b1072 0x16041228253064a 0x2424381807b0426))) (q (q (w 0x133c40987fb136a 0x17aa109c03d0bfa 0x20da148c9b519fa 0x149c3d888db1542) (w 0x1c9421f843d058e 0x55401d85dd03aa 0x76412b81e10b6a 0x20d429d85811662)) (q (w 0xfda0eac5fd0ff6 0xf5441b801b0a22 0x228c4e4809b1b3e 0x18bc0d289550c3a) (w 0x20cc61989270c56 0xdf403d83db0ee2 0x104c05c81488037 0x6c06c84470876))))) (q (q (q (q (w 0x219c54686cb02f6 0x17bc5f881550076 0x1694122822504a6 0x208c38185ab1076) (w 0x7544778213099a 0x26d42da87690522 0x20d43fd81c31212 0x20d4601803d0bfa)) (q (w 0x17f44da81c30ff6 0x6e4da85eb007a 0xf603a80830131 0x245403a80831ad5) (w 0x281c43385ec8133 0x6c28487fb136a 0x1e44569409b9212 0x9dc31587c912ee))) (q (q (w 0x1ec06d8b3f02ba 0x1c9427687b11076 0x101c22d82cb106e 0x24d464e83890a46) (w 0xd7c41d84fb0e06 0x16d42d588ef0ed2 0x15ec2bb809b0b6e 0x1fec2ae85091212)) (q (w 0x158441c856d0ade 0x161204dc9b50036 0x23ba05cc53b1752 0x1fec55e845b1b02) (w 0x275c3498aee8293 0x124c41187491242 0x17b43d888d90d0a 0x176c2eb82e10a72)))) (q (q (q (w 0x47c46441c38ff6 0x22ac41d811f84ee 0x120c3a483150b3e 0x17b43d884af090e) (w 0x26d4165829b05c2 0x133c0388cfd1212 0x33f40e18abb1026 0x1c942b088390ff6)) (q (w 0x14242b7856d0292 0x70e48489b50036 0x1f42248ba51025 0x17743818461106e) (w 0xd7c27d852502aa 0x76412b81e104d2 0x2e42c285b50b56 0x1fec0e188ef0a76))) (q (w 0x524392809b0ac2 0x6c284856f0ada 0x19ba04dc909136a 0x135c1cf83a7070a) (w 0x1a8423f847d0206 0x18a400f88f50c46 0xdac4f1862b0c5a 0x7e22780db1382)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048975366),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,136904298733729),(12,16711950450),(13,15839527104),(14,12619077197077225750535),(15,145657470359730513838448552595972283383833),(16,130868802688602808906743815),(17,133605495619799),(22,133053859905633),(23,126946140297083220592377920),(27,84629271881429188815798289),(28,136904298954866),(29,15033811097),(30,8412557572458780344335),(31,136904701575352),(32,1558304301452582941),(33,4381525423837087609684343861354641),(35,574469467897426504578755592326),(36,166577756618766),(38,1135044010396090482),(39,128451098641342737766514699),(41,616567287546068798802306121896),(44,96768768655499),(45,129207784038539),(47,129206576562349),(48,11585037213481465954351),(51,9187433426190589239469),(52,626472923923402158253639598274),(55,981887535050621074),(56,76473745668175471400386712),(66,842269349196734603),(67,1040428282691068039),(70,11678122127),(71,1089973926376087722),(74,76170812696490282544652313),(75,9335147001915733975254),(76,6494001559868256337945),(77,15033958496),(79,9298280515022361387031),(80,9335038892431845507240),(83,139102986313901),(85,1896140244672897094),(88,127242468005662085500534803),(89,534854176828936409132123234440),(90,1121523315976626345),(92,136905573925033),(93,12550594707),(95,752127529204236302),(96,133605830647955),(99,9039769388963176186008),(102,9335079442970366541992),(105,42041886293350019106621158532398366872),(112,117660227911766),(113,1121529912979325136),(115,9150639005139001606187),(116,9335115476168116551856),(118,9039733359066577502255),(119,396364600662245401),(122,75264561459018777228664984),(123,1062978719844090060),(124,1026919683100868776),(128,3210102802479558344718),(130,127007553093801),(132,8670951598329846628490),(133,8929264569304701395113),(135,626472924513711482160274931906),(136,65289410719586457463455889),(138,73450656238788712510881960),(139,1026919682966642856),(140,216198623455789070),(143,4243142982560129671197),(145,16980582593),(148,136903694753961),(149,1049464069583937707),(150,8412557569709195894923),(151,4496506894),(153,8043645193034236928064),(154,981883686357368922),(155,1139539913844727977),(156,119859250954395),(157,125903880405126),(159,127008962429102),(162,16913465536),(163,1042415336882693115867868577814),(165,1121515068766822581),(167,60152617728492460773728778661114495040),(170,1425454),(176,157234122432526),(182,70730204065627242857185294),(190,67706376834039782910918800),(193,194621209395299),(194,873790146729820294),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(198,16644833475),(199,69521130654015936266649614),(200,873791246241448070),(201,216198623455789073),(202,873797843311214726),(209,107214464712872),(217,16376553667),(222,123708011552925),(224,1035927981128999055),(226,819750800968704134),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981128999046),(231,106114483200145),(232,69519950035413760782499974),(233,1053965472737525835),(238,108203104088588605979025455),(245,8597218666330316988586),(247,15571148995),(252,2029358046731238055950),(261,837765199746654346),(262,1053937981860438154),(263,1053944578930204810),(264,129757473013921),(266,247617025176164643819313709072),(268,1117012566838542363),(270,136355146186849),(278,86447346507247450219020379),(279,9187568549575324868784),(280,626471715551034407630742618268),(285,564557181985426464443366473896),(293,8412544060560386654376),(296,842269349196734606),(300,106114617417873),(303,68915893003520062491336849),(305,1121512868468334737),(310,129757942718631),(312,75263528346763511171645526),(314,136904701509805),(320,1058460825156141226),(323,1094498968694874259),(325,837769598330101906),(326,1089973376620331187),(327,1089971177462849682),(332,75264044855604722401665196),(336,544755279328478220417351524496),(339,1058448728514699406),(340,1139547611231748280),(342,9187505475537081852076),(344,8966176092743229816966),(354,564568668108990981562980049041),(362,1022423230366228648),(365,2332704912893443004169322554933270),(381,97316912881702),(383,1116998273120755879),(386,414381199000289302),(387,138552827387990),(388,117660630597718),(390,810742502202146832),(397,139103993348139),(398,157240564826126),(399,86747548829283254440157198),(400,1288077325338091537),(404,1288131758479073302),(406,183623408467985),(411,106115221364881),(412,117657945169943),(415,188030850195478),(416,194621209362531),(421,26599578134316626766872598),(423,856730677998323770544490209351),(427,1135044011537080521),(429,57496048025773359164736260031914852374),(430,4612167953617241948177),(434,1121515067424448672),(437,252231818252861462),(439,12027736550504451858438),(442,1139540463869247713),(443,238050106269721),(444,69521204589670402100478086),(445,126458200121478),(447,108816532174561988472799270),(448,616567590478459443214514765992),(453,8560329705974532849858),(454,127008761258150),(458,1094475876803190823),(468,129207784661197),(469,9298122867041077305433),(470,1053968763756142663),(472,1139543759584690290),(475,12953460782),(476,1639378441399312428),(479,129207784546474),(484,1040455773166362759),(485,1135035764528775309),(489,1504261105521393734),(497,10552501459652729757722),(511,481935743770640398),(512,282280555275775397087943393298),(513,1139544310817661106),(515,136903694672041),(516,1094498968963571890),(519,8966135553199758000274),(524,4125806661722910743014263376384913609589063714),(525,1630361895557619754),(530,7933050312382290796692),(541,133055739748507),(549,16913309888),(550,1117015867252736089),(554,1135035757280059467),(557,136903694557337),(558,623987673119892091971343695919),(561,1040432131049119787),(564,8412728726838417309849),(565,1053948423999258730),(567,11812020305),(569,34759975017706603029930001),(572,777502516148493539412450148399),(578,139104462839981),(580,995413179554291858),(582,9187577560622870315190),(583,9335110971466762797228),(588,1135030266030686301),(589,10552672637127211581454),(593,1135026965348057115),(598,138555109883994),(601,8412728729037172129949),(605,13208337187767973240879),(606,16913031360),(610,133603213631642),(631,9334926305740165865625),(632,15705358563),(636,16242229475),(637,16242262243),(638,9335169514413695025309),(639,1621361843598065704),(641,129206173704365),(653,1139538263033782445),(667,1058473470882119885),(672,76171477274750966398550184),(681,127008761127081),(691,126456924520550),(693,1058458625931321514),(698,127007083323537),(707,157233854144537),(712,111829881506892948957519927),(723,9298249001915302977622),(724,2170465435547780508135207559380998),(734,1117027414004564148),(735,1117027414004367540),(736,1135041812513849524),(737,1135043461982617780),(751,139102986641621),(753,76171477315282263801692328),(767,1819522427232452672),(768,14351864145614343323654),(769,8633913992245169733770),(771,11437850617188719050774),(772,3449143),(773,123708011577497),(774,3514655),(775,133606166798551),(776,117660630065238),(777,14499591230488700059682),(778,9298212957725321977899),(779,14647165183078376472610),(781,10552546536331604877359),(784,14794739135668052885538),(785,3449113),(787,3416349),(792,1121530462063755417),(793,3547423),(794,1801508028722970688),(795,3187043),(796,3187015),(797,14647165200672710262850),(798,14942313105852063088706),(799,102816082608267),(800,129755862392977),(803,75264118642582117221253288),(805,3547439),(808,31131906138138427236147242),(810,11437823592292419944470),(811,3547447),(812,810742502202245148),(813,1053945129424298158),(814,9187352353150288101545),(815,1121529361075724457),(816,6288294751252320203342952284733454),(817,13208332681419566800943),(819,8633913996085943459883),(822,1035908187906162790),(823,2028466291749516060052333485178886),(825,702641815480746012),(826,1116972981198831736),(827,139103993143472),(828,1053922586415644778),(830,43985431379982),(831,3514703),(833,75263491412736369298186390),(834,9335079443521531822237),(836,3449175),(838,3514711),(840,614061785242683180695452770346),(841,2842911),(850,1026919682631073959),(853,8486371569801828384942),(854,8265010640367356575840),(862,1135035764461404329),(863,2973999),(865,2974043),(869,1008927827197239452),(870,1135035764461543593),(871,1292583126337929242),(872,287236849347309189185243791398),(877,981886983817609243),(879,3449209),(880,8966144543353965183130),(881,134156727574675),(882,1558304301049856026),(883,1558304301049856059),(884,3481959),(885,14832738480),(886,138553499009082),(889,481935743770910742),(894,9003105606939157643476),(906,684627416971264024),(907,1135041812513890484),(916,810742502202212376),(923,16980345037),(934,1103484724587069579),(940,264950604278852041718247383122),(941,1121531013027602608),(942,819735405792378934),(943,297137347420983308888509530152),(946,1053937981860438171),(948,1026937277300359313),(949,963869287847886934),(951,1288149350664855574),(953,1008886590141939808),(954,8043622687134687838346),(955,199018786103370),(956,1558314197728321565),(960,108211921663782136115421254),(962,101167351906343),(964,1135006073687965820),(965,139104530170069),(966,1121523862846480534),(970,102816082509963),(971,1425423),(973,13355924648408021164079),(975,247615514129579596624534192134),(977,819754099772031030),(978,1117022465396441256),(985,106114214731921),(1016,299616249482075197641676996622),(1022,19193315345),(1023,157236001447953),(1043,138555109621818),(1054,539769061058762446553242501160),(1056,1035926881885814886),(1058,1053941280395296874),(1075,1026942225639678146),(1076,12953428128),(1077,2941231),(1078,157236270161942),(1079,783720353071489158),(1080,824256599686439062),(1081,11142297321521979711530),(1082,12550750235),(1083,133603213631658),(1084,995414828620726448),(1085,101167352135703),(1086,15839617219),(1087,157236270161934),(1089,8965991420966902775942),(1090,34760417753075723381850126),(1091,1044961570743255174),(1092,129757942767789),(1095,136354475753530),(1096,1117015864971198632),(1097,1139517370165207197),(1098,725165861937872960),(1099,139103993397456),(1100,1121523864993988761),(1101,1117015865843679409),(1102,139103993348298),(1103,9334921798841869369497),(1105,3481935),(1106,2744623),(1107,3416379),(1108,2580767),(1110,9003105606937009922230),(1111,1504255606821888014),(1112,995398333932773533),(1113,9003105606937009897652),(1114,9335079445721964413122),(1115,1139531664957218976),(1116,3481903),(1117,123157785550906),(1118,2072805),(1119,2810167),(1120,252231818856939545),(1121,16980418780),(1122,2810143),(1123,396364600662245398),(1125,1292563332980850710),(1126,10588949044705714552854),(1127,1400667868462891030),(1129,1288079527045947421),(1130,106114617548960),(1131,76171514159212123890516140),(1132,9335079443522806939842),(1134,3800425643781877055505),(1135,14315123807345938333762),(1136,7121285487298574753916),(1138,123708011618457),(1139,869297544769192109),(1140,12550815883),(1142,12953518255),(1143,1008905284121591904),(1144,1121529913448792245),(1145,75264635327080758697967810),(1146,3416411),(1147,2842967),(1148,73450656252294015177212082),(1149,1135044010932404326),(1150,1135013220848730158),(1152,157785287868430),(1155,133605831155925),(1156,16644833472),(1157,127006881996969),(1158,136354475720758),(1159,626472621765747737291415683266),(1162,396364600662237198),(1163,1067478468093370536),(1164,8929260079443331440723),(1165,15503745190),(1166,1139531115671339189),(1167,116560246309013),(1169,136354878718054),(1171,216198623187353614),(1173,106115154485408),(1174,869295345141883022),(1175,102816619602090),(1176,16711983288),(1178,14564270256),(1179,2029353540382831616014),(1182,1116994424628682904),(1183,3449203),(1184,9298212957179056849065),(1185,1117019159478853703),(1187,12550750259),(1189,102816753819802),(1190,129205704016046),(1191,3122240455364105195389349438561857214248787978),(1192,16616688715103144019930474951534026758),(1193,133605831123122),(1194,3416435),(1195,35063091988392191936053318),(1197,12953518249),(1200,129207784136843),(1201,139103993348266),(1203,16980344949),(1204,139104060121269),(1205,139102986346675),(1206,3481963),(1207,4543804506497560867060990052827280),(1209,11585073225236054728730),(1210,13355929156955450859567),(1211,3416427),(1214,12953510057),(1215,35063092006408789468790858),(1216,129757875929289),(1217,157236001628185),(1219,3449191),(1220,9150639026029722034219),(1221,886434588447027815095504207910),(1222,70125667395848190443806784),(1223,9150648036531136757960),(1224,9187505493132019597506),(1225,8412692695292619317442),(1227,76171514204269013838266580),(1228,864788995325296698),(1231,69520134534379144305860742),(1232,1040432681274704047),(1234,9150454355355659141272),(1235,1026944424327389378),(1236,1094477526070509718),(1237,136905573728361),(1238,8966176068551893532811),(1239,106115154387104),(1241,16624574910307145563291670),(1242,16913268928),(1243,76170813101849437205921913),(1244,12953321518),(1245,136905573990569),(1246,40686628061198),(1247,8154384215269987958920),(1248,157236001456153),(1249,1094498968359362743),(1250,414381198463688726),(1251,119857237680263),(1252,127007620407462),(1254,252231819058135054),(1255,1292583676697788442),(1256,96218677125262),(1257,136904701509808),(1258,106115221397657),(1259,1558304301117038621),(1262,8560266647881624453293),(1263,134702725243050),(1264,157234122432534),(1265,436896997308579865),(1267,1099011914909311159),(1271,3948013103322346209294),(1272,70729244699792236700237838),(1275,96218878656654),(1276,23018520590),(1277,4243161012903637884942),(1278,396364600662482970),(1279,1414199006430904349),(1280,127008761110697),(1284,75264303285685782591512770),(1285,24360697873),(1286,58336574236444636603605009),(1287,139103993200816),(1289,1121523865061089449),(1291,1540287703315832914),(1292,157236001693722),(1293,1292599619347955737),(1294,1121523315976634537),(1297,8560329705974331408578),(1298,136905574113496),(1300,129758143275051),(1302,1058470169796780186),(1303,3984978658962427789329),(1305,127558852591655),(1306,1558296054712582203),(1307,9298276039463033012434),(1309,6899861494274374975636),(1310,123709622329528),(1311,76473229105300411766177986),(1312,43985162944529),(1314,1139544312227045589),(1316,9187519004480456163522),(1317,136905037242576),(1318,19193348113),(1319,101167352135815),(1320,96218408689806),(1321,1121530462130938039),(1322,139104933011676),(1323,43985431379985),(1325,1288079527045734425),(1326,1044962122311000233),(1327,12953452601),(1328,601697498894834647785387901062),(1329,129206576349357),(1331,133603213615274),(1332,8633913992795529773222),(1333,873801143859667114),(1334,1058470171877130378),(1336,4746653355894328173782950527434919),(1337,544983389170769934),(1338,1540279456911474713),(1339,34760602292582301121052759),(1341,129208186962093),(1342,1558314196654506013),(1343,106115154436265),(1344,3039579),(1345,127008761372873),(1346,134702725243034),(1347,12953321617),(1348,129757875929257),(1349,1121523315976626377),(1350,15839338695),(1351,15839338672),(1353,623996742166823858302160109778),(1354,492747810991224017340240771176099479879714),(1355,1139544311555875029),(1356,1139544311555596466),(1357,1288070729878945814),(1359,16980467932),(1361,139103993274569),(1363,19194560534),(1364,136905574113464),(1367,9335142501614104477897),(1368,1094477526137757862),(1370,136902151168176),(1371,8560329705972183711912),(1372,10552402401351715782670),(1373,9187505488733838868674),(1374,9187505488733100589209),(1375,16913465559),(1376,76171514204269013838307544),(1377,1135044011537137865),(1378,68915671633582329186009230),(1379,139103993299117),(1380,1121523865061171353),(1381,139102986543277),(1382,139104932823221),(1385,1089973926376145066),(1391,104580717454782197068726298),(1392,963872585039691799),(1393,12618090917005437370455),(1395,129205167079597),(1398,111829881547431942942285874),(1399,157233853972505),(1400,8117364624684741795988),(1401,1121529911972421813),(1403,16980541613),(1404,16980541675),(1405,103372086837060417840930838),(1408,8560329699376322068579),(1409,13208386729564038815814),(1411,100617059385513),(1412,8707921672962987213003),(1414,1103507265045233832),(1415,129206576324753),(1418,136902151168160),(1419,1121529913046393045),(1420,129757875806377),(1422,3039575),(1424,544757696995541912651406917772),(1425,12618090910408166268950),(1426,12618090910408166268998),(1428,34760011924705551143452694),(1429,11437373169657520111641),(1430,1094498968694833299),(1434,4746638510285263198006858000064571),(1435,463918595743883281),(1437,1876176),(1438,1139544861915709645),(1439,252231819058159630),(1440,139102986379445),(1441,139104530170037),(1442,139104530301109),(1443,2974031),(1445,1121529913046163637),(1446,1139512972722692265),(1448,136904701657286),(1449,35063092001903540909523014),(1450,1040428282691272873),(1453,599233708074473546525510582444),(1456,157236269916174),(1458,1896072624640639014),(1461,1139547060603052205),(1464,7158165463547868733606),(1465,8966135548799832473746),(1466,1040432681274695830),(1467,8412584591307564245134),(1468,127555161399467),(1469,8523413684433464967302),(1470,32644945066125572801159182),(1472,111829918476942290041921591),(1473,15369437304),(1474,11437499272096421175334),(1475,76171514168239666928992430),(1476,12953518253),(1477,127008760782983),(1478,133603750527158),(1479,1139539913509388492),(1480,104581381609640741120475162),(1481,136904701657254),(1482,8634013077484957196454),(1484,136905037054153),(1486,211692274780913678),(1487,1504258906229702670),(1488,8486511180284925698087),(1489,6715425589180903932050),(1490,463919145969459214),(1491,1540279456911474743),(1495,129207784399021),(1496,1089970077414260850),(1497,1116991675178483832),(1498,837768498281513018),(1499,8412526042313250930856),(1500,873801143859667117),(1502,1139547061408858292),(1503,864790096045736000),(1504,1135035764528513196),(1505,1040455773099180166),(1506,1035945574924869696),(1508,101716571013289),(1509,414381199000559638),(1510,96768768532615),(1511,6862977020473640075402),(1514,102816753819818),(1515,123159598211216),(1516,8560316194625559216304),(1517,139103993397424),(1518,100953939833753197487767566),(1519,183631797108750),(1521,8929066406522781909138),(1522,869297544769151130),(1523,247615514129579596624601300998),(1524,833262699832221838),(1525,8670987648018593210506),(1526,869297544567799968),(1527,864788439529537552),(1528,9335115476167445512386),(1532,1053944579802652841),(1534,136905037242544),(1535,136902151110825),(1536,9187577554575019221164),(1538,136902151053472),(1539,1121523315976298665),(1540,8597223195221127954626),(1541,8744815164959368052930),(1543,16913465568),(1544,1121502422369714342),(1545,9150422813659485626426),(1546,9150404799260976144438),(1547,74959009283906837427200087),(1549,1288165842534465562),(1550,2312449740690701925361026809258002),(1551,106115221545133),(1555,136904298733721),(1556,9187532497135450030186),(1557,136902150979737),(1558,869294795721678902),(1559,806175123316088846),(1561,19193520150),(1562,1139540463399223472),(1565,9150454355355390812312),(1566,9298276039463032750258),(1567,1121526064151470256),(1568,1044962120432033961),(1569,136902151151776),(1570,13208386729564038815782),(1571,106115154485424),(1572,1134986279256858705),(1573,8744810635517526139046),(1574,96768768458791),(1575,119860794843274),(1579,15772459226),(1581,1876144),(1582,1135033558256771143),(1584,8707921672960638042284),(1588,981870491076845706),(1589,8265136729060617158800),(1590,136902151168173),(1591,1053945129088696492),(1595,16980345005),(1597,130304678707373),(1598,123708011643025),(1599,124806650757288),(1602,9150566931049000927325),(1603,106115221545129),(1604,136902151102633),(1605,981896331747737756),(1606,1058452577610760367),(1612,103367622207080622914215958),(1615,75263934283242612441890950),(1616,9298262511619103187123),(1618,34760565385583354886971479),(1625,1058470166910853254),(1626,9298280542513306992820),(1628,1013416030842986649),(1629,11437499272096421175318),(1633,1026919682631098536),(1635,869290946759827591),(1637,119857236893723),(1638,1288149350664855566),(1639,1008926170479853643),(1642,139104060506337),(1643,117659959230487),(1645,136354072371290),(1646,136354476015706),(1651,3800277003555106373649),(1652,2951812344557387202574),(1654,4464630029828476837902),(1656,9150620988537844391975),(1657,183623408468015),(1658,1504258906229653551),(1659,1396163716999208998),(1660,1288061932712206361),(1662,134705208361141),(1664,26391433494550),(1665,97309933486102),(1666,1103505066156212320),(1670,123708011569297),(1671,6899915550115562381485),(1672,138555110088899),(1674,1067480117562171565),(1677,3948013091778749390865),(1678,13208337187768711438383),(1679,1040455773099180175),(1681,1121530462734844057),(1682,963869288183488598),(1684,1121529913381920857),(1686,8523413693230766112937),(1689,123159664599126),(1691,1121529912375124149),(1692,136353804165206),(1693,106115020251311),(1694,1139539913844588713),(1697,1013430876934242449),(1698,963849490866233359),(1699,136354475982934),(1700,76473745560083579966652502),(1707,157236270161967),(1708,238050374803503),(1709,8597209675625615868073),(1710,96216999378987),(1711,8117409660680814100507),(1712,86446313512106666805592078),(1715,130304678666394),(1716,216198623187353617),(1718,1094503917571121322),(1721,9187573052623585460403),(1724,391843957598208047),(1725,55011732994507992415272974),(1731,68916815340722098231640220),(1732,10588949062300115591190),(1733,9335079442972581363906),(1736,1139547061072363626),(1743,183623811121199),(1745,806229551289401399),(1746,134702188167317),(1747,216198623455821838),(1748,8412557569709867106472),(1749,1026923531458674856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1640691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c08d81271331 0x15843f487610fc6 0x26c2fe89b50036 0x1efc08f87ea803f) (w 0x120c39f83150b3e 0x7c3ef84af090e 0x17b4249809b0bfa 0x31a41bc401f936a)) (q (w 0xc54474841d138e 0x14e43df835f0d0a 0x1f7c51285d70de6 0x7c3ee84cd1576) (w 0x1f6c2b6850901b6 0xb2c00d85610fd2 0x1ea4179871d0536 0x26c2fe890905c2))) (q (q (w 0x33f44da85ed0926 0x2aec55e8070803f 0x242467e801f0bb6 0x6c3ed856d0a12) (w 0x7e04d85fd136a 0x1c61b085231789 0x312c60381a51315 0x15843f4890902aa)) (q (w 0x26d42b7801f177e 0x40e04d85fd0036 0x1e3c11f8795029d 0x1ba44b682690206) (w 0x1ec041868b0df6 0x245421a811b00ea 0x1fac27d807113c6 0x7c5df853b0ac2)))) (q (q (q (w 0x242400d89b50ade 0x17f43ee80dd089e 0x149c5e241038136 0x76c04c814986c2) (w 0x14ec08182a903c2 0x26d42b7801f177e 0x1f7422789090036 0xaca04cc09b0bfa)) (q (w 0x149c1378361119e 0x53e55e845a8207 0x1f9c37d84ed145d 0x13ec2c2852507d6) (w 0x76c06d835f0fd6 0x1ea42da85ab03c2 0x284c2eb85dd0742 0x2642668abb0fbe))) (q (q (w 0x2efc29d814f0e3a 0x15843ed87e9003e 0x26c2fe856f0ada 0x26d400d85090aba) (w 0x34c2ee401b9212 0x7e29d8a130bae 0x7c26c84df00d1 0x137c38b80b8803f)) (q (w 0x13ac03840698332 0x1a242c58099886e 0x574315862d12aa 0x16141f686fb00f6) (w 0x1a42ee898d03c2 0x16241fc801f0fde 0x1f6c3f280190a76 0x37407e84c90fbe))))) (q (q (q (q (w 0x1a600d84cb0fba 0x1c7404dc47108b5 0x243a034c01b00d2 0xd641f285370a66) (w 0x356c51f40d386a6 0x228c1b08d9e8387 0x1b54293815507b6 0x162c0ec8257112e)) (q (w 0x13e41fc8d3d0a66 0x13ac0e18a450fd6 0x1f942b080d301ee 0x1f7c26587dd0fb6) (w 0x1a40a2801b0992 0x17243468b2481a7 0x13b42c589570dae 0x1f6c51180710fce))) (q (q (w 0x1f7c26587dd07f2 0x2d4a0eac01b0992 0x14ac29987e7178a 0x1fac27d83f903aa) (w 0x132c3ee83550b62 0x1fb400d84c90fbe 0x34c3f48069028a 0x18cc55c41d58b4a)) (q (w 0xcb43df86811562 0x1bec03e8d1b06c2 0x7841348155072e 0x9140ec825703c6) (w 0x132c3ee853d17b2 0x169406987e90742 0x6642df84c90fbe 0x1f6c03481d5134e)))) (q (q (q (w 0x2a22069c01b0fca 0x34c1af890f0ada 0x1f9400d81d5134e 0x17b403481450fb6) (w 0xffa069c069028a 0x9a40aa86fb00fa 0x161409087e904ae 0x136c39f853d0386)) (q (w 0x12e425888b5096a 0x1f6c3f280d30926 0x51400d84c90fbe 0x52448a40d380d2) (w 0x55437d871d00fa 0x76412b826908d2 0x1f942bf85850ada 0x51426587dd0fb6))) (q (q (w 0x34c26f844900d2 0x241c3f541498036 0x15743f484f114ee 0x1f9c4c7890f141e) (w 0x524299853d03ca 0x514069844909be 0x1f743ed87e500d2 0x6c26487df0996)) (q (w 0x15b42ef835e80d3 0x13643ed87e50b06 0x17ba069c01b09be 0x6c26c80d30af2) (w 0x1ec5f740d38726 0x15541cc888519ea 0x13b43f48563045e 0x1a2c45186e90a26)))))) (q (q (q (q (q (w 0x1f9c5e284f90862 0x14bc4c880e307f2 0x1f940698145009a 0x1f7c26587dd0fb6) (w 0x1364224852b0992 0x3da069c01b09be 0x29344f8862d0156 0x1f7c39f812100f6)) (q (w 0x26f2055c01b0992 0x4844f88da71452 0x20c26487df0e7e 0x1bec32081550036) (w 0x1f9c5e282450156 0x22d425a8531151e 0x132c2f784930972 0x14ac3ed87e50036))) (q (q (w 0x1ba458187ea8157 0x2f1427886970dfa 0x1cfc29889d70fce 0x12e425888b50bce) (w 0x1f6c3f284cb0926 0x14ac00d84c90fbe 0x38e05585610fd2 0xb1438e845301dd)) (q (w 0x1f944de807b0df6 0x16ec2f640ef8fb6 0x2f14298814986be 0x1f743ed87e501de) (w 0x1fa41d0856d0996 0x6c26487df0ac2 0x38c56687ed0aee 0x1a4055856f177e)))) (q (q (q (w 0x1efc54285ec81df 0x38c077811b024e 0x1f7c055856f177e 0x2ae034801b0992) (w 0x2efc2768a2d0fd1 0x1a42d28a8512ae 0x1f9c3ee83f90a56 0x162427c84cb178a)) (q (w 0x2ac0a2852f009a 0x1f7c09387bf0236 0xba071c01b0992 0x176c04f84370d12) (w 0x46c09387bf01c6 0x1341fc858901a6 0x2f1426487df0fba 0x132c05581450a5e))) (q (q (w 0x974626402f8036 0x1ba437d878f0a2e 0x1a2c03a807b0106 0xfe429584370202) (w 0x13243ef87dd009a 0x5142978bc50fce 0x38e00d84cb0156 0x44c34180cf0b81)) (q (w 0x27c38e85db112a 0xbc07180d901ba 0x34c26587dd09a2 0x2ac0a2804d0b12) (w 0x1e143d4402f8036 0x364072809f0a2e 0x48434b80e30dd2 0x2f14017873f14fa))))) (q (q (q (q (w 0x13429783f90fce 0x14ac05587ef028a 0x13243ef84cb0fba 0x27c04c402f8036) (w 0x11c44c685dd0b16 0x1a2449f8a5b0e3a 0x11f434d86950c66 0x51402684a107f2)) (q (w 0x1f7c26587dd0fde 0x266017801b0992 0x2ae0178cd50035 0x1fac3df80e505b5) (w 0xb7c37e8bd50f52 0x152c38e84eb03da 0x18cc4b68a5b0a8e 0x12c423f869b0d2e))) (q (q (w 0xe8415185ed0926 0x15842b787e9177e 0x1f7416580ab0aba 0x6c26487df0996) (w 0x33e39f809900d2 0x1f9c3c78b750f51 0x13b404180d901ca 0x1c43f583d91652)) (q (w 0x25b42a384eb0dfa 0x179c23f86971146 0x132c3ee84930962 0xe842ae80cf005e) (w 0x26405585610fd2 0x6c26487df0e7e 0x10dc47b8ade81a7 0x1fac27d83f900e2)))) (q (q (q (w 0x3642f685b300e3 0x1f7c26587dd0586 0x33c017801b0992 0x2efc069896b0ac2) (w 0x26403480ab0ade 0x1c43ee40cf8e7e 0x6c26487df0996 0x1b0c2a34071805e)) (q (w 0x2a641f884eb15be 0x39403885b30b3e 0x34c4b580cf0f52 0x15bc3f48bbf0742) (w 0x1f74055855d0ac2 0x6c26487df0996 0x26639f809900d2 0x36407282c30f51))) (q (q (w 0x17b42d982a300e2 0x15842b78bbf12d6 0x132c3ee84b90156 0x2ae04c80690036) (w 0x1c5c15283cb02a5 0x138426c84df1412 0x34e2ee85d9019f 0x15fc2c084e315e1)) (q (w 0xa8c2158bbf0aca 0x28242eb89971582 0x1624069809f00e2 0x2640558145009a) (w 0x132c3ee87db0fca 0x1c601780690036 0x359c18b821f0b01 0x1624069894b177e))))))) (q (q (q (q (q (q (w 0x1f6c3f28145009a 0x1efc08d802f00d2 0x1c4090873f024e 0xbe00d84c90fbe) (w 0x17b418b8a85122d 0x1cfc01784b90bde 0x46c09381210f7e 0x1f943ef806900e2)) (q (w 0x11a017c01b0992 0x14e41bd816502d2 0x269c1af838d09d2 0x3c2da8991030a) (w 0x31fc5d980130012 0x132c2b6856f0346 0x17bc461802f0bf6 0x1a600d84b90bda))) (q (q (w 0x159a038c14f003d 0xe844bf81ef09da 0x1fcc3fb880307f2 0x14ec01c80710016) (w 0xe646184c90996 0xd542768d2d10ad 0xfe427d85bf12fe 0x207c40585a50b12)) (q (w 0xe344a140718742 0xc4c08d8595137a 0x7b408c4099862e 0x2ac43dd80e50132) (w 0x5540418b7d0faa 0x9140ec825703c2 0x16c41af853d17b2 0x20bc1d0807110c2)))) (q (q (q (w 0xe4405881f1b22 0x1324265856d0ac2 0x17bc2ae88c30bf6 0x10da038c5ed0b4a) (w 0x13ac1b0858b163a 0x17740ed8a1d0a4e 0xbc03880688133 0x26ea034c01b0972)) (q (w 0x7a055c0b909be 0x1fdc09a801f8136 0x23143fe409b8992 0x1cc438680dd086e) (w 0xd84274816502d2 0x215c29885230716 0xfe427d897f09da 0x269c2a183a106be))) (q (q (w 0x3644417873710c2 0x16cc2dd880b103e 0x15742f685a50b6e 0x12e446180690bde) (w 0x17ec00d84c90996 0x5bc3864069805e 0x296c52684e90e62 0x215c31985310716)) (q (w 0x25fc24084ed0d36 0x13ec4d3835f07f2 0x16942d985bb10c2 0x48440f880b109a) (w 0x36442f683a1153e 0x2e62f7855d0ada 0xfe44ab84ed10b9 0x215c4308aaf06ce))))) (q (q (q (q (w 0x26042d285b30a56 0x34e41785eb0afe 0x1c340aa8d5d0a95 0x1d403d808312da) (w 0xe844eb83ff0d2e 0x136c069855d1b22 0x213405c8493116a 0x484265881f1016)) (q (w 0x55205cc4c9105e 0x14f4041858504ae 0x124c45a84db07fe 0x15bc6c88bb300e2) (w 0x1324417880b109a 0x140c42e40718bf6 0x20c4de83ff0732 0x4541b3825302aa))) (q (q (w 0x15fc4c0853d10ae 0x124c45a84db151e 0x1c42f585ef0b7a 0x132c40f880b109a) (w 0x2e42fd84c9105e 0x13243aa882f0242 0x6fc38340718bf6 0x7b44e882430dee)) (q (w 0x25b42a3854b09da 0xfe446984810d2e 0x55452683a100ea 0xe84367815b0106) (w 0x2b3409a40b987f2 0x13b43ac40d38992 0x159c652867881c7 0x543f987f706ea)))) (q (q (q (w 0x13e4295800b0022 0x2e64525857f116a 0x132c2f7849309b6 0x3be45e85890992) (w 0x14e445a80e31005 0x13642f385d70a56 0x38e1fc85610926 0x211405cc1210171)) (q (w 0x16942db80390cb2 0x15842b6855d0bda 0x1c400c80ef0ade 0x214c05c874e8073) (w 0x13642f380e3144a 0x15842ae88bd0072 0xe6038801901de 0x361c6a485b7021d))) (q (q (w 0x1fcc184801f1322 0x34a05cc4c90996 0x7c4c885b7021e 0x2e401c87f70136) (w 0x22f4077856f0ada 0x6c26480710032 0x289200fc069005e 0x176a01cc52f1412)) (q (w 0x2b8c21b8449013e 0x12f401c8859069e 0x51402683f90896 0x7c41884cb1042) (w 0xbc2fb801b0992 0x287466b835a8073 0x16e43c4814f080e 0x158c4c88ac306be)))))) (q (q (q (q (q (w 0x162c27585550aca 0xe8442f80390b4a 0x255434484810732 0x12f4315862d11ea) (w 0x1341fc85890896 0x20c42658821028a 0x17dc00d84c9003e 0x36940894039805e)) (q (w 0x11c4691816f0586 0x27c39987bd0e1e 0x296c4698a4d01b2 0x20843ab803902b2) (w 0x6c26488310996 0x7c0a2802f0bee 0x1a0c4d384e88073 0x27c06e873302ca))) (q (q (w 0x12cc265882101b2 0x51402685891586 0x112c25e802f0bee 0x162a034c01b003e) (w 0x31744aa88fb1602 0x2934520862b06ce 0x20841ed83ed0e1e 0x23ec29140718bee)) (q (w 0xd841b38c5d09d6 0x1ec4aa81010b16 0x5a40ac870f0c56 0x12cc034807109d2) (w 0x162422584bd1586 0x20840a2804d07f2 0x132400f88310996 0xe401785f70036)))) (q (q (q (w 0x1c42e780ce80e3 0x162422584bd0b4a 0x6c00f8145009a 0x36244e040718072) (w 0x11c4399809b81ba 0x5a46a1409f8892 0x3174080807b0e1e 0x2b0c51280690966)) (q (w 0x12f401c8071013e 0x1341fc85890896 0x20c42658821028a 0x17dc00d84c9003e) (w 0x1ba45814039805e 0x10dc516868b10be 0x252c62e84f90f12 0x176c512852b11f6))) (q (q (w 0xfe42c480ab0bae 0x132441884cb1042 0x217c1038aa680e3 0x162c13784ed0632) (w 0x1a1c31989550b1e 0x216462e84370d1e 0x138c51d409f8bee 0x14bc04c878904ea)) (q (w 0x2a142e0842b013e 0x162403480710b4a 0x20840a2804d07f2 0x4843ab811b0996) (w 0x20c401c81270fae 0xbc2fb801b0992 0x9740524069803e 0x20c387815500da))))) (q (q (q (q (w 0x1ccc4fd807500f6 0x138426f84711322 0x4843ab80690892 0x12f4225804d0072) (w 0x7c4108831028a 0x132c264802f0bee 0x2de44fb401b8036 0x24043fe401f84a6)) (q (w 0x346c41c402f80f6 0x2f5456940398e06 0x48436788d2809b 0x1b6239872480d3) (w 0x1c60d582770da1 0x7ba04cc8a50471 0x2f7c294409f8a5e 0x2ae13b834a814b))) (q (q (w 0x228c2198be707a9 0x18bc1b483630d12 0x1ec0ae802f0c5a 0x1dbc19487c6805f) (w 0x158443e8bf08173 0x15541dd80f6819f 0x38e1298bb881a7 0x902077c45314e9)) (q (w 0x28f42ee410f96ee 0x136459e8990828b 0x5ac45b414f8bb6 0x275c33941698972) (w 0x5be00580111006 0x307c53f823b065d 0x1ffc38841858342 0x68e0b981710de2)))) (q (q (q (w 0x2d5428e8a7b0ed5 0x70e1038d25047a 0x27520eac117062d 0x10a406b421385ea) (w 0x7ec1278a6a81af 0x8ee17888f0844b 0x177212ec03b08e9 0xea063c5d7018e)) (q (w 0x91461d426982e2 0x7b402e8235041a 0x18bc18983151172 0xb5c59f815d04de) (w 0x207c3d6872119ae 0x8f2148c79301c2 0xa3a0e0c23f0382 0x88c5de40c5818a))) (q (q (w 0x277c2f5428f809a 0xa761038962852f 0x902152c9691779 0x182415a81a51a3e) (w 0xcbc16587fd0c5a 0x96c19981730dfe 0x13b450585488553 0x335c2ae82a91032)) (q (w 0x5cc15281ed0dfe 0x204c199832f14d6 0x6c2fc825b09de 0x206c40e87ad0fe6) (w 0xa762e280e1053a 0x207c154c1230035 0x1fcc479429d853a 0x292215ec81f0a5e)))))))) (q (q (q (q (q (q (q (w 0x207c3f985d31586 0xb141c5803e858b 0x14bc14e87f3057a 0x96c30842bd903e) (w 0x20842f982bc858b 0x27465942bd853a 0x2f242c28bc1066a 0x7ac11f8197198e)) (q (w 0xc1a164c25b0382 0x7ec15642d1853a 0x6c164825b102e 0xa7407082d1103e) (w 0xb1440f429d857a 0x277c55487f314d6 0x81c27c81c317aa 0x70e070829d09f6))) (q (q (w 0x5d214ec4e51a65 0x260445a82ad8076 0x9ac18a8143053a 0xcc45de832f053e) (w 0x17bc2f5881f054a 0x3842b0801b0246 0x13ec0e188170fe6 0x292c69c429d89f2)) (q (w 0xa9614e882109f2 0x163436c863307c5 0x9bc135881f0b4e 0x277c1978aa90236) (w 0x154402683170626 0x13ac0e18793103a 0x38414e84fb09f2 0x16e41348474857b)))) (q (q (q (w 0x30041988145007e 0x207c297835705e2 0x67415e82a5060e 0xa7614e84f90386) (w 0x80c2a88b190ed5 0x13ec27c829d15a6 0x1c5c01f429d81c2 0xa7400d42a59552)) (q (w 0xcc415089a4853b 0x9c20dec16b037a 0x204c00b8869180a 0x6c2f985f5103e) (w 0x252c2b0876484e3 0x64a150c96917aa 0x351466b82910636 0xcbc63e82450dfe))) (q (q (w 0x70c3c988e50542 0x17e44098485053a 0x9c44108123103e 0x2f8a148c01b01c2) (w 0x834197800d00ba 0x1dac569856104ce 0x48c2428291177a 0x70c00d82711042)) (q (w 0x13943c5405d81c2 0x1fcc2c28d4717b2 0x7a41998123102e 0x1743b58267065e) (w 0x2e24134893c8387 0x3843f980e310d2 0x1b8c24442918246 0xa7618a85ed0b3e))))) (q (q (q (q (w 0xb1613f82bd8b66 0x38402e82910386 0x9c4410405d8036 0xbbc476405d80ba) (w 0x1edc1fc86e481c3 0x2e020e1c7b90f5e 0x3945d38cbb0b8e 0x24fc344869b0cae)) (q (w 0x56a138c3f90d2a 0x78408b429180ea 0x1ef2164c3330662 0x7dc20d42d18246) (w 0x7de31b86010682 0xc1c186a90f01 0xfec1d083a317ce 0xb6e198801a8007))) (q (q (w 0x145a16fc4f514d9 0x6ac1b541ad835a 0x105c0a042e181b6 0x24c07f42e98196) (w 0x24e06582e9082a 0x1cf2065c9fd0f71 0x303a07fc747146a 0x198a176c01b090a)) (q (w 0x1ba425d42ef8dd2 0x65c2b787a485e7 0x1bbc16b870c8607 0x33e445489fe860f) (w 0xb740c2431b84ee 0x307c1278d0e830b 0x10d445f8cba864b 0x2182194c45301be)))) (q (q (q (w 0x225a196c5f30032 0x33a21a5ca0f03ca 0x277c569434f83da 0xa6c16443578bda) (w 0x219c43c435b8662 0x22402b831686eb 0x307c10f825f0113 0x9c13d80f9065e)) (q (w 0x2221bcc2bb1262 0x24c45ff825f10de 0x322401383790576 0x3e2013c01b06f2) (w 0x9ec583823d04a6 0x10fc64f825c8113 0x176c1548ca084bf 0xd441a682bb04be))) (q (q (w 0x6a0c4c2830312 0xafc13d8189021e 0x9e01382830276 0x1c9209dc65f0c8d) (w 0x62641b8813174a 0x51212fc487099d 0x6a0a2c32f03ca 0x9c07880eb01ea)) (q (w 0x2543994027850a 0x25641f83ab1042 0x222075c3bb0501 0x4ec00d4089840a) (w 0xafc4988089054a 0xaec14282a9004e 0x1114294402784f6 0xbac29d8cb48113)))))) (q (q (q (q (q (w 0x3c613d828501f2 0x303a07ac2850909 0x3d607a8b8905ce 0x9ec45e897d01f1) (w 0x374409413b81ea 0xa0609d8c0e84f7 0x17141738b8301e1 0x3c607a813b0502)) (q (w 0x3d60c281b10495 0x82405d809f0329 0x92c0e4892f0cb6 0xb9c2e28b8301ea) (w 0x4ec0dc86aa8277 0x239c07a82c3149e 0x3c460885c51706 0x17e433a40f585ce))) (q (q (w 0x3d447480bb0ee6 0x4ee0788a4f0586 0x3d442685f91069 0xb741928da8830b) (w 0xb74448419585c6 0x9ec5ce41c985c6 0x6942908075088e 0x3044d4899f137e)) (q (w 0x271c23b804b0186 0x13040378c6902ea 0x17bc2d888b10d96 0x23a405085eb177a) (w 0x1c9410f822303da 0xb7418a82c905ca 0x6540e4831305c6 0x3d409d80f1030a)))) (q (q (q (w 0x28607a85f9181e 0x2844058c35181d 0x724189821f0446 0x3d409d80f1030a) (w 0x4ec0c2819502aa 0x133401140a181e2 0x6c41718b708187 0xb7447640f184aa)) (q (w 0x1bac07484c081eb 0x17ac2f784271126 0x2134405824f0ade 0x3d45d9413b8bf2) (w 0x303c2fc813b14fe 0x4ea0c2c1550277 0x2ad209dc24f156a 0x25dc20d4195849e))) (q (q (w 0x15bc074421f8c56 0x67c13dcc0f01d3 0x65409d87fb049e 0x15bc1188af68503) (w 0x8c660782ed1126 0xa0e41c83a10cf9 0x1fec0ca82810461 0x23ba09dc24f0276)) (q (w 0x4ec3fd80f101ea 0x2e0c53f824a832b 0x8ac0c285c505ce 0x3d607a81950276) (w 0x2e0c12582671569 0x4ee63682e70b8a 0x42e08584f51401 0x20e40858b8911dd))))) (q (q (q (q (w 0x260c04187c9063e 0xec39280a102aa 0x42e266881301ea 0x42c0e4826104f5) (w 0x113441a87fb0312 0x4ec04184cd0076 0x8c2085c0f502aa 0x4ec08586ad04c2)) (q (w 0x3a4118410b8ff6 0x92a074cc0f04c2 0x213407481c912fa 0x4ec08585f91016) (w 0x20bc073869081d3 0x42e0aa85f90faa 0x42c3e480391045 0x311c091824504d6))) (q (q (w 0xc7c24d403982aa 0x17d423587d70106 0x3d405081550bf2 0x355a085c0e905ba) (w 0x208c41c8083063e 0x2840aa810b0f92 0xe407482dd01ea 0xe607480f50142)) (q (w 0x311c57c824501d9 0x3d407482dd02aa 0x14bc27c8c6081db 0x10fc55d878d0ac6) (w 0x6840ce819900a6 0x6641c0410b929a 0x112404d88208277 0x4ec02988630216)))) (q (q (q (w 0x303c39988310946 0xb740cc803b0bea 0x3d401c80ed01d2 0x15e462340538142) (w 0x2aa42ec84f918c2 0x303c16e819d0276 0x3d407480531a0a 0xe601c80ed0142)) (q (w 0xb0c62381a505f5 0x3d40aa829f0582 0x3a2029c0e905ba 0x17d40c4409b9256) (w 0x2aa452980950892 0xb740aa8053181e 0xec0748039099a 0x262445d405381ea))) (q (q (w 0x21ec08c409581ce 0x5d4257809512d6 0x48c076824504d6 0x5540418053188e) (w 0x3a401c80a105ba 0xe604d80f50076 0x1ec0aa82510ded 0x330a029c0750106)) (q (w 0x11d204dc1db1296 0x274c2118935134e 0x28662d8aa9007e 0x39e5db81b114d1) (w 0x1bc438883210e89 0xcac5318bb281d3 0x27fc13782c105ba 0x58431588a708f2))))))) (q (q (q (q (q (q (w 0x1f54386875500f2 0x303c0b581730be6 0x2ecc2f9878881db 0x3a60b080e881eb) (w 0x11fc07f83231061 0x18ac45388f50616 0x218a07fcccb199a 0x3a4570410b865a)) (q (w 0x17e438640e982ba 0x9c16341198e06 0x208403c8cec804f 0x219438787331062) (w 0x62c1a389c28277 0x356c5ec4161830e 0xbac01382c0830b 0x142448b4027836e))) (q (q (w 0x16c4202859e830f 0xb6016801a8313 0x166a0c5c0390035 0x5c00d41958b56) (w 0x25e2828096802f 0xdd20d8c09f01c5 0x22f45f841b798b6 0x8c617b865c8393)) (q (w 0x5ba128c19d0541 0xb5c194416f802a 0xa0606e87f084f7 0x208a021c3550085) (w 0xf3c00142a1966a 0x8c60cb82308007 0xa3a021c3eb0085 0x234019428f833a)))) (q (q (q (w 0x152c35f8238811b 0xaee2578174854b 0xccc16e826101e9 0x17cc4db42e38662) (w 0xe2172c17102e6 0x311c07342e78992 0x1d12073c25b16d6 0x2d84265816b0346)) (q (w 0xbae0df8b948347 0x207c41780dd06b9 0x1cc43aa870d10ba 0x34542b282e510ca) (w 0x5cc0b5817105ce 0x138c12d85830996 0x311c07a42ed8072 0xb9440580f105f7))) (q (q (w 0xbb412d80390996 0x41416e80f481e3 0x96c17680f11342 0xbea078c03909c6) (w 0xbb601c84e3020a 0x7b40d2892f01d9 0x207c06e81931a02 0x5c42f987310e1a)) (q (w 0xe427184cb02e6 0x3402076c0f102aa 0x4ec06e810b072a 0x92c07687331042) (w 0xb9c122832b04ce 0x2cec265817302e2 0x3c40aa803909c6 0xfe40d6800281db))))) (q (q (q (q (w 0x18b408089bd130e 0x260c0908b3706ce 0x215c40f882f01ba 0x212c39887550e1a) (w 0x14ac17288090f06 0xb9c076858505da 0x132c0b9816b02e2 0x554041803909c6)) (q (w 0x1de442e400381e2 0x3b64328755105e 0x42c4ba88770fad 0x17cc418813b10be) (w 0x3b647a897701da 0x18ac0ad887501d1 0x1574111856501da 0x20c00182610b06))) (q (q (w 0x132c27180f102aa 0x5cc0b5817105ce 0xa0441040038072 0x3a643287330eae) (w 0x18f2076c3f91795 0x1c32078c49f093a 0xee2080c70f0be6 0xd042a685470436)) (q (w 0x24c31e86a90d92 0x502049ca5707ba 0x180403284a5015a 0x18ec46f883d0d3a) (w 0x19641287f50eda 0x19417483f512a1 0xe941ce894f05b2 0x20943fa876d0126)))) (q (q (q (w 0xde22980dd006e 0x46c66584c50f8d 0x189c4bb8623006e 0xd9c1b4862b0c5a) (w 0x29cc48a815d06c6 0x20ac416845301ba 0x204439187470e02 0x5ac0b882e709a2)) (q (w 0xc2f0803902e6 0x1ddc0498214806f 0xe844eb89ef093e 0x18ac4bb88f50c4e) (w 0x484097862d0c46 0x5541db82ea80cb 0x7b443b87d103e6 0xf743378063009e))) (q (q (w 0x216c4298be7005e 0x1943bd88430e12 0xfcc1b1836706d2 0x114c06e80ef122a) (w 0x18b4344862f0bc2 0xedc23140658242 0x18c0fb804f02aa 0xfec33788df0e56)) (q (w 0x12741ef836706d2 0x295c4de8481093e 0x1c9c37783a113ae 0x18bc03287130e5a) (w 0x4bc315897711ea 0x1840aa404f8242 0x13c44e187c501ce 0x4057836f0a1a)))))) (q (q (q (q (q (w 0xfc446f84010c72 0x120424f849d07be 0xe844eb8a57137a 0x1bfc40a881d1036) (w 0x1344090812f009e 0x229c26e88c309c6 0xdc0d1862b11ea 0xe40b881730006)) (q (w 0x1a7425383fe8003 0xf74337863b024a 0x2454017801d06c6 0x114c06e83a107e6) (w 0x1bc4388875114e6 0x1d0439a874b0e8a 0x18bc34488a30002 0x5c426881a30c5a))) (q (q (w 0x178401c817302d6 0x17ba000c0370006 0x42b0801d89ba 0x17a2000c0030072) (w 0x142c28488490046 0xe426580008047 0x196414087288003 0x2fa017c76b026a)) (q (w 0xb0c160815501b2 0x311c4b588ed048a 0x25f4017403785ba 0x132c26e8485006e) (w 0xe40b5817105ce 0x600085890006 0xffc52b83df01e1 0x72017c1210742)))) (q (q (q (w 0x20bc2ff802f1b22 0x202442587550e1a 0xb9c26883270002 0x178401c817302d6) (w 0x37439140018006 0x760b8815d0346 0x2edc12081bf0605 0x1c1412d892d188e)) (q (w 0x1d4041807b0dea 0xe40b980030002 0xe03d830c8003 0x21a2017c001150d) (w 0x26bc17140378002 0x2834422404f8002 0x31fc1158bb5091e 0x18e45e8daa80c3))) (q (q (w 0x24ac186813500c2 0xbc4d782e7009e 0x600080371372 0xbe0848c57001d) (w 0x295a01bcb150001 0x13e4118ccf024e 0xe401b80170001 0xde02787028003)) (q (w 0x6a01cc3f9139d 0x132c0c5404f8002 0x1f8409989f080c3 0x17d45c840658fbe) (w 0x431582a111ea 0x332c24c8065199a 0x16c153406582da 0x100c1af405b97d6))))) (q (q (q (q (w 0x312c02c856d1106 0x160435e837106e6 0x14cc12b890b036a 0x160c095857e8127) (w 0x2b61df856301a6 0x2be58b8a97157d 0x54a05fc06b02a1 0x37609e813900a2)) (q (w 0xc9c26684cb00c9 0x39e0b188d480cb 0x2dec0da80e30bc5 0x344451b84410a52) (w 0x3be142860f015e 0x2982078cc7701f1 0x6d452e81e51236 0x1492078c0f10213))) (q (q (w 0x15b407c853304da 0xd0c1b8835f18ee 0x2bc06180f116f6 0x3be07782850c1e) (w 0x6cc078c5cf088d 0x4961a3834303de 0x176a078c0f10b35 0xbf407884390b2e)) (q (w 0x3e42918b7b044a 0x3cc092860f016a 0x31a095c289050a 0x10f42978ab7044a) (w 0x2d407c81250256 0xa1430780f301de 0x6c407c40c78512 0x31c01d860f016a)))) (q (q (q (w 0x89c5dc40ef8996 0xbfc2128a370bde 0x214112891f02f2 0x30c008812d0c7e) (w 0x3e4265803b015e 0x220c63b8d10810b 0x183c06180f9010a 0xec08480ef018e)) (q (w 0x1c92042c4cb018e 0xcbc3f040c78b0e 0x8dc16582cf048a 0x18bc30488b9055e) (w 0x20c06d80c70c5a 0x30ca063c7b10e4a 0x69406d826f1196 0x1ac05140ef8a52))) (q (q (w 0x10437b873b00d7 0x2f743db83db07c2 0x8e412281ed05be 0x23d445c88a3046e) (w 0x4263d7862b0c5e 0x2d840ad8d5f0e75 0x3bc3d780530212 0x69414280c3099a)) (q (w 0x2d8438840538a52 0x1ac37740ef9ac2 0xf54457871107b6 0xb7c39683a10082) (w 0x8dc11c824503da 0x18bc47a88b91146 0x1c8c04180ef0c56 0x2e2c00280c300a6))))))))) (q (q (q (q (q (q (q (q (w 0x9414480af01aa 0x183c0dd80f9018e 0x5541b98529034a 0xa1404283c90076) (w 0x9626684cb04de 0x170a020cc7b0bdd 0x77c35280410a5e 0x167422085230a52)) (q (w 0x2bc06180250b46 0x11045a840258c1e 0x2b2c60440538b46 0x148c0ef86a50a46) (w 0x30f41a384410a52 0x2bc06185a300a6 0x20c07f40538c1e 0x13c145406b88ba))) (q (q (w 0x21601280530816 0xb1a063c0c318ed 0x149429485d1088a 0x10f428f85dc81df) (w 0x3c6078852281ff 0x3bc15f82b901fe 0x22416340ef8b36 0x31c07c85530372)) (q (w 0x183c05780ef0b86 0x226042859b00a6 0x2bc0618a831b15 0x940448b8d0c1e) (w 0x147c2b88888818f 0xd7c0788b93038a 0x28dc05a8a8b01f2 0x2dcc00380bd018e)))) (q (q (q (w 0x14c0428089171a 0x96057860f004a 0x14e01781ff0381 0x279c0b080270b85) (w 0x8c400d4027850e 0x1594017800b010b 0x133462b80ad01ee 0x6ac04189368113)) (q (w 0x2d63ae866d0e2a 0x2f620582890b45 0x2f405a8089181d 0x29b410581ed004e) (w 0x15940178025015e 0x133462b80ad01ee 0x9e0aa84cb0076 0x21645980850b85))) (q (q (w 0x4407b8565005e 0x8240578c57015a 0x284a044c4cd004e 0x62c04440c79576) (w 0x10c03540898996 0x9bc1f884390882 0x12640638c3d146e 0x55406189ad02a2)) (q (w 0xec00680d512c2 0x441af853d0996 0x3dc2b2802f015e 0xe642668c57015a) (w 0x9c044855b00aa 0x1ae5d18c3c80ab 0x53422e8ccb0cf9 0x8c46b9817b0632))))) (q (q (q (q (w 0x20c02383db00d6 0xfc421c84410086 0x3544b081550186 0x14f4265803b001a) (w 0xbc057801106be 0x315c05680f70aca 0x2242ad8399099a 0x11e013800500aa)) (q (w 0x177422381e1110d 0x3cc0238a371576 0x341af853d00aa 0xec01380050022) (w 0xbc01280af0996 0x315c05680f70aca 0x2e340424027899a 0xbc013805b015e))) (q (q (w 0x315c05680f70aca 0x203a013c061099a 0x532023c7fb0bea 0x15c09e405581ba) (w 0x180c0fe824280af 0x20e401b87c880b7 0x174460f801a806f 0x38c45985c3003e)) (q (w 0x71c0e5800b0052 0x65c0278025015e 0x1d408787968053 0x30402b406b80ca) (w 0xec17c8c1e80af 0x126400d806b010b 0x67c01384cb099a 0x13c45985c30052)))) (q (q (q (w 0x128c170406b815e 0x17d442c87bd0e66 0xf6c19780370596 0x1334012806704c2) (w 0x1ac0e78027171a 0x13c45985c3010a 0x2c82044c4cb015e 0x74402b8221000e)) (q (w 0x55402d824f047a 0x133404281cf0112 0x9c01280c30996 0x22cc2e18029032e) (w 0x15e03580af009e 0x16e003800d0115 0x2cb202bc0570035 0x5da035c0d5016e))) (q (q (w 0x98a044c17b017e 0x54405a81750016 0x884100830102aa 0xc5c5f281ed03f6) (w 0x9406184cb0112 0x15c05e8197009e 0xc5a044c0af00d6 0x6c05ac19f0592)) (q (w 0x20c2044c0570112 0x17d40e940b788aa 0xf433e40b7816e 0x16142e881b2817f) (w 0x2dc05f83db00ce 0x6c60782611712 0x132c044811b033e 0xa42668027015e)))))) (q (q (q (q (q (w 0x94c0e0402780ae 0x15c013803b03f6 0x13c01284cb032e 0xa62fa885e804f) (w 0x303a027c5f50f11 0x203c02bc01b0462 0x1ef2033c4cb0bea 0x19c02740898bea)) (q (w 0x15c4774067804e 0x9c26580670ff6 0x19e0ed832e804f 0x1cc205fc7b31835) (w 0x1a6c31980bf15de 0x24343ea81270dce 0xf4a05fc01b0bf2 0x125424b88a3183a))) (q (q (w 0x21b4379862f09a6 0x16c11f40c181b6 0x304398803b0f66 0x243413387d51096) (w 0x2a400d89230bf2 0xfc45b9800d041e 0x336c10e8589017e 0x3626684cb085a)) (q (w 0x2a65fc88ed0035 0x20c06d80490471 0x5543928ba103ea 0x1f2409380a90076) (w 0x3441188390f62 0x16ac26684cb1122 0x31dc01280271166 0x3603080270186)))) (q (q (q (w 0x12601380c30bd9 0x34030c0ad171d 0x133401385890046 0x2a60618a54801b) (w 0x20c59f40ad804e 0x6c109806e817f 0x165c00680bd099a 0x133403740c18092)) (q (w 0x25ba063c00d017a 0x65c2b6835f0086 0x78c04640438bde 0x208a046c25503b2) (w 0xe846c840dd8506 0x3be2fc867d105e 0x2f6c1ed80dd81ba 0x79c01980750b0a))) (q (q (w 0x23419781db03d2 0x64402189a502ce 0x17bc18a88e90236 0x132c060806b018e) (w 0x9c01180af0186 0x3405e84cd0b12 0x11042218347015a 0x26a2019c0490b2e)) (q (w 0x1242cb803310e2 0xfba019c00d0886 0x16142b687690712 0x132c021c3430b02) (w 0x13342c48023015e 0x46c06e4049804e 0x8341ed83170106 0x2f340aa80610b0a))))) (q (q (q (q (w 0x13342c480230996 0x111c01380ad001a 0xf44e640618092 0x9c01180610eba) (w 0x9bc05e84cd0b12 0xb2c00689c30b46 0xf6024844701b2 0x1431f803b01e5)) (q (w 0x17bc0248447007a 0x132c0f081db03d2 0x65c05e80270186 0xce00680331386) (w 0xce019895b0035 0xf60cb88e1190d 0x3401385e10036 0x11dc12b89348093))) (q (q (w 0x2b405784cb0092 0x24d423b40498066 0x2b405780490076 0x6a019c0330996) (w 0xc4a019c03304ce 0x29c07c4049822e 0xcbc00d40498092 0x2242030c2850602)) (q (w 0xec02480610082 0x17bc11381c08093 0x36ac02081fb050a 0x3405680330092) (w 0x162401280270046 0x3606184cb099a 0x8e06a817b02a5 0x342ca85ed157d)))) (q (q (q (w 0xd2407140258186 0x8a013c00d18fe 0xeec1e08c8b161e 0x176c55d84590ad6) (w 0x8e26584cd05fa 0x160c2ac8051189d 0x8c13085650452 0x31fc2828349099a)) (q (w 0x9418b82850512 0x165401384cb0076 0x2772011c0c3001a 0x14bc22c82fd04c2) (w 0x8c2788a251552 0x132c01280270076 0x16541428c7f0692 0x2ff46074023801a))) (q (q (w 0x80c111811709e2 0x31fc28284cb0046 0x30c00685950bda 0x3463f8ae70047) (w 0x88c08b8bfc804b 0x31fc01185050626 0x303c006802509e2 0x31fc01180410996)) (q (w 0x9d2011c00d0186 0x147400f402587b6 0x14140328075021e 0x342788c7f0046) (w 0x7e26584cd0932 0x9e60784cb0109 0x7c265800d18fe 0x128c52b870e803f))))))) (q (q (q (q (q (q (w 0x96405b85f51892 0x8c26584cd003e 0xce27a8052803f 0x307c01b80250601) (w 0x96000825901ce 0x9424c80270541 0xcc278801f0f92 0x3463f84cb049e)) (q (w 0x7e01184cd0002 0x20e430d81f5043d 0x1b1a012c8230f92 0x1f5a013c79b1ab2) (w 0x9c01440338bea 0x20c2013c0250066 0x9401380298bea 0xa4411402589d6))) (q (q (w 0xa65b2862c804f 0x21643de849b0356 0x2e84014861a8067 0xcc2fa88370f92) (w 0x159413085810a56 0x133426580010106 0x7c0aa802509ea 0x31fc27584cb099a)) (q (w 0x111a00fc023001a 0xc040868371020e 0x16c4278832f06be 0x15a42b982270b26) (w 0x22dc2f785ed14aa 0xd240618001003e 0x7e0068c7f0a0a 0x151c011cb4707a9)))) (q (q (q (w 0x7e00f801a804b 0xa62f6859518dd 0x20c2fc821901dd 0x333c012403382aa) (w 0x157404180331072 0x4141ed802902aa 0x13c435e8b190126 0x13ac06184cb099a)) (q (w 0x8c413381970a0a 0x6c0068349003e 0xa633b80ce804b 0x1612019c2670696) (w 0x132c02b403783d2 0xcc0068349003e 0x6c00f800d0a0a 0x2d0c55f400d804a))) (q (q (w 0x6a00fc00d0186 0x16bc2cf84391a6e 0x552012c01f001a 0xadc69d852f1742) (w 0x6c436862d0c12 0x18c42ec872501b6 0x9f414d87c90f62 0x16bc012826f04fe)) (q (w 0x132c2668823003e 0x347447e401f801a 0x23ec2cd832f09d6 0x8ec3de84390a56) (w 0x17d400680a91a6e 0x17b44324025803e 0xbc435a80248067 0x1f5c06d886d0c66))))) (q (q (q (q (w 0xcc05487bd0e66 0x17e42fa800d0186 0x16cc4324025803e 0x9441840418b5e) (w 0x34dc21c846515e6 0x17e402080330152 0x3406184cd0bea 0x132c0c5801b003e)) (q (w 0x15540c3855a801b 0x13a45848554803f 0xce02280b2804b 0x172020cabd1591) (w 0x172022c3090002 0x1a4c52d40498996 0x11a401988b480a3 0x12e40cc819b05ea))) (q (q (w 0x1eba019c4b50962 0x5c445b4053823e 0x1cf44a581d480af 0x78408d8121024e) (w 0x7e00f816e80c3 0x2407d80d70221 0x44348013061a 0x4d41ff884480cb)) (q (w 0x244434802f0006 0x124c26484cb00ca 0xcc47284d90972 0xe45a84dd0036) (w 0x18a032cccb0db5 0x1ae08d8065016a 0xcc0358b3b0005 0x137426d84b90992)))) (q (q (q (w 0x7a001c01b11ca 0x44c31582f511ea 0x3ec06b81211432 0xd143fb87430f56) (w 0xc1a4800b002a 0x137425c84930992 0x402e88e509b2 0x2692001c4cb0036)) (q (w 0x7e000819d0552 0x466b84930609 0x11fa019c4cb0006 0x27f447a83690f3e) (w 0x1cbc50c84530c56 0xfe4423877f0f72 0x402e84930066 0x8b2035c4cb0006))) (q (q (w 0x124c03588610072 0x184178800100ba 0x132c00181a10662 0xe625c84dd0666) (w 0xe42cf83f10065 0xccc0d084b900c2 0x137419882a30536 0xfc450d80b88067)) (q (w 0x402e859f053a 0x1f1c12d82508073 0x1c8c01c882d00a6 0xa8c0198747105e) (w 0xcc416582f10536 0x466b805d0666 0x132425c84dd0006 0xd944d240338996)))))) (q (q (q (q (q (w 0x14e00081350073 0x404b80390229 0x1364001801f0066 0x18626584c909ba) (w 0xc01980010071 0x2ed201cc4dd09b2 0xe40318bb101da 0x7c019805300c2)) (q (w 0x132c000805d19ae 0x136426e84930992 0x30ea001c01b0006 0x17bc0008057044e) (w 0x138c01b401f8006 0x4541998033865e 0x132c26485ab003e 0xc00d8b431186))) (q (q (w 0x230c00f811504ce 0x16ac0018b430992 0x310200fc01b0996 0x138c6cf833506c2) (w 0x99c082853307b6 0xc00f85ec806f 0xe61338104803f 0x18b43048a5f1975)) (q (w 0x1ebc64c87ba80a7 0x18b4344800100a6 0xd842998a3280c3 0xb5c0658afb19ee) (w 0x20b43dc886108a6 0x18b4304868900c2 0x1202035c00113c2 0x184138827b1536)))) (q (q (q (w 0x1d4c3aa873b07f2 0x186000806b0e8e 0x1c6439780530171 0x7c032804500c2) (w 0x132c0008cd70992 0x18600d81231972 0x27ec4fe83d100d1 0x1cf460987a707f2)) (q (w 0x18438d87c70fa6 0x426580450246 0x32e4264801f00ca 0x18600d82670036) (w 0xfe45768a810dcd 0x2f0c336827700d7 0x1e8c5da8135108a 0xbc00780130012))) (q (q (w 0x15c5d886a518fe 0x11400188c311ca 0x7c00d80010996 0x20ba004c0610992) (w 0x1ac391827b0552 0x132c02284c906ce 0x1b9a007c2770012 0x24644148aef0d26)) (q (w 0x20433740578e56 0x1a424f845100fe 0xe8437988c7137a 0x20b4423877f0ea6) (w 0x1941b3800f0e5e 0x335c022801f0992 0x24265801b0002 0x9dc1d0882c801f))))) (q (q (q (q (w 0x229c451830f19e6 0x7d40af862b0c5e 0xd8430181550106 0x347c5e18529000a) (w 0x194022800f00ae 0x6c0008cd70992 0x7c27d80090996 0x51c1d68436801f)) (q (w 0x9dc1fc862d0d12 0x1cb442d882b15de 0x1142648065001e 0x132c00d800119ae) (w 0x3e00f84fb0012 0x1ebc39d80510385 0x132c022800f0e32 0x1324032801b0002))) (q (q (w 0xba007c009003e 0x10cc60a8ac7159a 0x296c1fc862d0d12 0x1c643dc87af0e76) (w 0x25544b38b8080a3 0xc54f800e80af 0x2ed456387d0801f 0x1f540348acd0742)) (q (w 0x1cf43d38c9907f2 0x3c38d87c70fa6 0xc05c862d0d12 0x184264801f008a) (w 0x132c00d800119ae 0x16dc352400f8012 0x1f543e8814f158e 0x1a416582d70742)))) (q (q (q (w 0x1cf43d383f906d6 0x1f0c38d87c70fa6 0x132403280031186 0x335c0308045003e) (w 0x24265801b0002 0xada034c00f034a 0x15e13b80570c9e 0x1cbc1b582d70761)) (q (w 0x1324032800300ae 0x466b8045003e 0x69400484cb0036 0x278202bc069001e) (w 0x15c3a3882d119a 0x2466b801f0992 0x694265801b0002 0x70a007c069001e))) (q (q (w 0x1cec02889e10d26 0x2466b8069001e 0x4032801f00c2 0x11400184c90036) (w 0x44d240098996 0x2d0c0b58a55001f 0x15ec274401f8006 0xcc42f785ed0ba6)) (q (w 0x116001816b0666 0x1142f682a3001d 0xc00d816b0662 0x34402a400f8012) (w 0x17b408a80130b7e 0x5a402288e505ea 0x230c26484cb13aa 0x2400781650006)))))))) (q (q (q (q (w 0x3346d440098036 0xbdc0a2400f9186 0xc566800f0036 0x41ab40138012) (w 0xa8c5f48300808b 0x3434476825b00b6 0x42648c6f00de 0x99c01982c880a3)) (q (w 0xc46180cd12d6 0x14412c81bc80ab 0x23b444f8c6f0002 0x24022805518de) (w 0xc2f680130e6e 0x4e0018a9f0036 0x55412a8067021d 0x1dd2022c0750106))) (q (q (w 0x43c31f826f00b6 0xcbc16581db139a 0x343401e8255003e 0x16cc00788c30bc2) (w 0xc00480130bda 0x402e80e50992 0xb2c4e6401f8996 0x31bc1378267065e)) (q (w 0x3c4618045003e 0x2400985ed0b66 0x402e80e50006 0x99c0c2401f8996) (w 0x230c00f87ab0ada 0x3c00085b10bde 0x2400985ed0b66 0x6c0018a9f0006)))) (q (q (w 0x1462001c00318ee 0x274a004c36d035e 0xb52007cbfd078a 0x22b42ed40138d9a) (w 0x1f4427687ce803f 0x20ec0368812808b 0x11aa028c7031046 0x15600d85f90bea)) (q (w 0x21b202bc3f90155 0xc6c3aa406181b6 0xb4c198841902d6 0x23943988b3f0596) (w 0x25544b9830f042e 0x49c43f862b114e 0x9dc149884b0f06 0xcb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,2072801),(4,13208332681419566800903),(6,1990871),(7,136904701485232),(9,76170960752404455522468017),(11,16711950497),(12,16711950450),(13,192),(14,86446498119169987733807118),(15,75264635376617605148655798),(16,130868802688602808906743815),(17,199566729756686),(18,584378731273543600310540959904),(19,138553499271258),(20,1139539913643532464),(22,16241279073),(23,1058465771280498856),(25,1013416030842986657),(27,12323465496459914584111),(28,127007553233065),(29,15033811097),(30,7121285481800815288444),(31,136904701575352),(32,75264192587193745604616345),(33,76473118406819371103609008),(34,8634112156672665083962),(35,16913268931),(36,15100985430),(38,1089973926577488042),(39,1135006073687965793),(40,4908897787115657153045541969133615),(41,86747548793258855467769878),(42,15704342625),(43,284753715345052498620337020950),(44,96768768655499),(45,9866182799),(46,14362787926),(47,129206576562349),(48,1288079525166899225),(49,1139513522142937256),(50,2765598690819322925757272446080512584596250638),(56,2353044271366085089298874074783786),(67,1040428282691068039),(68,138550679707702),(71,1089973926376087722),(74,9150639026030528282667),(76,1508731716511252494),(77,68915671633577930871070874),(79,16711999683),(80,75264155630649705172959384),(82,12323465497007857680398),(88,127242468005662085500534803),(93,12550594707),(95,252231819058339865),(98,1089987120515678387),(102,9335079442970366541992),(105,1062978719844090065),(110,5132063719620847063194447879815182),(112,106115020218521),(116,5111781303062993913600036316078094),(117,129206643695786),(122,1135043457620213928),(123,1062978719844090060),(124,1026919683100868776),(128,138555109277712),(129,4706091010450892527194492555943958),(130,127007553093801),(133,138554707288178),(140,136354475409424),(145,16980582593),(148,136903694753961),(154,981883686357368922),(155,1139539913844727977),(159,127008962429102),(164,76472970796826988486607029),(165,1121515068766822581),(170,1425454),(190,67706376834039782910918800),(193,194621209395299),(196,1139544311086096562),(198,16644833475),(199,69521130654015936266649614),(201,216198623455789073),(202,1139547611231699154),(219,121510599082160),(224,8486322025807343861928),(228,1139540462124204226),(229,1035927981128999046),(238,108203104088588605979025455),(245,8597218666330316988586),(252,2029358046731238055950),(264,129757473013921),(274,873804443132747949),(279,9187568549575324868784),(285,1121529913448865973),(296,1139513522478555310),(302,8265118743802991411374),(303,123160135123099),(308,106114550341785),(326,1089973376620331187),(327,76473708765659781815255213),(328,19194306586),(331,1139540460647653546),(332,75264044855604722401665196),(334,9335151513211137122482),(338,32644945066118975328665614),(342,1008901984848412816),(344,8966176092743229816966),(349,76472823227386242157183120),(350,9335146993666779160754),(354,1139544310750339253),(360,1121502422302162998),(365,1507488),(370,76170813151423121256095865),(375,15680196387296646717487),(377,15680200893645053157423),(387,9150269686871960772624),(398,157240564826126),(411,106115221364881),(412,117657945169943),(415,188030850195478),(423,6309146801864008130574),(429,1026926829926441120),(437,252231818252861462),(443,238050106269721),(447,108816532174561988472799270),(468,129207784661197),(479,129207784546474),(511,481935743770640398),(516,1094498968963571890),(519,8966135553199758000274),(525,1630361895557619754),(541,133055739748507),(550,1117015867252736089),(567,11812020305),(569,34759975017706603029930001),(572,777502516148493539412450148399),(582,9187577560622870315190),(598,138555109883994),(605,13208337187767973240879),(632,15705358563),(636,16242229475),(637,16242262243),(638,9335169514413695025309),(639,1621361843598065704),(653,1139538263033782445),(672,76171477274750966398550184),(681,127008761127081),(698,127007083323537),(707,157233854144537),(712,111829881506892948957519927),(724,2170465435547780508135207559380998),(735,1117027414004367540),(771,11437850617188719050774),(772,3449143),(773,123708011577497),(774,3514655),(777,14499591230488700059682),(778,9298212957725321977899),(779,14647165183078376472610),(784,14794739135668052885538),(792,1121530462063755417),(793,3547423),(794,1801508028722970688),(795,3187043),(805,3547439),(808,31131906138138427236147242),(810,11437823592292419944470),(811,3547447),(816,6288294751252320203342952284733454),(817,13208332681419566800943),(819,8633913996085943459883),(831,3514703),(834,9335079443521531822237),(836,3449175),(863,2973999),(869,1008927827197239452),(870,1135035764461543593),(879,3449209),(880,8966144543353965183130),(884,3481959),(886,138553499009082),(916,810742502202212376),(934,1103484724587069579),(941,1121531013027602608),(943,297137347420983308888509530152),(977,819754099772031030),(985,106114214731921),(1043,138555109621818),(1056,1035926881885814886),(1076,12953428128),(1077,2941231),(1081,11142297321521979711530),(1089,8965991420966902775942),(1091,1044961570743255174),(1095,136354475753530),(1096,1117015864971198632),(1100,1121523864993988761),(1101,1117015865843679409),(1102,139103993348298),(1103,9334921798841869369497),(1105,3481935),(1107,3416379),(1111,1504255606821888014),(1118,2072805),(1120,252231818856939545),(1121,16980418780),(1127,1400667868462891030),(1131,76171514159212123890516140),(1132,9335079443522806939842),(1134,3800425643781877055505),(1136,7121285487298574753916),(1138,123708011618457),(1140,12550815883),(1142,12953518255),(1143,1008905284121591904),(1146,3416411),(1148,73450656252294015177212082),(1157,127006881996969),(1158,136354475720758),(1162,396364600662237198),(1166,1139531115671339189),(1169,136354878718054),(1171,216198623187353614),(1179,2029353540382831616014),(1182,1116994424628682904),(1184,9298212957179056849065),(1187,12550750259),(1189,102816753819802),(1193,133605831123122),(1194,3416435),(1201,139103993348266),(1211,3416427),(1216,129757875929289),(1219,3449191),(1225,8412692695292619317442),(1234,9150454355355659141272),(1237,136905573728361),(1241,16624574910307145563291670),(1244,12953321518),(1250,414381198463688726),(1252,127007620407462),(1254,252231819058135054),(1263,134702725243050),(1276,23018520590),(1278,396364600662482970),(1287,139103993200816),(1291,1540287703315832914),(1300,129758143275051),(1320,96218408689806),(1331,133603213615274),(1333,873801143859667114),(1334,1058470171877130378),(1336,4746653355894328173782950527434919),(1337,544983389170769934),(1341,129208186962093),(1342,1558314196654506013),(1350,15839338695),(1351,15839338672),(1353,623996742166823858302160109778),(1354,492747810991224017340240771176099479879714),(1356,1139544311555596466),(1361,139103993274569),(1364,136905574113464),(1371,8560329705972183711912),(1373,9187505488733838868674),(1374,9187505488733100589209),(1377,1135044011537137865),(1378,68915671633582329186009230),(1401,1121529911972421813),(1404,16980541675),(1414,1103507265045233832),(1420,129757875806377),(1425,12618090910408166268950),(1429,11437373169657520111641),(1437,1876176),(1439,252231819058159630),(1440,139102986379445),(1442,139104530301109),(1445,1121529913046163637),(1446,1139512972722692265),(1453,599233708074473546525510582444),(1474,11437499272096421175334),(1475,76171514168239666928992430),(1476,12953518253),(1477,127008760782983),(1486,211692274780913678),(1487,1504258906229702670),(1495,129207784399021),(1497,1116991675178483832),(1499,8412526042313250930856),(1508,101716571013289),(1510,96768768532615),(1511,6862977020473640075402),(1514,102816753819818),(1515,123159598211216),(1516,8560316194625559216304),(1521,8929066406522781909138),(1526,869297544567799968),(1534,136905037242544),(1538,136902151053472),(1541,8744815164959368052930),(1543,16913465568),(1546,9150404799260976144438),(1547,74959009283906837427200087),(1555,136904298733721),(1556,9187532497135450030186),(1557,136902150979737),(1558,869294795721678902),(1559,806175123316088846),(1561,19193520150),(1566,9298276039463032750258),(1567,1121526064151470256),(1569,136902151151776),(1570,13208386729564038815782),(1573,8744810635517526139046),(1574,96768768458791),(1579,15772459226),(1581,1876144),(1584,8707921672960638042284),(1588,981870491076845706),(1589,8265136729060617158800),(1591,1053945129088696492),(1598,123708011643025),(1599,124806650757288),(1602,9150566931049000927325),(1605,981896331747737756),(1606,1058452577610760367),(1612,103367622207080622914215958),(1628,1013416030842986649),(1629,11437499272096421175318),(1643,117659959230487),(1646,136354476015706),(1651,3800277003555106373649),(1652,2951812344557387202574),(1656,9150620988537844391975),(1657,183623408468015),(1658,1504258906229653551),(1659,1396163716999208998),(1664,26391433494550),(1665,97309933486102),(1666,1103505066156212320),(1684,1121529913381920857),(1691,1121529912375124149),(1693,106115020251311),(1694,1139539913844588713),(1716,216198623187353617),(1718,1094503917571121322),(1724,391843957598208047),(1725,55011732994507992415272974),(1745,806229551289401399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1640691 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xcc2033c0db0325 0x42a034c89f04d2 0xb6016883b0006 0x1d7a035ca2907a9) (w 0x1b60eb83870b96 0x1be1208a5102f9 0x2a3c03fc1c90b05 0xa60148a0e8103)) (q (w 0x1cc2042c00119ad 0x17d439985f90246 0x13ec2a98300811b 0x5d409880dc8127) (w 0x16145ec83db013a 0x16c418081e90b02 0x4006829d0546 0x22f411282990666))) (q (q (w 0xc4408d8075065e 0x63a04bcc8d14d6 0x3054485891506ce 0x35ec45e8299167e) (w 0xb2c006805d04de 0x220c0158001065e 0x1d404b83150dc2 0x22f41128a6b040a)) (q (w 0xc4415e80628057 0x25e45e809b03b6 0x3404b802b0481 0x2384197822514d6) (w 0xae19785e1044a 0x18b428786df0b99 0x16940ab89fd06d6 0x14a414e80751002)))) (q (q (q (w 0xb2c04b83110482 0x4460b880b0686 0xd241a381950016 0x238438f80df002a) (w 0x1eac02e832f0bc2 0x2e08d80010056 0xc4c5e48a6701f1 0xc5403a8c2e8023)) (q (w 0x4404b800b0482 0x22f42f088e10e3e 0x43d5832f0596 0x368c189400b8056) (w 0xb2c0cb81fb0dc2 0xac00580010f56 0x22f4000805d065e 0x97c5a0400b84b6))) (q (q (w 0x2f8a008c0031296 0x133c0ba805b0262 0x76c2c28241013a 0xc0088bb703d2) (w 0x96c197833311c2 0x2c45e85e10002 0x440fd808e8023 0x1c92005c0010016)) (q (w 0x24f45c44011811a 0xc01d40158246 0x5600080150016 0x18b40f686090ca9) (w 0xae0d5815d173a 0x18cc2c3405b8106 0x248c1b384350d1e 0xc091844d02aa))))) (q (q (q (q (w 0x214005800100ba 0x23c02d872a811f 0x216042800b02aa 0x23e09180031219) (w 0x23a042c001010a 0x40c637408f8002 0xb2c0ed81e91a7a 0xcba04bc265065e)) (q (w 0x25c031826b04a2 0x1740b9844d19ae 0x409180150016 0x20ba047c08f010a) (w 0x27e204bc70d08e6 0x1c8c3778b2300f2 0x26c2fc80968137 0x5d40aa84fd00a2))) (q (q (w 0x23c000800b00ba 0xb140168123089a 0x76c4e483ee80a3 0xe458c832f078a) (w 0x54028806304ce 0x466b8085011e 0x114c41740398006 0x10d421b83f90e46)) (q (w 0x2694005825080a3 0xe419881230002 0x56005801500d2 0x1c3201cc1230129) (w 0x64c38185f90246 0xad2034c1550072 0xc41c4085919e 0x30a4198408f80aa)))) (q (q (q (w 0x217400b8869012b 0x6c047885f0be6 0x1852047c0551072 0x6c01c87c90bea) (w 0xe604781f50456 0x25e40785f31015 0x194a04dcbed0035 0x2a615a80a785de)) (q (w 0x6c13389410669 0x21a404d80f48157 0x37c054409b8036 0x210439484ed0356) (w 0xb2c17882f90f46 0x21a4198801b0002 0x13ec5c380190036 0x2ac04d80190b12))) (q (q (w 0x23c0f6822b0002 0x12400d88690006 0x16a204dc01b0002 0x69c0d4827904e6) (w 0x1ad2054c2b50566 0xd4004836d0042 0x31f42d486f900ee 0xb2c16682d304f2)) (q (w 0x37c05382b5056e 0x7d43e087cb0036 0x30ac38d40098356 0x209c00c801b0012) (w 0x11402481f50f9e 0x642c484fb170e 0xc04d8667104e 0x7d4115801b0002)))))) (q (q (q (q (q (w 0x13c4774009811e 0x48c6028c430043 0x18a01ac01b10d2 0xcc41998bd503c2) (w 0x6c4348035181e 0x260f680090072 0xe400b8003104d 0xd6004808f03ea)) (q (w 0x7b4022c947167d 0x30f2027c079006a 0x13c467882b704de 0x45338bb30d9a) (w 0x574316860903da 0x6c01a8b8900f2 0x2c41fe804880ef 0xaac2d480c9023a))) (q (q (w 0xcbc12289270352 0x5ac3aa8077005a 0x5743168001181e 0xb2c16b800900f2) (w 0xb4c04782cd0036 0x31ac0664049809e 0xcbc31a826709a2 0x1242f08313062e)) (q (w 0x240f68327109a 0x2e2416b80fd0122 0x188400d80350596 0x5fc04781f1059a) (w 0x2162024c04f05a6 0x2aa203bc8370bea 0x840d5807713be 0xcbc1228267124e)))) (q (q (q (w 0x2e240248123002e 0x240f6804f0596 0x12603c801b006a 0x5c40685f50ff1) (w 0x33ca027c01b0246 0x18bc451833b067a 0x11616b80448123 0x26e42785f51065)) (q (w 0x1144258123002e 0x2440f6801b0092 0xd4004807902ba 0x1ae414a8612808b) (w 0x24601d87248093 0x29e00480170456 0xadc0eb804906fd 0x21640d581dd09da))) (q (q (w 0xb427d80a9170e 0x7c40bf822b0002 0x5c04d85c5011e 0x12600d81230012) (w 0x5c053803b0119 0x23600d80090456 0x29e39985f30e61 0x2a600d8c0f02e2)) (q (w 0x15e42658ab71245 0x18c006829709f6 0xb2c5c4832f04ce 0xc4c015826f139a) (w 0x11404680a9002a 0x7b4115800100f2 0xae00d80350012 0x1c340b885f90e05))))) (q (q (q (q (w 0xb2c197826b060e 0x56431686090566 0xc5c091826f0236 0x82022c01b0626) (w 0x1dc3668aa913be 0x2e2460781ed0356 0x164c57940638036 0x2aa45c3802109f6)) (q (w 0x2e2460780010d9a 0x17d4381408d8036 0xcbc024826b0157 0x24027801b1696) (w 0x3402024c9870c12 0x73430b864d049a 0x23427880490042 0x18c15a82b7052a))) (q (q (w 0x8ac00d83271712 0x303c04781f102fe 0xd401580450136 0x12630481ed0012) (w 0x12416589470565 0x1260f680350c12 0x30ca027c0ab0e1d 0x402024c0490c5a)) (q (w 0x1140248173002e 0x7b400d80350056 0xc3de402b8012 0x400b87bb0be6) (w 0x17d416840358036 0x401a87b1121a 0xec39940358036 0x1142fa8090808b)))) (q (q (q (w 0x3340a182ac808b 0x2e24197826704d6 0x6c45e83170626 0x124006804c8093) (w 0x17406d84cb008a 0x2401a802b01ca 0x6c000822b03da 0xe40b8871a8093)) (q (w 0x6c01580db0092 0x23c0fa8009006a 0x46008801a8013 0x772015c0551071) (w 0x1ec201ac87310d6 0xe600d80010112 0xe201ac9ab0069 0x3402e404981ca))) (q (q (w 0xadc01a802d0092 0x21cc0d586450c12 0xa7c55480770072 0x4607802105e2) (w 0x984133824504de 0xec00840358036 0x243411580db009b 0xd400d80010246)) (q (w 0x243202ac0090056 0x18e00d800101ca 0x5400d822b00d1 0xac01a826b048a) (w 0x1a602a801b0012 0x13ec55b85790bd5 0x224414f8001001a 0x6c13382610246))))))) (q (q (q (q (q (q (w 0x26cc0d5892300d2 0xd4091890d00aa 0x2411580010056 0xd600d824504de) (w 0xd202ac50b1619 0x194442040698006 0x30b463f80f5170e 0x8ac00082cb0536)) (q (w 0x99c122826f0012 0x1eea044c01b04c2 0x36c046c7bd0be6 0x5c05481010326) (w 0xcc4047c01b0002 0x9ac01a80690112 0xd612280090036 0x1a61a9856d00fd))) (q (q (w 0x4146828f16b5 0x17203fc29b0036 0x243403f800d1af2 0x9bc11580010246) (w 0xd400d832f0596 0x2cfc046407f8006 0x408080a900f2 0x22600b801b02e6)) (q (w 0xbe400880bf0071 0xcbc1658089181e 0xd4137801b0666 0x4046403580fe) (w 0x8ec27d407f8036 0x236000852f170e 0xd841af8d290869 0x2460d285271392)))) (q (q (q (w 0xbe404dc8c10021 0xe40d5832f0596 0x112055c01b181e 0xe4115892701b6) (w 0x42022c04f00f2 0x9ac02240ad83f2 0x6c0d580ab048a 0x24467b40458072)) (q (w 0x1b0416586570d12 0x17466b80a10d8e 0x157400680410a92 0x161427584fb001e) (w 0x234009813f0b02 0x42978b87013e 0x11403b40138036 0xac60780390026))) (q (q (w 0x24da009c0090456 0x1fc08081ab00f2 0x215a022c0170152 0x114046c8590be6) (w 0x1b341998173002e 0x24600980090036 0x17cc4278a9510bd 0x24413847904ee)) (q (w 0x1574637818100fe 0x92412380350456 0x5743158977114e 0x84403c807f01b6) (w 0x11418080890526 0x23c165893d0202 0x5ac0b980170152 0x4199832f02e2))))) (q (q (q (q (w 0x24400980090036 0x99c6218840808b 0x9ac122808f04c2 0x13ec5c38009008a) (w 0x400980190b12 0x30b203cc22b0036 0x23c03c81ab1886 0x24022826b048a)) (q (w 0x22600d80010026 0x4d2048c0950035 0x6c2648c430836 0x190c4bb801909da) (w 0x22404880790466 0x914047826104ce 0x6c022826b0026 0x17cc42e40798012))) (q (q (w 0x8ac637408990be 0x6c0228261006a 0x25626484ac8123 0x1fc09380e502bd) (w 0x1834265805d012a 0x403e82350c92 0x9ac0808009048a 0x244413801b008a)) (q (w 0x2242009c01300f2 0x48c2b7856d0292 0x17bc022c8c30036 0x6c006801480f3) (w 0xb2c17a809a8123 0x2560d58267065e 0x48c4868b191246 0x26e009801b0002)))) (q (q (q (w 0x4c09180951219 0x152a04ac01b0002 0x18c5ce40238046 0x272426681a500ba) (w 0x33740c4835f0143 0x404180230742 0x63401580350012 0x26c2b6855d0336)) (q (w 0x254491810507b6 0x6c13380130246 0x36c18e8490812b 0x17b43198011083e) (w 0x2f5c25586810f66 0x24341b0804307ae 0x99c0cd80010246 0x1afc2a440438036))) (q (q (w 0x2ae0d584ed0472 0xe641d0804319b9 0xf6c00d81230046 0x248c29981050a46) (w 0xb427d80830156 0x99c04d855d012a 0x48c486802b0012 0x10e00d80010026)) (q (w 0x6340e488d90089 0x25600d8123117a 0x26e00d80010141 0x248c0d58099173d) (w 0x2434266805d0136 0xe8466e80950002 0xac00483db0046 0x4c021801b0246)))))) (q (q (q (q (q (w 0xfc403184368047 0x146c44885b30b42 0x1741b384bb0a56 0x1a244c38cdd0812) (w 0xa9401686450742 0x248c0d580ab0472 0xac01a800909e2 0x48c0218001121a)) (q (w 0x18e01180130036 0x25dc2a484eb156d 0x161412282350c86 0xac004822b0a62) (w 0x8c00d80430002 0x19fc052409580c6 0x152c15286c5034a 0x236403c40998742))) (q (q (w 0x162427d809919ba 0x48c0c6802b0012 0x254021801b0026 0x18e01180631676) (w 0xd7c448826100d1 0x48c0c689531532 0x23e402240798036 0x8d4122858300d2)) (q (w 0x13ac2a486c70c96 0x2cec031802d00f2 0xd40048023012a 0x48c021818d0056) (w 0x17aa011c0130036 0x33741d088af1a0a 0x6340158981123a 0x984448826b0232)))) (q (q (q (w 0x223a022c01b0246 0x17ac2d28c6f00e2 0x8ac022892309da 0x4486802b006a) (w 0x91411a86490cfe 0x22445a2802d0012 0x20c011855d04c2 0x4c00d81230086)) (q (w 0x9dc637888e808b 0x15142f585a50b1a 0xb402283db19d2 0x22443218955168a) (w 0x8ac1228261046a 0x243401580350012 0x20c011855d0002 0x6c00981230086))) (q (q (w 0x20c011855d0102 0x6c0098123031a 0xcbc0b883008013 0x8e00d80010666) (w 0x2600980030011 0x6c06d805300c1 0x9842b2822e8027 0xd4621802e806b)) (q (w 0x132400d8c050012 0x6600b80190b12 0x322c64c85910fa9 0xefc2ac802d09d6) (w 0x91404781ed1ada 0x1fc00485630b06 0x5ac0b980a9095a 0x1a24315895509c6))))) (q (q (q (q (w 0x174264801d0c5a 0x6c04180010996 0xa6c19740358006 0x302c2bc802f12a6) (w 0x13d455b80f70aca 0x24115801b0002 0x326453e8754805f 0xba021c3f901d2)) (q (w 0x228c04b8037006a 0x174264801d0c5e 0x6c04180010996 0x1b41b540358006) (w 0xfcc1cd8cf111ba 0x32140908a7d08fe 0x4432884b0eaa 0x234256807f0036))) (q (q (w 0xd404684bb05ca 0x261c19f8043005a 0x18ac31688f50d12 0x5cc0b5801d0202) (w 0x132c66b805d0152 0x12b403f801b0002 0x6400180830992 0xb5c2298084803b)) (q (w 0x11ba01ac5f30e66 0x8dc5cf84bb048a 0x1a2c32588a30dd2 0x13fa021c1ab0d1e) (w 0x18dc02a86b7039a 0x13ac0c1859b0b46 0xe641ed805f0b12 0x33d45cf86630976)))) (q (q (q (w 0x11441bb86810d6a 0x10c21b843507e2 0x6ac1b380350e62 0x20c03f80090a86) (w 0xf942b18024806b 0xddc3408037005e 0x132c02e84c90892 0x2427a801b0002)) (q (w 0xfc41ac8a92804b 0x1a3c01b8433005e 0x4265805d0d02 0x315c00180970036) (w 0x1982017c0090992 0x11600d864b0cae 0x25c0228025005d 0x96001808300fe))) (q (q (w 0x1c536835b081d 0x940d282b1000a 0x17401a808d09ea 0x6c00084cb19ae) (w 0x7400484c918ae 0x1600c8003014e 0x91413580670201 0x7b4199807f0036)) (q (w 0x1a2402840258036 0xdc293867b06c2 0x335c02e84c90a66 0xb400d80010996) (w 0x6ac04681a5000a 0xbe001801900fe 0x6c000830105b5 0x209c5398064806b)))))))) (q (q (q (q (q (q (q (w 0x94017803517da 0x1fc00485430356 0xfe4053801d0106 0x13242568005005a) (w 0x132c02e80190006 0xcca002c01b0002 0x335c00e80051a06 0x1600d80010996)) (q (w 0x15542ab8399069d 0x21a447280f48033 0x32e200ec01b02e2 0xc00e402584ce) (w 0x309c00d8005004a 0x10d2002c01b000a 0xd7a00ec3670086 0x48c69b814b1586))) (q (q (w 0xbe1798652804b 0x27c01f89930a4d 0xe40d281ab00ee 0xd6002801b0246) (w 0x9842b2875b0b01 0x4a40128021006f 0x48c02380091576 0x11628580050036)) (q (w 0x14ec0128b890041 0x1409180470ba2 0x29ea012c01b0a16 0x82028c01b04c2) (w 0x8600d82f705e2 0x1401280510bba 0x9600d81230012 0x37c02780351ad1)))) (q (q (q (w 0x235c008824504d6 0x108c2e78abd00a2 0x11402e80250ba6 0x11c01c80090002) (w 0x142c002801b0246 0x14115825c804b 0xd6012835906a6 0xe401f8ce700ed)) (q (w 0xcbc122826b009e 0x84000805d0092 0xd4002801b0246 0x3ac0f68066806b) (w 0x4400280390012 0x2b201fc57f1132 0xe4115803b0106 0x14bc03b81ab000a))) (q (q (w 0x1400d81230072 0x9ac0278035007e 0x48c010832f048a 0x942b180050036) (w 0xdc00d40258012 0x72012c009004a 0x842ec401d8106 0x1400d8123004a)) (q (w 0x1dc00e8038806b 0x1401280211552 0x76224801b0246 0x24115805b18c1) (w 0x162427c80050072 0x48c0108aa900ee 0x158c01280050036 0x3401640378012))))) (q (q (q (q (w 0x7402e8abb006e 0x6c09180470002 0x7601a8507000a 0x10a01bc00d04b9) (w 0xcdc50b804f00fa 0x402e847507f2 0xb422480770072 0xdc27c83a9004e)) (q (w 0x8ac01a853906b2 0x2401280211552 0x9e002801b0246 0x9c31880db0021) (w 0x1401280210072 0x9e00e801b0246 0x2af402e80df0021 0x400e80271576))) (q (q (w 0x6c09180470072 0x176c01a8507000a 0x1400d81230042 0x6c5c4801d804a) (w 0x195c595805c804f 0x13e428a86b5001a 0xd600d800109d6 0x1234016802f1709)) (q (w 0x2ebc37680250002 0x6ac17c8011006a 0x2ff4028852b00ee 0x2401c856504c2) (w 0x1400d8123003a 0x34a012c0270596 0xd4012805d099a 0x9c16582f90022)))) (q (q (q (w 0x160c29580770356 0x9842b2805117fa 0x40918039003a 0x7600280090036) (w 0x8ac551803b08ed 0x15842f78af9084e 0x1400e8c0f0012 0x8ac033804c804b)) (q (w 0x4641228001121a 0x15640f6802904d6 0x2be4213835f077a 0x6c2f7818d117a) (w 0x1400e8c0f0ac2 0x1ac11a40278012 0x1b6436a864b1146 0x20c4c083db048a))) (q (q (w 0x158445e8029004e 0x1400e8c0f0012 0x13340a18c68805f 0xc543a68331088e) (w 0x9dc1f8888f002a 0x4486858d0b16 0xa8c02a85a50bde 0x22445a2802d15f2)) (q (w 0x4dc45e802904c2 0x9c54680250036 0x740048c0f0ac2 0x62012c02f000a) (w 0xf6c041802509d6 0xa412280271302 0x246078561117a 0x337200cc005003a)))))) (q (q (q (q (q (w 0x23d408d848b08fe 0x1546308643062a 0x914130826710e6 0x17bc0148af90926) (w 0x4486822b117a 0x6449185610036 0x22741cc896303da 0x24002801d181e)) (q (w 0xa45a2889a804b 0x64012850509f2 0x1400e8c0f0ac2 0x202002c01b0012) (w 0x140aa825b031a 0x15c01640098036 0x11342cf80df111e 0x4486805d002a))) (q (q (w 0xffa00ac0110036 0x55412d80a300ea 0x66015801b000a 0xdac00c809d1899) (w 0xc54474811b00e6 0x36c043888f0096 0x340ba802d0026 0x1a1420e8cdd002a)) (q (w 0x4486835f11b2 0xb2c62d8029031a 0x34ec2b6825b0666 0x38400888ed0546) (w 0x55400d856f1122 0x360048493000a 0xc5406d89c5111d 0x337436583a10286)))) (q (q (q (w 0xac1998001121a 0x34ec12d8c5b0052 0x55400d80e10022 0x15d415d8493000a) (w 0x38412d8333001a 0x6c004856f1122 0xa8c2f6800502aa 0x242b7889111da)) (q (w 0x3600281550036 0x5540008a711895 0x111a009c01b000a 0x40e58bcd0062) (w 0x140aa801b04b6 0x54148806e802b 0x13b42a486c70c66 0x46c21d8143036e))) (q (q (w 0x24418a85ed005a 0x7040f680130016 0x384151800d1246 0x63400088911a76) (w 0xa4015833311da 0x55400d825b18b6 0x242b7855d000a 0x31444384468013)) (q (w 0x2f8c18a80070176 0x23b400081b718d6 0x161404e80910016 0x140aa825b0666) (w 0x2f5c2df40078036 0x24c04e80070bda 0x76c0488585158a 0x6645a6803d03d2))))) (q (q (q (q (w 0x316c19980290012 0x40c6825b11da 0x178400d800502aa 0x132c19c40038006) (w 0x6c0918002800f 0x96c0198c0e8007 0xc00d800502aa 0x6c00289b88013)) (q (w 0x303a004c0090017 0x554001825b0046 0x36004801b000a 0x32ec2a8859d0059) (w 0xa8c69d88271896 0xb2c15a81a5047a 0x18b4304800d11da 0x5cc080807b02ba))) (q (q (w 0x2c03f8c0f000e 0x140aa800304b6 0x13ac5c540138036 0x81c2a080890a92) (w 0x1640f6808b0026 0xad40d2823d0482 0x340ce88ed0596 0x140aa825b0aba)) (q (w 0x182431589770012 0x40403d815d0c5a 0x303c003801b02e6 0x844005800300fe) (w 0x6c002815504b6 0x182c0058003181e 0xc00d825b181e 0x235a003c00502aa)))) (q (q (q (w 0x7ac0e0819705ee 0x96c00380030002 0x2600d800502aa 0x57431686090c0d) (w 0x3c020801101b6 0x316c00380090a5e 0x8fc03a823d034a 0x6c002815504b6)) (q (w 0x2600180470072 0x96c00480170665 0x1c00d800502aa 0x7ec000801e8013) (w 0x13c447685810ba2 0x6c12d822317fa 0x140aa81ff000e 0x6945e740018012))) (q (q (w 0x2cfc3748075188a 0x7f465d82770ca6 0x7fc01581fb0dda 0x1dc2c0852b0596) (w 0x36c12d822317fa 0x2447682f90022 0xe400d800502aa 0xc003800b002e)) (q (w 0x34000802c801b 0x36010832e8003 0x1c00580170006 0x6c002815504b6) (w 0x30fc47640018002 0x140aa801b0446 0x60008009000e 0x2c00080170019))))))) (w 0x96c00380030036 0xd800502aa 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h94 h95 h119 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4092,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1057,Z2088,Z3317⟩,⟨(R u39 (R u15 Z318 15) 39),Z1271,(R (R Z2302 u47 47) u61 61),Z3688⟩,⟨(R Z588 u16 16),Z1444,(R u34 (R u18 Z2560 18) 34),Z3908⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1803 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4012⟩⟩,⟨⟨⟨Z113,Z4123,Z113,Z113⟩,(R u82 Z1108 82),(R u98 Z2154 98),Z3405⟩,⟨Z399,(R u82 Z1328 82),Z2339,Z3758⟩,⟨(R u15 Z622 15),Z1508,Z2636,Z3929⟩,⟨(R u82 Z914 82),(R u39 Z1866 39),(R Z2963 u125 125),Z4031⟩⟩,⟨⟨⟨Z185,Z4142,Z185,Z185⟩,(R (R Z1180 u95 95) u119 119),(R u111 Z2207 111),Z3525⟩,⟨(R u65 Z449 65),(R (R Z1389 u95 95) u123 123),Z2377,Z3805⟩,⟨(R Z693 u16 16),(R u34 (R u1 Z1669 1) 34),Z2697,Z3947⟩,⟨Z962,(R u98 Z1938 98),Z3016,Z4051⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4165,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u120 Z1223 120),Z2257,Z3595⟩,⟨(R u15 Z524 15),Z1424,(R u111 Z2468 111),Z3861⟩,⟨Z814,Z1746,(R u120 Z2781 120),Z3987⟩,⟨(R u82 Z1007 82),(R u39 Z2020 39),Z3177,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1069,Z2102,Z3333⟩,⟨(R Z347 u79 79),Z1280,Z2309,Z3719⟩,⟨Z598,Z1453,(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),Z2912,Z4016⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1126 u94 94),(R u98 Z2161 98),Z3460⟩,⟨Z406,Z1341,Z2358,Z3773⟩,⟨Z650,(R (R Z1627 u16 16) u31 31),(R (R Z2646 u119 119) u123 123),Z3933⟩,⟨Z934,Z1886,Z2991,Z4035⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4148,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1188,Z2223,Z3542⟩,⟨Z460,(R (R Z1393 u95 95) u123 123),(R u127 (R u111 Z2411 111) 127),Z3816⟩,⟨(R Z718 u94 94),(R u98 (R u65 Z1695 65) 98),(R (R Z2722 u55 55) u61 61),Z3952⟩,⟨Z966,(R u98 Z1949 98),(R u64 Z3088 64),Z4056⟩⟩,⟨⟨Z282,(R u120 Z1227 120),Z2262,Z3614⟩,⟨Z542,Z1428,(R Z2487 u128 128),Z3881⟩,⟨Z818,(R u39 Z1764 39),Z2788,Z3995⟩,⟨(R u82 Z1011 82),(R u120 Z2054 120),(R (R Z3224 u125 125) u128 128),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4114,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1075,Z2114,Z3343⟩,⟨Z353,Z1286,(R Z2327 u125 125),Z3726⟩,⟨Z613,Z1490,Z2610,Z3918⟩,⟨(R u82 Z901 82),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z4021⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1150 u31 31),(R (R Z2191 u47 47) u59 59),Z3465⟩,⟨Z429,(R (R Z1363 u31 31) u59 59),Z2367,Z3789⟩,⟨Z654,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u120 Z2679 120),Z3938⟩,⟨Z948,(R Z1901 u103 103),Z2997,Z4041⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4152,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1211,Z2232,Z3575⟩,⟨Z498,Z1401,Z2435,Z3835⟩,⟨(R Z722 u94 94),(R u98 Z1732 98),Z2733,Z3956⟩,⟨(R u18 Z974 18),(R u39 Z1971 39),Z3112,Z4060⟩⟩,⟨⟨(R Z296 u66 66),Z1236,Z2268,Z3633⟩,⟨Z558,Z1433,Z2512,Z3896⟩,⟨Z822,Z1780,(R u120 Z2795 120),Z3999⟩,⟨Z1027,Z2064,(R (R Z3229 u94 94) u128 128),Z4081⟩⟩⟩,⟨⟨⟨⟨Z88,Z4118,Z88,Z88⟩,(R u18 Z1082 18),(R u34 Z2125 34),Z3375⟩,⟨(R Z377 u16 16),(R u18 Z1296 18),Z2332,Z3739⟩,⟨Z617,(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨(R u82 Z907 82),Z1852,Z2958,Z4026⟩⟩,⟨⟨⟨Z159,Z4136,Z159,Z159⟩,(R (R Z1155 u31 31) u55 55),(R u111 Z2197 111),Z3491⟩,⟨(R u65 Z441 65),Z1369,Z2371,Z3794⟩,⟨(R Z667 u79 79),Z1659,(R u120 Z2690 120),Z3943⟩,⟨Z952,(R u34 Z1917 34),Z3007,Z4047⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4157,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1216,Z2252,Z3589⟩,⟨Z512,Z1410,(R u111 Z2462 111),Z3841⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3981⟩,⟨(R u82 Z997 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3119 u123 123) u128 128),Z4065⟩⟩,⟨⟨(R u15 Z308 15),Z1251,Z2276,Z3642⟩,⟨(R Z563 u79 79),Z1439,Z2538,Z3902⟩,⟨(R Z827 u79 79),(R Z1795 u103 103),(R u120 Z2898 120),Z4006⟩,⟨Z1046,Z2076,(R u64 (R u63 Z3270 63) 64),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4094,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,Z2093,Z3318⟩,⟨(R u39 (R u15 Z320 15) 39),Z1273,(R u111 Z2303 111),Z3691⟩,⟨(R Z590 u16 16),Z1446,(R u34 (R u18 Z2561 18) 34),Z3909⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4013⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1109 82),(R u98 Z2157 98),Z3434⟩,⟨Z402,(R u82 Z1329 82),Z2345,Z3763⟩,⟨Z628,Z1510,(R (R Z2641 u119 119) u123 123),Z3930⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1867 39),(R (R Z2964 u123 123) u125 125),Z4032⟩⟩,⟨⟨⟨Z186,Z4143,Z186,Z186⟩,(R (R Z1181 u95 95) u119 119),(R u111 Z2209 111),Z3538⟩,⟨(R u65 Z450 65),(R (R Z1390 u95 95) u123 123),Z2378,Z3806⟩,⟨Z701,(R u98 (R u65 Z1689 65) 98),Z2700,Z3948⟩,⟨Z963,(R u98 Z1942 98),Z3017,Z4052⟩⟩,⟨⟨⟨Z249,Z4166,Z249,Z249⟩,(R u120 Z1224 120),Z2258,Z3596⟩,⟨(R u15 Z529 15),Z1425,(R u111 Z2470 111),Z3866⟩,⟨Z815,(R u39 Z1751 39),(R u120 Z2782 120),Z3988⟩,⟨(R u82 Z1008 82),(R Z2037 u56 56),(R u64 Z3188 64),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1070,Z2106,Z3335⟩,⟨(R (R Z348 u79 79) u103 103),Z1282,Z2311,Z3721⟩,⟨Z604,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3915⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4128,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u98 Z2163 98),Z3462⟩,⟨(R u1 Z414 1),Z1343,Z2361,Z3774⟩,⟨Z651,Z1649,Z2647,Z3934⟩,⟨Z935,Z1887,Z2992,Z4037⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4149,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1190,Z2227,Z3543⟩,⟨Z472,Z1394,(R u127 (R u111 Z2414 111) 127),Z3817⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3953⟩,⟨Z967,(R u98 Z1950 98),Z3091,Z4057⟩⟩,⟨⟨Z287,(R u120 Z1228 120),Z2265,Z3619⟩,⟨Z546,Z1429,Z2488,Z3890⟩,⟨Z819,(R u39 Z1765 39),Z2789,Z3996⟩,⟨(R u82 Z1012 82),(R u120 Z2056 120),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4115,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2115,Z3349⟩,⟨Z366,Z1288,Z2329,Z3735⟩,⟨Z614,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3920⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),Z2946,Z4023⟩⟩,⟨⟨⟨Z139,Z4133,Z139,Z139⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3467⟩,⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),Z2368,Z3791⟩,⟨Z664,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u120 Z2680 120),Z3939⟩,⟨Z949,(R Z1904 u103 103),Z2998,Z4043⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4153,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u120 Z1212 120),Z2233,Z3577⟩,⟨(R Z507 u66 66),Z1402,(R u64 Z2449 64),Z3837⟩,⟨(R Z723 u94 94),(R u98 Z1735 98),Z2736,Z3958⟩,⟨(R u18 Z981 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3113,Z4062⟩⟩,⟨⟨(R Z298 u66 66),Z1239,Z2269,Z3635⟩,⟨(R Z559 u79 79),Z1436,Z2513,Z3899⟩,⟨Z823,Z1792,Z2799,Z4000⟩,⟨Z1037,Z2065,(R u64 (R u63 Z3265 63) 64),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4119,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1083 18),(R u98 Z2145 98),Z3380⟩,⟨(R Z378 u16 16),(R u82 Z1316 82),Z2333,Z3741⟩,⟨Z618,Z1501,Z2623,Z3924⟩,⟨(R u82 Z909 82),(R u39 Z1854 39),(R (R Z2959 u123 123) u125 125),Z4027⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4138,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1156,Z2200,Z3493⟩,⟨(R u65 Z443 65),Z1370,Z2374,Z3799⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1663 1) 34),(R u120 Z2691 120),Z3944⟩,⟨Z953,(R u98 Z1932 98),Z3010,Z4048⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4159,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u120 Z1217 120),Z2253,Z3591⟩,⟨(R u15 Z518 15),Z1414,(R u111 Z2463 111),Z3849⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),Z3982⟩,⟨(R u82 Z998 82),Z2011,(R (R Z3120 u123 123) u128 128),Z4066⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1262,(R (R Z2297 u47 47) u61 61),Z3683⟩,⟨(R Z564 u79 79),Z1440,Z2539,Z3903⟩,⟨(R Z828 u79 79),(R Z1798 u103 103),(R u120 Z2901 120),Z4007⟩,⟨Z1051,Z2077,(R u64 (R u63 Z3271 63) 64),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4097,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z2096,Z3325⟩,⟨Z329,Z1274,(R u111 Z2304 111),Z3697⟩,⟨Z595,Z1447,(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1812 34),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4014⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1114 82),(R u98 Z2158 98),Z3439⟩,⟨Z403,(R u82 Z1334 82),Z2350,Z3764⟩,⟨(R u15 Z633 15),Z1526,(R (R Z2642 u119 119) u123 123),Z3931⟩,⟨Z917,(R u39 Z1868 39),Z2965,Z4033⟩⟩,⟨⟨⟨Z187,Z4144,Z187,Z187⟩,Z1182,(R u111 Z2214 111),Z3539⟩,⟨(R u65 Z452 65),(R Z1391 u123 123),Z2379,Z3808⟩,⟨Z710,(R u98 (R u65 Z1692 65) 98),Z2706,Z3950⟩,⟨Z964,(R u98 Z1943 98),Z3071,Z4054⟩⟩,⟨⟨⟨Z261,Z4167,Z261,Z261⟩,Z1225,Z2259,Z3604⟩,⟨(R u15 Z531 15),Z1426,Z2476,Z3868⟩,⟨Z816,(R u39 Z1752 39),(R u120 Z2783 120),Z3991⟩,⟨(R u82 Z1009 82),(R u120 Z2051 120),(R u64 Z3191 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4101,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1072,Z2111,Z3337⟩,⟨(R (R Z350 u79 79) u103 103),Z1283,(R u111 Z2313 111),Z3722⟩,⟨Z610,(R (R Z1471 u31 31) u61 61),Z2594,Z3916⟩,⟨(R u18 Z891 18),(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z4018⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,Z2170,Z3463⟩,⟨(R u1 Z415 1),Z1355,Z2363,Z3786⟩,⟨Z652,(R (R Z1653 u94 94) u95 95),(R Z2673 u56 56),Z3935⟩,⟨Z936,Z1888,Z2994,Z4039⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4150,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1208 u56 56),Z2229,Z3547⟩,⟨Z486,Z1397,(R u127 (R u111 Z2420 111) 127),Z3823⟩,⟨(R Z720 u94 94),(R u98 Z1730 98),(R (R Z2726 u55 55) u61 61),Z3954⟩,⟨Z970,Z1955,(R Z3095 u59 59),Z4058⟩⟩,⟨⟨Z288,Z1229,Z2266,Z3620⟩,⟨Z548,Z1430,Z2499,Z3891⟩,⟨Z820,Z1766,(R u120 Z2793 120),Z3997⟩,⟨Z1023,(R u120 Z2057 120),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1077 18),(R u34 Z2119 34),Z3357⟩,⟨(R Z374 u16 16),(R u18 Z1290 18),Z2330,Z3737⟩,⟨Z615,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨(R u82 Z903 82),(R u98 Z1841 98),Z2947,Z4024⟩⟩,⟨⟨⟨Z146,Z4134,Z146,Z146⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3488⟩,⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),Z2369,Z3792⟩,⟨(R Z665 u79 79),(R (R Z1657 u95 95) u128 128),Z2681,Z3941⟩,⟨Z950,Z1905,Z3003,Z4044⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4155,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1213,Z2242,Z3578⟩,⟨(R Z509 u66 66),Z1403,(R u64 Z2452 64),Z3839⟩,⟨(R u15 Z735 15),(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3959⟩,⟨(R u18 Z983 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3117,Z4063⟩⟩,⟨⟨Z300,Z1247,Z2271,Z3639⟩,⟨(R Z560 u79 79),Z1437,Z2525,Z3900⟩,⟨(R Z825 u79 79),(R Z1793 u103 103),Z2804,Z4003⟩,⟨Z1038,Z2068,(R u64 (R u63 Z3267 63) 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4121,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),(R u98 Z2148 98),Z3395⟩,⟨Z388,(R u82 Z1322 82),Z2336,Z3745⟩,⟨(R u15 Z619 15),Z1503,Z2624,Z3925⟩,⟨(R u82 Z910 82),(R u39 Z1855 39),(R (R Z2960 u123 123) u125 125),Z4028⟩⟩,⟨⟨⟨Z172,Z4139,Z172,Z172⟩,(R (R Z1177 u95 95) u119 119),(R u111 Z2201 111),Z3495⟩,⟨(R u65 Z446 65),Z1375,Z2375,Z3800⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1666 1) 34),(R u120 Z2692 120),Z3945⟩,⟨Z960,(R u98 Z1936 98),Z3013,Z4049⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u120 Z1218 120),Z2254,Z3593⟩,⟨(R u15 Z519 15),Z1421,(R u111 Z2465 111),Z3854⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1742 98),Z2753,Z3984⟩,⟨(R u82 Z999 82),(R u39 Z2015 39),(R (R Z3122 u123 123) u128 128),Z4068⟩⟩,⟨⟨(R u39 Z310 39),Z1265,(R (R Z2299 u47 47) u61 61),Z3684⟩,⟨Z565,Z1441,(R u34 (R u18 Z2551 18) 34),Z3905⟩,⟨Z829,Z1799,(R u120 Z2904 120),Z4008⟩,⟨Z1052,Z2080,(R u64 (R u63 Z3274 63) 64),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,Z2100,Z3328⟩,⟨Z332,Z1277,(R u111 Z2306 111),Z3718⟩,⟨Z597,Z1452,(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),(R (R u120 Z2911 120) u128 128),Z4015⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),(R u98 Z2160 98),Z3452⟩,⟨Z405,(R Z1337 u94 94),Z2355,Z3765⟩,⟨(R u15 Z634 15),Z1606,(R (R Z2645 u119 119) u123 123),Z3932⟩,⟨Z922,Z1872,Z2966,Z4034⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4147,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1185,(R Z2220 u123 123),Z3540⟩,⟨Z455,(R (R Z1392 u95 95) u123 123),Z2380,Z3809⟩,⟨Z712,(R u98 (R u65 Z1694 65) 98),(R (R Z2721 u55 55) u61 61),Z3951⟩,⟨Z965,(R u98 Z1948 98),Z3087,Z4055⟩⟩,⟨⟨(R Z272 u2 2),(R u120 Z1226 120),Z2261,Z3613⟩,⟨Z541,Z1427,Z2479,Z3875⟩,⟨Z817,(R u39 Z1763 39),Z2787,Z3992⟩,⟨(R u82 Z1010 82),(R u120 Z2053 120),Z3220,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4102,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1074,Z2112,Z3339⟩,⟨(R (R Z351 u79 79) u103 103),Z1285,(R u111 Z2317 111),Z3724⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),Z2604,Z3917⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),Z4019⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1141,Z2172,Z3464⟩,⟨(R u1 Z426 1),(R Z1362 u31 31),Z2365,Z3787⟩,⟨Z653,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u120 Z2678 120),Z3937⟩,⟨Z937,(R Z1900 u103 103),Z2995,Z4040⟩⟩,⟨⟨⟨Z218,Z4151,Z218,Z218⟩,Z1210,Z2230,Z3574⟩,⟨Z497,Z1400,(R u111 (R (R Z2430 u79 79) u103 103) 111),Z3830⟩,⟨(R Z721 u94 94),(R u98 Z1731 98),Z2732,Z3955⟩,⟨(R u18 Z973 18),(R u39 Z1959 39),Z3111,Z4059⟩⟩,⟨⟨(R Z295 u66 66),Z1235,Z2267,Z3632⟩,⟨Z554,Z1432,Z2511,Z3895⟩,⟨Z821,Z1770,(R u120 Z2794 120),Z3998⟩,⟨Z1025,(R Z2059 u103 103),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4117,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1081 18),(R u34 Z2122 34),Z3366⟩,⟨(R Z375 u16 16),(R u18 Z1293 18),Z2331,Z3738⟩,⟨Z616,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3922⟩,⟨(R u82 Z906 82),Z1850,Z2948,Z4025⟩⟩,⟨⟨⟨Z158,Z4135,Z158,Z158⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3489⟩,⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),Z2370,Z3793⟩,⟨(R Z666 u79 79),(R (R Z1658 u94 94) u128 128),Z2682,Z3942⟩,⟨Z951,(R u34 Z1911 34),Z3004,Z4045⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4156,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u120 Z1215 120),Z2249,Z3579⟩,⟨(R Z510 u66 66),Z1404,(R (R Z2457 u16 16) u47 47),Z3840⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3960⟩,⟨(R u18 Z985 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z4064⟩⟩,⟨⟨Z306,Z1248,Z2275,Z3641⟩,⟨(R Z561 u79 79),Z1438,Z2537,Z3901⟩,⟨(R Z826 u79 79),(R Z1794 u103 103),(R u120 Z2897 120),Z4004⟩,⟨Z1039,Z2070,(R u64 (R u63 Z3268 63) 64),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),(R u98 Z2151 98),Z3399⟩,⟨Z394,(R u82 Z1323 82),Z2338,Z3756⟩,⟨(R u15 Z621 15),Z1506,Z2630,Z3927⟩,⟨(R u82 Z912 82),Z1860,(R (R Z2961 u123 123) u125 125),Z4029⟩⟩,⟨⟨⟨Z184,Z4140,Z184,Z184⟩,(R (R Z1179 u95 95) u119 119),(R u111 Z2203 111),Z3496⟩,⟨(R u65 Z447 65),Z1381,Z2376,Z3803⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),Z2693,Z3946⟩,⟨Z961,(R u98 Z1937 98),Z3015,Z4050⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4161,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1222,Z2255,Z3594⟩,⟨Z522,Z1423,(R u111 Z2466 111),Z3860⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),(R Z2779 u56 56),Z3986⟩,⟨(R u82 Z1000 82),(R u39 Z2018 39),(R Z3123 u128 128),Z4069⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1268,(R (R Z2300 u47 47) u61 61),Z3686⟩,⟨(R Z587 u16 16),Z1442,(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4011⟩,⟨Z1053,Z2083,(R u64 (R Z3290 u56 56) 64),Z4090⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
