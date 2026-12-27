import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14631329882) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 166029410254862) (lf 123709622509721) (lf 3547567)) (node (lf 1140973579) (lf 32439015923739) (lf 9298167940976811344028) (lf 3359055)) (node (lf 14429905047) (lf 1663051) (lf 136904835915977) (lf 3408249)) (node (lf 1297089471455658000) (lf 102158438020455122562727954) (lf 68727597867123) (lf 138548935098396))) (node (node (node (lf 4764852231) (lf 126458199326806) (lf 4764852231) (lf 4764852231)) (lf 63225878454323) (lf 51133398212635) (lf 3408153)) (node (lf 114908697059465) (lf 68723570810909) (lf 106390194929471084095537184) (lf 3178841)) (node (lf 32437539397643) (lf 7315628109) (lf 15772246187) (lf 3539327)) (node (lf 1368103) (lf 6241853525) (lf 139104933028021) (lf 15435874339))) (node (node (node (lf 84122371432583) (lf 136354475212896) (lf 84122371432583) (lf 84122371432583)) (lf 1482805) (lf 53332555817037) (lf 3440943)) (node (lf 12013756563) (lf 1679561) (lf 1053968771877191842) (lf 3162467)) (node (lf 12550627467) (lf 5033746447) (lf 138554371817676) (lf 136349106503696)) (node (lf 1400875) (lf 12617996333166656897046) (lf 2072701) (lf 11677769774))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (lf 12282388631) (lf 139103322218715) (lf 3473723)) (node (lf 47830433718279) (lf 1646665) (lf 128108608643271) (lf 3375473)) (node (lf 120956816408724) (lf 123709085524113) (lf 63228563054643) (lf 138548666662936)) (node (lf 8633913990596238000266) (lf 53332287348761) (lf 8658067577) (lf 136351656640566)))) (node (node (node (node (lf 1597575) (lf 15435874371) (lf 1597575) (lf 1597575)) (lf 11745419407) (lf 136904298930389) (lf 3227913)) (node (lf 3154239495) (lf 1414162721943142426) (lf 6510338139) (lf 3490127)) (node (lf 48930482233367) (lf 7181262859) (lf 59930564976683) (lf 3539321)) (node (lf 417827) (lf 133605361377491) (lf 68727329415221) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 138552827412566) (lf 13355786375) (lf 13355786375)) (lf 92487031301390908245950482) (lf 12765570287405265141786) (lf 3244321)) (node (lf 1812127763) (lf 614467) (lf 123709823844560) (lf 3473755)) (node (lf 50031738707979) (lf 14832738507) (lf 8389501035) (lf 95667175669776)) (node (lf 30239724199943) (lf 16443416787) (lf 1135041812513849524) (lf 16241279011))) (node (node (node (lf 109960827576454) (lf 16241279077) (lf 109960827576454) (lf 109960827576454)) (lf 11363716799950764785684) (lf 51133398294557) (lf 3162419)) (node (lf 29139004497941) (lf 1630279) (lf 860261) (lf 3342691)) (node (lf 120409073868939) (lf 1504253957554880526) (lf 1925295) (lf 10939990040)) (node (lf 32438747488267) (lf 118761685926086) (lf 14020102025498824900700) (lf 136351119769646))) (node (node (lf 24740957888523) (lf 16711606453) (lf 139103053766861) (lf 3547567)) (node (lf 10256632912558071889926) (lf 5436416009) (lf 127008828350631) (lf 3482023)) (node (lf 10335993998) (lf 123159329702032) (lf 1666395090623021106) (lf 100066027552796)) (node (lf 7315234859) (lf 53332287332377) (lf 8658034785) (lf 117660227125306)))) (node (node (node (node (lf 1335443) (lf 16241279043) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 123709622395033) (lf 3375377)) (node (lf 11745222795) (lf 12550815898) (lf 778331) (lf 3293523)) (node (lf 10330573015638421454856) (lf 120410282221707) (lf 1630361895557480490) (lf 3391869)) (node (lf 1466531) (lf 8043744303020015894674) (lf 112434676543674628493180980) (lf 1597603))) (node (node (node (lf 11208417415) (lf 128657491050586) (lf 11208417415) (lf 11208417415)) (lf 133603213615283) (lf 120410684874907) (lf 3309861)) (node (lf 5570256915) (lf 1663171) (lf 15101264080) (lf 3342685)) (node (lf 14698127515) (lf 14027432077) (lf 8389501005) (lf 13087408144)) (node (lf 88858040197222780681601030) (lf 16443482325) (lf 13872528070710125199448) (lf 16912769148))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 2007221) (lf 68725987057749) (lf 3408183)) (node (lf 99516339626131) (lf 6912794631) (lf 57731273482311) (lf 3506535)) (node (lf 15944730714125) (lf 6510223433) (lf 8657936465) (lf 13087473688)) (node (lf 102816082665643) (lf 118761685827734) (lf 139104664527069) (lf 13087719478))) (node (node (lf 95118293049483) (lf 2039989) (lf 123709890928797) (lf 3260741)) (node (lf 12282175639) (lf 15638012103) (lf 8121032807) (lf 3391859)) (node (lf 1228942) (lf 47834460741651) (lf 133605898215603) (lf 117658213859356)) (node (lf 15906218155) (lf 66526963769369) (lf 3195139) (lf 126456320278586)))) (node (node (node (node (lf 1543577607) (lf 16913031292) (lf 1543577607) (lf 1543577607)) (lf 11678351504) (lf 9150562459341049888920) (lf 3277077)) (node (lf 10035389081661512728588) (lf 68723570860085) (lf 53332555800609) (lf 3424599)) (node (lf 972861642219094152) (lf 1679437) (lf 130307900334283) (lf 3408255)) (node (lf 1417379) (lf 5973385299) (lf 136905641320629) (lf 14631067738))) (node (node (node (lf 22541666230281) (lf 15033213024) (lf 22541666230281) (lf 22541666230281)) (lf 6863008549520194945170) (lf 120960977551514) (lf 3326247)) (node (lf 14161191059) (lf 11953940565911115726914) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 120407060603019) (lf 8707854109071898132620) (lf 139104127639757) (lf 9664503824)) (node (lf 1035923583015338118) (lf 48934106587159) (lf 16712114409) (lf 13087653934))) (node (node (node (lf 10403029131) (lf 136355146301546) (lf 10403029131) (lf 10403029131)) (lf 170427993702422) (lf 68725718491165) (lf 3522871)) (node (lf 1237015) (lf 127007083520135) (lf 1612345848116297766) (lf 3506539)) (node (lf 121506572230805) (lf 663569) (lf 202318730297424) (lf 126454038577176)) (node (lf 129205167055019) (lf 66526426882133) (lf 16980476124) (lf 12214640694))) (node (node (lf 918828891648401546) (lf 1531963) (lf 139103053717661) (lf 3162443)) (node (lf 14429642899) (lf 14027399305) (lf 8121032777) (lf 3309941)) (node (lf 53328528777233) (lf 63227757748243) (lf 1099011914909499570) (lf 126454307012636)) (node (lf 1433647) (lf 136903762043093) (lf 3416479) (lf 138550948364346))))) (node (node (node (node (node (lf 1138823) (lf 15033172035) (lf 1138823) (lf 1138823)) (lf 166029410222094) (lf 136903762043081) (lf 3383707)) (node (lf 1140973575) (lf 1414163272303001642) (lf 9298167940976811278492) (lf 3408207)) (node (lf 118209782145159) (lf 6107537483) (lf 15638249672) (lf 3424633)) (node (lf 1335331) (lf 120410953392339) (lf 66528306159701) (lf 11677319203))) (node (node (node (lf 4764917767) (lf 128657222615126) (lf 4764917767) (lf 4764917767)) (lf 32439284424723) (lf 12765570287955625001034) (lf 3490073)) (node (lf 14026940559) (lf 68723570745373) (lf 106390194929471084095471648) (lf 3359067)) (node (lf 50029725442059) (lf 7315496973) (lf 129207851638955) (lf 83572547584016)) (node (lf 30239724216359) (lf 7852499029) (lf 1135043461982863572) (lf 15436374118))) (node (node (node (lf 110510650499207) (lf 138553498501216) (lf 110510650499207) (lf 110510650499207)) (lf 4094074931) (lf 68725987057755) (lf 3457327)) (node (lf 14161240211) (lf 1745097) (lf 1089997568896155810) (lf 3228003)) (node (lf 14698111115) (lf 1504253957957566534) (lf 130307833036972) (lf 138548129792016)) (node (lf 32438747504683) (lf 12617996333166656798742) (lf 68727329366109) (lf 126455514972206))) (node (node (lf 13624369291) (lf 12282290327) (lf 123709890977949) (lf 3506491)) (node (lf 47832447000599) (lf 5973286983) (lf 15638257863) (lf 3408241)) (node (lf 120956816408716) (lf 123159329734856) (lf 1666395641519816786) (lf 10469269532)) (node (lf 8633913991695749628042) (lf 66526426882121) (lf 1056893) (lf 138550679928886)))) (node (node (node (node (lf 1204363) (lf 15436636262) (lf 1204363) (lf 1204363)) (lf 1433743) (lf 123709622493337) (lf 3490059)) (node (lf 9731956875) (lf 102816351084699) (lf 6510338135) (lf 3539279)) (node (lf 48929945346057) (lf 58829979607051) (lf 1630362445917470794) (lf 3187075)) (node (lf 811043) (lf 120410953375891) (lf 68727597867093) (lf 12482723875))) (node (node (node (lf 10134610055) (lf 123159932829786) (lf 10134610055) (lf 10134610055)) (lf 92487031319405306755432466) (lf 121510733439179) (lf 3178789)) (node (lf 3422740499) (lf 680003) (lf 123709823844560) (lf 3490139)) (node (lf 10537361555) (lf 15906480331) (lf 7315742765) (lf 100065222246416)) (node (lf 56628540203047) (lf 14832836821) (lf 1135043461982617780) (lf 16241680498))) (node (node (node (lf 109961364447366) (lf 16643981413) (lf 109961364447366) (lf 109961364447366)) (lf 1482931) (lf 68725718605901) (lf 3309875)) (node (lf 46731190542357) (lf 5839069255) (lf 893029) (lf 3359079)) (node (lf 8043618171440365453450) (lf 1712209) (lf 1892527) (lf 95667712540696)) (node (lf 58827831894059) (lf 972895731106496662) (lf 14020102025498824900668) (lf 138550143057966))) (node (node (lf 9887797121271134789642) (lf 1499289) (lf 121510733389981) (lf 3178821)) (node (lf 10268893331) (lf 7047028745) (lf 15503777959) (lf 3506545)) (node (lf 10335993998) (lf 1728595) (lf 134706483716307) (lf 102265050841116)) (node (lf 4094009357) (lf 66526426865689) (lf 1056865) (lf 119859250413626)))) (node (node (node (node (lf 1597587) (lf 16241942642) (lf 1597587) (lf 1597587)) (lf 11745468561) (lf 136904298930329) (lf 3490065)) (node (lf 11745222791) (lf 12550750362) (lf 778327) (lf 3342675)) (node (lf 10268893333) (lf 129207314768011) (lf 15906726115) (lf 3416479)) (node (lf 1859747) (lf 8929188018558074372242) (lf 112434676557187076642734132) (lf 14362001443))) (node (node (node (lf 13355901063) (lf 133055537627226) (lf 13355901063) (lf 13355901063)) (lf 133603213631667) (lf 120960977617098) (lf 3326245)) (node (lf 5570453523) (lf 1728707) (lf 123709823844560) (lf 3318163)) (node (lf 102814874558611) (lf 15906611405) (lf 8389500973) (lf 117657408552976)) (node (lf 88859811120682653817520134) (lf 14832803989) (lf 1693423836756607080) (lf 100067235512366))) (node (node (node (lf 5033385995) (lf 136354877866086) (lf 5033385995) (lf 5033385995)) (lf 1499191) (lf 68725987057741) (lf 3424567)) (node (lf 117108525703317) (lf 98531217821732469624815622) (lf 57731273482279) (lf 3309929)) (node (lf 51129237069837) (lf 663625) (lf 1657395038865129552) (lf 117657945423896)) (node (lf 102815948431499) (lf 118211594469526) (lf 139104597410012) (lf 117659958689846))) (node (node (lf 95118293082253) (lf 16711590041) (lf 139103322218701) (lf 3293509)) (node (lf 14429659287) (lf 13490512009) (lf 7047274569) (lf 3424627)) (node (lf 10335993998) (lf 63228026200147) (lf 134156727894226) (lf 119857237147676)) (node (lf 1417357) (lf 66526426767385) (lf 3293443) (lf 128655343566906)))) (node (node (node (node (lf 2617319431) (lf 119861129461846) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 9150593986187708924056) (lf 3293461)) (node (lf 10035389081661512728584) (lf 33539064438813) (lf 53332287299617) (lf 3473751)) (node (lf 1269787) (lf 5436448843) (lf 130307900334251) (lf 3441023)) (node (lf 1482915) (lf 6241820755) (lf 139104664576213) (lf 15033172003))) (node (node (node (lf 40133852274697) (lf 126458870415456) (lf 40133852274697) (lf 40133852274697)) (lf 8929061901273753084066) (lf 120410617757850) (lf 3522857)) (node (lf 10403111059) (lf 1646787) (lf 106994141352965631956762658) (lf 3473761)) (node (lf 120409073885339) (lf 5436432455) (lf 139104127639725) (lf 126453501706256)) (node (lf 7046766631) (lf 48934106488855) (lf 16712114393) (lf 117659421818926))) (node (node (node (lf 10403045515) (lf 138554169589866) (lf 10403045515) (lf 10403045515)) (lf 170427993604118) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 30238247673875) (lf 127008023044231) (lf 1612345848116068390) (lf 3539307)) (node (lf 121506572230797) (lf 5436448785) (lf 1990771) (lf 128653061865496)) (node (lf 129205167022219) (lf 48934106603545) (lf 139104597410012) (lf 126456051843126))) (node (node (lf 918828892453707914) (lf 33539064487979) (lf 139103053652125) (lf 3244363)) (node (lf 118209782145171) (lf 15638143177) (lf 8121032745) (lf 3342709)) (node (lf 53328528744465) (lf 63228026183699) (lf 1099011914909499570) (lf 128653330300956)) (node (lf 25841409253391) (lf 119311441764505) (lf 3449251) (lf 14362001475))))) (node (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 1360112928808026126) (lf 119311441666201) (lf 3178761)) (node (lf 3154255887) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3440975)) (node (lf 7896026202252887867526) (lf 7181393995) (lf 16644907208) (lf 3449251)) (node (lf 319523) (lf 133605092925651) (lf 66528306159669) (lf 11678277678))) (node (node (node (lf 9597689991) (lf 133055269191766) (lf 9597689991) (lf 9597689991)) (lf 63225878470707) (lf 12765570287955625000986) (lf 3522841)) (node (lf 936828446616682632) (lf 1597507) (lf 106390194929471083827036192) (lf 3391835)) (node (lf 50031738724379) (lf 100344827939109294114947084) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 56628003282983) (lf 14564368595) (lf 1135043461982863540) (lf 15704342563))) (node (node (node (lf 110511187370119) (lf 15435874405) (lf 110511187370119) (lf 110511187370119)) (lf 7852171315) (lf 53332555816989) (lf 3506479)) (node (lf 14161436819) (lf 1745101) (lf 1089999767919411362) (lf 3260771)) (node (lf 14698373275) (lf 1504253957957566478) (lf 138554371571884) (lf 85772107743256)) (node (lf 58827026571307) (lf 12617996332616565440534) (lf 68727329235005) (lf 128654538260526))) (node (node (lf 13624500363) (lf 100617260679318) (lf 139103053766869) (lf 3522875)) (node (lf 47832446984211) (lf 7047028807) (lf 15504007367) (lf 3441009)) (node (lf 120956816359564) (lf 114912656949392) (lf 1666395641519816754) (lf 10940022812)) (node (lf 1417261) (lf 66526426882073) (lf 8658067553) (lf 12482797626)))) (node (node (node (node (lf 1335435) (lf 15704342595) (lf 1335435) (lf 1335435)) (lf 11745452175) (lf 136903762026649) (lf 3244301)) (node (lf 9731956871) (lf 102816283967642) (lf 794719) (lf 3162451)) (node (lf 10330573015638421454868) (lf 99740291233316286277107722) (lf 1630362445917470762) (lf 3219847)) (node (lf 1368227) (lf 133605092909203) (lf 68727597867061) (lf 12483584058))) (node (node (node (lf 11208351879) (lf 14630559834) (lf 11208351879) (lf 11208351879)) (lf 102816619602099) (lf 121510733439131) (lf 3227941)) (node (lf 5570224147) (lf 811075) (lf 15101296856) (lf 3539291)) (node (lf 10537361547) (lf 14832771277) (lf 68726792478797) (lf 102264245534736)) (node (lf 56628003266567) (lf 16443449557) (lf 2039929) (lf 16643981347))) (node (node (node (lf 1138699) (lf 16912449637) (lf 1138699) (lf 1138699)) (lf 16443154611) (lf 51133398229021) (lf 3391797)) (node (lf 10182981059645553156114) (lf 6912925767) (lf 958565) (lf 3424615)) (node (lf 1286173) (lf 6510223437) (lf 15705358510) (lf 100065759117336)) (node (lf 58827026554891) (lf 118761685926038) (lf 14020102025498824769596) (lf 102266795671606))) (node (node (lf 9887797121271134814221) (lf 2039991) (lf 139103053766813) (lf 3195205)) (node (lf 118207768879251) (lf 14027399367) (lf 1044962122311188646) (lf 3539313)) (node (lf 1261718) (lf 50033618231379) (lf 134706483716275) (lf 10469531676)) (node (lf 7315365933) (lf 66526963769417) (lf 3162371) (lf 123157785346106)))) (node (node (node (node (lf 873787397950750854) (lf 16644595832) (lf 873787397950750854) (lf 873787397950750854)) (lf 1433745) (lf 136903761928345) (lf 3178773)) (node (lf 783705509597364358) (lf 102816283967642) (lf 1843297) (lf 3359063)) (node (lf 14563877015) (lf 981896882577490058) (lf 15906726091) (lf 3359103)) (node (lf 368681) (lf 8929206032956583854226) (lf 139104933028083) (lf 14362632278))) (node (node (node (lf 13356032135) (lf 136354072559706) (lf 13356032135) (lf 13356032135)) (lf 133602945163411) (lf 990912328639266970) (lf 3162407)) (node (lf 10134659219) (lf 1859779) (lf 1859683) (lf 3375457)) (node (lf 120407060603027) (lf 14832738445) (lf 7315497005) (lf 119856431841296)) (node (lf 127005875298439) (lf 1761367) (lf 1693423836756607064) (lf 102266258800686))) (node (node (node (lf 80396297311661228071944203) (lf 138553901154406) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 30239992635415) (lf 53332555702301) (lf 3473719)) (node (lf 954862087250813074) (lf 127008023060679) (lf 57731273252903) (lf 3391851)) (node (lf 51131384602653) (lf 794705) (lf 202318730330216) (lf 119856968712216)) (node (lf 129205167038635) (lf 1777753) (lf 16980541676) (lf 119858981978166))) (node (node (lf 112710479126669) (lf 2039961) (lf 123709890863261) (lf 3342661)) (node (lf 118207768879239) (lf 14564335817) (lf 7047274537) (lf 3178869)) (node (lf 18143888220177) (lf 63228026216531) (lf 134156727894194) (lf 123155772080156)) (node (lf 1941677) (lf 103972048137830297449857048) (lf 3326211) (lf 133053390143546)))) (node (node (node (node (lf 1543626759) (lf 123159664394326) (lf 1543626759) (lf 1543626759)) (lf 32439284441139) (lf 1794139) (lf 3277079)) (node (lf 9731956877) (lf 68723570860077) (lf 106390194929471084095537232) (lf 3490135)) (node (lf 32437539397651) (lf 6241755211) (lf 15772442827) (lf 3473791)) (node (lf 1482925) (lf 7852433491) (lf 139104664576181) (lf 15033720928))) (node (node (node (lf 9740205152083120300038) (lf 128657893703776) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 8929043885775664726162) (lf 1810525) (lf 3359023)) (node (lf 12013723795) (lf 1679555) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 12550627475) (lf 5436432399) (lf 130307900154029) (lf 128652524994576)) (node (lf 7046766601) (lf 47834326425623) (lf 16712016089) (lf 119858445107246))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 1396146124410372118) (lf 123709890978005) (lf 3391803)) (node (lf 47830433718291) (lf 963880284776317062) (lf 1612345298024710182) (lf 3244397)) (node (lf 86321998758028) (lf 6510223377) (lf 64329148555347) (lf 133051108442136)) (node (lf 6862972516324592599178) (lf 53332287348809) (lf 1056863) (lf 128655075131446))) (node (node (lf 1171471) (lf 33539064487963) (lf 9298167940976811344076) (lf 3342667)) (node (lf 12282159239) (lf 14564270217) (lf 7047028777) (lf 3252619)) (node (lf 1297054836503805968) (lf 102157552558725185994768402) (lf 133605831098546) (lf 133051376877596)) (node (lf 1360112928808026126) (lf 123709622509769) (lf 3482023) (lf 14362894422))))) (node (node (node (node (node (lf 1335431) (lf 1597541) (lf 1335431) (lf 1335431)) (lf 11745452175) (lf 136903762043033) (lf 3211529)) (node (lf 3154239499) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3457359)) (node (lf 1253401) (lf 6107521035) (lf 1925227) (lf 3506553)) (node (lf 352291) (lf 133605361361107) (lf 68727329415253) (lf 12214255651))) (node (node (node (lf 10134560903) (lf 136353804124246) (lf 10134560903) (lf 10134560903)) (lf 63225610002451) (lf 12765570287955624935450) (lf 3178785)) (node (lf 1204243) (lf 581699) (lf 123709890961617) (lf 3440987)) (node (lf 50031738707987) (lf 14027432139) (lf 1941613) (lf 10939924496)) (node (lf 56628540153895) (lf 14832804051) (lf 1117027414004367540) (lf 15704809578))) (node (node (node (lf 110511187435657) (lf 15704342629) (lf 110511187435657) (lf 110511187435657)) (lf 7852236853) (lf 68725718605909) (lf 3522863)) (node (lf 15944596496403) (lf 116561924391106) (lf 827491) (lf 3309923)) (node (lf 120409073868947) (lf 1504253957957533710) (lf 1925351) (lf 10200834072)) (node (lf 58827831877675) (lf 119311441748119) (lf 68726792364093) (lf 133052584837166))) (node (node (lf 15944059559947) (lf 1499317) (lf 121510733455517) (lf 3350935)) (node (lf 47832446984199) (lf 5973352521) (lf 15504007335) (lf 3457393)) (node (lf 10403111055) (lf 123159329734800) (lf 1666395641519685682) (lf 95667980976156)) (node (lf 4094009387) (lf 66526963769429) (lf 1056889) (lf 13087752250)))) (node (node (node (node (lf 1597579) (lf 15705071722) (lf 1597579) (lf 1597579)) (lf 11745419407) (lf 136904298930377) (lf 3326221)) (node (lf 11745239183) (lf 12550815914) (lf 6376087639) (lf 3277139)) (node (lf 10330573011789929414664) (lf 129207314784459) (lf 1630362445917274154) (lf 3375485)) (node (lf 1400995) (lf 133605361344659) (lf 112434528969722038816768052) (lf 1597475))) (node (node (node (lf 13355835527) (lf 126458467762266) (lf 13355835527) (lf 13355835527)) (lf 133602945179827) (lf 121510733373595) (lf 3260709)) (node (lf 3422773267) (lf 1630403) (lf 15101296848) (lf 3244381)) (node (lf 12550643867) (lf 15906513101) (lf 68726792478765) (lf 9664225296)) (node (lf 56628540137479) (lf 14564368533) (lf 66528306077785) (lf 16644333688))) (node (node (node (lf 1812062219) (lf 128658296356966) (lf 1812062219) (lf 1812062219)) (lf 1482901) (lf 68725718605853) (lf 3359031)) (node (lf 86321931657363) (lf 5839052807) (lf 1892455) (lf 3457383)) (node (lf 51129505521691) (lf 663629) (lf 7315726417) (lf 102264782405656)) (node (lf 58827831861259) (lf 972895731106496662) (lf 14020102025498287898684) (lf 12214362166))) (node (node (lf 86321394720907) (lf 1482905) (lf 139103322218709) (lf 3227973)) (node (lf 10268893319) (lf 14564270279) (lf 1908841) (lf 3359091)) (node (lf 1261710) (lf 63227757764691) (lf 134706483585203) (lf 13087506460)) (node (lf 1417387) (lf 53332287234073) (lf 3187075) (lf 12483076154)))) (node (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (lf 1417361) (lf 9150593986187843240136) (lf 3227925)) (node (lf 1187857) (lf 33539064504349) (lf 53332555800657) (lf 3408215)) (node (lf 14563877013) (lf 1053954476615417994) (lf 15906726059) (lf 3383707)) (node (lf 10773348927599370633250) (lf 1744981) (lf 136905641320661) (lf 14630469667))) (node (node (node (lf 13745036271623) (lf 138553095848026) (lf 13745036271623) (lf 13745036271623)) (lf 133603213598867) (lf 120960977617050) (lf 3227943)) (node (lf 10403094675) (lf 696397) (lf 63229100089443) (lf 3408225)) (node (lf 102814874558603) (lf 15906480269) (lf 110016824868412175078228012) (lf 123154966773776)) (node (lf 819750800901554310) (lf 48934106587207) (lf 1693423836756508760) (lf 11677491246))) (node (node (node (lf 9597722763) (lf 133056611369066) (lf 9597722763) (lf 9597722763)) (lf 170427993702438) (lf 68725987057693) (lf 3506487)) (node (lf 954862087519248530) (lf 118210990497927) (lf 1612345848116297798) (lf 3457387)) (node (lf 33537050976269) (lf 6510223377) (lf 202318730330192) (lf 123155503644696)) (node (lf 102816082649227) (lf 53332287348821) (lf 16980541660) (lf 123157516910646))) (node (node (lf 112711552966797) (lf 136351657132184) (lf 139103322218653) (lf 3211591)) (node (lf 12282159251) (lf 15638077641) (lf 66527500754985) (lf 3277173)) (node (lf 53328528777241) (lf 50033618214931) (lf 134156727763122) (lf 10469810204)) (node (lf 15906218125) (lf 123709622509781) (lf 3350935) (lf 136351925076026)))) (node (node (node (node (lf 2617368583) (lf 14362124374) (lf 2617368583) (lf 2617368583)) (lf 63225610018867) (lf 51133398278219) (lf 3375385)) (node (lf 114908697059469) (lf 68723570860061) (lf 106389051217826615441096736) (lf 3539287)) (node (lf 50029725442067) (lf 6241787981) (lf 15772442795) (lf 3506559)) (node (lf 12081004706) (lf 5704933397) (lf 139104933028053) (lf 1335397))) (node (node (node (lf 9740205152083657170950) (lf 133055940280416) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8929061900174174208146) (lf 53332555817045) (lf 3408175)) (node (lf 14161207443) (lf 1745091) (lf 133606435250403) (lf 3514795)) (node (lf 14698111123) (lf 5436399631) (lf 139104127393965) (lf 133050571571216)) (node (lf 1333122667058085896) (lf 12617996333166656897094) (lf 136905574121688) (lf 123156980039726))) (node (node (node (lf 13624270987) (lf 138554706460786) (lf 13624270987) (lf 13624270987)) (lf 12282388647) (lf 123709890977997) (lf 3440955)) (node (lf 30238247673863) (lf 1035937878814244998) (lf 15638257891) (lf 3285391)) (node (lf 990878240020267148) (lf 123709085556881) (lf 64329148424243) (lf 136349643374616)) (node (lf 8633859947400709554314) (lf 66526963769431) (lf 25636634718) (lf 133053121708086))) (node (node (lf 25839664226315) (lf 33539064422427) (lf 8265136760400524181660) (lf 3375437)) (node (lf 14429642887) (lf 15638012041) (lf 108807751456828358694338600) (lf 3375481)) (node (lf 1297089471455658008) (lf 102158438002440724053245970) (lf 2007157) (lf 136349911810076)) (node (lf 166029410254886) (lf 136904298930391) (lf 3514795) (lf 14630469699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0a431c3890791 0xb1a432c355091a 0x1c5c365486785ea 0x21ae382864090d3) (w 0x21b641d84f11081 0x1c0a437c11b0521 0x1c1437248718e0a 0x21d62ac88738e06)) (q (w 0x18f243bc405058d 0x13c43e148798e2e 0x21f638286b890f7 0x2206252887f8e06) (w 0x177a441c4f10b61 0x1bfa442c6030e2a 0x1c5c38a48878e2e 0x222e2ef86b51113))) (q (q (w 0x21a437f488d894a 0x13c444184d710d3 0x224638b865a911f 0x1374449c5fd0d9d) (w 0x222644486fe912b 0x221c32748978bbe 0x226e19388669133 0x1c5444ec7170dc1)) (q (w 0x22862ef8559113f 0x14dc33786fd0db9 0x1afc30945378572 0x1b760d581fe8c27) (w 0x177a451c8790dc1 0x180439048a58e3e 0x5ec25248a78bbe 0x3d41e848a986ba)))) (q (q (q (w 0x22b60e582009157 0x22be0c882370029 0x5ca324c70b0c91 0x9442d548b18202) (w 0x163414c85ca9167 0x13ec2aa48b58bc2 0xbb417a83d0916f 0x22ee44e86ca9173)) (q (w 0x13c42db88730aa9 0x8e245ec5e10a52 0x7c42ea48bf8496 0x185e37e86169183) (w 0x12b425783a51135 0x15da461c439086e 0x9bc0cf48c58b2a 0x232620884b0918f))) (q (q (w 0x232e38887130d6d 0x5b2466c0f302e1 0x23463dd88cf81e6 0x5b407880f30fa5) (w 0x1ff43ca801491a7 0x235e048801491ab 0x23663d987d10f12 0x1ec440c88d70f95)) (q (w 0x2376301870e91b7 0x1af246fc795033d 0x1ba434348e18d7e 0x177c1a3871d11c7) (w 0x239e140825c91cb 0x1914344c6bf0d11 0x23ae2fd865291d3 0x1ad4351c7170d45))))) (q (q (q (q (w 0x198e2ff866291db 0x1aaa477c7130cb9 0x1e6400a46638cc6 0x1a8c38747999002) (w 0x1ec440c801491e3 0x1e74402801491e7 0x1f9c3c6801491eb 0x23e6095812d11ef)) (q (w 0xae447dc5f70ce9 0x1c6c2ef48fd8c66 0x229e453865891ff 0x2406239846f058d) (w 0x21da481c1f50bb1 0x124c40d487787f6 0x17f432149058922 0x1234249881c920f))) (q (q (w 0x242e43c870e9213 0x2436301863d0405 0x243e09f81430029 0x124c3fe87951036) (w 0xacc21949118922 0x1c5c32749138562 0x245e10d8284922b 0x10ca2ffc5ff0cad)) (q (w 0x246623084af1136 0x1a5248dc7050d31 0x247e37f891d8e2e 0x24862ac86010dd9) (w 0x1e263e887890029 0x190c491c6e90e39 0x249610186438bbe 0x80c493c6010c8d)))) (q (q (q (w 0x24ae48d86849253 0x1f82496c469058d 0x24be3eb87d307be 0x1c42498c91d0d69) (w 0x8440cf49338e26 0x24de3d887cb126b 0xa3a49cc66b0571 0x24ee463818f0322)) (q (w 0x18ca3d8c7b1033d 0x5ba2fbc1970bee 0x3ac0b646338122 0x5ca49fc13d127b) (w 0x6441324941828a 0x4f43cc4943831a 0x5ca4a2c1450282 0xf4a4a3c1410122))) (q (q (w 0x524a4c2af0566 0x19424a5c141027a 0x974142894d91de 0x25462ca8574929f) (w 0x235a4a9c8dd0d01 0x235e0b6816f01f2 0x128a4aac13f02d9 0x1c5c34049578916)) (q (w 0xd1c4adc6b512b3 0x257e38986a492bb 0x16542df46978d2e 0x17942f0884092c3) (w 0x179c2f5884092c7 0x1e7449a87be92cb 0x21ae43586528f3b 0xdd441749358406)))))) (q (q (q (q (q (w 0x136a4b4c85112cf 0x22ec2ac496b89e2 0x1e143dc801492db 0x25244a1801492df) (w 0xecc0ac80d69287 0x12dc41e4971816e 0x6e60c681b892e7 0xa3a4bac6bf0e3d)) (q (w 0x17f43734977845a 0x1eec1ef87c88bfb 0x210c227882a92f3 0xcbc2a2497b8eea) (w 0x154c43985b692fb 0xa7c0e5828690e7 0x26060ce827692ff 0x20aa379c7050de5))) (q (q (w 0x6ac41749838922 0x1c4c32849858faa 0x1bba4c4c6f1130f 0x16da377c5cd11ba) (w 0x224437f48dd8dfe 0x3fc07c80149317 0x14a42788872931b 0x92c14848738bba)) (q (w 0x26464358256931f 0x18ac4c9c70b0bd9 0x7344cac1970002 0x160c2da4997838a) (w 0x251404687349333 0x123441e499b828a 0x267e1f885b4933b 0x962378c7130de1)))) (q (q (q (w 0x26862b289899312 0x17b62f785ed0001 0x159a2f7c9330dc5 0x4fc47a49a38b02) (w 0x96c44c85b6934b 0x1974389863e9133 0x1fdc0e587c8934f 0x26ae246883e9353)) (q (w 0x210a4d6c48d0fad 0x51421b49af891a 0x260e24689829363 0x8124d9c2250511) (w 0x180433249b58356 0x199606c81728c03 0x130a4dbc1ab09b9 0x224438744c38326))) (q (q (w 0x1fb24ddc2851373 0x26f610d8225052a 0x16da4dfc8a30405 0x15fc2b249c189e2) (w 0x227644e86809387 0x95a4e2c57f0bad 0x8942b449c7929a 0x18402e816e9393)) (q (w 0x24b6232892c9397 0x2fc0b649cd8866 0x27461d685a6939f 0x1b5a4e9c43d1389) (w 0x89414246d78dd2 0x275e0e5850e93ab 0x23d236ac7130da9 0x149c2ec49d9891a))))) (q (q (q (q (w 0x2776300828293b7 0x20ea4efc8a30401 0x6ac12b49e1891a 0x27961d885d893c7) (w 0x279e15882b30875 0x19ac346c70b0d19 0x19e6385867893d3 0x173a4f5c5dd1381)) (q (w 0x247437049ed8a52 0x27c61c4843a93df 0x1b324f9c5290aad 0x117c16349f58e0a) (w 0xc401a83d293ef 0x27e61d582c6806b 0x10da443c8870d01 0x4fc0b949fb8652))) (q (q (w 0xfdc1fe82c693fb 0x280620782c693ff 0xf424c3c9870d49 0xe9c1634a0393fe) (w 0x16fc12885a8940b 0x281e22e89f68b53 0x5b2494c9290e11 0xf942da4a098186)) (q (w 0x283610d82949417 0x89414f86ef0acd 0x253412c46ef8bba 0x283e2bf85be929b) (w 0x143a508c5030b7d 0x134c2aa4a138dae 0x285e4ef8556942b 0x14a4100890b0b9d)))) (q (q (q (w 0x25f2485c5dd0396 0x24a44f5497d83ea 0x248432349298356 0x3040dc82648c8f) (w 0x52490c0f702da 0x1e623a4c7510e92 0x286607c89eb8922 0x2640868157050d)) (q (w 0x17e4308861f0cba 0x80431e863f0c06 0x20bc2a388310396 0x5d424880851252) (w 0x21cc2ec883682af 0x152c2a4882f1062 0x1cd441a81570f7a 0x1f543aa87eb0ee6))) (q (q (w 0xb1c197834b0922 0x26cc112894c82af 0x286e0ce8218929b 0x46c4a5812d02ad) (w 0x43250ec00f001a 0x184430f809902a2 0x72c100863d0c06 0x20c414981570fd6)) (q (w 0x5d4494882f0a8e 0x1dcc39a88350f7a 0x57c24887d50eaa 0x1f402e8a1b01aa) (w 0x2874198816f11ae 0x3641a584a706be 0x3407c80f30202 0xfdc16383ff07aa))))))) (q (q (q (q (q (q (w 0x5461fe8a19001e 0x242c41785471061 0x55e24880851252 0x152441788731061) (w 0xd640ab87bd0a96 0x12c05241578922 0x96a46bc08b10e7 0xa7c0ab486b90d6)) (q (w 0x44c9866a82af 0xec01b89938572 0x43408880cb018e 0x193c301861f0077) (w 0x17414a821b04b2 0x55c3f5894502de 0x20d441b873502ea 0x1e5c3ea87550ee6))) (q (q (w 0x13424887ff105a 0xee0ba803a818f 0x11d419a88d7018d 0x544257843d1202) (w 0xfdc1fe82c70632 0x40406c83d507fe 0x31e50c800f01e6 0x20cc3f581cb1299)) (q (w 0x12443ea88310f7a 0x22c0b7811b1296 0x13941d883650ae6 0xb7c16385470a96) (w 0x12b41e482ed065a 0x40406c80c70962 0x31e50c800f001a 0x32e2a585490981)))) (q (q (q (w 0x54610e82231329 0x9640dd852b0352 0x194c2ac855704b6 0x190430185fb0dc2) (w 0x17740e582010c7a 0x6ac4b684d882af 0x9440cf45fb89e2 0x1c40ae464f9302)) (q (w 0x3540cf8653825a 0x16fc2ca8599090a 0x124441a494b801a 0x92c065857492db) (w 0x28764c082770432 0x28722fdc5dd0bf5 0xd8417b894b0c9e 0xe9c1968395058e))) (q (q (w 0x31c1e384b1095a 0x3e450c800d001e 0x12b2063c10101e6 0x28661e6894b874e) (w 0x287e4a489ff058e 0xd7c510c20b0129 0x288e02d88b9143e 0xa7c2e689b90505)) (q (w 0x1dcc2c082250396 0x1ef43f58831106e 0x12442ee87d51066 0xf4c2bb82df0a8e) (w 0x30c09e80c10c9e 0x11d410589eb0022 0x25244b68a1f1202 0x1004257843d00b6))))) (q (q (q (q (w 0x5b451184b107fa 0x6e24b6c0c702e2 0xf4c13284eb041e 0x16c4a180c30182) (w 0x27aa107c17102da 0x25b41ff83cd0186 0x5c40b6805b041e 0x28840b840c7818e)) (q (w 0x12b44ff83c706be 0xacc0a1842d095e 0xa54377878c841f 0x1eac3b287af0b02) (w 0x1e24479818f0322 0x286c13b46ef802a 0x1bbc048808b0f1b 0xbdc16346ef82de))) (q (q (w 0x118422f86ef0b52 0x12c4256843d08c6 0x5b408080f3078e 0xe241c1838b041e) (w 0x83e06382b306d6 0x117c377c2af058d 0x12b41e482ed08ba 0x5ba4b6c3ff0962)) (q (w 0xbb416349eb8116 0x117c22e84b10792 0xa1250fc45f13fe 0x160411285b51316) (w 0x22fc2bb829f1026 0x5143e8864f0fce 0x40407983d50236 0x1dbc40c83c90876)))) (q (q (q (w 0xabc1588949102a 0x118450f80130f22 0x83c4b685dd08c6 0xfdc163496d818e) (w 0x12bc256832705ea 0x83c4b689130866 0x8fc13240c7818e 0x10041ff8a1b04ee)) (q (w 0x83e0b681450712 0x99411981650295 0x262e24887d492db 0x286c06a896d04ed) (w 0x5b400184af0662 0x27fc1d2839507fe 0xb404683d3041e 0x1400380090126))) (q (q (w 0x5c401783d10802 0x28724b6c0c701fe 0x2876129864f04a6 0x262c50fc23304c9) (w 0x25b423a814b143a 0x1004107839513fe 0xf4c1e883a507fe 0x24c016808d005e)) (q (w 0x2407f817102da 0x31c0018005000e 0x12c419684ac818f 0xb041628419041f) (w 0xeb42a185d292db 0x2ec0b8498b858e 0x31c4824a1d82de 0x1f4c49488269443)))))) (q (q (q (q (q (w 0x103c24987bb1042 0x28c25883d5058e 0xc5c2a38549012a 0x10ec21b832908ba) (w 0x5bc05f80f700fa 0x2c009813f02da 0x24a651080c7000a 0x288e257889b0959)) (q (w 0x2352512c2c30576 0x10bc0b6802b0926 0x24a4510805f144a 0x8cc14a4a25818e) (w 0x151c2fd8820944f 0x55c2ba8823096a 0x16ac14987e9117e 0xd2c50d8275104e))) (q (q (w 0x3c420888d30962 0x5b406c82c31252 0x288415d88c308c2 0x1e4c3fd8795103e) (w 0x65a0abc0c70f76 0x16342c585fb91fa 0x173c2e681a50a62 0x17e431e87110406)) (q (w 0x156437086e30c06 0x208247ec5dd09e2 0x28ae4118a298a8e 0x207c1ac890b11fa) (w 0x67c0f287930ff6 0x1fa414f879505c2 0x99c41388290ee2 0x55c0828a2704da)))) (q (q (q (w 0x22c02e87bb0e66 0x124c46a804d0122 0x10f423184610726 0x5b4461843b0056) (w 0x31c03e89291442 0x55e51282c30576 0x14a40e58359142d 0x23f62ee85471046)) (q (w 0x6ac10d82650fa5 0x18f432d8203050a 0x13c42ac86e10c06 0x243232dc5dd06b2) (w 0x17343e9870f0356 0x10f42df857f04da 0x103c25884ad05ee 0x23f4410865b104e))) (q (q (w 0x23414f87bb0e66 0x20a43f48093005a 0x31c2ee88d50ee2 0x50c08d807d1252) (w 0x55c098814502ce 0x12b20abc4931442 0x1184485c4af05ea 0x55e5108157121b)) (q (w 0x25b250bc3ad0ba5 0x174c1c98595118e 0xd94162832f1232 0x124c3ca88d5011a) (w 0x12bc25688c30286 0x288423089031226 0x231e0ab80c71252 0xa14033803902a1))))) (q (q (q (q (w 0x184432e80990136 0x18f431f86030bf2 0x1f4c0f281ab0406 0x1d4c0ba826d033e) (w 0x286c32d882704ea 0x230c08d84af0696 0x1fec3ca881f1226 0xa7c46a80170f26)) (q (w 0x1ccc47e88210ee2 0x23441487e90f76 0x24a446a8093005a 0x5140b388c700fa) (w 0x244c46181430262 0x19e2498a21018e 0x117c16384930ff9 0x31c0ab806708ba))) (q (q (w 0x124c41140679442 0x17e6249873282af 0x20840d5886b0405 0x1fa407e88fd0fa6) (w 0x124c48880851052 0x1eea308c5f901b2 0x16ec2ba465b8926 0x3bc06588bf12da)) (q (w 0x124c488879501fa 0x19c0b7814502e2 0xe9416389290726 0x12b417a8a211226) (w 0x2442435c0c7095e 0x16542e948c781de 0x21ac32d8611144b 0xc9c4b684330726)))) (q (q (q (w 0x24a4162835f065e 0x244c46384af028a 0x19c0b781711442 0x6ac4a74611818e) (w 0x3f414f87d3044a 0x20a43f48821104a 0x46c24989110ee2 0x15cc2e9886b81b2)) (q (w 0x152428e85150cb6 0xeb421983170a8e 0xbd430882c7074a 0x5c448984af095a) (w 0x5bc09881450286 0x18460638a2100ce 0xbec463c2f70961 0x151c16384c509da))) (q (q (w 0x1e543fe80310066 0x5c4249891110d6 0x19c0b78131028a 0x117c230845d018e) (w 0x2082435ca210c22 0x21447e82030356 0x180c1b0863d0bf2 0x1734207870f0962)) (q (w 0x22fc2bb857f0c9e 0x3bc163829f0fa6 0x1dc441487e901fa 0x124c48887950ffa) (w 0x5140b889290bba 0x117421e80c70262 0x1844216845f08c2 0x21ac033816f1442)))))))) (q (q (q (q (q (q (q (w 0x32c45f857c8bf3 0x24443ca87fd01fa 0x8944dd46038926 0xa7c29487d30b9e) (w 0x20a43f4882501fa 0x177424989110ee2 0x15240ab86030236 0x118421685f90cb6)) (q (w 0x5140988611087a 0x24a4033816f02e2 0x1dc2033c0c71442 0x1ef2063c81b024a) (w 0x1efa0abc7bb091e 0x2fc08245f9891a 0x120416284828c07 0x120e1ae84a48903))) (q (q (w 0xf32308c6bf0dd5 0xc3c21c463d8712 0x1e5643b88aa8c9f 0x10dc435c3b10ae5) (w 0x11842eb48fd870e 0x24a64fd843a9223 0x12ba4a7c2330af9 0x22242da49bb86be)) (q (w 0x27ee2c088898bbe 0x1c62510c88b0941 0x177c2118a2d92be 0xe601c8110945f) (w 0x894212898704b1 0xc1c4c9498786ea 0xffc1e64a318606 0x10cc03183169467)))) (q (q (q (w 0x15bc2d34a35886e 0x5141484a37849a 0x10ec29182949473 0x14a42854523828a) (w 0xa4179804a9477 0xddc1b689928053 0x104420582c6947b 0x28062048a00947f)) (q (w 0x13c41f888810b6d 0xb1c1c183149103 0x110c2134a418562 0x184630886bc9487) (w 0x155a522c2330ae9 0x4c40b74a4786aa 0x292e1aa84a29493 0x5a2453c8a704b1))) (q (q (w 0x256c1a14a4d8116 0x17fc34e4a4f894a 0x177a528c2590bff 0x1a1c3748a538e3a) (w 0x295e03e816894ab 0x128252cc2910f69 0x154a43ec69910fa 0x4b43b34a5b86aa)) (q (w 0x76c5134a5d82ee 0x297e1a884a4944f 0x298636384bd09ad 0x25d62ef89750d39) (w 0x2882531c7190bbd 0x110c5104a6588ae 0x1c44389871894cf 0x1724535c5df14d3))))) (q (q (q (q (w 0x19d633a82b894db 0x1c4438987010b69 0x166c3e584430b92 0x1c3c2e547018afe) (w 0x177c49186ce94df 0x16da491c4f109ae 0x1f0c27884d710d2 0x29c6289857290d3)) (q (w 0x29d61e48a73875a 0x135a53bc59714e1 0x1a7245dc5531176 0x29a42e7469d8d7e) (w 0x1c045384a698bbe 0x76c4574a798a4e 0x1f244bc8a7894f7 0x29fe1d884ac94fb))) (q (q (w 0x1efc5388a81875a 0xb7c53a8a7714fa 0xd0a53ac7bd0f72 0x18043904a778696) (w 0xf2253ec5df0512 0x1ee44874a8385be 0x29d421d8a858f0a 0x165c53c87c894eb)) (q (w 0x29d628a8a7494f3 0x229a32cc6690cb1 0xa7c3b34a8781c6 0x2a2e14f8a689513) (w 0x2a361e480330799 0x2a043df4a7394e6 0x29e63de8a7114f2 0x2842540c08d0e51)))) (q (q (q (w 0x29d453989790b2e 0xf5453f4a7387aa 0x29e453987bf14e2 0x29d614f828494e7) (w 0x29cc21983b114e1 0x184424e4a718a2a 0x29e61aa8a738aa6 0x3bc0b880250231)) (q (w 0xa7c14787b494ff 0x2a461a584ae951f 0x29c2549c3d50959 0x196412e4a718a8e) (w 0x17ac50087be952b 0x12fc54bc7b91422 0x179c3e485970ae6 0x2a0a538c2c514e2))) (q (q (w 0x1b8c5234a83951a 0x15fc2e487110e26 0x144c3e585e30ae6 0x14e43e584430a4e) (w 0x1c463dc8a71058e 0x2a663c2824b033d 0x12a254dc3ff1421 0x12bc3df4a9d87fe)) (q (w 0xb1c199832f0e22 0x220a388ca710f72 0x10cc3de4a9f912e 0xb1c199832b0e22) (w 0x29e2388c7b914e2 0x29c62f1844312f2 0x1e1453cc599033d 0x144c54c85749543)))))) (q (q (q (q (q (w 0x284254cc53d1542 0x2a6416383a50752 0x234254cc7110f72 0x1d2c35484250236) (w 0xed437383f10dd2 0xd54538855314e6 0x110c3e485eb0912 0xdac29385390f96)) (q (w 0x2a643e484f10e22 0xefa538c7c30f7e 0xd54166855313de 0x1eec4bc89ef8bd6) (w 0x13c453882c7070a 0x149c3dc8a990f92 0x12243e1871106d6 0x13c44f74a718f7e))) (q (q (w 0xefa4f7c7c912f2 0x1b842ab4a73859a 0x122c1df86950e2e 0x29e45084aa186aa) (w 0x1e141668aa107aa 0x1f0c388836b0a4e 0x14e43e585e50a7a 0x1eec3dc8387058e)) (q (w 0x1c4453887bd0712 0x1eec24589ef0f7e 0x1efc53887bd0712 0x1f0c388836b0a4e) (w 0x29c619784ae93df 0x227c2ef4a798666 0x1b04385866a913f 0x29e44f7466b8572)))) (q (q (q (w 0xe941d384a894f3 0x27bc53c87b9058e 0xf8c33549ef8e22 0x22ec1df8303097a) (w 0x1a6c34082cd0686 0x1b9c37086e90e2e 0x1eec4f7834b0aa6 0xe1c1c287bd02ae)) (q (w 0x13c453c82c7072e 0x1ee43e087830f6e 0xdac29385070ab6 0x2a643e485e70e22) (w 0x1acc37c466b8f86 0x1b9e15c85910ce6 0xf02388c4f109ad 0xae245dc6b91236))) (q (q (w 0x9d43a5466f8cde 0x172253cc3e113df 0x298a2f7c5530bde 0xa1c32ec65d0e26) (w 0x19ae2a3866a9533 0x1272550c03b0e51 0x12242218aa39116 0x2a9e2ca85d4954b)) (q (w 0x19ac5528aa98f96 0xd543dc8a8307aa 0x1ee43c2898c954b 0x12542fc85de931b) (w 0x2ab613687b29557 0x1af435f871f1555 0x2a0c1aa83d5093a 0xc3c219843d0bf2))))) (q (q (q (q (w 0xb1c24a8aa50f7a 0xffc541471f8f72 0x1c7e3dc871f0f7e 0x1f2c3df89011449) (w 0x2a963dc85e30bd6 0x1f4555c0d902e1 0x28c407283c4955f 0x12f426e81af147a)) (q (w 0xae433986b30d8e 0x21941ee83d7060e 0x1a643668687093a 0x1c5c38286e90d6a) (w 0x122c38a871b0e3a 0x1edc2ef8355059a 0xc6428387c10f06 0x1ecc3e187b9058e))) (q (q (w 0x1b3622187bb0916 0x1ca448780410149 0xf840bc807d0e96 0x1a1c24e8957068e) (w 0x1c7438b86e90d6a 0x122c3dc87850e2a 0x1d9c16683550bbe 0x10f42358335065a)) (q (w 0x1ef4494830f0866 0x1ee4163848b0d9a 0x109a020c7c30f76 0x39c518816d0236) (w 0xf0c1bb836d01b2 0x1f043c187b7077e 0x1a6438c87130d4a 0x12c2366c71b0e0a)))) (q (q (q (w 0xb34366871587aa 0x1b361a9834b0f86 0x113c19c80750ecd 0xd6439486cd087a) (w 0x2aac1e140758696 0xce41ea820e8673 0x1a64166834700fa 0x1ba4343871b0e0a)) (q (w 0xce63e185df0e3a 0x1b3403a843d1445 0x1ee416385df0672 0x1efc32d87b30f76) (w 0x2a9438f855b0082 0x117c21940758cd6 0x1a1e3de8339861e 0x156c02087bf00ea))) (q (q (w 0x2a9438f87b9058e 0x1063358aa90cd6 0x17cc27986b314c1 0xddc00e8001147a) (w 0xd1c1df83c3060e 0x1b44340869510ca 0x1af435a86bf0e2e 0xd54166848b093a)) (q (w 0x106136804080eb 0x12ca34cca93077d 0x24c424e44b38696 0x19cc15c46cd8786) (w 0x1afc38385b68ce7 0x179c24e86bd0e0f 0x10ca35ec35509e2 0x10f422187bd061e))))))) (q (q (q (q (q (q (w 0x17e454183d50d7a 0x1ee416387c30f7e 0x15ca38dc0410f92 0x1c7e2bf871d896a) (w 0x15cc2be824d0b55 0xae447d8638921f 0x23ee0ed82928c73 0x124444bc8970b6d)) (q (w 0x1f0c3e484f10bce 0x1c6c54183d50d0e 0x1a1e02087b9058e 0x25e438dc4430d79) (w 0x1eec24787c30f92 0x179c1ea88689263 0x1efc166820f0f92 0x1f0c3dc82c71262))) (q (q (w 0x1042e0890f096a 0x1af2498c6870f76 0x117c3df865b12f2 0x1ef41878433087a) (w 0xb1c3e186871262 0x1a1e02087c90f72 0x15cc2bf88750b61 0x1f0c27885e7096a)) (q (w 0x10f42e946bd86aa 0x15fc38b86b5093a 0x179c26b888f0d96 0xd5424487c309e2) (w 0xb2407983d28d97 0xf5420d86bd0d96 0x1ee433587bf1506 0x1a1c3e580410f92)))) (q (q (q (w 0x223e48085d890eb 0x1f2c3dc866b10ea 0xc3c4e648758d0e 0xb3435e86ca9263) (w 0x1f243e1866b12f2 0x1f2c49887bb0f7a 0x223c3df46bd8f72 0x24c43de88750d7a)) (q (w 0xb1c33586870f96 0xae2020c0410f72 0xfe4541468793d2 0x1a0443246bd8f72) (w 0x1d435a83030e2e 0x28943e58443093a 0xb341aa83d50756 0x1e0c3db8a971422))) (q (q (w 0x19ac283855b0f82 0x1a062cb82c50f86 0x1a02365c6bf0d55 0x1efc3dd841d02ae) (w 0x55c5008a1082af 0x165c16287b90d7a 0xeac21941578082 0x10ea340c51d1422)) (q (w 0x1a043de46bd8292 0x1042cb857302ae 0x110c298807482af 0x2a0c3dd89790e02) (w 0x1ee43e087830f6e 0x55c3e485070ab6 0x166c3e583ad0f86 0x248c3e140758082))))) (q (q (q (q (w 0x1c0654f87c28d03 0xb3443288871105 0xc0454187bb12f2 0x1ee403a87bd0866) (w 0x15fc3e181570f92 0x1d602083b1075a 0xeb403a84ad0f7d 0x1ef203ac0410762)) (q (w 0x1efc28e84330e36 0x1f0c0ab87c907ee 0x174c3e583d50ae6 0x19ac03a80410756) (w 0x1f0c16688688e37 0x1eec1ea8573096a 0x1d40ab87c90e36 0x1eec16689228e37))) (q (q (w 0x15cc25a87c90f86 0x1d40ab87b91506 0xfdc54140758e36 0x1ee42fc865b0e37) (w 0x1d602080750bf3 0xa12434c0c102d9 0x1c443e1465d8cba 0x166c23785d290eb)) (q (w 0x17842f487cb0f7e 0x222e44584a2910f 0x55c3e4888700e9 0x1562020c66b0082) (w 0x28b421240758696 0x221e09281578bbe 0x223e25783ab0961 0x174a491c12f0521)))) (q (q (q (w 0xb3434049319202 0x27a6166834292af 0x102516c2cd10c9 0xe944a540418a8e) (w 0x2fc504494b8082 0x29863dc8a098722 0x1094355c7070d55 0x13c40b687bd0236)) (q (w 0x5b2383c7bd0922 0x1a942128a938236 0x1a962ef87190e26 0x12c41ea83c70e0d) (w 0xcb421e87c306d6 0x252c163845f14c2 0x15ac49887cb0bc6 0x1c1e02087b90cd6))) (q (q (w 0x1c660b6805b02e1 0x225a530c0ff07a1 0x1f0c27884ad07aa 0x178c3de84910e0e) (w 0x19ac2b589310f96 0x1a6254bc0410f72 0x21d436786e90d36 0xe243dd865b059a)) (q (w 0x1f0c1b58707152e 0xefa34cc041096a 0x1eec32d82cd12ea 0x1f245088a9b07aa) (w 0x24c43e585e30d32 0xdac33587b90ad6 0x288a34cc7c30082 0xcb425846cf8652)))))) (q (q (q (q (q (w 0x1ee44a58a088dd3 0x1b3c29247078082 0xe1416386990cd6 0x1b3e3dc80410e0e) (w 0x1c640b6828b0295 0xe3437483c710eb 0x1ee41c282c708ea 0x252e10782c68dd3)) (q (w 0x10438387b9070a 0x28241ff88b29413 0x1a6423986e90aea 0x1043838385058e) (w 0x592374c6cf0f72 0x21d406a8a098662 0x10044dd8a1b095e 0xb1c1c6820f078e))) (q (q (w 0xd1a43ac7b9070a 0x1d42574a238592 0x1b943e187c909e2 0x1f2444187030e0a) (w 0xf543e1857f07fe 0x1ba443a8575095a 0x1a6402087070d9e 0xa2c0f781dc80eb)) (q (w 0x12b2367c0610f0a 0x16ec3e446e588be 0x1a5438b86ff1106 0xb3437283d5077e) (w 0x10e436785750afe 0xb1c187845f0a4a 0xe241c387bb0cb6 0xdac33587b900ea)))) (q (q (q (w 0x1d634c87c30082 0x2a9434ac5e70f91 0x1d633580750d33 0x1302261c2b50985) (w 0x64411f44c18326 0x6de0c681b6847f 0x13121c8c2b30721 0xabc16e44c58326)) (q (w 0x8f60c8823c85bb 0x7721cac2b30729 0x63c0f041dd831e 0x77e0c781de83c3) (w 0xe4a18ac2b10629 0xabc16f43938566 0x8ee0c8823a85bf 0x78a11cc1910471))) (q (q (w 0xac418b41e3831e 0x19ae158889a862f 0x32a367c191117d 0x179c44140cb8326) (w 0x164626685908dcb 0xc32169c2a705a5 0x132427f430d8552 0x164e266859289ff)) (q (w 0x8aa2c7c4cd0b1d 0x624114422b8312 0x6c60c281b08453 0xdf21c0c2ab0701) (w 0xaac1bf437d8556 0x6ce0c281b286ff 0x12e225dc18b0975 0x62c25e44b98316))))) (q (q (q (q (w 0x1ba62f4899e897b 0x22a2381c4891485 0x179c45b47058bd6 0x1c5e2f584828e0f) (w 0x265a3c2c4710959 0xaa45184875830e 0x226e2468a4e9107 0x28f2454c48914cd)) (q (w 0x122c36648b78556 0x22062f488808d9b 0x22f9c5f30001 0x17c400045f58bea) (w 0x15630580548003 0x65a2f8c62b032d 0x18bc0cb460b8c5a 0x65e31881968c57))) (q (q (w 0x9220dfc63b037d 0x19b415c42498c9a 0xae633882b88c5b 0x177a192c67f0649) (w 0x1c4c12445df8e42 0x188e35f86228493 0x189202ac6bf00a9 0x19a40df46258cd2)) (q (w 0x18be38586c0837f 0x2318c70b0c69 0x1c3431640018e1a 0x18d637e86c28c5b) (w 0x18da304c6fd0c11 0x1bf430546378dfa 0x18ee37e866e8c17 0x18aa326c6df0d89)))) (q (q (q (w 0x1b7c15c462b8dbe 0x186e359861a8573 0x17ca334c6b30d21 0x1acc33945f38d66) (w 0x183e333860e8cdb 0x522fac6670be9 0x66c00a418d831a 0x64e0c980148337)) (q (w 0x520c1c1830029 0x64400a418f831e 0x6660cc80148323 0x52333c79f0029) (w 0x1eac00a466f8f46 0x19ce3b280148ce3 0x5233fc7af0029 0x1c9c00a46918f4e))) (q (q (w 0x1e003819e802b 0x67a006c00d033d 0x1e440cf40118022 0x12ee15684ba833f) (w 0x12f225cc2ad0971 0x131c25d44bd855a 0x12e626384b88977 0x130225ec4c70979)) (q (w 0xea451b44c1856a 0x64e15a81928d67 0x199a0c1c78f0305 0xcbc2a14667900e) (w 0x19be405866e8d7f 0x19ca338c8130ce1 0x205433f46738ede 0x1a4640786908cff))))))))) (q (q (q (q (q (q (q (q (w 0x22a200ac7310029 0x123c4c346c18bca 0xf8c1ec866c8d87 0x1b1636384bc87c7) (w 0x27a203ac54700e9 0xe9425646df860a 0x1c2e4af86828dfb 0x1b3a386c12514e9)) (q (w 0x3142ba471384c2 0x1c9e03a854c8e43 0x1d9600680070321 0x1c862b987210721) (w 0x10a23c8c4910f79 0x257c531479f860a 0x1e9e1828a2e8f47 0x5bc0b6802b0209))) (q (q (w 0x1ebe54485cc8f57 0x674454c06103bd 0xa4245fc291051e 0x21bc21249878186) (w 0x265e44f855690df 0x10a44cfc27f0a1d 0x1c3c4af86d50b96 0x192a4f4c88514c6)) (q (w 0xc9c257464b8be6 0x28c61978698945f 0x1aae08d86ab084d 0x15f2435c3a710d5) (w 0x1f2251bc5750752 0x166c2cb87cb0bc2 0x290e08d816e947b 0xd142138a4f80fa)))) (q (q (q (w 0x1b643448a678d96 0x12c41a583051476 0x22944718a668db3 0x1f12533c30514a6) (w 0x1f2c3de843d0db2 0x21ac3de8491096a 0x1b661d5845d08de 0x28ec36a86e30aad)) (q (w 0x240c4c54a758a52 0xd2c53a87cb1317 0x1b643e284af095a 0x29d603a87b9058e) (w 0x29d2544c3ad0959 0x1b6451a87bd060a 0x1d43e287b9058e 0x1b5c5294a75896a))) (q (q (w 0x2a963e28a3b152f 0x29d42b986d91511 0x1bf403a87b9058e 0x1d43dc82c70db2) (w 0x173c47884268db3 0x1bf614f844f024a 0x4b40b7805702bd 0x2a2644f855294eb)) (q (w 0x1b6238ec36b0e39 0x2fc1c84aa9841e 0x28ec38f85c89563 0x1c7e29486d51266) (w 0xd241a982cf116d 0x1f438f8683068a 0xdac08d812302de 0x1e0c3e08423084e))))) (q (q (q (q (w 0x3141c8471f860a 0x7042bf8a8f0ae6 0x143c2e785c9096a 0x1a8c36b870f1476) (w 0x18945504a8f8d52 0x28ec4b786db13d6 0x12d401580d901f2 0x48c487816f02da)) (q (w 0x108c213836b0236 0xb143c187b70f82 0x1aaa312c5c10632 0xa4c33685f709fa) (w 0x91c2c586c70d92 0x172425d81c10546 0x1c3c51d850f0b9e 0x189435486a30dae))) (q (q (w 0xffc20087c90e96 0x113c38f87c489fb 0xc6416287bb151e 0xc1422786d9083a) (w 0x13f403a87c50a52 0x1f0422786fd0f6a 0x133c2ad87830f6e 0x14a455483d50632)) (q (w 0x1f1436c8727060a 0x141427644fd80ea 0x12ec2fa86c88c4b 0x1b6e52a83448d57) (w 0x1eca38fc4751375 0x295610d8233150e 0x1f14547c529132d 0x11d454880751543)))) (q (q (q (w 0x13f636c84fd0ece 0x34008800712dd 0x2ace1b585769553 0x176255ac2cb116d) (w 0x11cc2578ab7865e 0x46c3324ab98db2 0x13f455c87ca9577 0x2ae6002814a89fb)) (q (w 0x5c40b68719012a 0x2afe03e8170957b 0x29a63e2852914d1 0x1f2a560c7a3084d) (w 0x1d43e28a8f0bb2 0x1b6427e87bd08be 0x2b0e36c834b065e 0x13f43de845f095d))) (q (q (w 0x10ca27ecac30db2 0x117c54e8389064e 0x2b1616d83d29587 0xc4409f896f01fe) (w 0x196c1c489290866 0x1b6427e879108be 0x178c3e544fd8e4e 0x1a62393c46f0db3)) (q (w 0x28f403a85d70a82 0x13f43dc82c70e4e 0x1d4199869880eb 0x1d451884af09fa) (w 0x1bfc2d9407589fa 0x1f0c27884fd910a 0xb1c23787cb0b02 0x17e403a87c70f72)))))) (q (q (q (q (q (w 0x15063dc82c7074e 0x20e04182d1068d 0xd0a168c37b1105 0x15043e4437b8592) (w 0x172447884228a83 0x151c3e28529060a 0x17244a983428bf3 0x1f1234cc529060a)) (q (w 0xb2434c87278a8e 0x17e41ba87bb0792 0x17e61a587cb087a 0x17e234cca6b0b99) (w 0x11743de83a70756 0x1d43e387c90b02 0x1ee4163846f0f96 0x3641e245418a82))) (q (q (w 0xeac2a084b08bf3 0x11743c887b9058e 0x28422a0c7b9058e 0x1ee416383b10756) (w 0x1b2c37549538a82 0x14a418285530846 0xd2c21e85470f8a 0xf22375c7cb06ea)) (q (w 0x13bc37587bb09c6 0xeac4a985bf0962 0x1ef41d883a708de 0x1f1c3dc82c708ba) (w 0x11743c8854100ea 0x2aa2271c7b9058e 0xa7c34c454184e2 0x1c342af84248d33)))) (q (q (q (w 0x138c25646eb8b9a 0xdee1bd83c892a7 0x154a518c0e30781 0x262c293854710f6) (w 0x27ec37087cb0ba6 0xb1c1d683d5110a 0x138c257834b0f72 0x254c3e480750f8e)) (q (w 0x262e165888290f7 0x15fc2b14a3d859e 0x1b4e33686d2958f 0x5c2254c3650951) (w 0x51421c4ac9811a 0x2a3405d896e9597 0x10dc0318acd879a 0x2b461c18acf8866))) (q (q (w 0x1c062c085470e01 0x28d438089110f95 0x2b4432d4ad38f72 0xfdc32d47918f22) (w 0x1ee4163887b0f22 0x37444144e389c6 0x14c42fd465b8596 0x3640b647918a66)) (q (w 0x2392568c11b10f7 0x14a42a948e5859a 0x138c204895295ab 0x10ca4a9c7b9058e) (w 0xd0c1b58ad78602 0x229448d8689078a 0x15fc2f74ad991fe 0x113c09286ea95b7))))) (q (q (q (q (w 0x2b7610789528dd7 0xa4a56fc6f30d4d 0x2dc06a4ae180ba 0xf4a05bc16502c6) (w 0xf544fd4ae3805e 0x1f2403a87c715cb 0x254c2398a7095cf 0x254c2398a718bb2)) (q (w 0x2b9e56e8ae70f96 0x238424e843d0bad 0xf22574c355114a 0x10f42ec4aeb86d6) (w 0x5bc03e834895db 0x2bc62cd85d695df 0x12721bfc68706fd 0x23841df84230676))) (q (q (w 0x298c452891b12be 0x84169433b91fe 0x1a1e1aa8aa285a7 0xf3219dc3750675) (w 0x2bd61b58af381e6 0x2bde23c847b058d 0x1e9a57cc11b14ad 0x13c42ac4afb95ea)) (q (w 0x1c9a57fc35515fb 0xeac50b4b01860a 0x46c0928a58942f 0xd0c33b82d294b3) (w 0xfb424b862d068a 0x18b627d855885a7 0x19de2d984f10971 0x2baa581c5290b91)))) (q (q (q (w 0x21942118aeb8592 0x2c1e2938556960b 0x2fc1ca4b098bb2 0x1092585c3d10792) (w 0x1f0a586c11b06d6 0x2c462788b0f8a8e 0x1f0a589c0f307a1 0x2c5e2a38b1595fe)) (q (w 0x294c57d85fd0f8a 0x25e41f8874b07aa 0x9bc5544afb8f92 0x22ae16d88aa9633) (w 0x243a57dcafb0d0d 0x741a44b1b897e 0xb4a58ec2cf0786 0x154c27887c31602))) (q (q (w 0x229452986890bfa 0x1edc3e0849707be 0x1764293843f0882 0x1f2422187cb087a) (w 0xe142b94b0195f6 0x27144444b1f8b36 0x110c590c43d0f96 0x2bee5808afb0f92)) (q (w 0xd0a580c59d0ae9 0x17d2591c31f063a 0xd1c1a18051003a 0xf0c0568380964b) (w 0xde45924b27877e 0x18ec16583bf0786 0x1ac622d86af0d62 0x1a4a594c13102d5))))))) (q (q (q (q (q (q (w 0xf0c0568381164a 0xcac18b4693877e 0xb2c3494b2b80be 0x1f45944b2d86a2) (w 0xb8415c4b2981b2 0x2c9c1b5868f0082 0x1f1c3db87c1077e 0x2cbe0988436964f)) (q (w 0x170e2a985c30b61 0x17f458789f30f89 0x21c42e184f114a6 0xd5452985fd11fe) (w 0x1d2c0f28b188b87 0x1ac43368177032e 0x1ac63c187b70f82 0x142c594855d0781))) (q (q (w 0xc8418e8767068a 0x13ec27c86b108aa 0x1ef444485b70b0a 0x1b5447f88711236) (w 0x2384252868914c6 0x116a358c355114a 0x2aa222dc63b0d5e 0x1be42c882411206)) (q (w 0x10f43db87c10cda 0xdac2b946af8f96 0x2ca425a83c11663 0xc743b383450a16) (w 0x15fc35784550642 0x1ac43e38b2d1112 0x1edc3e185470f8a 0x1b5447f891b0f06)))) (q (q (q (w 0xd54452868914c6 0x1f243dd89790b86 0x1a4a22acafb0f7a 0x1b9434083bf0aba) (w 0x1edc22a84cf059a 0x1eec57d87c90f06 0x21c448d835512f2 0x1156452868911fe)) (q (w 0x25e422a83a31111 0x2cc1be44558f92 0x25ba2e1c5650ac6 0x10cc21c838b0272) (w 0xd0c028830c8d03 0xe2459746af868e 0x1ac622b8767087a 0x1ac43e389fb0f91))) (q (q (w 0x2ca657d87bd08aa 0x2c660bb8b190e95 0x2c865948b210f91 0x2a12562c1031589) (w 0x10e407983d105b6 0x1edc3e082d30602 0xf9c1ea83b5087a 0x229434483f10e96)) (q (w 0xc842ab42d38f86 0x294c2fe849705a6 0x1ef422a87c91642 0x2bf43e442d395f6) (w 0x2ca616483d088ab 0x2cb6190831d0a15 0x294c2fe845505a5 0x2b3a169cb21092e))))) (q (q (q (q (w 0xb4c34344558712 0x27c409c8486959f 0x2cbe16a83c89643 0xc4c16082c31641) (w 0x2bca590c3890082 0x2c5c3e44b338712 0x2c0a58bca530bfa 0x24b456b4b358b02)) (q (w 0xf2416482d510ca 0x14fc58c876695af 0xb1c18085d90d02 0xb6c16a8865125a) (w 0xe0c58987b90592 0x25e41ea87b915ae 0xfc43a58afb0f7a 0x23842518689159e))) (q (q (w 0x2cd43e58355114a 0x24cc3e38b170f8a 0x2c543e482d314c6 0x2ccc52985fd0f92) (w 0x2bec3de897907aa 0x1f2456783f10e96 0xe0e189843885a7 0xf42340c8bb0941)) (q (w 0x22bc14a48bb85b6 0x76c09b829292f3 0x10e40618392959f 0x117c187833915af) (w 0x2b4c3df4afb858a 0x172a569c7c905a6 0xf8c2fb8531053a 0x12e411086c70d92)))) (q (q (q (w 0xb341db85630ace 0xf5425983430c5a 0x16043c187b70f82 0x24cc34485fd15a6) (w 0x298c4528a530de6 0x1eec219830111fe 0xb4c3df85070f92 0x118c34c87668443)) (q (w 0x1efc3e48581087a 0x1ee4461469985a6 0xe4c06182d30f7e 0xb0c2d186990442) (w 0xb4c3df8afb09c6 0x1efa110c7cb0f8e 0x242c271c2d315ce 0x17322d1c2d30f7e))) (q (q (w 0x24cc2b3842504fa 0x23fc53186f312be 0x1ef41ba85a3087a 0x1f1c2c087bb0442) (w 0x10ca110c7c90f96 0xc9c09a82c50726 0x242c25788c312a6 0x14a42e5829f0ece)) (q (w 0x1f243e385810f72 0x1efc3e28a631266 0x118c3d745a385a6 0xb4c3df85a3087a) (w 0x24cc3e487c70b02 0x14a44f445a394c6 0x168c3de8375060a 0x16043dd82210f8a)))))) (q (q (q (q (q (w 0x1ed43e487cb0f8e 0x15dc08d89168443 0x242c03a45a3886e 0x1f0a34cc2d30f7e) (w 0x12f42a387af92ae 0x14c42c5866d0d8e 0x298c49985cf0b9a 0x1d9c14f8a690a0e)) (q (w 0x1f0434c843d08c6 0x1eec3e587c90f6e 0x1d4170855b0f6a 0x1a6616987bf0442) (w 0xefc211830307c5 0x12f4363890f06d6 0x1f0c3d782cd096a 0x1edc3e085070a8e))) (q (q (w 0xb0c2ad87bb0f92 0xb4c3df822100ea 0x23fc48d86990f7a 0x109a3d7ca6312be) (w 0x29a41828529133e 0x1ed43e587af0f8a 0x1b544af86990f7a 0x10f4485469994c6)) (q (w 0x1efc11080750d32 0x1c043e2422185a6 0x12c421e83d5166a 0x298c49987cb1216) (w 0x1c0606289868d33 0x65c3c883e31331 0x1d9c0f682a10a62 0x10f423185cd0b92)))) (q (q (q (w 0x1a641a5862d1216 0x1eec3c187b70f82 0x298c49988ff10e2 0x1f1c2c08a530bfa) (w 0x21ba34cc2e10f96 0x159c10d890b087a 0x138c34c87bd06ea 0x8843dd82d30f7e)) (q (w 0x298c4af88ff0de6 0x1f243e587c70b02 0x1ebe16683c28d33 0xa3c14881ef1151) (w 0x13c45878a5510df 0xf5420885b70e96 0x245e03a88ff10e2 0x2a844abcb110ab1))) (q (q (w 0x1f2448b84b10696 0x17f411087bb0f96 0xb4c3df869914a6 0x1a660ea82928443) (w 0x245e1a785310aa5 0x261e16182ed1615 0x266616182d51615 0x12b24cfc9870961)) (q (w 0x1f2416987bf15ca 0x158a4f4c7cb0f8e 0x13c41cc86c90972 0x15644fd87910bee) (w 0x1604258834b0c5a 0x294c2fe88ff0de6 0x118c3b382a10a66 0xb843c187b70f82))))) (q (q (q (q (w 0x1efc11084e307fa 0x173459a85c905a6 0x298c49989e9087a 0x1f2c3e387c90b02) (w 0x88427183fd133e 0x2282271c2d30f7e 0x1e9c3e248a189e2 0x1ef445087c30a8e)) (q (w 0xbb41e4836b0712 0x12b4258843d0696 0x138c03a83fd0f92 0x88616987bf0442) (w 0x220a271c90b14e1 0xf041e283d9059e 0x46c08f816d01b2 0x246c4af84250846))) (q (q (w 0x1f041ba88ff14c6 0x47e17087c90f06 0x47c3dd83fd133d 0x11dc23087670f7a) (w 0x1ee4271843d1202 0x1f1c16987bf0442 0xf6618b8438823f 0xd2c53389570f89)) (q (w 0x1ef421e87c90962 0x47c03a890b08c2 0x17f411082d30f7e 0x27043e144e394a6) (w 0x23fc43887c90a8e 0xd3c09188b692af 0x1e9c5338b1d084e 0x1eec4ab87c5060a)))) (q (q (q (w 0x238c27183d507fa 0x298c529891b12be 0xb843c187c111fe 0x1ef423b8767087a) (w 0x47c03a890b08c2 0x47e11082d30f7e 0xb3456c8aaf068d 0x294c47185470f86)) (q (w 0xb1a110c7bf06aa 0x27ba169c46b08ce 0x3bc542446b82ee 0xd1c03e816f02e2) (w 0x1d2c2a387c3059a 0x1a1c52983e111c6 0x1efc110843d06aa 0x138e07f88ba8443))) (q (q (w 0x29044b782d714c1 0x10e41c5830f0626 0xf543b38131086e 0x238425184a508ae) (w 0x255e3e58355114a 0x10e40b683131319 0x5c40bc8a8093d3 0x2a1409880ff0ece)) (q (w 0x222a4abc95713d2 0x255c21e89e986aa 0x27be3df82210f76 0x1d2c045817b0e51) (w 0x5b4468816f131a 0x2a3454248d18f76 0x1a1c1ea88d1085a 0x1eec4ab843d13de)))))))) (q (q (q (q (q (q (q (w 0x24e2110c7bf0442 0xf4233cc6af0cf2 0x240c2a0495785ae 0x11ac25149ef823e) (w 0x2294470835508d7 0x290621e846d0ece 0x1efc08f822113de 0x1b4c27f42218f7a)) (q (w 0x1b4e098816c89ff 0x27be3e28355151d 0x232c2e74a558f96 0x232e22b829f0946) (w 0x29861108a550f7d 0x5ba533c07d068d 0x29c61a28a6980fa 0x8fe132824b047d))) (q (q (w 0x2c22540c0fd036a 0x1592542ca530bfa 0xd545424aa1938a 0x299a530c7bf14c2) (w 0x2346468816f059a 0x47c45288e108d5 0x290452a446b86aa 0x1efc08f822114c2)) (q (w 0x1f451142218f7a 0x29060b98a2387a2 0x295620183f9058d 0x298622883d70939) (w 0x103620a840d058d 0x219e1d5832d10cd 0xdee180842b06f5 0x10da533cad70865)))) (q (q (q (w 0x98c0db4135826a 0xc61e884ed0062 0x175a542c53b0bb1 0x14e42ec4aaf8b42) (w 0xa4c060823c95a7 0x151c2614ad7851e 0x2b9617b85a895b3 0x12b41104ae78586)) (q (w 0x2c5657384b09623 0x1ef4588845f12a6 0x19f2588c11f0442 0x11842564b178bea) (w 0x8843de8b111633 0x23fc37985629623 0x299c33584ae9667 0x280422f8409166b))) (q (q (w 0x2c441ff87bd0f72 0xf12110c221023e 0x151c3e182cd10f6 0x1a7436584250236) (w 0x8842218375114a 0x2c463df87cb0f8e 0x2bcc5668a5d0e95 0x234408d842506d6)) (q (w 0x151c3e183550946 0x229435a86890d96 0x1efc1108443110a 0x297658887bb0f96) (w 0x175c588c5a11551 0x297408f843d150a 0x19d41aa8b24966f 0xf741eb80a90606))))) (q (q (q (q (w 0xcec2128423078a 0x1edc3e08375059a 0x1b2c34e86890f06 0xcee3e38221114a) (w 0x47a59cc53b0a81 0xbc45854b119622 0x7bc2924b3b8a06 0x2c2c16488650602)) (q (w 0x2294344859f1622 0x1eec20e84c31672 0x1f0c1108b370676 0x47c3df8a5d0a8e) (w 0x28441618b3a94bb 0xcec3dd8a5d0b7e 0x1efc2a387c3166e 0xcee110841d023e))) (q (q (w 0x297616182c512a5 0x2c4621e84b30ab1 0xd1a59bc34b0961 0x36408d8b3714ae) (w 0x151c3e182cd078a 0x1a743658b11084a 0x221445286e10d12 0x297408f85a909de)) (q (w 0x8843e383750676 0xbc42a3850294af 0x295c3dd85a91616 0x297408f8221083a) (w 0x38c3d945038676 0x9a613982690e96 0x1492139c53b1551 0x108c4608a578602)))) (q (q (q (w 0x16e42e9843d1552 0x9ce1ba826904e6 0x11dc2128a590ecd 0x86c5548a85087a) (w 0x9a42df857f0ace 0x1bcc1e2827306ea 0x229447f869d0d96 0x151c3e184c3059a)) (q (w 0xcec3e3822106ea 0x2b72134c503023e 0x1eec110841d133e 0x17ba134c33b04d2) (w 0x2a941aa85290aba 0x88422187a7060a 0x9ce27787c50f8e 0xcee2df857f1605))) (q (q (w 0x1f1408f88850e1e 0x1f2c13982210886 0x291a139c2690f7e 0x22143708aed0a4e) (w 0x1eea139c2730f7e 0x1a243658375160a 0xc143e388a50f4e 0x1efc11082690f8a)) (q (w 0x10f4259427384e6 0x1e9c2ae85c88967 0x1b8438785530966 0xc143e38885154a) (w 0x1f1429482730442 0x47c2d484ef04d2 0x12ce3e5827314ba 0xb241668b0b0f75)))))) (q (q (q (q (q (w 0x157648084ac8a07 0x140413987b90966 0x10f425645a9823e 0x1f1c1ba87a70bdf) (w 0x9a43e2822104e6 0xb2453b8a9c933f 0x1eec4cc80311202 0x10744528689133e)) (q (w 0x1f1418287b9098a 0x16a4259822104d2 0x142a259c11f04e6 0x1b541a184d70a9e) (w 0x23fc531868913ea 0x1f0c25b8503114a 0xc141398a5d0966 0x88420e82690f8a))) (q (q (w 0xdcc16842698f8e 0x9a41ea868684e7 0x10a2168c2210886 0x2ba21b9c3c115a2) (w 0x1f2c13483d50b76 0x2aea168c11f05a2 0xb443df44b380fa 0x16a6221868685a3)) (q (w 0x25d64ba837514e5 0x2c3a4cfc6f311fd 0xb441ff87bb12ea 0x1f1c110826907aa) (w 0x1b2c1b94a47823e 0x1f1418288a50d3a 0xffc3dd8375148e 0x88413483d505a2)))) (q (q (q (w 0xf3a110c11f0f8e 0xf22134c04105e2 0xa3a168c04105e2 0xb421b9c23303aa) (w 0x1a8c58242d18712 0x149c2ea4a4792b2 0xccc195843294b3 0x29ce2348a2494bb)) (q (w 0x295253bc1f302c9 0x2b6a52ec38914ba 0xd5427085730a52 0x1ee427782f11506) (w 0xf2421e87cb0f8a 0x2a961198290953b 0xf542d4c5a90f7d 0x1efc35886869553))) (q (q (w 0x88455487bd07aa 0x2aee1aa8ad48d63 0x1a2434e84510d25 0xd5416688a50d0e) (w 0x1efc2ad87830f6e 0x151c3e18aa907aa 0x27bc35887bb0442 0x1efa358c7bf0f96)) (q (w 0x47c2ca83d515d2 0x29ca358c2210d62 0x1c9a52eca5514ba 0x13bc44286e11576) (w 0xb8c1a147278f7e 0xe64058837f06a2 0xc143d3852d0e06 0x15fc2e485470f8a))))) (q (q (q (q (w 0x1c3c34486cb0b7e 0x1edc3e08885114a 0x1ac408f82210ab6 0x1c9c2d487bf0886) (w 0x98445387b28163 0x15dc134821b01b2 0x2342134c2210d62 0xb8e1b584250236)) (q (w 0x2aec25187c504d2 0x1eec3df844306aa 0x1a2444286e10d6a 0x2c43e188a50d96) (w 0x47c2dc84ef0f96 0x1b2c34482e284d3 0x1ad41aa84a3114a 0xb8e3df8443110a))) (q (q (w 0xdfc05980ad114d 0x26341e645a98732 0x46c0b1854100e2 0xb8423e85a9084a) (w 0x1ecc17180410582 0x14c43b387c504da 0x1f04343846b0a52 0x1b2c20e855b0f6e)) (q (w 0x15fc2e48597114a 0x88435882690b7e 0x1efc221811f0f76 0x2c43e188850e1e) (w 0x29e434340418f96 0x2c63df8443023e 0x102134c5290f89 0x2a72020c7cb0162)))) (q (q (q (w 0x2c61c4845505a2 0x115459080f912dd 0x1ef41c483cd151a 0x9a411086b10082) (w 0x2c42df857f0b92 0x1f2c35887bf023e 0x1c3c11080410f7a 0xb3458740b1910a)) (q (w 0x18ec33d86af04d3 0x1a1c48b8a6107ba 0x1edc3e0850706aa 0x1ad402087cb0f7e) (w 0x229434488850dc2 0xb4627780b10f76 0x13bc1688abb0f89 0x221437087cb0f7e))) (q (q (w 0x1724298867885a3 0x29841ee85bf0afe 0x1edc3e083550d0e 0x1f2c35887bf023e) (w 0x221438786b50082 0x9a428388a50d12 0x2c605887bb05a2 0x1f2c358833b023d)) (q (w 0x1f1416888850e1e 0xf7431d40b18162 0x9a43578b270cf6 0x156c3db87c10a0e) (w 0x1a74344835513de 0x1f2c2298451114a 0x10f422a87bb0f7e 0x88402087bd0162))))))) (q (q (q (q (w 0x2c5c18640418d62 0x14400e82b706e2 0x21941a38693077e 0x1b3435a8959123a) (w 0x154a00ec355093a 0xd5444286e114b2 0x16542df84ef0f7e 0x47c02082210d62)) (q (w 0x1d420788c68083 0x2c608f82210082 0x2ab215bc40f0961 0xa443da827d114e) (w 0xdac2b784250236 0x103c1e883c901b2 0x1b2c3de811f00ea 0x221438785cd114a))) (q (q (w 0xb4602082210afe 0xb44171c2ed0961 0x1d420780b10b7e 0x1f2c08f80410442) (w 0x5c445b85f885a3 0x12c41b087290106 0x1d417087830f82 0xd1c03e8343060e)) (q (w 0x1f0c16887bb04d2 0x14c429487c50a8e 0x1c3c344869d0b92 0x1f2c3de8885114a) (w 0x103c05885bf0afe 0x47c110804100ea 0x1d9c14f87b48107 0x10ec2318acd0292)))) (q (q (q (w 0xb461c4845506f6 0x17d412180e5114d 0x13d400f860b0362 0x1f0c25e84d709ba) (w 0x19f42a386350c6e 0xd1c35780510cf6 0xb443dd82690686 0x14c429985290f8a)) (q (w 0x1a244fa85c90b9a 0x221445288ff0e1e 0x1edc3e08083083a 0x15fc3e5855b0f06) (w 0x1d420780b10b7e 0x20e08f82210082 0x88402082b700e9 0x17bc041834b023e))) (q (w 0x8840208075081e 0x18bc2f84083823e 0x165446385be8163 0x47c1108075081e) (w 0x20c0830082 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,12081004679),(6,12081004683),(8,12081004691),(10,657604719695413264),(14,1427402879079514399639850796589976475211939874),(20,13355909257),(24,70126220951342823417364654),(26,118211594215559),(28,84628054184646193696653329),(29,381132868086438622483239765877504878977034),(32,95666102321198),(42,129660024460957366941220875),(51,1843295),(58,1094498417932353582),(88,13097638680886774136866),(91,8117522254519789093004),(99,8043744272225300602907),(101,15235301551),(154,990912328638898323),(168,16616688732438838669006218255830958086),(171,4722789871818260496410),(193,80273610948643),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(203,14905419600110310195234),(204,873793445264703622),(205,873797843311214726),(207,13087703212),(217,10847144912192706764806),(219,100067236438150),(220,126455515504774),(223,1950115816007843848),(238,837765199746654346),(239,1053937981860438154),(240,1053944578930204810),(241,1053944579064422538),(263,15101264077),(276,11289920813158069854226),(277,11289920815357093109778),(284,837769598330101906),(285,1089973376620331187),(286,1089971177462849682),(287,8929061901822569136274),(292,15385107008019447037972),(313,284756435538809090376894529542),(348,14794739153262386675778),(361,995415927595483293),(366,117661167575174),(367,126457260597382),(369,123709555286215),(394,119860459298954),(395,128656552321162),(402,124523344331401877609070604),(412,1058469622188753101),(441,1094503914618151085),(446,12470404365078758055954),(447,2312442308819152052944432278290450),(448,12470512453668838203410),(449,1058466873409224843),(456,981902380739747986),(457,1089988771796639890),(458,1089990970819895442),(492,8634067138824306376842),(497,122408203798455938494070850),(518,1121515617918664857),(557,2515266406971510306941989988876316),(576,1135030266232520860),(577,106390194929471083826642961),(596,8302025743848267382928),(601,1812127759),(604,194620672491619),(605,194621209362531),(606,194621209395299),(608,15705358563),(609,16242229475),(610,133056612294850),(625,127008090284167),(638,576527280542384222),(639,2434149150677748508063339809095720),(641,599228873441241348969150865454),(657,8670992152169519997106),(667,2515288693821595292415957181939756),(672,136900876009518),(686,1139534415280013506),(711,13724918087124272185396),(712,13724936101522781667380),(713,13724936103172250435636),(721,777500098112323837167787278395),(737,916177787583101432530488442964),(751,28992077918),(758,14351864145614343323654),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(765,2028448957264014187371642338213922),(766,3481969),(767,2810167),(768,3547451),(769,7896156823134823178374),(772,3252489),(773,14647165183078376472610),(775,3350797),(776,3023201),(777,3514641),(779,3252501),(781,3318037),(785,3514649),(786,9150625516332097519782),(789,14794739135668052885538),(790,1657395039737348137),(791,3187043),(792,3186983),(793,11745312907),(796,10884029409635961733186),(798,1094495120471548054),(801,20335034462),(803,166584602394704),(804,3186995),(805,11326598117525976858630),(806,3285347),(807,1058466873409642650),(809,95118293106827),(812,3547447),(813,16617195862012337758505627821839409158),(814,4722789854223926706202),(817,2842939),(818,10335928343),(819,80273610948709),(820,3318099),(821,119311240405195),(822,14942313105852063088706),(823,1035908187906162790),(824,1089951383434608754),(825,702641815480746012),(826,15052993570294320398402),(827,113652087915106609327325283),(828,454634856505791657618867499522093308493890),(831,1116972981198831736),(832,2596388618048186536256528225402902),(835,576514084926357592),(836,3514703),(838,3187027),(840,1053922586415644778),(842,136351119843374),(843,2842967),(844,129205167038618),(846,3514711),(849,3383643),(850,5534599734548390174802),(853,282281160218219458583758716934),(857,136355885244595),(862,986403780672577675),(863,130307833077932),(864,563003285842886688),(865,284754017687187866719820660758),(866,222109000089699),(869,3514715),(871,102266796662930),(873,14698127510),(874,3416427),(875,3481963),(876,138550143098926),(877,576512434719244302),(878,1360143716006092842),(879,100949254004975754705297488),(882,1693419988130259032),(883,2515308503280075497729613917339700),(884,1693419988130209817),(885,517286693199637728055689100903967571271709),(887,116561924391111),(888,3416435),(889,3449203),(894,316950432973840415854866948125),(896,14161502355),(897,12765709902292852490266),(898,12986944728738331566097),(899,202318260568105),(901,2842959),(902,11585118278274758623261),(904,1612355193965133894),(905,102266595106962),(906,15101198425),(907,12986944728738331623441),(908,1228939),(909,69521536631065378811347138),(910,134156726853715),(911,123708816728209),(912,9003105606939157643476),(932,684627416971264024),(946,873797295770271890),(962,123709555384477),(964,819735405792378934),(966,1116992774824198288),(968,2535571101611267883558907536539682),(970,7933018794883762299015),(972,981864992377716826),(974,123157382692910),(975,12765628835850292445210),(977,23287824478),(979,4722848419712995123282),(981,963870386151424146),(983,12618036868861905264662),(984,138550546104444),(1073,1094495120471548102),(1074,183624952004678),(1075,121510599205058),(1076,12013715603),(1077,133605831188693),(1078,1117019166458323040),(1079,128655411265710),(1080,3449209),(1081,62871522002217068389302406),(1082,2170465435547780508135207559380998),(1083,977399330331181209),(1084,3383599),(1085,1261591),(1086,103670111835338168452448288),(1087,3088737),(1088,36573806509522562972909593),(1089,247615514018863101733507317766),(1090,27717009502),(1091,38689094629935189986861085),(1092,576527280542302296),(1093,4722803383716721328160),(1094,4722803383716452892704),(1095,15101239504),(1096,3383611),(1097,3481959),(1098,1914086473058533414),(1099,576527279736995928),(1100,38690090808156714751541270),(1101,38689205292379185883955232),(1102,3023183),(1103,24764219486),(1104,576527279669887056),(1105,3023151),(1106,28723642462),(1107,576512433041326102),(1108,1053937981860438171),(1109,1040450275608043655),(1110,1360145915297783822),(1111,8965991420966902775942),(1112,118209782169742),(1113,138555110105300),(1114,14020088512500382261301),(1115,2028466291749516060052333485178886),(1116,118211527385238),(1117,1040450275608019079),(1118,563016481056284760),(1119,1053945129290055854),(1120,139104596893867),(1121,1013430877135847578),(1122,1139547611231568050),(1124,123709018415257),(1125,2596457946921811380661609713369117),(1126,14429659278),(1127,14429667481),(1129,84672663699510),(1130,963850593868234838),(1131,62871522002217068255076486),(1132,6715272446999947296814),(1133,9297816617319285096494),(1134,1855553423341846616),(1135,117659825176662),(1136,3514721),(1137,3481935),(1138,4722830405314150006798),(1139,93693927983656080322551830),(1140,2744623),(1141,3449143),(1142,2892123),(1143,3416379),(1144,3121499),(1145,1134987379708313724),(1146,1008886590141939808),(1147,837749804301860922),(1148,837755852756664378),(1149,129205166882955),(1150,1094498968963555482),(1151,28186771550),(1152,1139534415615557826),(1153,16980345005),(1154,14631485535),(1155,3481903),(1156,15034138719),(1157,15101296841),(1158,139103322202313),(1159,9298276039463033012434),(1160,139104597319899),(1161,14765744323),(1162,3383607),(1163,1657395040005980237),(1164,76472860111866094232944834),(1165,3449175),(1166,3383639),(1167,3088727),(1168,1035928531287302278),(1169,12550815901),(1170,576512432504356878),(1171,3547439),(1172,120410617782426),(1173,2810191),(1174,1139532216458084546),(1175,9150593984536427307062),(1176,9335151509363584729282),(1177,3416445),(1178,170977212547086),(1179,138550545711150),(1180,14315123807345938333762),(1181,12550766745),(1182,10336018579),(1183,12550611091),(1184,120409073827982),(1185,7932924192900087103622),(1186,102814740168794),(1187,102816082477195),(1188,14430003350),(1189,1013428677642879170),(1190,4243016879570600280086),(1191,1094498968359362743),(1192,1139547611231699122),(1193,8301953677456122576942),(1194,14698070163),(1195,972895730502123655),(1196,3383631),(1197,2892111),(1198,1589822350877573134),(1199,3416411),(1200,1139547611231748312),(1201,136354475286653),(1202,16644833409),(1203,8486484121853924925523),(1204,8929260079443331440723),(1205,1612355193964904486),(1206,1117016417008984216),(1208,121508115734677),(1209,8634085096041432768608),(1210,38689869442727531560763479),(1211,102816619602090),(1212,73449401720555920811966598),(1213,9298167939323382202461),(1214,16913375441),(1215,94905289007684416478355482),(1216,136351657074840),(1217,15034171487),(1218,8486484158686758821927),(1219,8929206035155875668169),(1220,203963098349590),(1221,2028466291749552949036331521163270),(1223,12550840474),(1224,166579703005222),(1225,2028448957264014187361744988487686),(1226,2028404384168011861222355525255174),(1227,70375992705104),(1228,8929264583050610270409),(1229,842258352066740240),(1230,128657893703775),(1231,24898437214),(1232,4280162592937524740118),(1233,13651153631026661179442),(1234,8265127718561686536288),(1235,2580783),(1236,9150422825756194070571),(1237,133055940280415),(1238,123157516902454),(1239,138553498501215),(1240,120960977617083),(1241,11585073224686030372890),(1242,11142297321521912561678),(1243,13208332681418425950255),(1244,3121467),(1245,123709823754385),(1246,67706118485021866007650355),(1247,202863049752590),(1248,1693423836756500568),(1249,1666466560019808306),(1250,16980344949),(1251,173176772771878),(1252,13651108582383788974135),(1253,1400971),(1254,9335038905077705801922),(1255,14161232019),(1256,1117027414004408500),(1257,16979501149),(1258,11585073225236054728730),(1259,13355929156954310008879),(1260,1008886590141939807),(1261,16980344941),(1262,1950091627960090666),(1263,202863049785358),(1264,126458870415455),(1265,1396172513025081391),(1266,139104664518869),(1267,14698438810),(1268,576514084926357536),(1269,10335953035),(1270,14020102025498220789820),(1272,1094495120404332698),(1273,1657395040006004816),(1274,3449191),(1275,8302030249097699066050),(1276,995414828352340162),(1277,4722929499351238295640),(1278,120406590775438),(1279,1013429227600052418),(1280,1121520016837673154),(1281,8302003219252658061462),(1282,995411529817456834),(1283,1013431426891710658),(1284,990906830745215124),(1285,13872528070710125060121),(1286,102815746965555),(1287,136904768684149),(1288,1121530463070650568),(1289,1914089222441615402),(1290,13577380158383074336807),(1291,139104060383445),(1292,1013428677844312214),(1293,12148129936),(1294,1204366),(1295,1094477526070509718),(1296,4722803383716721393696),(1297,100953275899617771468341328),(1298,1139547611231781084),(1299,8966176068551893532811),(1300,129206978396246),(1301,117654858547286),(1302,1504258906900848714),(1303,123709823754443),(1304,103366625961301253300871193),(1305,1121520016703504534),(1306,8634067138824709439682),(1307,133605831123122),(1308,14698373298),(1309,1630371791766306890),(1310,247615514129584100224161562642),(1311,1013429226861772953),(1312,100953275899619970961358928),(1313,1163291),(1314,1099011914909311159),(1315,1022603762376520149584294142026),(1316,14698127502),(1317,12987084341976450695200),(1318,84672462856331),(1319,221199),(1320,188569935560726),(1321,28455207006),(1322,1121515618656944322),(1323,1062978719843696715),(1324,16980541549),(1325,1657395038865129569),(1326,76473745663669123195527362),(1327,106390194929471083826978848),(1328,871548477895258300936702566480),(1329,27918336094),(1330,38690238350587407785787421),(1331,8929215044004330766538),(1332,1261583),(1333,25569525854),(1334,4722929496601989464156),(1335,15200693646216236204092),(1336,1504286944245973066),(1338,120956816359563),(1339,120957890175124),(1341,73450914385104509913620614),(1342,4722789853673566847002),(1343,118757524668551),(1344,8929264565456209068167),(1345,8486475169637500256450),(1346,139103993299117),(1347,4722789869067065245721),(1348,576520132911415376),(1349,38690238400127003955519517),(1350,118761685926023),(1351,576529478961578064),(1352,15101296721),(1353,1228827),(1354,1950088878576943126),(1355,24361566302),(1356,4722789854223926640666),(1357,9187577553475373555912),(1359,4722911482203144437848),(1360,13651730146204790308914),(1361,4722803383716721393744),(1362,133603213631642),(1363,139104933011692),(1365,1163287),(1367,139104932823221),(1368,981902380739747991),(1369,134156727500883),(1370,2028466291749516060051783729364998),(1371,139102986576077),(1372,8043618171440365387911),(1374,8043618181336037245072),(1375,1228815),(1376,4722789871818260430874),(1377,9187573047126564462797),(1378,1040449725516931207),(1379,1666466560019808338),(1380,10067517575),(1381,120960977551547),(1383,129205166907531),(1384,221207),(1385,139103993299149),(1387,1089973926376145066),(1388,16242270435),(1391,3039579),(1392,102814673133707),(1393,968389378673074311),(1394,76171514204260216671445193),(1395,9298280542512233455817),(1397,118761684885575),(1399,1504286944245923910),(1400,139104530170069),(1401,118761685926041),(1402,118761685459027),(1403,1139532215182966941),(1404,10066550799),(1405,8929282601297611768013),(1406,1657395039737536592),(1407,1657395039737536609),(1408,1139544311555596466),(1409,14020102025498824892508),(1411,202326045360208),(1412,1657463765858254928),(1413,8929206035155875692742),(1414,12766097243746845032539),(1417,118761685827737),(1418,9298280542512837492937),(1420,139103322202328),(1421,76171477315286115515269330),(1422,103375480425478781741383687),(1423,1139544311555875029),(1425,1504253958830006342),(1426,8296332500252484392701897606357010),(1428,118761685434439),(1429,130307833028751),(1430,1630361895557636173),(1431,1040450275608510665),(1432,134156727894099),(1433,4722888963654916227154),(1434,73148314112430563477078228),(1435,15101263953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2842041c29f0dd5 0x164a08fc2c30b3e 0x6c62b18569048a 0x28c2110c53b0ba9) (w 0xbdc2df426987c2 0xb461698438856f 0x1732169cad3058d 0x21fc250430d8b02)) (q (w 0xdc6161847e8677 0xdee27b81a709b1 0x115633686f90b1d 0x24ea235c32913f1) (w 0x3ec1e644f7842e 0x165c2b945a9871a 0xe3c0a3843a8bdf 0x18d61c683cc8bf3))) (q (q (w 0x281231bc06302dd 0x14042df463b8652 0x154c30884a48cf7 0x4d61c781348cfb) (w 0x16c2349c3a50729 0xb142a146af8dfe 0x184630885588d63 0xf02366c35d0e2e)) (q (w 0x21dc58946eb86ea 0x1c9e1ba83be8e2f 0xf12394c0f702d9 0xa1a3c1c4230d2e) (w 0x117c53346638cc6 0xb4a3daca0107fe 0x219c2df42d39202 0x17ac3df47c18ba6)))) (q (q (q (w 0x38c09286c290ff 0x12bc2078900918f 0x16742eb48d18962 0x26362ce85d492df) (w 0x23424f7c5e30081 0x1a544f787cb0f72 0x2802502c04110fe 0x219c2f387c9156e)) (q (w 0x27bc3e580410f72 0x1d42ca82b68f93 0x28143e484ac9463 0x1e0a539c04110fe) (w 0x130c28185250602 0x1f1c1ba85470f86 0x196412d45038f7a 0x13b421181a10d5a))) (q (q (w 0x1f14262854d060a 0x1ecc0f780e30a06 0x9b42a0874b06ea 0x16fc13a87bb0ba2) (w 0x240417682f7130e 0x1f1c539843d08de 0x27bc3e587b91462 0x10443f8a050f92)) (q (w 0x140e02086950f7a 0x1022a0c0e30d85 0x118425745d18bd6 0x10241938a668d87) (w 0x1d434a8a0107fe 0x1f2c2308a0505ea 0x1ee42e887bf0bc6 0x10234ac5030082))))) (q (q (q (q (w 0x17443df40418db2 0x140c58c80408ba3 0x1752020c5d10d2a 0x9442ea450383ea) (w 0x16342c587908ba3 0x1e0e09284248db3 0x1e223dcc0ff02e5 0x257424e47bd8256)) (q (w 0xfc4079874c8f8b 0x1f2624a87e1125e 0x109a3e5c29f0b9d 0x13ec3c8487f860a) (w 0xc143ee495d89f2 0x1ef609687bc93df 0x1f4a502c1db0529 0x3ac07c874d07c2))) (q (q (w 0x29ce1f88a209463 0x29e623a8471058d 0x1e2254ec1450875 0xa4a554c011001a) (w 0x8240db413b8276 0x1c5544209805a 0x43e066810e9553 0x2ab61d683a50ae5)) (q (w 0x27da55dc3a50721 0x4bc0b749f78756 0x2ac61d28ab0959b 0x1e2256ac3050a21) (w 0xd1256dc141027a 0x8dc148495b92b6 0xa601480a495bb 0x2ba611885990ae9)))) (q (q (q (w 0xf42576c5af0b91 0x77a582c171005e 0x2c3e148828f0282 0xa3a38ec71d1475) (w 0x1f72588c2930182 0x4944bf4b138a8e 0x2c661378aa8962f 0x8f2590c2250ac9)) (q (w 0xac0c84b27849a 0x249c1004b39817a 0x191e32382029677 0x277e4f981cb13bd) (w 0xf424fec0f913f9 0x3fc47a4b3d8d26 0x2d0605e8190967f 0x15f42b9824d0471))) (q (q (w 0x2d1629785ca9687 0x5bc07f814313b1 0x24244c189fd02e2 0x255607c8954968f) (w 0x2d1c048809313b2 0xb7a5a4c9091306 0xf4c1e68b4b85de 0x2d3e1c4857c969b)) (q (w 0xe242b9824d0af9 0x2d4411c857c96a3 0x4fc4ec4b518712 0x1e625a9c9830286) (w 0x20f25aac0ff01f2 0x3fc0b84b578396 0x26960a189a496b3 0x17ca5abcb570fd9)))))) (q (q (q (q (q (w 0x271c1424b5b8392 0x2d7613289ac938f 0x80c0d585471075 0x21e65a487bf10f2) (w 0x130c2928359160d 0x21e437085dd0a8e 0x8044d382828bbb 0x1904475825890f3)) (q (w 0x26740e58201134f 0x26f406c8b490f7e 0x27c414987ed1356 0x3e44ec805f00ba) (w 0x5b408089ad01fe 0x260c5a3807d1212 0x22c39b807d0bba 0x17402f89f1135a))) (q (q (w 0x3e45a380ff13b2 0x260c484816d0202 0x26cc10d8b5c8bbb 0x80431f88ef0512) (w 0x1f45a487bf0396 0xb40a287ed0236 0xbc1e983891356 0x2d1c2ee816716a6)) (q (w 0x8624cec9091306 0x2d2414f89af1206 0x27840d58202935f 0x241c5a487bf0a8e) (w 0x8944d782850cc2 0x267441e823f135a 0xf4c21683891356 0x1dd4046802d005e)))) (q (q (q (w 0x4fc5a981670fda 0x177408d81450262 0x260c4848b4700fa 0x242607c816c8bbb) (w 0x1d222eec48d0bb9 0xb1a4c1c75301f2 0x6e411f499d85aa 0x1754199847e8373)) (q (w 0x8942b349ab8bae 0x26be3788566935b 0x95a4d9c92703fd 0x131c4ca49bd844a) (w 0x21410149d9855a 0xf340178b4a93c3 0xb411f4b0787a6 0xf5459441b98372))) (q (q (w 0x2d1e1c9843a9653 0x2d2609f80bf02e5 0x2d2e098846d0871 0x2d4e07e80f711a9) (w 0x1af41c983a70871 0xc005810496bb 0x2d861d3839296bf 0x23d25b1c1ab1075)) (q (w 0xa641414b6581de 0x3bc3cc4b67843a 0x188c01d4b6981d6 0x2db629f85d896d7) (w 0x15925b7c5290b95 0x8843b24b71896e 0x15cc15980c50496 0xd1a5b9c5950aea))))) (q (q (q (q (w 0xd642ac4b75859a 0x190e321820496ef 0x19f62f583550cf9 0x1f5a492c1ab1249) (w 0xd6439b4b6396c6 0x27dc3278a0096f3 0x103c1ff8721028a 0x2ab42b982b30bba)) (q (w 0xc3c22f84388c9f 0x1b3c1598a01028a 0x2dee2b98575018a 0x1d9429e81d50a49) (w 0x1b3c163824b061e 0x2bba29ec2b3018a 0xb341df869b11c6 0x238c5384aef87aa))) (q (q (w 0x6ac1aa82570caa 0x2bbc3e987bb103a 0x38c528826894e3 0x208441d87db0eb2) (w 0x10c42a48a7114a3 0x10c61b5821b0602 0x19e234ac9e30d29 0xd5400e8a6108a6)) (q (w 0x1f643eb87e30bd6 0x1ad434a87870f9e 0x1a6c48e865911c6 0xf5416683bf0d3e) (w 0x127421e8aca803b 0x178c1aa865711c2 0x1f4c414881d0d2a 0x10c42a48a51003a)))) (q (q (q (w 0x2dec29e82e1082a 0x156c283841d0712 0xf541b5821b16e6 0x314367864f155a) (w 0x5c200ec5750ae6 0x1d54382816d1336 0x10c6097816c882b 0x105422184450f02)) (q (w 0x10562f58355093a 0x105442185e311fd 0x1a5432b88eb11c2 0x1a643b2453d87aa) (w 0x1a8c212811b0496 0x105622184150d6a 0x1b3c3ea87d70fc6 0x20ec20a88548d3f))) (q (q (w 0x152434f853d105e 0x1c841ff8407078e 0x2dcc367864f003a 0x3141b582b30436) (w 0x2ab41ea85750ae6 0x18c18a401d8a8e 0x7540fa85250526 0x151c50882c10712)) (q (w 0x31412587650d9e 0x742ba85730566 0x14f61aa8344882b 0xa4a327c5eb14b5) (w 0x1054390869f828a 0x7542a38a110586 0x74367824b0eca 0x15d42b980c50566))))))) (q (q (q (q (q (q (w 0x10564ee85de803b 0x266e00680070ce1 0x1d924eec211000d 0x1c47b4a518422) (w 0x51414a4a5b801a 0x2ab6049817094e3 0x4fc49e4aef81de 0x2df6385834496f7)) (q (w 0xa3252dc01114b5 0x81c0488b7f8322 0x644147420782de 0x113c2ec87e29703) (w 0x5041494b83887a 0x10b41d38394970b 0x17541d885a6970f 0x15d451b88b29713))) (q (q (w 0x244049819a9717 0x2e3e0608264971b 0x15da19dc33b0b69 0x2e245424b918186) (w 0xe9c1c84b898a76 0x10ec49483169727 0x27964f285a6862f 0xa3a5cac8c103e2)) (q (w 0x27942d24b978496 0x110c22287808b4b 0x50409e88f493cb 0x2b145834b998fda) (w 0x2e761c4814a9737 0x1d9e3b381770e95 0x2e7e3a781770ed5 0x1d125d0c0cb0ae9)))) (q (q (q (w 0x1d525d1c77f07e2 0x15325d2c83507e2 0x11143b54ba78a4a 0x149c5c14ba98fda) (w 0x2eae4ac83449707 0x2eb62fb86c90975 0xd125d7c3050685 0x4ac4844bb1860a)) (q (w 0x11d450484ae9767 0x2ed61c68b4c9413 0x52484c13d1211 0x2ede049808f0122) (w 0x2ee607f809302e5 0x2ee40c7838b062d 0x7640eb814513ce 0x2eee08089429773))) (q (q (w 0x27fa5dec271000d 0x2344a14bbf8656 0x2e6a5e0c1010116 0x5144a1802f167a) (w 0x115c41b4bc38282 0x1cfa5e2c9e50ee6 0x5ba5e3c7430b02 0xa525e4c14115c2)) (q (w 0x83c2424bcb847a 0xa325e7c4ad179b 0x2ce41484bd18496 0x21f43754b3982de) (w 0x2ce65e48b3890fb 0x1caa5e9c2cf1569 0xc0c45b4bd5810a 0xccc2a14bd7860e))))) (q (q (q (q (w 0x175c2ea81d917b3 0x2f761288b9717b7 0x5740b0833500f1 0x2ace2bf8ab297bf) (w 0x273e00589cf062d 0x2f8616082c30909 0x242a4bdcbc512f5 0x2e4456e4be397c2)) (q (w 0x17545ec85d69723 0x2f961a5871497b3 0xb1a5f3c42d1725 0xda25f4c35f06c2) (w 0x15521b3c3670582 0x15b4261436989e2 0x2fb6023811897d7 0x1b6e24883050db5))) (q (q (w 0x263a5f7c6f30ad1 0x21fa5f8cb971152 0x2a225f9ca6312be 0x1412544c5e30a52) (w 0x16f62de8bf585f6 0x80a5fbc1cb0a19 0x14041634bf991d2 0x210c2f4886097f7)) (q (w 0x2254529496392c6 0x4945604895896e 0x1fdc1f2874e9583 0x1f841f2874c97fb) (w 0x300617b850497ff 0x300e3a483e50cfd 0x30161ef83e50ead 0x30143af83e11081)))) (q (q (q (w 0x20741f88752980f 0x3dc5c787289813 0x136e16684da971f 0xd92605c5fd16ed) (w 0x209a606c2c3058a 0x216a603cc071812 0x250c46a4c0f860a 0x304e06183cc9823)) (q (w 0x30561e482f11505 0x305e41e83e10eb5 0x30663ae83e1107d 0xf3a60dc2df07a1) (w 0x4434843cf85be 0x30761388bbd001a 0x307e21e843712f5 0x132415382cb09fd))) (q (q (w 0x1b8421e8b0889ff 0x2c261aa88850d0e 0x230a610c2171551 0x27fc2584c2388c6) (w 0x309e5f48218984b 0x1e224fbc3fd13ed 0x1312614c0eb01de 0xad406544c5856a)) (q (w 0x1afe0fa86be8197 0x2ac2033c0670bb9 0x30c5c34ab1878e 0x2d4e0808b52970f) (w 0x302258cc26b1631 0xac42354c05980a 0x18ee159863a88d7 0x27ca604c0f11851)))))) (q (q (q (q (q (w 0x3dc51849f38bc6 0x1d9600887649463 0x27b2186c5e10619 0x123c37549ed8bc6) (w 0x30a60778ac88dd7 0x298236fc4910dbd 0xbd44c34a618916 0x30ae2ee8040930f)) (q (w 0x276233ec48d0cf9 0x17ac52549d98316 0x2e260ce8b889497 0x28d23cac0090f29) (w 0xaac1bf4a359226 0x2a060028a8086ff 0x25d222ac4cd08a9 0x6745ee49758922))) (q (q (w 0x2e6e0158b9a97bb 0x13fa4e7c13f139d 0x179c54f44ff859a 0x235e00188d6953f) (w 0x2c724fdc5e113f5 0x17ac3434b1d8926 0x18b62f3862c985b 0x25723c8c4cb0f21)) (q (w 0x132c36c495d8992 0x1ed620487b48db3 0x2c2246ec5e711b9 0x67c3b24b09891a) (w 0x29862f28a608ecb 0x9a248bc5e3122d 0x123c39342698916 0x14f6246853c8917)))) (q (q (q (w 0x2e42393c48d1495 0x11a45694a4b846e 0x30b62468c2c9723 0x232a3d3c4910f4d) (w 0x178c4ef48cb8bca 0x30be2f38afc93bf 0x150a584c5eb1611 0x1ebc3ed4c3183e2)) (q (w 0x16ac2ba47af8a96 0xac5714c33946e 0x30d627888dc95c7 0x2c068812b17bd) (w 0x2f7e21e843681a3 0x2ae261bc4b709b1 0xd5c3a14ab98006 0x30ee1ab87249873))) (q (q (w 0x215261ec6c90979 0x4ac3944c3f859a 0x310e061857c9883 0x2a42622c0f7031d) (w 0x13c44304c47887a 0x4b40b74c4990aa 0x5c2626c0911897 0xb344b54c4f811e)) (q (w 0xb141d384a898a3 0x15fc52c44a98586 0x314e2d385d494b3 0x217262ac29f0619) (w 0x216262bc85109e2 0x19ba62cc84f09e2 0x8444ee800d0022 0x19fa62dc26713bb))))) (q (q (q (q (w 0x3176003800d0022 0x317e108826704da 0x244630c14302dd 0x23545a9894898c7) (w 0x16044144c658012 0xea41e64c67904a 0x12e17f804a8753 0xa4217fc33700f5)) (q (w 0xcde0ce89771152 0x158a454c2331715 0x11d44ff456386ea 0x31a62788b7692ef) (w 0x266a635c2a3032d 0x4433f88f30b02 0x64a636c007001a 0x31be003800d0022))) (q (q (w 0x1cfa638c22d0ec9 0x16043f04c7386b2 0x2ffe5ff87d298eb 0x15ca63bc4f10b65) (w 0xe245464c798712 0x1af618986bc98f7 0xc0456ccad90a49 0x31fe119828e98fb)) (q (w 0x27e22d2c5a50ba9 0xf341e9894905de 0x32062c685fa93f3 0x169a641c3e50dd5) (w 0x1ac65ec85a50d62 0x1ac4642c1f50b49 0x2f7e1b58bde8d63 0x321e2f08a6b0619)))) (q (q (q (w 0x1c3c2128ab30b99 0x2ace45288850d96 0xb3426e4c898922 0xf9407188989917) (w 0x323611282589133 0x27c2647c27118dd 0x260a648c06100ca 0x1d224c1c3b501fe)) (q (w 0x324e003800d0022 0x4400680070d21 0x44003818e992b 0x9b46378c32992f) (w 0xc144ad849e9933 0x214396449f810a 0x1cb4222849e92b7 0x1fcc3b587ed0fd6))) (q (q (w 0xc14415449f8bba 0x1f340e587dc9937 0x327e06c83cc993b 0x29ca650c5e91115) (w 0x17743f6874f0bd2 0x23d4222879894e7 0x1c47a4ca38ce6 0x52652c00d0022)) (q (w 0x1c8a653c67302f2 0x1e2654c17902ee 0x1e60b2816100b2 0x1e7a5d7c491175d) (w 0x2ec43ee479f8922 0x32b600680149957 0x32be1f885e90939 0x3400880070cdd)))))))) (q (q (q (q (q (q (q (w 0x266e008899a9963 0x23a610088e90689 0x214a659c9b30bbd 0x127a65ac7e10356) (w 0x1cb40bc849506ae 0x27e421b449f8ed6 0x218a65bc3891252 0x218a178c2f105f6)) (q (w 0x305217dc2ed05ea 0x11ac435886309c2 0x279c4f882f1058e 0xbc61c484371252) (w 0x2c02235c5e314a5 0xeb44594cb98462 0x32f6015816c9977 0x2a465fc22304b9))) (q (q (w 0x3b407a818e9983 0x330e042873681eb 0x1224d6c3751359 0x213a024c2f90142) (w 0xd1c1a282cd060a 0x33160d5884e8143 0x243a663c52917ed 0x332615a82b3057e)) (q (w 0x1062665c1d318fd 0xd645474ccd875a 0x198c2134ccf8bc6 0x334607781688cc7) (w 0x11443364cd38126 0x2ce659c816c99ab 0xf542554cd7825e 0xfb452f44ab887a)))) (q (q (q (w 0x33562298cd494bf 0x33662c0858d1759 0x7fc100801f0365 0x2bb6576849c8367) (w 0x24f266dc13311a9 0x18c40d9493d8256 0x6ac26c4cdd8be2 0x319c5904cdf89e2)) (q (w 0x23c0b74b21904a 0xc86190853699c3 0x128a29bc6d70a19 0x4b44f54ce38886) (w 0x339e1aa888c99cb 0x33a6294853708d5 0x33ae256847117d1 0x1c7c51f8ced8962))) (q (q (w 0x2dbe2bf8b6e99df 0x5a6075812b02d1 0x28de2be8a370721 0x33c606c81a104b9) (w 0x33ce2e78509084d 0x208a67aca9113e5 0x1ff42a48ba116de 0x9bc10888de96df)) (q (w 0x302e605846a99ef 0x178c0338a6b16dd 0x2dbe2fe846a94d7 0x13c452489051815) (w 0x9c40688827171a 0x2084535829f0ee2 0x1ccc3f487fd0a96 0x178c10888df042a))))) (q (q (q (q (w 0x178c1ae8ce294d7 0x36448288a69817 0x3445c681711492 0x338e46f87d30ffa) (w 0x46c0b680d9114d 0x8942f18cf98cba 0x338c0338771053e 0x8942f18211042a)) (q (w 0x1fa43e98a6b104a 0x338e48285de94d7 0x237a67dc0930209 0x29ae53582110496) (w 0x222267ec1f302b9 0x9f44534cff980e 0x340e1978a3e9a03 0x164a682c4450f05))) (q (q (w 0x177467f4593873a 0x341e0948a7c99ff 0x2fa2684c3af02c9 0x342e25684af0816) (w 0x5bc21b802b0c05 0x180e08d80c702da 0x1972686c5950bad 0x2d7c0a54d0f844a)) (q (w 0x344e12885d69a23 0x33dc3a9817b1941 0x344c21e873306ba 0x84446f85dd103a) (w 0x265a650c827042a 0x24142ea852706b2 0x179c65082511222 0x85410888df0e66)))) (q (q (q (w 0x265e4138a6b1052 0x844535c27111bd 0x33de222888a9943 0x19724cbcca1132d) (w 0x177c32c82231982 0x330625d8bf69943 0x26440fe4d158a5e 0x26460d1825683fb)) (q (w 0x1b1c26cc4bd09b1 0x6a40d181509a2f 0x54268cc1c30392 0x6a40d1870300a2) (w 0x1dc452481ff1036 0xa24143829f053a 0x1fec100807d149e 0x22943658793103e))) (q (q (w 0x177c4938a6311de 0x1c0e40e85e50bba 0x208406c81ab04b9 0x28a268dc54702da) (w 0x249c3e982030356 0x20742f285dd0bbe 0x1fa40e588231052 0x96a68ec9970f76)) (q (w 0x7ec68fc17101b2 0x19643818d1d00fa 0x265c3dd87d30bbe 0x20742f285dd0fd2) (w 0x1fc39947039052 0x6a40d1821702a2 0x9c40ff820111be 0x1fec53e8287053a)))))) (q (q (q (q (q (w 0x298c4778793103e 0x105268ec5df124e 0xa044da44158396 0x46c2a38d1b1042) (w 0x34524dac659124e 0x68c2fa81510d92 0x105410281ab0352 0x249c4da88230396)) (q (w 0x1fec53185df0daa 0x4a42ad8793103e 0x178440d8905024e 0x46c0b7807d104e) (w 0x8140d485ec9a2b 0x14b42c581cb1272 0x26d42e785cd1046 0x298c2ef8933124e))) (q (q (w 0x17843c9881f0ff6 0x48408e82e100ce 0x118c22e8771058e 0x3454461843d08be) (w 0x1ff408d816f00fa 0x1f4101452d904e 0x347a68ac16f136b 0xa1c68c820300fa)) (q (w 0x197447789270cb2 0x207c3fd8a630bbe 0x14b441385e10f26 0x265c3dd88290e06) (w 0xdea296c7e90fa6 0x88c0a885f5187a 0x14b6033852c86f7 0x9f40b7807d03f9)))) (q (q (q (w 0x24120fec11b04fe 0x36413ec16d0262 0x241c4758a5304b6 0x19646714c3d8c82) (w 0x9ec03e82571492 0x6ac61e81ff0406 0x1f4c3dd85471042 0x544028851099c7)) (q (w 0x36431782590976 0x6a40d181710be2 0x22b40ff807d0356 0x177c36a89270cb2) (w 0x19c68dc1cb14c6 0xa643b88ce31046 0x1784296829f053a 0x1e4c40f87fb104e))) (q (q (w 0x156c3f488290fa6 0x345a296c9970f76 0x13d60a885f309ea 0x197427a80890405) (w 0x34540e481c30236 0x3284483889303fe 0x141c03385e308d6 0x156c3c9881f0ff6)) (q (w 0x241c23544f58356 0x338e0e581fe9943 0x208c67180671941 0x80227ac1ab09ea) (w 0x328408d816f00fa 0x20842a388230396 0x178c68e4ca189ea 0x151c41181cb1942))))) (q (q (q (q (w 0x12c227ac4f51042 0x19c27a4ca19402 0x6ac4f044f59052 0x208c2a388211a2f) (w 0x1fec2358d1b120e 0x178c2ad8793103e 0x237c10b873300ce 0x13d414e829904e2)) (q (w 0x10f467a44f59052 0x22442fe870f13da 0x11d45004cf58cc2 0x14b268dc4af0962) (w 0x265c3dd87d309ea 0x46c68a44f58fd2 0x19c0d5865d0a5b 0x2754568825c9a2b))) (q (q (w 0x18fc32088ef11d6 0x8940d58d151a3b 0x271a68fc7d3104a 0x14b641282250a5a) (w 0x49c3b88c231035 0x47608d87fd023a 0x17cc36384b91341 0x36443c81c9023a)) (q (w 0x46c0b7816d00fa 0x47611287930ff6 0x10f425683d50b69 0x2244438870f061a) (w 0x4744ea865f8cbe 0xa0a08ec5e1104a 0x178411281cb0cbe 0x89468e852c8cbf)))) (q (q (q (w 0x6a408e452d904a 0x209468f865f0a5a 0x319c41485e10fa6 0x2924482411d904e) (w 0x80c32c807d0bbe 0x14b60d58c3d137a 0x12e436484fb0bed 0xa2459085b30396)) (q (w 0x245447786f10dfe 0x207c4de81fd0ca2 0xa6414e82250f26 0x319c14f87710a5a) (w 0x7f641488250bc2 0x72c4538ad114f9 0x8944cf8b210972 0x194641485e1104a))) (q (q (w 0x72c4568a4f1299 0x268432a84b9120e 0x194413e80d904b2 0x7f40d185f70d92) (w 0xa7414c87710a5a 0x1784633811d053e 0x20a43c9881f104e 0x4763e98825044a)) (q (w 0x34520fec2251a39 0x20a40d581fd0bc6 0x13d43e98825044a 0x7f64cb87e90f76) (w 0x28aa13ec5471045 0x33d414141fd83fa 0x89441481fd0396 0x1c0c27a87d3104a))))))) (q (q (q (q (q (q (w 0x7f63f489970f76 0x2a3a296cc3d13c1 0x14b40d58a2b00ce 0xd2c10b85e30e66) (w 0x1dc41388d1b11be 0x13d408e81fd053e 0x1fa43fe88290e06 0x4764cb87bb0fa6)) (q (w 0x12e42b285930ad1 0x17c42fb862f0df6 0x13d625f8b7283fb 0xdf42f981c91a0d) (w 0x15942b48583015a 0xdf63348a630de2 0x206c287846d13b5 0x25aa029c12900a6))) (q (q (w 0x70c1bd825b0046 0x207c3fd86dd0392 0x278c11281ab0f26 0x249c32c89f519c6) (w 0xdee0d585df11fe 0x177c4938ce304f9 0x14b62f4837b1042 0x1b1c25d852b17ed)) (q (w 0x4842c1c5f302a2 0x1e4c40f87fb0ee2 0x160a090c2230ab6 0xa1c411812100a6) (w 0x1fec1118d190a8e 0x20842ad8793103e 0x9f2029c1a30352 0x14b40298121882a)))) (q (q (q (w 0x1b54477837b1042 0x1592296c5e914c6 0x1b1c0cb84b90b0a 0x17cc05488a68b07) (w 0x70c4de81a90b06 0x105414189910392 0x14b4412822513aa 0x177c47786f10cb2)) (q (w 0x207c3fd837b14c6 0x1eec3e987e90f26 0x17a42ee811d132e 0x1302054c81d104e) (w 0x86c55389510a76 0x133c138825711be 0x1f4c2ef86590356 0x14b44de88248a5b))) (q (q (w 0x1f4c0d585df0cb2 0x149c553452d8bd6 0x1b3a2c9c4b517ee 0x164c2b98651818a) (w 0x86c14186610dae 0x13d441181cb0b2a 0x265c3dd87e9023a 0x254454b85928cbf)) (q (w 0x17ac27a88230cbe 0x177440e852d1042 0x1fa44cb87bb023a 0x894090465f8152) (w 0x14b4410865f104a 0x1eec2ee87d30fd2 0x47405485eb132e 0x9ec0ff40a9903a))))) (q (q (q (q (w 0x196412b81ab0243 0x209c2f485df124e 0x14b60d5881d0bba 0x8e232fc53b14d5) (w 0x25442b9819d018a 0x197c26086618a86 0x16545538d0d0666 0x2a408e87e90a5a)) (q (w 0x265c3dd87d3099e 0x177c32c89bc8a5b 0x6ac29688250bd6 0x265c3dd87d30fd2) (w 0x482296c81d0bba 0x209c2f485df124e 0x1eec2ee881d0152 0x1f4c12b87e9132e))) (q (q (w 0x209c2f485df0cb2 0x1aaa090c5dd103a 0x22b42878bf700a2 0x144456465f83da) (w 0x17c431784bb0a22 0x151c411865f02a2 0x1fec10e822304f6 0x6a44108793103e)) (q (w 0x22b2028c55b0346 0x151c41182590966 0x1964493882114fa 0x72c13e465f8bbe) (w 0x1b5441080510cbe 0x1462ef892714c6 0x249c13ec4b30401 0x17a41128a7d0bbe)))) (q (q (q (w 0x17a41128a7d1a02 0x16142fb44b3904a 0x2b425c85670d92 0x298c378858306fa) (w 0x160c2f988a706fb 0x12cc0e581c90386 0x68c0288825044a 0x298c37881210352)) (q (w 0x207c3fd88270bd2 0x1eec3e987e90f26 0x2a440e85dd132e 0x164c41141218a5a) (w 0x89441284f512a2 0x1982259c7d30436 0x343441183330b26 0x1fa427a8595154e))) (q (q (w 0x48408e89970f76 0x95a27ac52d1042 0x164e2f585df0cb2 0x1f4c53e827d1a01) (w 0x1b5425985df124e 0x323213ec82114c6 0x12e436485f5015a 0x7f412385650ace)) (q (w 0x9f40e581c90386 0x20942c981a90346 0x1bc432c84b309ea 0x1fec53185df0daa) (w 0x1f4c3f48793103e 0x208405485dd0b82 0x265c3dd852d0b5a 0x207408e81210bd6)))))) (q (q (q (q (q (w 0xa1c568825a8153 0x18fc32088ef11d6 0x7f603388848243 0x19c3e9837b1451) (w 0x48467142479046 0x1b5402941218396 0x8944128a6311de 0x91c09080670356)) (q (w 0x177a029c5e70fa6 0x91e4d9812180ce 0x1460d5806700a1 0x14c13d8825048e) (w 0x209c2f387d3044a 0x9f60338a5280a7 0x265c3dd80530fd1 0x179c5314053823a))) (q (q (w 0xa0c47780670967 0x2084033837a8507 0x72c41185e70a8e 0x95a141c7d30506) (w 0x14614187d300a2 0x144141c6590241 0x265c3dd87e90bce 0x31a028c053104e)) (q (w 0x95a063c60308c2 0xdee3e982578506 0x12bc2568d030bb1 0x17cc2c144f588c2) (w 0x22b40e481c306fa 0x5b403e811b14fa 0x1bc449380d902e2 0x241453185df114e)))) (q (q (q (w 0x1e4c40f87fb09ea 0x6ac41288270ffa 0x33e21bec1a30352 0x2d6a296c7d300ce) (w 0x24144538a7d01b6 0x1dc4063829b032e 0x94448885d708ee 0x14b44c088df0482)) (q (w 0x6a40d1837d0ea6 0x1e4c40f87fb06f6 0x209c2f387bb0fa6 0x265c3f4805300a2) (w 0x1302028c0a9023a 0x11bc3908a010cf6 0x244429d853f1202 0x9c446f8aa71a1a))) (q (q (w 0x2a408e85950ffa 0x16ec256405380a2 0x13b21bdc5d7018f 0x26f21bec547098a) (w 0xdf4410452d926a 0x21429681a10356 0x85c17b82ed0e66 0x9c41bd88df1202)) (q (w 0x20943e987fd11a2 0x1eec3f4805100a6 0x146054811d132e 0x33a2029c1cb19b9) (w 0x110c39340a9896e 0xdee25b8568823b 0x2c02296c0850689 0xc144eb422f845e))))) (q (q (q (q (w 0x346c5008cea8b27 0x280425645dd8e3e 0x2402301c4af06be 0x197e468860306c2) (w 0x2322330c33d0aad 0x85c46f466986c2 0x8aa355c05104ce 0x110c41a422b8c96)) (q (w 0xaac1e2464b90c2 0x2bc11546fb854e 0xb344db422b8312 0x15bc2b8801c8e07) (w 0x67c0068c9690f3 0x2416042873e9123 0x18461aa86110e4d 0x24563a184430e69))) (q (q (w 0x24d60d58bf916e9 0x16c24c0c21b0cb9 0x18324cbc4cd0992 0xc1439e460d8c12) (w 0x26860ea8ad6933f 0xa424d9c13719b5 0x4465649c798e2 0x34c0af49d5800e)) (q (w 0x26a442c40d388ce 0x26a64ae855888cf 0x10924ebc2cd0e21 0x136a139c42704e6) (w 0xecc08c44db8356 0x219c0af49db8756 0x1c008867293c7 0x4b45264a29801a)))) (q (q (q (w 0x8941ba85689457 0x1e5c3ff85fa949b 0x110c4184797905a 0x19442ba4a6b90b6) (w 0x4a42f946518ae6 0xdbc4c94127824e 0x2a5e47885c89327 0x30da590c1ef1121)) (q (w 0x13c426d4b5b8356 0x30f60ce8bd897f3 0x20d2633c765146d 0x2164430877f162e) (w 0xdac3d34b178fee 0x32b65328c3a992f 0x277a66dc88d1872 0x337639b8b79010a))) (q (q (w 0x20ec5bc85e311c9 0x263a472c81d1086 0x99c62e4ce3825e 0x31bc6334ce9842e) (w 0x1c3cc4c678022 0x1fda67ac011001a 0xfc43914cf987e2 0x128425183570e82)) (q (w 0x340e448828e9a03 0x5ec3924d0798e2 0x28a2654cca90e8a 0x218268acc9302ee) (w 0x1d3a68ec76107e2 0x110c61c4cf999f2 0x347268fc4a50942 0x20a2690cd010886))))))))) (q (q (q (q (q (q (q (q (w 0x347a691c76107c2 0xf843ac4d1f9a42 0x349604287349a43 0x110c6164d278406) (w 0x1d5422187609a53 0x2a8c695c91502f6 0x2a8e24a8c0706aa 0xa4a696c9fb1335)) (q (w 0xecc06a4d2f825e 0x25421d9c15d02c6 0x13ac1e94d318eca 0x24545d2848289d7) (w 0x3262241cd011a3e 0x15e268fc2670eca 0x99c64c4d33875a 0x22a427384c09933))) (q (q (w 0x3172273ca1f04da 0x10d2696c7b11a5a 0xd5c39f4d358272 0x1fe40e5885a9a6f) (w 0x216423380a89a73 0x2a6430885d10a6 0x8fe11f81b51821 0x2eaa19bc22d066d)) (q (w 0x106a5d5c6b506ae 0xf4c17784e5163e 0x140c5ec4d3b879a 0xf4c177841a8a07) (w 0x13c444b42ef879a 0x34fe5d487ea9a7b 0xea64e883a90b4d 0xdcc28f822f1121)))) (q (q (q (w 0x22a2117cc7f0a9a 0x8626a0c3730982 0x26a42ab4d4383ea 0x351644f8b769353) (w 0x351e278835d0ab1 0x52a6a4c52914d9 0x115c61d4d4b8006 0x115c5d14c3b9872)) (q (w 0x32a466d8d011a3a 0x208a68ec8850d6a 0x2a8c4464c17982e 0xf843f44aa386aa) (w 0x32b44464d4d8e9e 0x1d141f08770995b 0x7764e581dc9a9f 0x32b462486cd0e85))) (q (q (w 0x272e4bd8c2c8d9b 0x1254656cc07092a 0x31860458c609aa3 0x2b2231bc08b0c6d) (w 0x4040b84d5381fa 0x9845c54d559782 0x1b043cc4d578326 0x5ec6ab816d0262)) (q (w 0x19fc00a88f307e2 0x3104136826b0e92 0x5bc02b83b29aaf 0x99c6adc12d1ab3) (w 0x2a8a6aecc4104d6 0x9b41358495180e 0x355c07e816d0262 0x29dc0034d5f9aba))))) (q (q (q (q (w 0x106c06a82c108fa 0x357c1e88ae3070a 0x9b41358267092a 0xbc0b681311882) (w 0x35746ab80fd02e2 0x336e6548cda9aaf 0x9ac24a8c071aae 0x13a46994d5d84da)) (q (w 0x1fda177c3d305de 0x50c65b4a7394e6 0x125460386cc9a67 0x15c427646cd9952) (w 0x358602d80949abf 0x35840028b9d1589 0x4040b6817100b6 0x2b166ab81f91aba))) (q (q (w 0x52a490c0051241 0x5b40b88d5d80b6 0x35961c48ae29ac7 0x5c402d814b1286) (w 0x2484366810102da 0x9ac0fc8d57158a 0x66468f4ac584da 0x33946abc26d1992)) (q (w 0x1ca26b3cd531882 0x31846ab8d69827e 0x359c6a88d6b9aa6 0x3546136826b158a) (w 0xe342d482ef171d 0x35440808d55046a 0x2b14136826b092a 0x19bc69e867e85df)))) (q (q (q (w 0x34543608cf49aa3 0x354467282170f62 0xbbc4908d55180e 0x7e45628d531ad6) (w 0x9b41358267092a 0x19fc4fd88f285df 0x35840b846c18ce2 0x35460808ac582da)) (q (w 0x356e6208d5b0d81 0x2a046a88c0719b6 0x9ac133849503f2 0x5c266dc2ef04da) (w 0x6e608089210372 0x3f40b681311545 0x6e460386cd1ab6 0x99c24a81f919b6))) (q (q (w 0x1b36177826d04d6 0x31046ad8d55180d 0x85c6964aa39aa6 0x125413386cd180e) (w 0x336e135826d05de 0xb241ea83550f89 0x25ec06183d3079a 0x5b40b8895500fa)) (q (w 0x2a8c66d81011aaa 0x9ac13682ef0d9a 0x1e62177c49504ce 0x3643388b5310fa) (w 0x2143a040f781ee 0x7de0fb82fe8d9b 0x260a024c0250091 0x3c63242ff81e6)))))) (q (q (q (q (q (w 0x124e2498b748f8b 0x34243ec4891a09 0x8b414840d1833a 0x12362468a5e845b) (w 0x302a1b4c5e706d1 0x179c6a344898912 0x297e23785d69307 0x3362254c3a50951)) (q (w 0x132c1904aa38316 0x2dd60c48d188643 0x282168c9e705a1 0x6240a840a1891e) (w 0x123e2f48aec82a3 0x1f124d4c5e11351 0x17a424647c58026 0x21fe248887e891b))) (q (q (w 0x2b9a52fc59b14bd 0x13345514ae785ea 0x18462f586109547 0x9ca547c5e3151d) (w 0xd5c1a242738922 0x2bb602f8b5c8923 0x24240b68bc302e1 0x2f0e07e8c4496bb)) (q (w 0xe4c1d382c507b1 0x301c07b43d9862e 0x5bc0b6808b01e2 0x2dfa078cd53092a) (w 0x1ca40158aed1786 0x5144f3816f02da 0x23541ef8a2081ef 0x3c40a0813d0cfe)))) (q (q (q (w 0x7cc10c40f19aa6 0x99c0978c410766 0x5dc3a44aed84d6 0x2741d94b7f8ce6) (w 0x3472605c16f1787 0x9b413581f915da 0x85c68a4c4585de 0x99c24a897b01e2)) (q (w 0xbbc07b826b04da 0x9840b640f1988a 0xbbc078812f1246 0x32640f78c7e81e3) (w 0xbbc0788c458466 0x2b8c0178b3c81e3 0x4045ae82ee967b 0x4f46ab4b5d81e2))) (q (q (w 0x332c6a08291036a 0x8cc50f8c9904da 0xbbc078810116ba 0x7c60f8889081e3) (w 0x2c22177c7651a05 0x3c424a826b180e 0x46c53488ac943f 0x287e1368a1e96bb)) (q (w 0x1242632c1f90a99 0x1302248c72d010a 0x7bc0ef4cd98a26 0x1cd44c1883499b7) (w 0x2f0410c4d03905e 0x99c2d2890903ea 0x358410b80109a0b 0x34140dc8a81047e))))) (q (q (q (q (w 0x5c402d8267076a 0x175211fc10102da 0xb4132856f1a86 0x16c5e0894315c6) (w 0x250e080816d02e2 0x250c1c68d3b1241 0x9b41358101047e 0x7e424a80f1143e)) (q (w 0x8fe294883c81e3 0x22b250fccdd1079 0x294c4838cdd810a 0x156444e84929a0b) (w 0x20ec43680851a33 0x341441e854716f2 0x2144724d058e6e 0x124a472c7370a8e))) (q (q (w 0xacc2b94d2d91c6 0x14a444f83689a83 0x210c2c08cfe913f 0x9ac0788841107e) (w 0x354e67288f49a8f 0x359e258888f0831 0x2bb45f18d6b86ca 0x7e4135896d01ee)) (q (w 0x25b46b540f79a8e 0x208444f882295db 0x2f8c576489f9052 0x31241f288969ad7) (w 0x9ac6b54d6d8ec2 0x35c618a8ad89adf 0x7cc0f783b3025a 0x35bc62082191a86)))) (q (q (q (w 0x351c135896d18ca 0x27ca6b7c26703f2 0xf541f2875b166e 0x160423588890bfa) (w 0x7e4054889f1ada 0x1ca40158198913f 0x10bc189816f02da 0x8646a181ef15b2)) (q (w 0x1ca65fe87e8885f 0x2bb415d842f1215 0x351c1358d6f113e 0x225a217c0f703f2) (w 0x209442e83e518ae 0x10be135842f0eba 0x254161805f168d 0x227e135816f15da))) (q (q (w 0x227c0a18c030d81 0x1b060fc8a8104d6 0x227c360814311a9 0x1b060fc8a811ad2) (w 0x13b413187190319 0xf5425882ed05ee 0xaec5f18c411ab6 0x9ac26286c115da)) (q (w 0x10bc2a382671502 0x1e0207bcd4701ee 0x17f44d4418d824a 0x237c1f2888884c7) (w 0x85c6498c6d18ba 0x3de07b826b04ce 0x642217cad910ad 0xa4c1478b11026e))))))) (q (q (q (q (q (q (w 0x225c4fd8c488d83 0x11c468484ac913f 0x31b63358a66968f 0x3da684ca3f0961) (w 0xb3441740f784da 0x124a6a3c3c30dd6 0x28c2574d5b8696 0x1e0c06c843d02e2)) (q (w 0xa3a6b4c3751906 0x1ac429d81f118e2 0x13c402941f18b4a 0x20f42c2890709f6) (w 0x2e2467f8a53112e 0x1fb46528c0703ca 0x21043cd8839107e 0x175c23b8a2880a7))) (q (q (w 0x1a74365857f1ad2 0x33d41f288a51112 0x266c46f8c9314b6 0x175a2c2cc5d0432) (w 0x140a4e8c4ad13a2 0x16145c4846f0b4e 0x14c4e8846103f2 0x99c0f8825301e2)) (q (w 0x14e136826b01ee 0x1fb410b88e5143d 0x18e207bc843194a 0x143c0d9831b055a) (w 0x14a40e589f3198e 0x161668f80528637 0x13ec27c835b0bf5 0x16dc547858d0b16)))) (q (q (q (w 0x2ff439687f31416 0x1fe43f787e50f16 0x1bfc3f4874f0fee 0x162c18d4639910a) (w 0x312427d84f109f2 0x1b8444b8889132e 0x298c36a88850dfe 0x2a3a472ca53120e)) (q (w 0x12c43b08c718696 0x33fe47283d507ca 0x214c2948a15198d 0x72c6598cff10c2) (w 0x298c36a88850dc2 0x33fe1f28d3c942b 0x285442c875b109e 0x35a62948368942b))) (q (q (w 0x20a441388211046 0x285644286e1142a 0x1c1c45a84c71759 0x1d0a45ac529198e) (w 0x1c3c37088b5010a 0x133c53186d5110a 0x6145298907115a 0x22b436681cb1966)) (q (w 0x19b26b7ca53120e 0x13e40cb89a906b6 0x225c2c6858b09f6 0x1d6c42383e51416) (w 0x208c39e87a5101a 0x28546b7885910b6 0x221437f86e104a6 0xd644d4435b8c72))))) (q (q (q (q (w 0x162c404873b0f42 0x225c44484f10b1a 0x1d6231cc8850dc2 0x312250ac72318d2) (w 0x208231cc8970c72 0x18e41f2873318d2 0x18e644286e1142a 0x1b34624c3590925)) (q (w 0x209c366c74110a6 0x151c52988e30c72 0x16140f2821706b6 0x9ac62280f70ab6) (w 0x3de078805304ce 0x1fea1adc35913bd 0x21b444b45858df6 0x65c22c866c8c73))) (q (q (w 0xf943ad46fb8f96 0x7bc68349df9046 0x3412622c26718fe 0x20743f68ca5042e) (w 0xd640428bb09a0b 0x1cb423089590fd6 0x282c10b89030dfe 0x1fdc3f98a5b0e9e)) (q (w 0x3414281857f0fd2 0x3c40298267188a 0x22225d8c0f704d6 0x1c00680111806) (w 0x21fa6b7cc5d11be 0x1f4692816f0236 0x241c531895f115a 0x277c4444d7394a6)))) (q (q (q (w 0x10f42308d7310b2 0x2ec46b782171206 0x311413380f11a0a 0x14c281857f04d6) (w 0x4944174bb181ee 0x356c2584d6f8ef2 0x1b345058a149ab7 0x209c63b88208d9b)) (q (w 0x1b8437f88e30d9a 0x8842bf888514a6 0x1c82366c1f90432 0x1c862eb891108de) (w 0x4461386c3146d 0x67c390859b0eca 0x3414366821718de 0x8bc13380f104d6))) (q (q (w 0x3dc0298bb10a8e 0xf7c3f6405383f2 0x227c62b40f78fd2 0xf943ac46cd912e) (w 0xf7c41447219042 0x34f442a47e99086 0x155250ac861113f 0x1b8441e886d0a52)) (q (w 0x34f462d4a53910a 0x33a43a04bb1980e 0x294c5d8875f0e0a 0x221435a80530082) (w 0x1042a48a15180e 0x2a22382cc0700a6 0xf544ef84b10696 0x10462d84f11a7a)))))) (q (q (q (q (q (w 0x35b44144a1580a6 0x1042a48c5f142a 0x152c135870500a6 0x2a0a382c0530082) (w 0x21b427e4a15874e 0x20fc42088430b02 0x514254839489fb 0x5b44848bc1160e)) (q (w 0x1c1408084fd02e2 0x294a5d8c0f114a7 0x2ec65d88c2b092a 0x8cc26083371865) (w 0x2f041b98c989783 0x294a1b9cbb10466 0x5b46aa812f1a3a 0x294e38281011212))) (q (q (w 0x8444ee8d691929 0x13044548a529763 0xdce13583730a92 0x7e449b8b6f1761) (w 0xdcc38281b9126f 0x317c0544a5384ce 0x17ea054c37314a6 0x172c59683a30b12)) (q (w 0x210a2c4c29f0f96 0xd2c258823f847e 0x34f41b4855907aa 0xda644286e109e2) (w 0xfcc1f581950635 0x213c3ac88e5116a 0x1e8442288550fe2 0x1b8438786d506d2)))) (q (q (q (w 0x177c4428a63124e 0x94c49b804101e2 0x99c054855b06e6 0x134c65940a984d6) (w 0x15540208467198e 0x1b5c1338c5d0422 0x14a43fb846b0bfa 0x21fa0cac86110b2)) (q (w 0x654429431b824a 0x102054c3730152 0x15240dc41958a92 0xda605483730e0a) (w 0x17dc36381a509b1 0x119e2c686750cda 0x134e258834b15f9 0x34f444283d50dc2))) (q (q (w 0x16ca26cc7f10fda 0x224c37f891708ce 0x22141f983eb0bfa 0x1e6c69e81e508d6) (w 0x32943ab886d1006 0x134a233c83b1072 0x1bea269cd3d07aa 0x13e42c5858d0db2)) (q (w 0x1c3c44b888909f6 0x16344d44555910a 0x12b41a5843d0b9a 0x15541ea83eb0962) (w 0x32c43ac829f03ca 0x1e8440488450ef2 0x22142fe870f09a6 0xe14541455588d6))))) (q (q (q (q (w 0x2f8c17d84b08bf7 0x27fc54146fb87fa 0x119a472c3890672 0x99c28384d90aaa) (w 0x104078855b04d6 0xdcc05483690a92 0xf542fd8bce89b3 0x210c37d88e51a7a)) (q (w 0x332407884d910aa 0x1c141b485490082 0x85c52d44d98152 0xfc41088c928aab) (w 0x17ee07880410d9a 0x11c44c386ef1615 0x83c25884ad08c6 0x17ec36684fd07aa))) (q (q (w 0x9ac133870509b2 0x11ac2fe84d289fb 0xbc5048a0289a7 0x31040b88ac501aa) (w 0x85c0f98b470202 0x33242698cb10bf7 0x1c142a4826b04ce 0x141c133826b08ce)) (q (w 0x104078855b09b2 0x119e05484fd0a92 0x99c13585fb1a3d 0x3c4233884309a7) (w 0x13f42a480411992 0x119e054870509b2 0x239408089211ac5 0x210438288150df6)))) (q (q (q (w 0xda42a4804101e2 0x134c23383730152 0x152402080f11082 0x2a4233881506d2) (w 0x332c6ab40a98e0a 0x40c07d8c3318de 0x8cc2a584e7066e 0x287c3f640f18a8e)) (q (w 0xda61c48432866f 0x22ea1b9c4e507a5 0x5146b08b9b0d26 0x24240b681711aaa) (w 0x119e38280a90202 0x35545c780c309d5 0x2a04080816d1aa2 0x2fa44ff8a1889a7))) (q (q (w 0x2a226cc35f1292 0x119e233870509a6 0x16c0028b9d15c5 0x13a465d857889cf) (w 0x2e3c2d4823507a6 0x16c2738c11071a 0xed4080816d02e2 0x2a4382846701e2)) (q (w 0x22b2078c0a90a96 0x357c1324235924e 0x22ec0da82db0b7a 0x4b40b88c1115c6) (w 0xed40808c4102da 0x99659782c6836b 0x2a438281b508cd 0x2a6054854b01e2)))))))) (q (q (q (q (q (q (q (w 0x243a078c44f18a9 0x1b2c43f41b590d6 0x2a413381f088cf 0x1ac20f8c0a9045e) (w 0x2a40f8854904ce 0x2c040e88d06845f 0x15241198c7f0982 0x7c605481f1045e)) (q (w 0x7c402081b900a5 0x31bc3b285748373 0x24844a1422f8442 0x2a402080530372) (w 0x139e25b89d68373 0x237c62e8cff1961 0x99c13582111926 0xf7c65244e98372))) (q (q (w 0x1fda27ec8df18ba 0x111441a40f781ee 0x32c469e8c5c8af3 0x16f60dc82670422) (w 0xe245a782610799 0x1c9c476887e84c3 0x324a2fdc125088a 0x1e7462e83f104d6)) (q (w 0x7e42de82670422 0x11bc1ca45bd8372 0xf2425680fb08c2 0x225c16483d507a2) (w 0x32544cd84b70e22 0x3ee47f89f509e2 0x11dc67a831b1451 0xf542568261087a)))) (q (q (q (w 0x229436580fb1a7a 0x32c464a8a5b18ba 0x13040f882670422 0x2a40dc84e90a92) (w 0x311435840fb8b7a 0x85c65241b984ce 0x104269805283e3 0x11dc4e8426181f6)) (q (w 0x151c0dc826089a7 0x2e3a0dcc0a901f6 0x4044a1838d09d6 0x12bc35f85d884c3) (w 0x9840dc44e988ee 0x2a407d804100a6 0x312a029c0fb0a96 0x4e41d940fb971a))) (q (q (w 0x124a038c19900e2 0x8b4619413986aa 0x6e61198a270982 0x18ca116c1931151) (w 0x74c4e342338282 0x4bc33941d38526 0x1a02130c141027a 0x10ec21c836b087a)) (q (w 0x16f61c2857689d7 0x19fa340c3d5193d 0x19fa358c13d0282 0xe9460d46ef99ca) (w 0x15a2382c3950586 0xdea0c4c1890316 0x1c145a6437b86ea 0xc5619483148ad3))))) (q (q (q (q (w 0x310a0dcc1b90459 0x30c5a6422d8182 0x22a61d58a828e0b 0x2cf21bcc3791325) (w 0x14e449848ed800a 0x166c2de49218582 0xfdc558890e8b7b 0x165c54d493787fe)) (q (w 0xc4618884329327 0x271e15982af0791 0x28d24ebcae706c9 0x2adc4ff43118622) (w 0x286606c8c8c9407 0xffc1fe8815058d 0x289e1ff89c6943f 0xd6a4fec9fd0331))) (q (q (w 0x51459c435b810a 0x2a0607f8ac894a7 0xa5257ec3f705a5 0xe1c51a4b2f9772) (w 0x3e431a42c5858a 0xe0e0a183828c6b 0x29459ec1f300f5 0x218c4e3899c968f)) (q (w 0x1da44bf87cc933b 0x29e42564b6f8fba 0x28740828170971f 0x2e7607f8b049737) (w 0xb125d8c2ed0791 0x4c5a14bb9940e 0x9225e0c2b50566 0x35a064c0c9043a)))) (q (q (q (w 0x20da124c119049e 0x20da608c85b10fe 0x27b4418418d831a 0xbc01583d09837) (w 0x22c41e882df1883 0x19c3d148b18202 0xa7c33147a390fe 0x1dfa331c067024a)) (q (w 0x198a621c067112e 0x14a45454c55860a 0x2a2e03385e30ee6 0x143c43f827f13d9) (w 0x221436b86cb0e1e 0x14a42f1846b114a 0x27ca62dc30500ce 0x2d0262fc6bb0bfa))) (q (q (w 0x26045594c9981fe 0x72c62a498180ce 0xb04161847c9567 0x327e620809498ab) (w 0xd5c0428bab0945 0x4b464f4bab80ce 0x327e079816d02e2 0x19c61c852d0e85)) (q (w 0x19c0d586428a5b 0x19c5f9883c8c87 0x1405e83ce97e7 0xec42bb826d0d9e) (w 0x316c3bd43cf874e 0x22c46a582de9873 0x22c608083d117c2 0x260216fcb0505bd)))))) (q (q (q (q (q (w 0x802582c29f024a 0x229c020807d0502 0x1a4408d86331896 0xdac3d384250fba) (w 0xbb406c80ff0792 0x12c45f483651172 0x249c0298635041e 0x178c531895f0bbe)) (q (w 0x2c1461c847100ce 0x288a140c5e3087a 0x32bc3ad88cd01e6 0x316c41e885906aa) (w 0x178c45288e10d12 0xa0621e828100ce 0x20c4511cc710961 0x16bc5444c7180ce))) (q (q (w 0x19c1aa8c2d1a92 0x20c463885af9056 0x178c21e8281106a 0x31c61b084b08503) (w 0x151c54183a71799 0x9da5e6c28117c2 0x15245f48a1b193e 0x12c423885e300a6)) (q (w 0xe3411c4caf80ce 0xa046578bcc9967 0x32be0d3825a979b 0x66c65dcce51435) (w 0xac07983b3171a 0x109408d816f02da 0x298c4af8a8306d6 0x11f419a80670bc6)))) (q (q (q (w 0x10f4541838d074e 0x2f342a38c550902 0x28545f44bcd8502 0x1040d58d2706c2) (w 0x19c41784b10a92 0x249c2a380530faa 0x156250ac0670bbe 0x1b8450a882b06aa)) (q (w 0x151c41784f1110a 0x2f3441a85e30502 0x2fec2df428180ce 0x1a4250ac47108ea) (w 0xadc68d4bcd8116 0x152c01842b79536 0x99428082d50ad6 0x11d45fdca1514f2))) (q (q (w 0x33a667286909997 0x22c41e882e314f1 0x2f438948b18202 0x14a454b887e8e27) (w 0x40416f83d0952f 0x27b4478887e85bf 0x21ac26f85be91e3 0x15ac0184cff8762)) (q (w 0x99450a850105aa 0x33fc2428031858e 0xf3c5e74a158a96 0x14a460e4d0597c2) (w 0x662683c54d0422 0x341c2a48c270ca6 0x3540fe870f0b92 0x22e42bf827501fe))))) (q (q (q (q (w 0x11c41388a79056e 0x83c2588a151a0a 0xa0431a8279087a 0x1b3c26f85748ca7) (w 0x1a4250ac26d0b7e 0x46c09684e3152e 0x28542bf82750766 0x151c67f847d066a)) (q (w 0x9c431a8279087a 0x2c842924a158902 0x7f438785c91a0e 0x11f42b5863b0666) (w 0x28441e78a830afe 0x194c62a8271142a 0x17261408279087a 0xc623884750061))) (q (q (w 0x18ee2df84e10ae5 0x15cc2ba82711965 0xbdc68d465384da 0x285654d85bf17c2) (w 0x3412018c54b0061 0x178c2e44a9784f2 0xec431d83c88b93 0x332c5e74a9b874e)) (q (w 0x652665c2811536 0x1964418825b0356 0x3643ea85df1a92 0x29e425888b904da) (w 0x20bc50a857f152e 0x17242f1843d1996 0xeca0cac0670502 0x33d40f98275025a)))) (q (q (q (w 0x18d427182710f32 0x17240ca84810502 0x8440f78ba6952f 0x1724541856b19ea) (w 0xca41998a110b32 0x315454b83cf08fa 0x6560ca82790502 0xa063d3854710b5)) (q (w 0x252a1e7c067148d 0x1b5c28884b510d6 0x304469c83050d52 0x2f842a3818d10b6) (w 0x152c0208837087a 0xa022e4c06704f2 0x994430836b0bce 0x172423884750062))) (q (q (w 0xc60ca8837087a 0x1d0c64f817b0ec1 0x23cc0968ce50c66 0x1ad4393863509c6) (w 0x151c42d8305079e 0x10f401884811086 0x252a018c195106e 0x2f84140ca83074e)) (q (w 0x17262f38860879f 0x14942b58925056e 0x1042a6807d00be 0x4b43198c4b00ba) (w 0x3fc4be87e311e6 0xe3445c88551162 0x29e425882ed0792 0x65413c83cf00ce))))))) (q (q (q (q (q (q (w 0x6ac47343cf8062 0x310446d80d90c86 0x46c0b7816d00fa 0x177c4af8659084a) (w 0x10f416f87e314c6 0xdac1c6806710aa 0x31544218a830bd6 0x65441b8031079e)) (q (w 0x656033888a8063 0xb7e2f18b051871 0x151c16f8a8b1061 0x13c462142df887a) (w 0x178c582877f0ef2 0x20bc2f08d3c879f 0x25dc16f83cf106a 0xc41ea843d07fe))) (q (q (w 0x2cc43d342df80ce 0x46c4af887e879f 0x106c079816d14c6 0x7c419b456b80ce) (w 0x844652433784f2 0x15ac13883370082 0xeac21e8067107a 0xcde62a882b0bc6)) (q (w 0x1094348836b15c5 0x164a2b5c06710fe 0x10f4616488b8a52 0xcdc473c3d511b7) (w 0x5b219bc03105be 0x3cc583894b961a 0x298c4af8067119a 0x19c4b1882b148f)))) (q (q (q (w 0x2a2c03386869517 0x1a1e1ea841b12c6 0x2ac407c86cf0aed 0x26042bf811b02da) (w 0x298c49982790b9a 0x9ec34a496380ce 0x249c32c896303fe 0x20ac3eb81ab0bbe)) (q (w 0x178c13680670082 0x21449241ff8a92 0x1a1c0ff883a84f7 0xb7c62a83370a8e) (w 0x7fe21e80310756 0xb7e13882171961 0x7fc19bc3d51859 0x28ea0ffc43d0062))) (q (q (w 0x257c2594687860a 0x19c0c688611822 0x21542f38d3c8967 0x25dc43084b30a8e) (w 0xc41ea843d07fe 0x210a259c06703fe 0xc425981ff11ce 0x232417687168063)) (q (w 0x12ce16b879483ff 0x19c4158ba51441 0x20f418d87748d2b 0x2d0c05e857c92c7) (w 0xb041b84981879a 0x40e081895686e3 0x221e03388870ee9 0x1e0c3bf8aff0ef1))))) (q (q (q (q (w 0x221445286e10d96 0x179c42c495780ce 0x2a5e2f388349517 0x13045d08cb30ae5) (w 0x9942604aff8a96 0x2c1e281803084cb 0x9da586c07d1199 0x404598cd6301e6)) (q (w 0x167413c86351ac6 0x26025d2c031160e 0x56408c426584ca 0x3cc38b816d05e6) (w 0xbce57b847b04ee 0x2c1c0188ba50b3a 0x1c5c4b280528e2f 0x19c0188ba508ee))) (q (q (w 0x2fa450d8b308e2f 0x11bc31a85490962 0x2c1e13c80310e2e 0x221a598c5e710a5) (w 0x349a443c96512ae 0x2d52451cd031146 0x228c6b180f311ae 0x20ac3ea882f0356)) (q (w 0x11fc1968335110e 0x2a0c1b5838d074e 0x10f458383710a8e 0x9e438b85490082) (w 0x32ec0c9488780ce 0x2a344c0863505e6 0xc42a4888704f2 0x144c58048a38e2e)))) (q (q (q (w 0xe3417986cf0ba2 0xc438b88871146 0xd643a0488784f2 0x16a44a148a38bce) (w 0xc438b8549110e 0xb1c1d383c88e2f 0x1304199850109c2 0x9c46378221154e)) (q (w 0x1c5c2ca85bf0ca6 0x240238bc03104f2 0x257c4b1488787fa 0x19c21e8a63110e) (w 0x86c45387d69287 0x27e42bb80d90202 0x1e9c444836b0afe 0x2104033883d087a))) (q (q (w 0x221c4b2894292af 0x255a4a1c0310e2e 0x221c4b2894308f6 0x250e018871707aa) (w 0x21041ea85470c71 0x1c5c4a1888712ca 0x8b231cc0670062 0x358c0b6838d06e6)) (q (w 0x291c13c837381e6 0x106c033849512ca 0x1c5c1d5843d06e2 0x140a4a1c639092a) (w 0x258e13b89578b3a 0x11ec43b896500a6 0x125401887171286 0x15d24c0c0670c72)))))) (q (w 0x16742e8824b0a26 0x25940298a4784ee 0x11ec43b8067092a 0xc431c89811286) (w 0x239c41546398e2e 0xc438b8639110e 0xc73 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,12081004679),(6,12081004683),(8,12081004691),(10,657604719695413264),(14,9187577560622870315190),(20,7674741834561635860620),(24,76171292748756839694876731),(26,118211594215559),(28,84628054184646193696653329),(29,381132868086438622483239765877504878977034),(32,11677712430),(36,14026924169),(37,128103306305670),(40,117660227911766),(41,136351723815006),(42,129660024460957366941220875),(51,95),(56,542276376750854945513627861126),(58,1094498417932353582),(60,8117486221324723585168),(65,63145348290971402350547985950191345693),(80,100953940049925980071526414),(84,1135043457821179998),(88,13097638680886774136866),(91,8117522254519789093004),(99,136905641173212),(100,1032477053826651004975223906329),(101,1859759),(104,99516339609744),(105,8080633257327412322444),(120,114852565094406981922807837),(122,7932973744041330139274),(123,9150593984536695742522),(125,7158151948349664805003),(129,972895730502393991),(135,46528578015425499687696590346813325320),(142,1585335794821455904),(143,1139547610359202005),(144,3539072),(147,122407096840672632358789126),(154,1094495670428213395),(156,1504258906900848654),(157,120409073991837),(168,2028404386284037923462673126735878),(171,4722789871818260496410),(180,86321931640974),(193,80273610948643),(196,203417369329699),(198,9298140883638609731611),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,576514084792041504),(203,14905419600110310195234),(204,873793445264703622),(205,873797843311214726),(207,13087703212),(216,921139219441970303187357958226),(217,91284746525816695866867752),(218,9298276039463033086162),(219,100067236438150),(220,5111781311830436381587432015020166),(223,1950115816007843848),(233,102816619380875),(238,102266259734699),(239,1053937981860438154),(240,1053944578930204810),(241,1053944579064422538),(248,123157383094368),(251,130302598029450),(254,3383424),(255,8302003219252859388057),(259,7158178969947227701382),(260,12215181455),(263,15101264077),(272,139104597401773),(276,11289920813158069854226),(277,282270278373146871828672757766),(278,133605830647955),(279,1139544862452703412),(281,12550791307),(282,1950117466483318798),(284,837769598330101906),(285,1089973376620331187),(286,1089971177462849682),(287,1135035763991093344),(291,70371898638374),(292,65289816381322892860866696),(299,70372435574822),(304,102814740168732),(305,1052286816788926603017270493218),(306,40380046990669158686786263525182881974),(308,12618009843415447429145),(313,7017998479299053705291418459914246),(317,4722830405312002252817),(318,3473536),(320,69521536658088626178556098),(321,2547840),(347,616567892525631571863658840221),(348,14794739153262386675778),(354,1094503367077224661),(360,986399382491603098),(361,9335110970918752026818),(366,117661167575174),(367,136904633884774),(369,123709555286215),(375,12550832300),(376,1094502817254269082),(377,5132063714784479661403693697630365),(381,1094495120404390089),(383,118207634554904),(390,14020088512500852293692),(392,1053963273782313099),(394,121510666264714),(395,1053962723422060682),(397,12765628834750780629021),(400,307042076882487431396084695084),(402,124523344331401877609070604),(411,14563418204),(412,1058469622188753101),(413,316949224343182218854402818080),(429,563008781253206033),(435,15034097808),(436,1094495670428688586),(440,1008927827197239452),(441,73450766919253704926527641),(444,19109680895795185690677187267669344262),(445,111829881547431942942285874),(446,1089998668676251814),(447,282280555275775397087943393298),(448,12470512453668838203410),(449,129207382007947),(456,981902380739747986),(457,1089988771796639890),(458,1089990970819895442),(468,9150688575523980214422),(473,6641535016349532831884),(487,73753441131996094210474075),(492,73148646149317537614151818),(497,122408203798455938494070850),(518,1121515617918664857),(522,38689574254271261716135983),(535,8929287092249566265450),(536,12550643862),(554,297140974714950986839901093940),(557,2515266406971510306941989988876316),(563,1932103070188789786),(565,28455182430),(576,1135030266232520860),(577,58491143595840570179890746128945889312),(580,12987070831177366765585),(581,12618090910408166268998),(582,1585333595798052896),(583,63145469517485573163278127267844948048),(584,827000166606345297963457658927),(585,1504258906229702670),(591,4746623645332425949806445384384559),(596,123709354041488),(597,123709017530457),(601,968386083560824967),(604,194620672491619),(605,194621209362531),(606,194621209395299),(608,15705358563),(609,16242229475),(610,16242262243),(617,9335169527060628930717),(620,1013428127685329041),(621,13208337187767973240879),(625,127008090284167),(627,13208413755560050876503),(628,139103926231197),(629,36391713812676230963383885471431262230),(634,1139534415481290905),(635,12550611089),(638,9150593984536293769305),(639,36271648796553706417479720),(641,16980541674),(657,8670992152169519997106),(662,100954603745421208274419759),(667,1914089222441812010),(670,183624952004622),(672,284754017687187866719820660761),(682,102266662166586),(686,1139534415280013506),(689,13651113095330339184727),(692,73148498570861897797746822),(693,7018293143787013422300862255685658),(700,9150566911255912357917),(705,549957784193497929607120731413282958934050),(706,1540348726613663766),(708,19084608424911073897227272737965378333444705984738815713230877),(711,13724918087124272185396),(712,13724936101522781667380),(713,13355929156955450859567),(721,777500098112323837167787278395),(722,1139547061408858292),(724,1094493471136735379),(727,554663028779948859795530547290),(734,1139544310817661106),(737,916177787583101432530488442964),(740,138555109154940),(744,16980476085),(750,1121520015293784209),(751,28992077918),(758,14351864145614343323654),(759,1121529913046376658),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,1094495119531794579),(765,3948040130969437732893),(766,3481969),(767,2810167),(768,3547451),(769,1121520017038917777),(772,3252489),(773,14647165183078376472610),(774,2203913),(775,3350797),(776,57181114957856),(777,3514641),(779,3252501),(781,3318037),(785,3514649),(786,9150625516332097519782),(789,14794739135668052885538),(790,202318260338729),(791,3187043),(792,3186983),(793,11745312907),(794,133605160050835),(795,13624287371),(796,74962366929142210520170555),(797,75264635376620353927921863),(798,1094495120471548054),(801,4722830383870988599310),(803,4722834901214511284238),(804,3186995),(805,9298276025712023183453),(806,3285347),(807,202317388120161),(808,1099011914909302966),(809,9187577560622266245306),(812,3547447),(813,16617195862012337758505627821839409158),(814,4722789854223926706202),(815,1139547610023477393),(816,1657395038864891919),(817,37782326473734976247775261),(818,10335928343),(819,80273610948709),(820,123708548259985),(821,119311240405195),(822,14942313105852063088706),(823,1035908187906162790),(824,1089951383434608754),(825,702641815480746012),(826,15052993570294320398402),(827,113652087915106609327325283),(828,454634856505791657618867499522093308493890),(829,1121530463137759433),(830,486445940870938656),(831,1116972981198831736),(832,118211593576471),(835,1630371791766306907),(836,3514703),(838,3187027),(840,1053922586415644778),(841,1089990971155439762),(842,614085967374912069239392911392),(843,2842967),(844,129205167038618),(846,3514711),(847,14698373290),(849,3383643),(850,5534599734548390174802),(853,117660227608662),(855,15200693644017212915800),(856,1116995522328051832),(857,136355885244595),(862,1058466323049701515),(863,15906717905),(864,873801143456866438),(865,139103322202320),(866,222109000089699),(869,3514715),(870,623996742129907795524573708376),(871,102266796662930),(873,14698127510),(874,3416427),(875,3481963),(876,309521584144417456451582492706),(877,576519582283071502),(878,1360143716006092842),(879,12322906983029065572432),(882,1693419988130259032),(883,2515308503280075497729613917339700),(884,1693419988130209817),(885,12618090910408166268950),(887,9150292205975515480184),(888,3416435),(889,3449203),(893,9298253511568553222300),(894,316950432973840415854866948125),(896,14161502355),(897,13208332681419566800943),(898,8486470633048497086598),(899,202318260568105),(901,2842959),(902,11585118278274758623261),(904,1612355193965133894),(905,12483715223),(906,15101198425),(907,73450397984372782437777467),(908,1228939),(909,69521536631065378811347138),(910,109416789780675346681192522),(911,123708816728209),(912,8486466127797655748697),(915,193520556802080),(916,9150548933144977547322),(932,684627416971264024),(946,12081062060),(947,6420169582762187407393),(961,104575551798932480008347677),(962,123709555384477),(964,819735405792378934),(966,1116992774824198288),(968,309517956149306867213540851746),(970,968386083359498375),(971,539769061058762446553242501160),(972,981864992377716826),(974,123157382692910),(975,1558304301049856026),(977,576519582350270490),(979,576519582350270546),(981,963870386151424146),(983,846805999452776386206116528150),(984,138550546104444),(986,75264561508572668794323138),(988,118207835914375),(990,819741454247182390),(992,76473745668182069678317762),(994,13087727702),(996,9150404798711757217846),(997,114852675792881974466011165),(1012,9298167937122211668057),(1073,1094495120471548102),(1074,183624952004678),(1075,121510599205058),(1076,12013715603),(1077,133605831188693),(1078,1117019166458323040),(1079,128655411265710),(1080,3449209),(1081,62871522002217068389302406),(1082,2170465435547780508135207559380998),(1083,977399330331181209),(1084,9187573052623585460403),(1085,1261591),(1086,12765583798204147130397),(1087,1558304301117038618),(1088,36573806509522562972909593),(1089,247615514018863101733507317766),(1090,27717009502),(1091,9335065932723790733506),(1092,576527280542302296),(1093,13356005718149116157999),(1094,4722803383716452892704),(1095,15101239504),(1096,12081004715),(1097,3481959),(1098,38689869460746878073749542),(1099,576527279736995928),(1100,38690090808156164995727385),(1101,38689205292379185883955232),(1102,3023183),(1103,76170812714524474545520728),(1104,576527279669887056),(1105,136349106577489),(1106,28723642462),(1107,576512433041326102),(1108,69521389057112789134934210),(1109,1040450275608043655),(1110,1360145915297783822),(1111,8965991420966902775942),(1112,343042845725274183715844703031559913398418),(1113,138555110105300),(1114,4237642543515028428393852107909265964690407458),(1115,2028466291749516060052333485178886),(1116,118211527385238),(1117,1040450275608019079),(1118,563016481056284760),(1119,1053945129290055854),(1120,139104596893867),(1121,1013430877135847578),(1122,1139547611231568050),(1123,284754017687187866719820685337),(1124,123709018415257),(1125,309517654397566396361548759069),(1126,14429659278),(1127,14429667481),(1128,1139547610023592130),(1129,84672663699510),(1130,963850593868234838),(1131,7674746338161263214731),(1132,6715272446999947296814),(1133,14831853656),(1134,226507516346456),(1135,117659825176662),(1136,3514721),(1137,3481935),(1138,601709891971112877298493751490),(1140,3468348214512670031886),(1141,3449143),(1142,8929206034601757237383),(1143,3416379),(1144,4612167954171158822938),(1145,1134987379708313724),(1146,1008886590141939808),(1147,837749804301860922),(1148,837755852756664378),(1149,129205166882955),(1150,1094498968963555482),(1151,28186771550),(1152,1139534415615557826),(1153,16980345005),(1154,1089950282311655439),(1155,3481903),(1156,14429937811),(1157,15101296841),(1158,139103322202313),(1159,9298276039463033012434),(1160,139104597319899),(1161,14765744323),(1162,9298140877039728304144),(1163,202318528970829),(1164,76472860111866094232944834),(1165,3449175),(1166,3383639),(1167,3088727),(1168,9335151508813828956354),(1169,12550815901),(1170,4722830405312002252814),(1171,3547439),(1172,120410617782426),(1173,2810191),(1174,1139532216458084546),(1175,9150593984536427307062),(1176,9335151509363584729282),(1177,3416445),(1178,31133308234819710382104590),(1179,623995230382314998365729513623),(1180,14315123807345938333762),(1181,12550766745),(1182,10537345171),(1183,12550611091),(1184,120409073827982),(1186,102814740168794),(1187,102816082477195),(1188,14430003350),(1189,12766097240998065963099),(1190,4243016879570600280086),(1191,1094498968359362743),(1192,1139547611231699122),(1193,8301953677456122576942),(1194,14698602643),(1195,139104530284725),(1196,3383631),(1197,837748699420811279),(1198,309521583849251543470790049826),(1199,3416411),(1200,1139547611231748312),(1201,9335169527610988740760),(1202,16644833409),(1203,8486484121853924925523),(1204,8929260079443331440723),(1205,1612355193964904486),(1206,1117016417008984216),(1207,139104530170037),(1208,121508115734677),(1209,8634085096041432768608),(1210,4722884453457749278807),(1211,8302030247998388715677),(1212,73449401720555920811966598),(1213,1135030266030686301),(1214,16913375441),(1215,94905289007684416478355482),(1217,1657391190238830609),(1218,8486484158686758821927),(1219,1089990971021205705),(1220,203963098349590),(1221,2028466291749552949036331521163270),(1222,139104530301109),(1223,12550840474),(1224,1396146124410445865),(1225,75264598424582112751034568),(1226,2028404384168011861222355525255174),(1227,1693423836756484184),(1228,8929264583050610270409),(1229,133052987965554),(1230,73450766923757856256327884),(1231,1053921483749416976),(1232,8929282580404407533741),(1233,13651153631026661179442),(1234,1008926723457204320),(1235,166579703005206),(1236,911161652310393251678770331682),(1237,9335151502766045298844),(1238,111829918476942290041921591),(1239,1878064824006098994),(1240,120960977617083),(1241,7896048723000072126550),(1242,166035852746790),(1243,13208332681418425950255),(1244,3121467),(1245,123709823754385),(1246,1396179110363324454),(1247,202863049752590),(1248,1693423836756500568),(1249,1666466560019808306),(1250,16980344949),(1251,14497276099),(1252,13651108582383788974135),(1253,9298167939323382210648),(1254,9335038905077705801922),(1255,15705268371),(1256,9335169527060629258420),(1257,16979501149),(1258,98967590404112),(1259,9298280542511763652752),(1260,29922832695026112912244742),(1261,995412625906122888),(1262,126455918223462),(1263,8634040080387332194393),(1264,166029410222097),(1265,65591937326901093029019788),(1266,1134992874514653275),(1267,14698438810),(1268,576514084926357536),(1269,10335953035),(1270,1711436585058926652),(1271,1053942374470344758),(1272,1094495120404332698),(1273,202318528995408),(1274,3449191),(1275,8302030249098034733250),(1276,995413729243398294),(1277,563016481593081944),(1278,66196621597646087418626182),(1279,1013429227600052418),(1280,1121520016837673154),(1281,76472860116369694061633730),(1282,1058448728715903115),(1283,1013431426891710658),(1284,123708816728212),(1285,13872528070710125060121),(1286,102815746965555),(1287,136904768684149),(1288,1121530463070650568),(1289,1914089222441615402),(1290,41875732791400419970329149140931109058),(1291,139104060383445),(1292,1396198905330753591),(1293,12148129936),(1294,1204366),(1295,8302012232500166361208),(1296,4722803383716721393696),(1297,1013428671803646046),(1298,1139547611231781084),(1299,136904298913987),(1300,98967590502428),(1301,86321730297995),(1302,1504258906900848714),(1303,123709823754443),(1304,680124364347875382),(1305,1121520016703504534),(1306,1053963273782313164),(1307,8966135553199758000274),(1308,14698373298),(1309,1630371791766306890),(1310,247615514129584100224161562642),(1311,1013429226861772953),(1312,100953275899619970961358928),(1313,1163291),(1314,1099011914909311159),(1315,9335169527611055849624),(1316,14698127502),(1317,134156727574675),(1318,111829881506892948957519927),(1319,221199),(1320,873797295770296466),(1321,14698430651),(1322,1121515618656944322),(1323,1062978719843696715),(1324,16979501165),(1325,102266662387770),(1326,76473745663669123195527362),(1327,139104530211029),(1328,12987070831177098764368),(1329,27918336094),(1330,38690238350587407785787421),(1331,8929215044004330766538),(1332,1261583),(1333,9298212975316300472413),(1334,4722929496601989464156),(1335,15200693646216236204092),(1336,120409074057386),(1337,74961665795205130460020768),(1338,120956816359563),(1339,120957890175124),(1340,1013431425616593053),(1341,73450914385104509913620614),(1342,4722789853673566847002),(1343,118757524668551),(1344,14429593735),(1345,8486475169637500256450),(1346,139103993299117),(1347,4722789869067065245721),(1348,563008784273490000),(1349,136355146375274),(1350,118761685926023),(1351,68726658154576),(1352,15101296721),(1353,1228827),(1354,1950088878576943126),(1355,136354072633434),(1356,4722789854223926640666),(1357,75264598429083513422274773),(1358,120410617757883),(1359,544999333499224152),(1360,13651730146204790308914),(1361,37783396502000237560561704),(1362,133603213631642),(1363,139104933011692),(1364,100067639132214),(1365,1163287),(1366,11745280135),(1367,139104932823221),(1368,119861331779735),(1369,37782879880570133010571293),(1370,2028466291749516060051783729364998),(1371,139102986576077),(1372,981886983818403975),(1373,981904030141407378),(1374,8043618181336037245072),(1375,1228815),(1376,38689094629935189449990173),(1377,9187573047126564462797),(1378,95667579125894),(1379,1666466560019808338),(1380,10067517575),(1381,120960977551547),(1382,12550643854),(1383,129205166907531),(1384,221207),(1385,139103993299149),(1386,1630361895557619754),(1387,1089973926376145066),(1388,1090000867967975594),(1389,842273196279382070),(1390,133603213394067),(1391,3039579),(1392,102814673133707),(1393,118211594018951),(1394,76171514204260216671445193),(1395,1135044011537080521),(1396,1121529913046163637),(1397,118761684885575),(1398,9150598488137263153296),(1399,11745304711),(1400,139104530170069),(1401,118761685926041),(1402,118761685459027),(1403,1139532215182966941),(1404,10066550799),(1405,8929282601297611768013),(1406,76473229073769166389444802),(1407,4949509652880193699464826622214319),(1408,1139544311555596466),(1409,14020102025498824892508),(1410,73446966471072129072193565),(1412,16979337304),(1413,8929206035155875692742),(1414,14429659151),(1415,1053945129088696492),(1416,12550750355),(1417,127005807689782),(1418,9298280542512837492937),(1419,6369300612288459218998474782474287),(1420,11543978038),(1421,76171477315286115515269330),(1422,12619077197077225750535),(1423,1139544311555875029),(1424,1474731),(1425,1504253958830006342),(1426,8296332500252484392701897606357010),(1427,1103514961828012178),(1428,118207567044679),(1429,130307833028751),(1430,1630361895557636173),(1431,8080642281020952273050),(1432,136354877939814),(1433,4722888963654916227154),(1434,73148314112430563477078228),(1435,15101263953),(1436,13020651674),(1437,238047421874190),(1438,112160656171146),(1439,8265109701964690702432),(1440,873796744135131270),(1441,8966135548799832473746),(1442,114852675792886373519163437),(1443,62871669594184056575180936),(1444,120410684416142),(1445,139102919409821),(1446,1035946125889290374),(1447,1094498968963571890),(1448,73450582456316567458594962),(1449,100615448510550),(1451,8634085135073625366571),(1452,14429569159),(1453,108203104088588605979025455),(1454,1360145915297783835),(1455,963870386017198219),(1456,1089992620221554834),(1457,8486511180284925698087),(1458,8264830478787793731680),(1459,11585118260682304167978),(1460,981868841540862042),(1461,583941158771317946707411031906838733004810),(1462,139102986543277),(1463,6369256027706776000641441565368346),(1464,13651113095330943262770),(1465,1139547611231772898),(1466,247607957310063223079140941863),(1467,202318730297361),(1468,123154966773841),(1469,14698094739),(1470,1562800753113382926),(1471,47153715432770366409023521),(1472,7158178967197911695494),(1473,6715105786323058212893),(1474,12550750347),(1475,133055739748507),(1476,1139547061408850093),(1477,1135043461848514738),(1478,873797845257437327),(1479,1013428676837523613),(1480,139103993290957),(1481,995415378779332754),(1482,9335169527057608974507),(1483,12550840490),(1484,1008891537675518010),(1485,963870386017124486),(1486,14497276039),(1487,6862891440531216744481),(1488,1099011912761753775),(1489,9150287705671201398812),(1492,8264979100320718872634),(1493,38689205310390284046303249),(1494,282281160255261575416230772770),(1495,1504261105521393734),(1496,972895731106586825),(1497,14429692051),(1498,8966153565944704819334),(1499,96217066496016),(1500,73450877631245545410986178),(1501,968374534997622918),(1502,16711516295),(1503,8744770120165927510210),(1504,133603750527158),(1505,54407454853935372958834831),(1506,1135026963334570077),(1507,9298248963432396005392),(1508,1532043),(1509,73146911988722732079726738),(1510,8633733831765856927850),(1511,9298172442927037055132),(1512,102816485294234),(1513,247615514129579597174290006026),(1514,819734300642893839),(1515,247615514129579596624601300998),(1516,139104597393580),(1517,9335151482422194176171),(1518,139100771754159),(1519,120406858768467),(1520,1135028616763613340),(1521,1135030815786868892),(1522,15100223569),(1523,995413179554291858),(1524,1013426478418247825),(1525,134705611301043),(1526,7969898747490334834833),(1527,1896078671618916402),(1528,1053945129290023084),(1529,70730425165314363635752986),(1530,16644907225),(1531,13355929156955920621615),(1532,13208413748961638539311),(1533,338961617439420434691496346735603044860061),(1534,9150422813659485626426),(1535,9150548930945954291766),(1536,16644907217),(1537,74959009283906837427200087),(1538,1008923974476701785),(1539,1117015867252736089),(1540,84122774093878),(1541,6641535016349532831889),(1542,14295900304),(1543,1135035757280059467),(1544,104581381609640741120475162),(1545,972895727415115923),(1546,8597218685024632193218),(1547,8634085150470546735193),(1548,8929233021562488823895),(1549,114856586921469712085499964),(1550,136904902541418),(1551,9298167934925336166493),(1552,100067638911030),(1553,1013430325702008986),(1554,1013428127618662594),(1555,8301989711202286420140),(1556,10268844167),(1557,15033810990),(1558,6510313560),(1559,202318260527184),(1560,130307833036971),(1561,9298276039463032750258),(1562,226507516338264),(1563,13208386729564038815782),(1565,9297861653862831333457),(1566,139104597393589),(1567,1135033558256771143),(1568,118761685377159),(1570,16308986039),(1571,15100256337),(1572,1504258906229186574),(1573,10537255051),(1574,11745337483),(1575,11745280145),(1576,1612355193965043750),(1577,9335169527061367390388),(1578,1135030266232520905),(1579,1117025763930816617),(1580,1117021365884239977),(1581,563008783468159035),(1582,136351522848888),(1583,194072191787088),(1584,14698029195),(1585,14698274955),(1586,15705358383),(1587,1094494570581229740),(1588,1657395039737536529),(1589,1000293334364073782189368819741),(1590,73148129640485127041220817),(1591,15235186860),(1592,123709555286161),(1593,133050571571281),(1594,9150404784419448447030),(1595,1693423836756607079),(1596,1099011914909573335),(1597,1094495120471548039),(1598,1090000867967713355),(1599,133603213631658),(1600,170161290407195015609613930756355599433762),(1601,103367622207080622914215958),(1602,1139547061408399533),(1603,4612231017210527318076),(1604,601692661014597148005957599258),(1605,1612345298024849446),(1606,1396179110363324438),(1607,16711966892),(1608,1094495120404078731),(1609,98967590469656),(1610,128654941454442),(1611,950329897300754523),(1612,968380584526274698),(1613,1008926170479853643),(1614,8633913996085943459883),(1616,1121520016233693378),(1617,67707889381477186628796509),(1618,123157383315552),(1619,47153494062834282639663137),(1620,702645114417979425),(1621,827014675118119710667733123086),(1622,623996741465771012956850684001),(1623,1396172513025007638),(1624,126455918198886),(1626,9150620988537844391975),(1627,1094495120403939478),(1628,1139544311555645621),(1630,10335936647),(1631,11437247068317056942099),(1632,896375582583995310105178890287),(1633,1008885487811026959),(1634,8634112112688173015079),(1635,13356005718149585920047),(1636,138555110088899),(1638,9150688561780017922200),(1639,68726658154513),(1640,84672664158343),(1641,96217603448967),(1642,122408351372412926619615298),(1643,13020651677),(1644,15906685155),(1645,128654538793098),(1646,1360145915297783825),(1647,13208413748962376736815),(1648,11745312913),(1649,12550840477),(1650,10537279627),(1651,576514084926324768),(1652,8633783371911648034922),(1653,8302007725600795762833),(1654,1013428676434567313),(1655,1013416579323601041),(1656,1396207703839662130),(1657,517286689427102108695301729244003095109658),(1658,119858848432218),(1659,38689205319406831364472861),(1660,9150422813660022513722),(1661,64684246752438998931751055),(1662,95118293155988),(1664,7140022244689367922009004334350368),(1665,111230326025554214737682522),(1668,1013424279059447961),(1669,1013430875457790097),(1670,139104933011676),(1671,38689869402176441069002778),(1672,4422095188154644224748008728879250),(1673,16980345013),(1674,6641602571443454615585),(1675,1360143716006092817),(1676,4722834913861579702286),(1677,1121520016233611421),(1680,8486186877131357364311),(1681,9298122867041077305433),(1682,981863889644150799),(1683,11142815284410213326886),(1684,68725987041368),(1685,76170370100764090078830625),(1686,1914086472320417806),(1687,12550750365),(1688,9335174031210079223980),(1689,1094495120403906699),(1690,8117553796212875042955),(1691,1089950282312065105),(1692,9298212957725321977899),(1693,5132063721434125112150308842307734),(1694,576527279669887064),(1695,8265123232005697019962),(1696,134156727894211),(1697,15906226320),(1698,70375724269585),(1699,846820508149126330986011484182),(1700,4722929496601922355292),(1702,7896044216647773003834),(1703,7895909108658951888924),(1705,8264848490437457002592),(1706,118209782104209),(1708,6641535016349532831883),(1709,12323438469908307566606),(1710,8043618171440365453455),(1711,73450803871286449283686566),(1714,1094495120403849351),(1715,9150598488137800417432),(1717,623996741502664501104269787280),(1719,8486484144393913065499),(1720,73148720008353628869181578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165461e826d15fd 0x16541d589aa91cf 0x1c5c31c83ff0062 0x18e4201803115ee) (w 0x289c23e40318e2e 0x18e615e82bf1992 0x9e401887c51781 0x22cc5224031876a)) (q (w 0x257c08d856a8e2f 0x298c4a3816d02e2 0x243c1c68bcf126e 0x15fc38e456b80ce) (w 0x298c6a487a70daa 0xe9c38d471d860a 0x1c76033871c8e37 0x1fcc3fc87f70bc2))) (q (q (w 0xc421e87eb0f8b 0x1a9603386a49287 0x6d61e484e50369 0xf4c07f8bc90325) (w 0x2606484890f09ca 0x26041b58ab10d49 0x1a96240843d179e 0x6d61d383f70369)) (q (w 0x1722352c4810d4a 0x1a9635285c98bc6 0x130438d856b0a99 0x2f8421e85c90d4a) (w 0x2a222b5c4811286 0xa8c3cb84f906a6 0x16342c587071836 0x352418c86e10e1e)))) (q (q (q (w 0x6d42428529110a 0x17844188773087a 0x19c2408837106a 0x83c1ea88bc836b) (w 0x6d438d882f090a 0x15ac41b88351062 0x34f20dac48117c2 0x1fc4033820f07aa)) (q (w 0x173a2b5c5c90fee 0x162c36c866d18d6 0x1de427c84fb0b1a 0x225c44488090f42) (w 0x1bfc4cb870f1a7a 0x1a9621e8067110a 0x3fc12e86b11419 0x252c1e946b181b2))) (q (q (w 0x147c26e82c90d62 0x252a26ec067096a 0x1ac6033890f126e 0x1f8465a84dd10a5) (w 0x227c1ea86a489bb 0x19644fa86b109ba 0x298c2ef88ff12be 0x152403a8319087a)) (q (w 0x17240548be1090a 0x2f3c033848107aa 0x1c6c24280310ad6 0x2f8424081b50a8e) (w 0x364564879889bb 0x1964693825b11ae 0x10042db8709124e 0x13c44848bcf07aa))))) (q (q (q (q (w 0x152403a882f0356 0x13743f588350faa 0x1214054832d066a 0x6d42a3871b0b92) (w 0x19c2408be10062 0xffc54d89928153 0x2a41ff8be1179e 0x6ac39540a98902)) (q (w 0xf5457a41b58e76 0x1fcc5398a210f4e 0xa4226ec0670fda 0x4cc0c7456b915e) (w 0x177e63f8aa500c2 0x1faa352c12f119d 0x4cc0c946b199ae 0x11d41ff8bfa8267))) (q (q (w 0x4dc099470988e2 0xc466b87c48267 0x288a09bc0a9087a 0x20d42d7806712ee) (w 0x172409b88371062 0x124209bc0a9087a 0x296c370821712b2 0x19c1aa827113e6)) (q (w 0x1fb4182854b1856 0x1c2466b87f30ff2 0x2a401881370d62 0x124609787b8826f) (w 0x1fcc3fc85e30e39 0x8344bc45af887a 0x4bc56686330126 0x4dc01885af0a9a)))) (q (q (q (w 0x75c0c741378152 0xc409b86b08b5f 0x1ac62a481378152 0x1f34396827b0fe1) (w 0x29e40298c710a8e 0x178409b80a912ee 0x10401887f90fee 0xd54450471b80ce)) (q (w 0x1c6c2a387ed0fe2 0x1fe43fb85e10d62 0x1c6e03381370062 0x1b0238ec3a71151) (w 0x9dc45c84b301ea 0x31c456784b11436 0x1c6c09b897714f2 0x3d605484750d62))) (q (q (w 0x16a408181330371 0x151c38b897714f2 0x4dc054847101ea 0x310424840f58e36) (w 0xa442b8852514f6 0x4bc352841b1506 0x11f419983290e3a 0x315438d80a90e3a)) (q (w 0x3d607a81370a8e 0x296c108827b0081 0x1cb450a85e30b32 0x1fe43f887cd18e2) (w 0xffc53c87090062 0xa52099c0670152 0x2541e481db0ade 0x31c40b6802b05da)))))) (q (q (q (q (q (w 0x4bc56682b71a36 0x1ac41ff8a790e12 0x2a409b80f50266 0x2a438488b08267) (w 0x3d41ff81330b52 0x29e409981030bbe 0x40e07a80a907fe 0x109408d82750765)) (q (w 0x28441b5838d0b32 0x298c1ea895f1506 0x1fe43f685e5185a 0xcd40548031087a) (w 0x31542a3871d08fa 0x19c09b80f50206 0x17ac2f1884281eb 0x2a466b80f48207))) (q (q (w 0x1fac66b80a881eb 0x31a2054c03101ea 0x3d62a587f10bce 0x1040428b370689) (w 0x1fda099c0670e5a 0x1cb409988e701ea 0x1aa42fe88e318e2 0x1fcc1b583050846)) (q (w 0x11cc3f5843d04ca 0x19c443890108de 0x13c44df8b7681eb 0x1cb404287f70bce) (w 0x19c2a480410062 0x2dcc1108c8e8267 0x6ac09981378b2a 0x31c402085470fe2)))) (q (q (q (w 0x240444380f50a92 0x19c01887cd0152 0x1fcc26083ce81eb 0x5dc1b9874e8267) (w 0x1fdc2f487eb09ba 0x2d320dcc76b0fda 0x2d0c20d800501da 0x130438e8c971506)) (q (w 0x1fac3f9843d0372 0xc43f687f70bd2 0x992076c0f506e2 0x1fcc3d3836b066e) (w 0x11ec23c87f70bd2 0x3d43f6843d01da 0x3b605480310fd6 0x6e62df84df0ca5))) (q (q (w 0x6e41ea8555093d 0x10f447380410266 0x17ac2ca8c3d0fd6 0x6e603380310152) (w 0x2bdc52a867b0265 0x16542f581b908f6 0x1fac054843d01da 0x3b601880f50fda)) (q (w 0x1d3c49389b51199 0x18442ac81770dda 0x1040d584f106aa 0x1fdc2f4843d0a92) (w 0x151c3f8876b0fda 0x1f3407680670062 0xbca07ac03101ea 0x2bdc523826f080a))))) (q (q (q (q (w 0x4dc05480f501da 0x23fa076c0a901da 0xf5457940f580ce 0xd6404286468267) (w 0x76e03389e88373 0x32e413b820b1199 0x99605480ed0196 0xa3a13dc1fd0d69)) (q (w 0x141416d8ae31abe 0x82449d819903de 0x258c466893f1792 0x9942a680a901da) (w 0xb040ff878c8413 0x27fc638854b04cb 0x7fc13b42b78582 0xadc2608cb90582))) (q (q (w 0x2a4076820906e2 0xa3c2b685d483ff 0x55a104c51f0a26 0x31c4132415780ce) (w 0x7fc2a48901110e 0x24ec13b42658152 0xccc194852503aa 0x32e41328b1f08fe)) (q (w 0x2a407681ff0412 0x34c2076c0ed19ae 0x8bc28141ff98de 0x2a4076859504e2) (w 0xc145be84228153 0x179c02940ed80ce 0xc405480670fee 0x82462280a88413)))) (q (q (q (w 0x9da054c0a904da 0x45420d42098802 0xaec4e389490412 0x253c2b98595057e) (w 0xacc3f386391972 0xc601880a9056a 0x2a607889b90e19 0x3c653c89771331)) (q (w 0x82614289b90619 0xefa117c0670675 0x19c252426580ce 0xade03384a0850b) (w 0x1092179c067084d 0x19c211430d80ce 0xcd603384a28667 0xf0a19dc0670939))) (q (q (w 0x19c1e2437380ce 0xf0603383c0877f 0xd121e1c0670851 0x19c1a3434580ce) (w 0xd0e0338342868f 0x28821a4c0670691 0x19c4fd43c580ce 0x106e0338880879f)) (q (w 0x2a1a211c067114d 0x19c444442580ce 0x10a60338a62884f 0x2c9223ec0671149) (w 0x19c53e449180ce 0x20e0338082893b 0x2c8a24fc0670df9 0x19c52044a180ce))))))) (q (q (q (q (q (q (w 0x129603388ca8947 0x102259c0670cf1 0x19c446404180ce 0x137e0338ac089bb) (w 0x2a22282c0670f05 0x19c44a451380ce 0x16660338b328ae3 0x2a7a2d4c0670f5d)) (q (w 0x19c65545df80ce 0x18e603388e88c23 0x321a323c06714d9 0x19c32e465380ce) (w 0x19e60338cce8cbb 0x33ca235c06708d5 0x19c20a467b80ce 0x1ac60338a8e882b))) (q (q (w 0x33da247c067091d 0x19c49246c180ce 0x1bf603389348ddb 0x3402384c0671531) (w 0x19c687471780ce 0x1b3603386cc8e37 0x35223c1c0671a79 0x19c6a2479780ce)) (q (w 0x1ee60338d468f5f 0x225a241c0670905 0x19c53247c580ce 0x161603385849103) (w 0x339a029c06700a5 0x19c450488580ce 0x19e03384ea9113 0x266a115c1230455)))) (q (q (q (w 0xad46a044eb84e2 0x225634e8372911b 0x113c33148978da2 0x1de414f87f08cc7) (w 0xb3444b8702913f 0xc140508822912f 0x20bc249881a8143 0x22961ff83c89143)) (q (w 0x9c4453c5e30f61 0x22c601588ec9153 0x3c245ec461130d 0x19d2078c81308c6) (w 0xd1a1f4c3e907de 0x3e433843ef8592 0x232e625817101fe 0x110c3be8a491065))) (q (q (w 0x72c31c48e788ae 0x241410148e9860a 0xd34220833491ff 0x24d60f7899a924b) (w 0x19c249bc3550509 0xcea4a1c08d0116 0x34c1c9427b84f6 0x17a41ef827a81a7)) (q (w 0x252e13a885c84f7 0x10f40b1496384f6 0x1d74079882512c6 0x1cfc02b817b1a6e) (w 0x258e6728c4b025a 0x25e607780eb0ce1 0x85c5de8d1304ed 0x1cfc21e88e710be))))) (q (q (q (q (w 0x30b2473c75d02f6 0x125446588251832 0x250c33880fd11ce 0x25e43ae817b0e7e) (w 0x2740ae48e792c6 0x2d405d816f013b 0x1d740bd873f11ce 0x266a473c96312f2)) (q (w 0x260610b896384de 0x5e43ae89938e7e 0x239e473877d02ee 0x151c42b499982da) (w 0x249c37688ad10a2 0x1f7c42e85e90242 0x24c3e3826b04ea 0x4ac09786710fea))) (q (q (w 0x26d60b8805b00fa 0x26d43be81791325 0x5c24c9c8e71332 0x26660b6812b1286) (w 0x5ec0bb873f0efa 0x239e47389930eba 0x59c4a180b50139 0xf41b6810e9327)) (q (w 0x88c27d84f90782 0x108c3e286230d3a 0xf9412085e708fa 0x2ef43ef885d04ee) (w 0x19c43fa801701fa 0x287456688251066 0x3644c988cb1492 0x85c30486171332)))) (q (q (q (w 0x239c0c08ce50c52 0x43e04b814d0eba 0xbca0adc15b0149 0x11f40ab86cb17ae) (w 0x5bc338811b002e 0x286c0688b8d01f6 0x20cc3d4884904ee 0x29e4170846300a6)) (q (w 0x204c68d885d0bce 0x20fc08784af087a 0x12bc4bb882511ce 0x3ee473883f1026) (w 0x19c2304c21109d5 0x4b4098816711da 0x27fc19881630256 0x219c473883f1196))) (q (q (w 0x20fa30bc81301f6 0x3ec17a88e715da 0x282230bc617021e 0xcc40b1812b01aa) (w 0x20fc1388a010812 0x204c07d886711ce 0x151c42840fb8c2e 0x80c5bb834709aa)) (q (w 0x209226ac73f120a 0x315c36c80f11416 0x20442ab8b7709f6 0x204c53c82e10f52) (w 0x217423b885f0bc6 0x215c26a80410c12 0x249c37086ff13e6 0x11f409081fd0d12)))))) (q (q (q (q (q (w 0x11dc42f85e30e7e 0x12c41a588e7107e 0x20fc08780fb095a 0x2842078c75d11ce) (w 0x1b844f988570a8e 0xec41b0834b03fa 0x1cfc4098be9095a 0x1d74078877d02ea)) (q (w 0x1b6207dc8e7107e 0x154c08483f3195e 0x214462b86cd0b66 0x21742e087a91022) (w 0x1bfc37081210cb2 0x27cc42b854703fa 0x14c3ef81fd0dc2 0x3ee3ae834b01f6))) (q (q (w 0x13e42c687910aad 0x1f1421386e109f6 0x21743d4881103fa 0xe5c07d83d50812) (w 0x20fc409834b17d2 0x1df40ba873f11ce 0x155a07dc75d01e2 0xa8c0cb866d069e)) (q (w 0x16342c587910b9e 0x1b8438784fb09f2 0x21740fe87c5084e 0x43e3d488111092) (w 0x2f5c45b812305e5 0xdcc1e082cb059e 0x38c23e869d0d96 0x117c419826d0fbe)))) (q (q (q (w 0xffc50088250632 0x12bc1ea843d021e 0x212440980fb0962 0x1df4473883f0f52) (w 0x8aa07dc0f10eba 0xb3c5eb82f3024a 0x1b2c12283730782 0x109423e84270d3a)) (q (w 0x209441987df01c6 0x118442e805305c2 0xf5421e8901110e 0x204c25884af11a2) (w 0x20fc3d488111092 0x3c43be875d11ce 0x113429a8324821f 0xae41c08069060e))) (q (q (w 0x2cc34685ed0c56 0xf0437a86f7059e 0x13e4122859106e6 0x1f14213869d09f6) (w 0x38c212847d03fa 0x217402988250fbe 0x12b41ea840907ee 0xd2c5f4839708de)) (q (w 0x20444248813021e 0x1cfc473883f0f52 0x1d74078877d02ea 0x217a034c0fb10be) (w 0x179c2f1885d0cbe 0x1a4473883f1026 0x3c43be81750e7e 0x25c408c40698eba))))) (q (q (q (q (w 0x1ac421740b3895a 0x219c33589d110be 0xd2c02480b30816 0x5b413a819d1026) (w 0x5c403481ef03ea 0x3202078c8e7107e 0x109c1ce84fb09f2 0x20cc0ab885f0f8a)) (q (w 0x281c21e89010632 0x232425783d5147e 0x5b408d80f10962 0x1ea440888491026) (w 0x179c0f288e7107e 0x3c6034827510ba 0x1a6207dc19d1909 0x68c0a887f50282))) (q (q (w 0x215c2a487c70352 0x96c07d885f13e6 0x4840fe86590dc2 0x134258834b0846) (w 0x3c406c8979022a 0x9d43ef885d0bce 0x20fc408884904d6 0x3c60f2806911ce)) (q (w 0x258a07dc1411409 0x2b62034c06901e2 0x72c24e40f1865e 0x4561f783ca821f) (w 0x282a091c70b0689 0x8ae6418581123e 0x27cc122c89d0689 0xf2e1ba8156864b)))) (q (q (q (w 0x22da1f7c3750785 0x2e5c56b44d5839e 0x7b40f482868a6b 0x7b621e833283d3) (w 0x12b22a9cbe9095d 0x31c42ae461788ee 0x35e06b81188abb 0x2f2a315c9c70ff9)) (q (w 0x17b2032c00b00ca 0x4c00a404f809e 0x5040e94699801e 0x1bd61ba830c83a7) (w 0x9f2385c375077d 0x113c582489d8bfa 0x232e34e83be9193 0x10a2050c0a10689))) (q (q (w 0xfcc13948e7935e 0xc96182832484e7 0x1d4a476c8e304f9 0x98a48fc17504de) (w 0xb1c13e834b072e 0x1ff4131cbe31ace 0x209c2f387fb0f26 0x2924c9c82912da)) (q (w 0x7dc17e88d5011a 0x2f244338901027a 0x17542ae85d70522 0x92c13782411326) (w 0x1aac529827104a2 0x4bc04e41f78ffa 0x1aac12781f7159a 0x5dc671877083ef)))))))) (q (q (q (q (q (q (q (w 0x9bc3a981f7103a 0x7de10b88df0d56 0x208a355ca1304f9 0x8042ab83450a12) (w 0x249c2fe88e30a8e 0x1bb4090827d1042 0x9d441383590bce 0x9ac3e981f70e66)) (q (w 0x2bbc0b887bb00fa 0x32f4566450981de 0x179c029481d825e 0x1444c9c26d104e) (w 0x1d4c0ba8771103a 0x14260fb87330a12 0x2c840ba8d2f0ee1 0x1ccc13a82710ea6))) (q (q (w 0x26be4c9805103ee 0x142449f8b8511a9 0x264c13b8b2100a2 0x34408248d5935e) (w 0x247c3b889b302da 0x7dc39988d504de 0x7de4c980510a12 0x278a284c443056d)) (q (w 0xbd406b409f813e 0x113c47840d78586 0x23c636b827c91ab 0x18448fc54b03bd) (w 0x8c40ce8291051e 0x264e0288ae9097e 0x14a42f181fd14dd 0x19e410b8732935f)))) (q (q (q (w 0x26d62ca85029367 0x237c41189b31052 0x20a24c9c5471326 0xd5435849b98cf2) (w 0x8545f888de937f 0x19e439988231366 0x274641480511046 0x46c34f87a31035)) (q (w 0x240c149843d13c7 0x140c12888df1642 0x264c41385e700a2 0x264e2a389d11046) (w 0x31f24e8c231051d 0xd7419a49e98382 0x342c334890093f7 0x28365ca8534940b))) (q (q (w 0x2fac41183150a49 0x10f414785d513c6 0x179c4c981ef03ea 0x294c4818bc91672) (w 0x9bc49d8827141a 0x278e02887fd04ea 0x94461e851b0ae9 0x9dc12585d1172e)) (q (w 0x19841004a1380a2 0x9f417989270bfa 0x206c23e81210d96 0x175c08d8145087a) (w 0x1744128898f0a4e 0x284c29a81c11642 0x1444f188270bce 0x2a9c29a46618f76))))) (q (q (q (q (w 0x237c4f1c1ef03ea 0x1986028866104e2 0x20a42f182470f75 0x9bc46f4a138cc2) (w 0x1ccc04286ec942b 0x14d2510c7bb042e 0x1f4c51088211326 0x14433088290bc6)) (q (w 0x7045094a15942a 0x2c8429a4a15942a 0x28540d588211326 0x1443dd87d304de) (w 0x90459b89a8942b 0xf5460283eb04ee 0x1fec3c985ad079e 0x17f44128a150ea6))) (q (q (w 0x178c410899304fa 0x208a3a9c6611052 0x9c444881d51366 0x264c29a8753104e) (w 0x1eec3e981ab1042 0x1d4e02886611052 0x86c12b47939426 0x20a42f187d3051e)) (q (w 0x7043a980510cc2 0x111417942578f26 0x8445ee88de8cc3 0xb1448582c68ea7) (w 0x152412b42c59376 0x1d4c4dc87328f27 0x1443c98823042a 0x15fc5b8405184ae)))) (q (q (q (w 0x6742d08bd884af 0x1d4e0ce8ad68e67 0x175c2bb8a4b17cd 0xc1435547938522) (w 0x10b406183908d57 0x110c0ca4391874e 0x10b61ba879e874f 0x12b23cfc7d50fba)) (q (w 0xf7433a47bb940e 0x221c2ec47d387ae 0x179c4e087da9053 0x23b436f48df8fc2) (w 0x26ce09282f29327 0x26e62f284570329 0x11f2330c1250cc1 0x5b244ac2cd112a))) (q (q (w 0x24c5ac49c19812 0x28562c086469427 0x17c2510c3fd15f9 0x1dea151c2a10546) (w 0x1442511c85b089e 0x2a5409048f191e2 0x136a520c1ab144f 0x89424e4a459126)) (q (w 0xab4285880c948f 0x9142ab450b8552 0x51c3808316848b 0x9444cd41478016) (w 0xa4c4c78b208e03 0x11bc613498f825e 0x298e62b85589497 0x2996205841105a5)))))) (q (q (q (q (q (w 0x29220dc3550835 0x2cec09040438086 0x215433c873a94db 0x25cc41d4a6f909e) (w 0x29ce1f0872292e7 0x246c1e28bdf0781 0xb343854a7b81ea 0x29f62398b6c8e17)) (q (w 0x1562078c32701e1 0x2dc44184a87913a 0x159e2b383751066 0xd8a544c69d0f71) (w 0xd545bc436381e2 0x1d9e3b387be951f 0x30b2117c5e9045d 0x2acc3ba4a9587e2))) (q (q (w 0x1fb4415883d1086 0xd641a34a9992f6 0x2a7e07183729537 0x179c62e4aa587c2) (w 0x2ace13382171563 0x253a560c5e310bd 0x2b260c781930566 0x150a567c145165d)) (q (w 0xa1257acc310ea6 0x280c59a4afd87be 0x2bfe25686c3075a 0x30a4582cc610d21) (w 0xfdc50f4b0796f6 0x2c7e2ca8572943f 0x14224fdc5eb13f5 0x17ac49b45098bca)))) (q (q (q (w 0x2a0e4e38a82926f 0x322591c9c71829 0xb0c38e40c9852e 0x8ae2f0822a8e3b) (w 0x35a032c06300c9 0x178c3cb40d785f2 0x1e5e2f2888085f3 0x1c2440c5e71111)) (q (w 0xaac1bc4071833a 0xa064e3828086f3 0x1722366c5e70d99 0xaf449048899152) (w 0x1e0e2f387829153 0x285238ec2bf0e39 0x17ac44249218bc2 0x280e2538a02910b))) (q (q (w 0x1b32506c19d1419 0x9bc00346cd8b5a 0x4fc16d8192942b 0xe246998cb707a6) (w 0x2cbe1378b20964b 0x10e2599c29d1689 0x20a62308829177e 0x14a59ac1250ee9)) (q (w 0x11842e44b4592ca 0x14a5aacb4500a6 0x5144614b6d8b92 0x2df62f3874096e3) (w 0x14c48182671561 0x19b25aacb5516da 0x2282226c44d0892 0x22b441840a18142))))) (q (q (q (q (w 0x1041088ab09143 0x2acc5be808504ce 0x48c1794b8580a6 0x2e5655880528247) (w 0x31fc0fa85a516d9 0x99c5ca82671642 0x2db62f3877e8b4b 0x2d1423b89031561)) (q (w 0x2e5602985c904ce 0x22da5d2c5e70fed 0x257c101830d035a 0x124c3458683124e) (w 0x179c3d6884b104e 0x2bb4183830305c2 0x176421e80310246 0x2a2c2a38b891662))) (q (q (w 0x9ac0208d4311d2 0x2db40928ab10422 0x228c1338b95174a 0x14c5598a970b92) (w 0x2d145aa8b850b4a 0x178c3c0405384da 0x99e4f08736835b 0x1292135c211033d)) (q (w 0x1dd2136c3550a52 0x210c3f6882b1192 0x348c4dc8d4e8607 0x23b462444a589ba) (w 0x137461d83c48b4b 0x1bc42b389688d17 0x1c4c2bb456791ce 0x348c22187548f5b)))) (q (q (q (w 0xed4142833507c2 0x18ee2cb863a904f 0x1aaa45bcc0f106d 0x40c415883d047e) (w 0xdfe1cc837e92d3 0x16aa559c8851081 0x14f45bc45ab875a 0xb341324b45868a)) (q (w 0x10e45b0843a96ab 0x9742ff83be96c3 0x1ad44ac83428bff 0x2e16029805096f3) (w 0xf043ed80e30eb1 0xd6437e4b9596aa 0x2ec0c9857c974f 0xc4c1e684371682))) (q (q (w 0x2efe1b48389151a 0x12ce18e82a90965 0x3044624bcb8686 0x3642114bdf8186) (w 0x30944ff8cea97cf 0x8940544beb8e3e 0x2fc62788d188153 0x11cc01889871849)) (q (w 0x237a5fdc90108c2 0x21437e48df97fe 0x31e06385da980b 0x10f46b78c7d0245) (w 0x23a44278477105e 0x1fc40638461105e 0x1f0c5538753010a 0x14c10881f503de))))))) (q (q (q (q (q (q (w 0x1f0e40588d10696 0x16e60fa85b90ba9 0x10ba607cb0b1049 0x23fa217c301060a) (w 0x10247fc1ab042e 0x249c47f8c158422 0x7d421782f30d5a 0x1f7a356c12503de)) (q (w 0x10f435688ff80a6 0x11dc3be84611066 0x7d455388511206 0x306e1298ad68d5b) (w 0x1ab43fa80530ea5 0x1ab60fa8aa703de 0xdf416c81d30331 0x1f7c588828f04be))) (q (q (w 0x204c0f7819d1836 0x48a0e9c1f5154e 0x1cfc63987c7010a 0x1fd409282170422) (w 0x2404356842f03a6 0x7bc40988330efa 0x240c2308477087a 0x74e0fa8aa70b72)) (q (w 0x21412fc5470c21 0x1bcc4d6872b06b2 0x141435486a711c6 0x228216cc04106ea) (w 0x96432a89070a8e 0x34943aa822501c6 0xb6602082d90faa 0x38c11289891359)))) (q (q (q (w 0x10be3a287730ed2 0x1f6c39580851891 0x1a9c47186f3135a 0x19561ba85050d52) (w 0x1f546928ba70e69 0x1d4232ac655105e 0x1a9e40087d1118e 0x15fc21782d90ca9)) (q (w 0x10f413a80410b7e 0x16e4481846108ee 0x74c108821700a6 0x1f0c2a387f285b3) (w 0xd2c0428c0501da 0x1043e683750962 0x10f410b82110e5a 0x10be029890313c6))) (q (q (w 0x14c21787530fd5 0x2a9c0f781d305b2 0x2e14481846103ea 0x2c2c171890083a7) (w 0x2a9c0e983b50c56 0x240c230846f03ea 0x240c2378c5303a7 0x1184018819d03ea)) (q (w 0xc141a242d99206 0x11dc3b7890085c7 0x16e63f38900885f 0x14c0ce81d304ed) (w 0x1aa628089008cab 0x177a356c1cb0e11 0x228c47447c38afe 0x228654b8ba51516))))) (q (q (q (q (w 0x1bc637889c51359 0x16624c4cc210e55 0x14c13b49c58972 0x206c273882e9837) (w 0x12c2615c8351062 0x14125facbf51802 0x1a5e1ba86eb0d2e 0x2ed2600c9f10061)) (q (w 0x38c44a4bb5800a 0xa4c1188b209873 0x21c3214c3b8522 0x39465f4c438392) (w 0xe141fd83cc988b 0x2bc623c8af087f7 0x314e3f984b70fe1 0x1b72634c3df09b9))) (q (q (w 0x29e42574c6b8396 0x31fe3348a0698fb 0x320632e8b750e11 0x16543c989d10ec9) (w 0x1ae306806a8f27 0x3342306c44304f5 0x5ec26e4c85811a 0x32f45244c8786ae)) (q (w 0x158c40f4c8f8262 0x1334263882d1092 0x159e2b384288ac7 0x20844298afd1075) (w 0x20b634e83c0903f 0x1eea0d2c1a50db1 0x318433947bb8cd2 0xcec2a7892095fb)))) (q (q (q (w 0x1dfa64bc1fd0d6a 0x1ac425c4c9f879e 0x31dc07a86f30b86 0x1b1c34681fd0dfe) (w 0xfb424b8cd51272 0x11442298c9f07be 0x179c3b6877713ca 0x1dd43bf85810b82)) (q (w 0x2574121858288a3 0x179c2d98c7709f6 0x14c433685330b02 0x3d432989210de6) (w 0x179c3b687630eee 0x1bfc229c58105f2 0x179c1f383ed03fa 0xfb622887750efe))) (q (q (w 0xfb40fe8c970d5d 0x16042f3877508a2 0x179c2da43ed8efe 0x179c27c85b288a3) (w 0x17c43178676892f 0x1ddc258834b0c5a 0x166412185e70ec6 0x125c229839911ce)) (q (w 0x248437086ff0a66 0x327c1ea81fd0ca6 0x1dfc2c085e705f2 0xf541e7424387da) (w 0x125e21e84ad08a7 0x90e3bf824307da 0x175a1d6c3ad0bad 0xfb6500859508e6)))))) (q (q (q (q (q (w 0x28042398ab711a1 0x19fa299c76f16da 0x2d422c1c0ff01f2 0x32dc592813f028a) (w 0xe241498b428c5b 0xd6404282e28cef 0xbfc0bd80148d5f 0x12c23b1c0f901fe)) (q (w 0x1eb41e649e587fe 0x2a0a2cbc3850b2e 0x21439e47ad9762 0x1de03b81649763) (w 0x3fc07c81430325 0x18b61c4862d1252 0x2954163863b0791 0x1b1c2c389c48c77))) (q (q (w 0xc1c18285f31106 0x2716690883a8b0f 0x5bc319809311ed 0x1d5c44c884098ef) (w 0x17941d348998fae 0x258c13789a0874f 0x50433849a180a6 0x325e0b8816f01fe)) (q (w 0x50464fc8b10ce1 0x242464b816d028a 0xac57086709957 0x242464b8cab02ce) (w 0x292c4a18042992f 0x19c42eb8a1b1202 0x1ec12881d9027a 0x325c49a827112da)))) (q (q (q (w 0x5044098cd71342 0x10e029853503de 0x29b203dc89d1351 0x2b0413141d9920a) (w 0x21744b6804310be 0x14d449a824104e2 0x14c40887a91342 0x10e4098cd7192e)) (q (w 0x2a046728bb30ce1 0x111c1b687a684c7 0x12ae255887e913b 0x8f405e813d02d9) (w 0xa3249ac24b00a6 0x2b844bc428d965e 0xa3a4bcc16d02de 0x5044d0893519b6))) (q (q (w 0x704147497992f2 0x24d409089270402 0x9c459049a18f8e 0x2174597c28f14db) (w 0x268649a89a10bce 0x325e0bb89230ef9 0x32ae2228a391065 0x76c6558acd0ef9)) (q (w 0x1f43ae85eb192e 0x32ae38085d6992f 0x24d4147804319b5 0x20fc0b78141028a) (w 0x1f44bc8935192e 0x93c0ae40439342 0x28040e9899a92f3 0x17542ec85a108e6))))) (q (q (q (q (w 0x14ec27549a19026 0x31cc47449a19342 0x9c44cd8217120a 0x179c42e89a110ae) (w 0x1f1c2f5883f1582 0x268641980430fea 0x17cc0f486c71981 0x46c24e822302a2)) (q (w 0x68c03e807f02de 0x91c63582010352 0x1f7c42488110f52 0x180449381cb00a6) (w 0x1fe13e86d70242 0x2b5404381e913b1 0x290c24e82230d56 0x6a40d1807d0482))) (q (q (w 0x85c12382011336 0x14c3ef807f0e7e 0x249c3fa81cb1066 0x9f436b81210c02) (w 0x217436c85b480ff 0x104c0d182cb10be 0x2a6c2ab83d514ca 0x9463980b30406)) (q (w 0x4ac096826f0ce2 0x38c0b681710eba 0x204c40887a901b2 0x16d639f80530fbe) (w 0x8041018b750845 0x327a2f9c121124e 0x5c4412812b025a 0x17cc06c85b502da)))) (q (q (q (w 0x14c3ef88491022 0x484493847d0d12 0x9f42fe80f510e2 0x1fd403f8857120a) (w 0x1fe3e380431342 0x24142f980d91579 0x1f7c424881100fe 0x10c4d087f500a6)) (q (w 0x9044ca407f8f8e 0x7240e181a90346 0x85c10082031336 0x1f7c42488110f52) (w 0x52c03e80a700a6 0x3640b6817100b6 0x16d63fa8121124e 0x48432c8c8104b5))) (q (q (w 0x204442480530fbe 0x157444385d68ce3 0x9bc380885f020a 0x85c4cd8671053e) (w 0x5bc50e81711572 0x20442da85f300fa 0x14c3ef88131092 0x20cc3fa877d024a)) (q (w 0x19c606c89988b6b 0xddc01e80010c0d 0xf0408884f909f6 0x21743ae88250f8a) (w 0x9bc034826307aa 0x21c4cd8ced04e2 0x20443d485f30112 0x14c3ef88131092))))))))) (q (q (q (q (q (q (q (q (w 0x85c34e8623012e 0x1fd42da847d0ce2 0x10c3e3807f1066 0xf7c4a540019342) (w 0xf141a8837e807b 0x212422286c110fa 0x11f447089250d96 0x217c5428caa80ff)) (q (w 0xb8c21e844310ae 0x98c69b8905032a 0x98e034847d0d12 0x1fc19e80ad0be5) (w 0x111426f86c110fa 0x204403482630efa 0x1b2c02987df1092 0x17ca03fc82508fa))) (q (q (w 0x38c55284dd067e 0x2124408875d1832 0x11f434e80530fbe 0x34da056c83f00fe) (w 0xf426e42639302 0x1fc03480ad04c6 0x20cc4d08001107e 0x602187f50f8e)) (q (w 0x34d201ec90312c5 0x233c02f805701a6 0x4c46478943012a 0x217c22b877d1492) (w 0x10f40008b7b007a 0x9c4038899a807b 0x13aa038c813191e 0x1df44dc885f1206)))) (q (q (q (w 0x209442e895500e2 0xf43ae8c1907e2 0x12540ca84dd087a 0xd542f5800100d2) (w 0x30342008c6c807b 0x204c2578d0b095a 0x7644f4834480d3 0xd6c4be88e310ae)) (q (w 0x1cfc4828c7308d6 0x19a442f8ac10962 0x117c5038461147e 0x1a63fa881300d2) (w 0x204c2308aff1221 0x16342c5807a80e3 0x12b41a583d5084e 0x217c40887a9095e))) (q (q (w 0x20fc42e80711582 0x96a03fc001007a 0x68c3e281bf0216 0x16342c586d912ba) (w 0x1df414f87cb0b9a 0x10f4503846305c2 0x217c40887a900fe 0x10a449981210cb2)) (q (w 0x204c3fa80711582 0x1d7402987df10ba 0x401e883f00d2 0x2c52034c7c70086) (w 0x204c22f8a071402 0x2bec1ad885680ff 0x180c1ff8a010e7e 0x217c034807f095a))))) (q (q (q (q (w 0x20fc3fa881300e2 0x1f1c0218001007a 0x10fc1a886748003 0x24941f483c509ba) (w 0x201ec47d11c2 0x1c0428140438a92 0x1a60008ac10422 0x2a7a038c3551371)) (q (w 0x107c1a1407f87ca 0x42a58a62815b 0x34e2f581fd0dc2 0xd5406986090001) (w 0x42e2a5800081a7 0x217c48087010bb5 0x204c35f82110d62 0x215c069883f0002))) (q (q (w 0x30e441241bf8696 0x34c258883e83b3 0x85463989f284c7 0x217c56081fd0dc2) (w 0x20fc00088131202 0x20fc257885701a6 0x1e0a000c1bf01a6 0x34c41f81bf8e2a)) (q (w 0xcf642e810b10a2 0xb0419e8a0104c5 0x204c069883f0002 0x144c5738c5684c7) (w 0x42c42f82630696 0x303a131c00110ae 0x42c42888330dbe 0x1a241618857121a)))) (q (q (q (w 0xbd41a5826308fa 0x34c41f800105da 0x30941ea81d884c7 0x1d7408588510962) (w 0x34c41f82c11a12 0x1a400082631026 0xa4a000c8ff0086 0x10e294850d0382)) (q (w 0x1d439181ab0371 0x14c2a489bb0e9a 0x27fc1fe88e50062 0x1d7c27885e70ea2) (w 0x177a034c75907fe 0x416987610b02 0xf54034875f0ea2 0xffc3ac83f707fa))) (q (q (w 0x2a8c21340698a8e 0x1c1c34386ab038a 0x1b5c0fe86e10a52 0x1c8a03ac5e704fa) (w 0x281c4dd80d38cf2 0x1d63a880750eaa 0x273412283050ea9 0x1c8c3598359010a)) (q (w 0x26ec293832b161e 0x240428185d914fa 0x1d6c3a880750ec2 0x152c3af85e70e96) (w 0x27fc1ff83fd07aa 0x1d626780690ea2 0x160400083890b45 0xffc3af89af0afe)))))) (q (q (q (q (q (w 0xff43a88a070e9e 0x1d6c03a81210c02 0x2fac069410b80d2 0x1d6c085829f0e8a) (w 0x1d4403a874f00d2 0x1764195836881a7 0x1d2c0e58a470002 0x46c029854b0e9a)) (q (w 0x27fc06987611052 0x1a403a874f0eb6 0x179c1fe8751140e 0x23a2069c3ff0ebe) (w 0x152c3a5808506b2 0x1d43a780690eb6 0x26ec39180d30eaa 0xff43a8890113fe))) (q (q (w 0x6e614f86528217 0xd6c0ecc54b0081 0x1d145f58723048b 0x1d842f08529093e) (w 0x34c3aa83050216 0x1d7c3a880750e9e 0x1d6034875b07fe 0x26ea069c581135d)) (q (w 0x15fc3918c790062 0xf5428985df06b2 0x13043ad875113fe 0xffc3af84f100d2) (w 0x175a034c0750eb2 0xffc3af83d50f86 0x1d4448080750eb2 0x1a6034876107fa)))) (q (q (q (w 0x1d844808a03095d 0xff41ea85df0b02 0x41ff875f0ea2 0x1a603a875900d2) (w 0x23b45d74075895a 0x98e2a3875a8217 0xcae68686a912c1 0xcf601882fb140d)) (q (w 0x1d621a8c4b70d0d 0xbe43ad85471102 0xcf43b080010b02 0xd2c256843d0ea2) (w 0xdfe034875f0962 0x195413b8bdd1495 0x1d4425684b106fe 0xbba1bfc05300d2))) (q (q (w 0xfa65368655172e 0x324a20fc37f00d2 0xcf44eb8271042e 0x1a43a884b1041e) (w 0x1a4256841f06fe 0x107e19e84ac86ff 0xd92275c0690ea2 0x168e19689d7117a)) (q (w 0x178c14f81250e35 0x24043a287550ec2 0x168c6388beb140e 0x1d44275800100ea) (w 0x1d3c029874d00d2 0x1d603484b106fe 0x7fc32882210981 0x9c4029832b0b2a))))) (q (q (q (q (w 0x1d5405487608657 0x1d142568a071202 0x1a43a882c30f0a 0xdfc3a780530e9a) (w 0xdf2054c0750ebe 0xbb417b88b919e2 0x16d410783648b6b 0x48432c80a917d2)) (q (w 0x1a43a88001044a 0x1d7c2f3837f0e9e 0x107c029874d00ea 0x1d82054c0690ea2) (w 0x261c1b584611346 0x411282810f5a 0x13ac07a86f30e9e 0x179c029874d06fe))) (q (q (w 0x12b405480750ebe 0x1a603484b100d2 0xd0a03ac28304b5 0xefc1ee849b17ae) (w 0x1a7434482cd112a 0x2b419d40a988fa 0x33945d98748815b 0x2d7c51542839502)) (q (w 0x107e236816286ff 0x123a275cb4f0001 0x126c24c83e712ba 0x1ad42c083cf0b66) (w 0x17940fe870f0dfe 0x14044d1875e891f 0xdf421d82d106d6 0x6840d582c90eb2)))) (q (q (q (w 0x1a24379825d068e 0x11f407a82250cb2 0xa4c2f2874f0242 0x27c41ab87610002) (w 0x17c06c874b083e 0x1740b6863300ae 0x2924098874900fa 0xa0c3918c8f12aa)) (q (w 0xb46029874d0eae 0x318454089550e91 0xb463ab82d11952 0x2941a585eb150d) (w 0x42a025c4ef0096 0xd2c1b1875b0bd6 0xdf416482d50052 0x21fc13142d58eae))) (q (q (w 0x68412e86570d96 0x8943ab844505aa 0x98e029874d0002 0x15243a585eb1481) (w 0x10a216ac0530e9a 0x1d6c43f895f0bd6 0x1d34112844505aa 0x46c131875900a6)) (q (w 0x1d3c0b880d900c2 0x164000804b0282 0x1d5c540808b02de 0x1d2c66f875e8097) (w 0x1b3c25a80cb118a 0x27d43b0836b1686 0x1d3407a88c902ae 0x46c02987590e9e))))))) (q (q (q (q (q (q (w 0x98e3a4816f0282 0x98c2a387a30eb5 0x1d5422285eb0096 0x22c0b7811b0eae) (w 0x452025ca810e92 0x11f4616868907aa 0x5b403e80c306aa 0x111402580f902e2)) (q (w 0x1d543ab85eb0e8a 0x16745ed404b85a2 0x45610882ef13a2 0x1d4a131cbdd05dd) (w 0x14c08a826303a2 0x98e2f587d6822b 0x6740298b210ea5 0x14c4f1827685ab))) (q (q (w 0x3bc06b4363833a 0x107e457890101af 0x6dc27688810cdd 0x107c00482af102a) (w 0x109a20fc13d0696 0xf5440a849b8bce 0x15b420f84b11a12 0xa3c5fa85d50afe)) (q (w 0x2c841b189e303ea 0x263c4818bc91876 0x67408a805314fa 0x29fc457441f85aa) (w 0x166c20b847f057a 0x51414785d506e2 0x2c8413a81f512e2 0x263c4818bc91876)))) (q (q (q (w 0xd8c20f82d5033a 0x2dcc28d879285ab 0xb542ca8aa717b2 0x107c49a8b2e883f) (w 0x20ec5478c04883f 0x1cda28dc7d70e6e 0x1efc41d87d7180a 0x14c3c6459b951e)) (q (w 0x2e5c28b8bd88b6b 0x14c13b82510ba2 0x226220fc41f05aa 0x21045b1883b09e2) (w 0x17a4142451792ca 0x1d541f28834850b 0x17461b983bf06ea 0xb5616a893b083d))) (q (q (w 0x31a20fc5eb16ad 0x85c32a8d43094e 0x2a2c46881f9183a 0x20f42f1885b101e) (w 0x178654582750bd6 0x5bc5af802b0129 0x2e922f2c05302da 0x3b22f4c5e10396)) (q (w 0x214000805106ea 0xbb439689611616 0x129c3f58be905ee 0x10f4230846f1202) (w 0x1baa076c34b0fce 0x299c3f582e31256 0x1d3c51280e30002 0x19ac042832f00a2))))) (q (q (q (q (w 0xd941ea83ff0826 0x242c256872d181a 0x23441a580ed0c06 0x14c64e87e70bd2) (w 0xb62076c5e10396 0xbbc1b182d98802 0xb5414785350462 0x3b60e0805301da)) (q (w 0x8c607683ff0b91 0xec43f895f0c41 0x1e0418c87430236 0x280410b829301c6) (w 0x1ec43b088371a36 0x213440b88190fc6 0x129c21e83d500a6 0x7340c385e30826))) (q (q (w 0x172402980510bc2 0xee0e080ed0462 0xec29a888d140d 0x17242dd840f00a6) (w 0x172413881c101da 0x2dac0d6403b81da 0x35412c81650cae 0xc641478b110436)) (q (w 0x1d843a18a0101c6 0x213440b88190fc6 0x229c10b81f30bc6 0x61c2e484130812) (w 0x2e5c1ea85e1039a 0x14c11880510076 0x1d0a01dc1c101da 0x178c3f141658bc6)))) (q (q (q (w 0x303425841ad80a6 0x206466b8a53179e 0x172413888a7042e 0xee076803b0bc6) (w 0x3b401d85e31a71 0x1ccc4da8ad68077 0xec20f810312ca 0x206201dc1c100a6)) (q (w 0x178c42640ed8bc6 0x14c2f387e0839b 0x107e2f187608463 0x14c38988690d9d) (w 0x257c2f18c108bc3 0x10f404282010c7e 0x178434f82930236 0x222410b816503de))) (q (q (w 0x178c45b45e98076 0x12bc1a580850c72 0x5942f0869f0bd2 0xec44481ef042e) (w 0xb6449d45e98206 0xb6616a805304ee 0xb5413a83ff07d1 0x17a412585e105b2)) (q (w 0x2c9c0058cda85b3 0x14c281873315ae 0x9c411d45e1936a 0xb644b289b50bc2) (w 0x8ee2f481f900a6 0x216cc5e310a9 0x52c0b745e18afa 0x181e23089128bd3)))))) (q (q (q (q (q (w 0x1fb2304cbb90001 0x269c13146218bd6 0x2b4401d820100a6 0x431082250512) (w 0x14c4b28263136a 0xec100863f11de 0x98e0fc823b10de 0x2282144c9b50001)) (q (w 0x2ac410b890308c2 0x74c0cf8c268c43 0x18842cf85bb0962 0x140c437826304a2) (w 0x216a131c23b03f2 0x68c0a846218bc6 0x966167825b04b2 0x12c425688630b45))) (q (q (w 0x18e608185c907fe 0x18e402880e304b1 0x1d843fc88b70592 0x14c15485e31536) (w 0x7360b281cd035a 0x9661a285510a1d 0xec12c83090399 0x7bc10b828f0c42)) (q (w 0x23ac344888903ca 0x18fc32086450daa 0x9d411d803b0402 0x17820e6c2630b92) (w 0x9661b584b50ac2 0x98e0d680e3083d 0x2df220fc5eb1949 0x15460e68217010a)))) (q (q (q (w 0x15445ec82511561 0x253400045518b92 0x296c5548c6f12a2 0x364444873305de) (w 0x14c0b781710236 0x73403e823b0076 0x16ec281403b8aa2 0x59211dc2750caa)) (q (w 0x73411d8085042e 0x107a01dc03b0aa2 0x17ac661423b842e 0x40c399823b039a) (w 0x16e201dc5510076 0x14cc50080510d4e 0x118423b83ff081e 0x31c0e9843d08e6))) (q (q (w 0x31e0298d430432 0x73602883ff0c55 0x17a20e9c5eb1009 0xdd42ff4533943a) (w 0x20040e680e3059a 0x202c30382250356 0x15f42a380ed0002 0xad401d87e70d9e)) (q (w 0x14c3e880130566 0xaec1ff8a82839b 0x229416a45518566 0xabc15981cd01da) (w 0x2e9c16c40ed8ea2 0x85c0b280850a8e 0x73644481ad0076 0x1c74140833d15c9))))) (q (q (q (q (w 0xffc2a384ad0962 0x15840e680508ac3 0x736076803b00a6 0x280416a81dd01e1) (w 0xec09b81f907fe 0x3c607681cd11a2 0x83c00688911ae1 0x286c01d813701e2)) (q (w 0x7e40e680ed0cbe 0x280452584ac81e3 0xec0fc80f10a72 0x3c607681cd11a2) (w 0x7e40788363018d 0x197c01d81370002 0x1ed2063c1cd01da 0x197c2568c0d0cd6))) (q (q (w 0x3c609b84610d86 0xdcc0428d2d0d35 0xf541a582cd02ca 0x4de25684af0c06) (w 0x32840b2834b1809 0x281c22f840f18e2 0x15840288263026e 0x151c07881ad05b2)) (q (w 0x3b401d8053018e 0x1d7a076c5c9018f 0x20b209bc0c70bce 0x15ec32b816586d6) (w 0x14c028824b04b6 0x6b425a8896835b 0x42ce85471662 0xb540718ba50d2e)))) (q (q (q (w 0x31c461283d500a2 0x240454b8c2716da 0x11cc230846f08ee 0xec0ce8053087a) (w 0x286c0638231026e 0x333209bc0ed03f2 0x26ec48585d713fe 0x286c0638137095a)) (q (w 0x2052076c0ed03f2 0x31c07681378bce 0x6ac2a38b3081db 0x31c01d80ed0462) (w 0x31e063805304ee 0x1bf42ec8bfb00a1 0x2cc40fc80531a86 0x228c5be80850462))) (q (q (w 0x4dc06385c9140a 0x31c13a803b0a8e 0x3b6138841e818f 0x3b209bc0311449) (w 0x31c081803b0a76 0x73606380ec835b 0x11fc13a80d519f9 0xc54194800b00c6)) (q (w 0x7bc2ec859f15b2 0x4dc0e6819d0442 0x31c01d8103035a 0x2a3404a89fc826f) (w 0x7bc56c842b0626 0x24b411d840301da 0x17542ec8aa70b42 0x74c0fc8137035a)))))))) (q (q (q (q (q (q (q (w 0x40e01d80c70206 0x7e410b85eb0b35 0x14c0818051018e 0x31c076803b0a8e) (w 0x140a01dc0c712ca 0x844558854904a2 0x142063c03b0082 0x3b61ea83ff0dd6)) (q (w 0x31c13886171451 0x4de01d8c148207 0x31c09b8733083d 0x10f434b842e835b) (w 0x24442eb80e319ea 0xffc20785bb00a2 0x24020e6caa907aa 0x4942a08051130e))) (q (q (w 0x12c421e846119ea 0x296c0e68103095a 0x324c177819f1552 0x4dc4da82710002) (w 0x31c02981ad04ea 0x40e2a48040818f 0x1442063c0c70076 0x209bc1cf0612)) (q (w 0x15d400041ad9866 0x1041088888839b 0x54201dc0c70076 0x3252063c1a7035e) (w 0x1ec44ea85490cf2 0x92c51c8d6a835f 0x84410a81af04e2 0x73e12588be835f)))) (q (q (q (w 0x32d44c2822b10a9 0x2e2c00082470356 0x14428f803b0a8e 0x1ec3f041d38382) (w 0x74c3c387cf0fc6 0x309c1cb81cf051e 0x2e6c0b8800901b2 0x2f8c6b3834b0146)) (q (w 0x286c138824b1472 0x6bc020819d0482 0x73e01d8053020e 0x5340e78b2f04ed) (w 0x10920e9c053020e 0x151c4f741ef8076 0xd642d287db0246 0x113c4c481238076))) (q (q (w 0x14c0f787e30faa 0x30845ea422b8236 0x364211823180a6 0xa4c115807d02e2) (w 0x41c0d7804100a2 0x73c0e9821b00a6 0x9dc536803b029a 0x14c083814d039e)) (q (w 0x294c0a289e6835f 0xec44a41af835e 0x74e1ac8c04839f 0xec42c86db1069) (w 0x1d041ac89cf0457 0x24c048808f0cfe 0x211dc54900fa 0xc46854263976a))))) (q (q (q (q (w 0x1d2216cc4010f76 0x26fc3f9431582f6 0xec23e43298ff2 0x107e01d8a8686c7) (w 0x191a05bc1f3016d 0x109601d844b0a62 0x220a215ca3d0689 0x237a23ec7a1108a)) (q (w 0x85c4ad447f80a6 0x7e4437851f94b6 0xb541168b428a83 0x23342b6856f02de) (w 0x1f402982770a82 0x2b5c0188a848a83 0x14c59082ef0d3e 0x1504281456185aa))) (q (q (w 0x2c8429a82ef13c6 0xbbe029851f0ac2 0x147e01d8aab0845 0x147a29ac03b17cd) (w 0x2c8403e828f0436 0x7ec513451f8462 0x7ee01d8a47044a 0x147a2a0c0850369)) (q (w 0x290c087451f833a 0x72c12381a302a2 0x1cbc39e851f0e5a 0x21404380890e72) (w 0x8c410b81e500fa 0x1d228fc03b033a 0x151c2a0817101b2 0x674118851f00fa)))) (q (q (q (w 0x1d601d8053042e 0x5c408d80d903f5 0x30b2118c07d02de 0x1da43f187d708ae) (w 0x109c4e983c48a3f 0x2213c03b07e2 0x167400043898712 0x15b62b980008ac3)) (q (w 0x22b9c5770001 0x12fc00045758af6 0x15de2ad85a6897f 0x13122bdc8af0001) (w 0x156c11e44c58ab6 0xe562ad8394847b 0x215bc03b056d 0xec2db457d8b2a))) (q (q (w 0x166e01d85b08b2b 0x22cec03b0b65 0xe1c0004385870a 0xe4e2ad8392870f) (w 0x21c7c38f0001 0x15bc000438d871a 0x155e01d85568adf 0x172a2cfc03b0b9d)) (q (w 0xec19a45a18076 0xcee01d833a866b 0x22d3c03b0b99 0xec2ac4237846e) (w 0x16c64f880008ab3 0xf12261c55b0985 0x253c00043c58076 0x16de47e80008b67)))))) (q (q (q (q (q (w 0x226a2e4c90f0001 0xec21145cb8076 0x173652f80008847 0x22e7cac30001) (w 0x156c58545e39636 0x17a601d89528bcf 0x4820fec03b03f9 0xec07a41218076)) (q (w 0x10a601d842881eb 0x1e9a13ec03b04f9 0xec24e45eb8076 0x17fe4358000893b) (w 0x127a041c03b0105 0x218c000449f8076 0x18e652e80008c43 0x2b9a31fc55b14cd))) (q (q (w 0x156c4c346418ab6 0x17e62fc80008c8b 0x25d2328c55b15f5 0x4d400046578076) (w 0x19a65a88000826b 0x137200ec01d0001 0x2ba400044dd8076 0x19d62ad8b868ce3)) (q (w 0x1b6a26fc03b09bd 0xec2b846978076 0x1a6e56e80008ae3 0x2dda2ccc03b0b31) (w 0x2544000469f8076 0x1aa65d080008d4f 0x2359c55b178d 0x31e400046db98f6)))) (q (q (q (w 0x65601d81948dbf 0x237ecaa70001 0x332400047019602 0x1c5601d8a0a8e27) (w 0x2323c03b0c8d 0x324400047399686 0x197601d865c8e7f 0x1d2e01d8c890001)) (q (w 0x2178c2f10001 0x32dc00042fb85f6 0x19ee01d867a8ea7 0x220ac03b0829) (w 0x28dc000475d9a1a 0x1b0601d86c08efb 0x265a123c03b048d 0xec37647858076))) (q (q (w 0x1c2601d87088ddb 0x2b5a38bc03b0e2d 0xec38d478d8ab6 0x1b362ad86cc8e37) (w 0xea22c4c03b0b11 0xec3d743a98ab6 0x1e8e2ad8b888f27 0x23d3c8e50001)) (q (w 0xec24146fb8df6 0x1ea601d87c48907 0x1f2a3d7cd3b0001 0x16f400047b58076) (w 0x19e01d80668b7b 0x15a23ddc55b1161 0x156c26945698ab6 0x8b6116800089a7))))) (q (q (q (q (w 0x23e1c03b1755 0xec32140318062 0x1a5601d86948c87 0x21b4c3690001) (w 0xec0ab47c5933a 0x1f1e5e0800082af 0x232231ac6350001 0x23e5c0010076)) (q (w 0x15ac00047df90f2 0xf2e01d83ca8ad7 0xf621bec55b06f9 0x319c00043d98ab6) (w 0x204658f80008feb 0x2409c88d0001 0x156c032482592c2 0xb16162800080cb))) (q (q (w 0x2832414c03b148d 0xec47848338ab6 0x1aae01d86aa907f 0x29ea424c03b1325) (w 0x156c57a48518076 0x209e01d882690af 0x2252c03b0949 0x156c349485d9592)) (q (w 0x217e2ad8afe8d27 0x2431cb250001 0x1a2a181c03b0606 0xec473468b8076) (w 0x169601d85a490d3 0x2435c03b1665 0x156c5b045ef8bde 0x21e65ef800090df)))) (q (q (q (w 0x20edc03b03b5 0x2efc00041ff83fe 0x223660080009113 0x244ac96f0001) (w 0xec5f848979876 0x43e01d810e9133 0x310a44dc03b1605 0x2bc400048a18076)) (q (w 0x22964e880009147 0x3202356c03b0d59 0xec5f948a78076 0x207e01d881e915f) (w 0x1ea31dc63b0001 0xec2b3407b8076 0x156c2b145678ab6 0xf601d803c8ac7))) (q (q (w 0x22cbc5970001 0xfec000463d8c7a 0x161e01d858687f7 0x321a2f9c03b0be5) (w 0x18b400048b18076 0x227601d889c8c5b 0x233bc6770001 0x359400043ed87da)) (q (w 0x22fe01d8c68917b 0x2085c03b0215 0x156c2d1433d867a 0xcae19580008ab7) (w 0x23b2054c03b0151 0xec05645a38076 0x2b64c680008077 0x2462c9570001))))))) (q (q (q (w 0x31fc685400185b2 0x232647580f485b3 0xe5246fc97b115d 0x15e442044a98952) (w 0x81e34d82068af3 0x86c1718acf0f31 0xd8c21183590d12 0x3643c480150d22)) (q (w 0x5b403e80911212 0x14c509816f19c2 0x7f4387469b8a92 0x113c233836291cb) (w 0x14c590878c88cf 0x46c23388f317ba 0x1524348894504c2 0x1a6c09e8a130282))) (q (w 0x19c4389819a91cf 0x239c1358193118a 0x152434d813d0282 0x16bc5c0426b9426) (w 0x1a6c09e814104d6 0x26b9426 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8302003213752079622258),(3,12081004679),(6,12081004683),(8,12081004691),(10,657604719695413264),(14,9187577556224219463794),(20,7674741834561635860620),(24,121510666362994),(26,118211594215559),(28,84628054184646193696653329),(29,871610736541923761314897461318),(30,123314123386406113793802265),(32,1425454),(33,13356284967166818476130),(36,14026924169),(37,67707778701016043375304728),(39,117570471080877648846643206),(40,14362787926),(41,183),(42,129660024460957366941220875),(50,7490220367124035100787),(51,542278793642921171429886263318),(52,123709487775768),(53,9777116656828877479946),(56,68725986557981),(58,11610218511),(59,990904629574475924),(60,8117486221324723585168),(61,37783396353369353014902818),(63,12618117929805699014681),(65,940939013525403965817992208413),(78,707149813825806479),(79,537329150581973754093730144399),(80,100953940049995807582715918),(84,2089335806503787954629580826001414),(86,139104060088434),(88,13097638680886774136866),(89,68010047157495888950247560),(91,8117522254520862875800),(99,2089335797133432116889645822042122),(100,126034796605192810220724249),(101,1859759),(104,99516339609744),(105,563016481593188412),(107,63173790476715710720655495),(118,846826250805483333048840445974),(120,9335174026811965923522),(122,420),(123,9150593984536695742522),(125,129205167079563),(129,1925166),(133,58829979648070),(135,481917599077490714),(138,16980074671),(142,1585335794821455904),(143,1139547610359202005),(144,432),(145,450637982951428820805578006542),(147,122407096840672632358789126),(153,118211594100825),(154,990912325082046578),(155,1630361895557357579),(156,1504258906900848654),(157,120409073991837),(163,128657558823059),(168,2028404386284037923462673126735878),(171,50583642456090),(173,66800826086393288456257672),(178,1932160244524965910),(180,86321931640974),(193,80273610948643),(196,203417369329699),(198,9298140883638609731611),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,53332488618016),(203,14905419600110310195234),(204,873793445264703622),(205,873797843311214726),(207,13087703212),(210,20771641895412268587960340550068264994),(214,9298276030114096889970),(215,9298172440726066143257),(216,921139219441970303187357958226),(217,91284746525816695866867752),(218,8486322008206566809616),(219,100067236438150),(220,4612231017210392829981),(223,123709017759847),(230,134155586650226),(231,56630755123222),(233,463918594066341905),(236,1892398),(237,6510313504),(238,102266259734699),(239,1053937981860438154),(240,1053944578930204810),(241,1053944579064422538),(244,1414190210337841178),(246,1558366973212639306),(247,47832447205401),(248,123157383094368),(251,14362001441),(253,34758794277445106273533967),(254,413),(255,1139547607003398258),(259,7158178969947227603058),(260,309521584070553912365539541018),(263,15101264077),(272,139104597401773),(276,11289920813158069854226),(277,9150639022727563444238),(278,124255217016946),(279,4464634536726975152160),(280,517946396431998991),(281,12550791307),(282,1950117466483318798),(283,102816350888050),(284,837769598330101906),(285,136351187067000),(286,819754100241612915),(287,1135035763991093344),(289,1116978477884399644),(290,1040400240580452369),(291,3154460710),(292,65289816381322892860866696),(299,13651694059682874056754),(300,97863179329587),(303,100953829153288755230457870),(304,102814740168732),(305,1035946121862733938),(306,1540279456911474758),(307,11142842306008380203046),(308,12618009843415447429145),(309,14429937839),(310,4612167956917790179357),(313,470970902724739800522338860973214102921222),(317,544988887400505424),(318,424),(320,8486515705333084250312),(321,968360241749172248),(322,12987052816778656350240),(324,139104932937842),(326,102816283836569),(337,117270416639030957860732957),(347,1585320401323098144),(348,14794739153262386675778),(354,70730462473201303583596658),(360,8265127751547974066200),(361,9335110970918752026818),(362,16980295867),(364,1013430325701976209),(366,117661167575174),(367,136904633884774),(369,1504261105521393678),(375,1139509665663934479),(376,1049459124130234482),(377,1558296054712582170),(380,68727262240860),(381,986406529921523826),(383,118207634554904),(385,76170591758953643703681120),(390,1558296054712647706),(392,1053963273782313099),(394,45944568216195854193926161),(395,1053962723422060682),(397,12765628834750780629021),(400,307042076882487431396084695084),(402,563008783400960014),(404,1135035761440858170),(405,76473745582602679091675250),(409,1558296054712647754),(410,1585320401323032608),(411,14563418204),(412,1058469622188753101),(413,1585320401323098192),(414,8302030246898474434674),(417,183623811153990),(418,183623811153934),(419,183623811121166),(420,183623408467982),(424,13356005722548236771419),(429,563008781253206033),(433,428),(435,15034097808),(436,990912328974811250),(440,1008927827197239452),(441,1540279456911376406),(444,2332724718724998253256490438705158),(445,111829881547431942942285874),(446,1044962120431878259),(447,7896026205001734037643),(448,12470512453668838203410),(449,129207382007947),(450,118211795902578),(451,120410819158130),(452,120410953375858),(454,118211661160562),(455,120410684416114),(456,121510397894811),(457,963886882650996851),(458,981901281160478835),(467,563003285842821152),(468,9150688560678224183411),(470,139102986641621),(473,6641535016349532831884),(479,1540278906820018198),(480,1540279456911474710),(481,1558295504352788506),(482,53332488683552),(485,517964540790104090),(487,68727597850712),(492,70730241085215083955568755),(497,122408203798455938494070850),(500,9335174021313803542680),(502,9335174021313870708850),(503,12765664862997775466522),(509,968391028141899890),(518,1121515617918664857),(522,481918149437308975),(525,544992186270482457),(527,852048),(529,3691397142),(530,68727262109773),(531,1139477232688037913),(532,416),(533,55497297290311987246705499096362401806),(534,12765664871794137030682),(535,1139534415615557660),(536,12550643862),(550,122407429003680743806222365),(552,206716307144792),(553,119305401213043),(554,297140974714950986839901093940),(557,2515266406971510306941989988876316),(563,563008783400542234),(565,3473533),(574,569483249037360864517907693574),(575,13873068562595370434614),(576,1135030266232520860),(577,871585959134110364018242494496),(580,12987070831177366765585),(581,12618090910408166268998),(582,1585333595798052896),(583,309521584070576433661741383713),(584,1012735900393173226457181380626),(585,1504258906229702670),(587,1013378643756212317),(589,8121122904),(590,32438948806682),(591,4612172457219889520669),(592,183624683593798),(593,12323397936965328486480),(594,76170222544830296958304288),(596,8302016733896340799603),(597,104580385368306145383096346),(601,55497419007054343473973257905394745414),(604,194620672491619),(605,194621209362531),(606,194621209395299),(607,129208120270962),(608,15705358563),(609,15436898419),(610,15705333875),(617,9335169517711760007283),(618,145657470238023674397888280710453490106374),(620,1013428127685329041),(621,13208337187767973240879),(622,53332220182560),(623,414381198463688733),(625,127008090284167),(627,13208413755560050876503),(628,139103926231197),(629,1017933926738837618),(634,1139534415481290905),(635,12550611089),(638,9150593984536293769305),(639,36271648796553706417479720),(641,16980541674),(642,12765561280206010277917),(644,12987070831177367224352),(645,199027308986435),(649,68726658236496),(651,614087780985137541250898649135),(653,69521499588920502886522927),(655,9298167919532172836918),(657,8670992152169519997106),(662,100954603745421208274419759),(665,981886983818297482),(666,10133889074),(667,1914089222441812010),(670,183624952004622),(672,8486322008206566809615),(680,1121522766153703619),(681,1013430876666085521),(682,102266662166586),(683,24696946768),(684,24696914000),(685,75263934301257564599484531),(686,1139534415279964305),(688,139104664068210),(689,1666451723256750181),(691,70730646931578211273465906),(692,69521278376613707965841523),(693,7158178958401281769586),(694,134155586912370),(695,134704335839346),(696,517972787932479526),(697,134154512908402),(698,1099002567986659442),(699,1117027411990839411),(700,9150593986731289845789),(701,7158178972145177116786),(702,139104933027954),(705,1117010915222438008),(706,188030850195478),(707,1393953121746632990587090987503092396695109638),(708,2329664114094884505091516547099688827202001722914122252317),(711,13724918087124272185396),(712,13724936101522781667380),(713,13355929156955450859567),(714,206716307046488),(715,9187451444438664429682),(716,63779392733266),(717,1693419988130267224),(718,206716307144808),(719,1711436585126035516),(720,1711436585663037500),(721,335),(722,56630687440910),(723,1711436585662906428),(724,103369872980071943854538774),(725,1135043461982658740),(727,7158178969948368552070),(728,986406529451376754),(729,1017928977057505394),(730,136351120031888),(731,1017933926604423282),(732,9335065932722649645114),(734,1139528917520367730),(737,916177787583101432530488442964),(740,9298276030116244635762),(741,3579064711052293357600),(742,139103322153074),(743,9187491979034468393074),(744,846825948315481241548315213846),(750,1121520015293784209),(751,66528238952536),(752,124258908258418),(753,76171477279255118197964914),(754,963865988104913040),(755,8043753311868605218931),(756,1013422079767593006),(757,58830046847058),(758,14351864145614343323654),(759,1121520566325100658),(760,14315123789751604543522),(761,30225580726326076767387662),(762,15089733908562725388294),(763,15089887040847405711394),(764,986399381619105906),(765,3948040130969437732893),(766,3481969),(767,124259646742642),(768,3547451),(769,1121520017038917777),(771,139103322202307),(772,70730462468694405824397426),(773,14647165183078376472610),(774,4612231007314721300560),(775,3350797),(776,100953939833753197487767566),(777,3514641),(779,139103322177693),(781,3318037),(784,986407080079966322),(785,3514649),(786,9150625516332097519782),(789,14497112150),(790,69823841890960828628648050),(791,3187043),(792,3186983),(793,11745312907),(794,118761685409906),(795,13624287371),(796,76473745555581632492617842),(797,616563962963247941515067539570),(798,986407080079573106),(799,8117553798412569755763),(800,1135044009322422387),(801,463901001343385614),(802,981902930294153331),(803,68727262249052),(804,3186995),(805,9298276025712023183453),(806,3285347),(807,202317388120161),(808,8670983144970533838963),(809,563016481593065532),(810,1139534415279792280),(811,517970588104065111),(812,3547447),(813,16617195862012337758505627821839409158),(814,32989308665882),(815,1139547610023477393),(816,12765583798203610259485),(817,4612095886679368613917),(818,10335928343),(819,80273610948709),(820,68312389450507019835555954),(821,119311240405195),(822,14942313105852063088706),(823,1035908187906162790),(824,1121520564580032626),(825,702641815480746012),(826,121510196109427),(827,559615094378535485497832259698),(828,8389484561),(829,7708172341677700124820318760296474),(830,486445940870938656),(831,1116972981198831736),(832,118211593576471),(835,1630371791766306907),(836,3514703),(837,9297861653862831292448),(838,3187027),(840,1053922586415644778),(841,981904029939548275),(842,74961665939320318536138784),(843,58829979648014),(844,107212048482320),(846,3514711),(847,24696913937),(849,3383643),(850,118210050629785),(851,1139547610090455154),(852,1098984973653106802),(853,59380809293866),(854,481918149437284378),(855,1504261105521123345),(856,8389484624),(857,9297807598024261525520),(862,1058466323049701515),(863,15906717905),(864,436899197002973213),(865,139103322202320),(866,222109000089699),(869,3514715),(870,1135033558055673944),(871,102266796662930),(873,14698127510),(874,3416427),(875,3481963),(876,309521584144417456451582492706),(877,986407080079450226),(878,1360143716006092842),(879,1099002568590942322),(882,1693419988130259032),(883,2515308503280075497729613917339700),(884,1693419988130209817),(885,12618090910408166268950),(886,56628540203022),(887,9150292205975515480184),(888,1032518465439183130984138104887),(889,3449203),(890,12765664863547799822362),(893,9298172441276762521714),(894,139104932954226),(896,1139534962686836850),(897,13208332681419566800943),(898,8486470633048497086598),(899,202318260568105),(900,32989308600346),(901,12618090917005437362198),(902,11585118278274758623261),(904,1612355193965133894),(905,138555109695602),(906,1693419988130127897),(907,106394622395774242019573792),(908,1228939),(909,517946946456313882),(910,126458670014677),(911,123708816728209),(912,8486466127797655748697),(915,193520556802080),(916,9150548933144977547322),(921,139104932937909),(924,8338874179505261527154),(927,986406527370879090),(932,684627416971264024),(933,53801811172330366824841242),(937,986406526230118514),(942,139104932823154),(945,7932780074412939157537),(946,12081062060),(947,8264925057129149480993),(958,8338910223695174844530),(961,8121016408),(962,206716307021912),(964,819735405792378934),(966,842273197957398643),(968,309517956149306867213540851746),(969,851985),(970,968386083359498375),(971,563003285641101341),(972,981864992377716826),(974,123157382692910),(975,856725237389530740534217719834),(977,1139547060938580083),(979,581901340000777810078749704306),(980,8121024600),(981,963870386151424146),(982,1035946675981140177),(983,5132063717807089358354240066732146),(984,138550546104444),(986,14020088505352482938909),(988,103371644061172647422779414),(989,981902925864427635),(990,819741454247182390),(992,76473745668182069678317762),(993,3579082722150455705617),(994,69823546729544850863652978),(995,107214867447922),(996,9150404798711757217846),(997,563012631691485213),(1001,123314123386405015691821122),(1007,9187537010630480781426),(1012,9298167937122211668057),(1018,981902378591944818),(1032,1139547610090717298),(1033,16376160370),(1038,12550643847),(1039,871584749544235018415329902624),(1042,1139547610493419634),(1043,871585958027008451779867836448),(1044,517946396431958042),(1046,1932092624492707862),(1049,9335169496821173428339),(1055,58830449360938),(1060,481941791085092944),(1064,66194370657973198062354454),(1067,8744810645413869043827),(1070,56524034345510701504708722),(1071,76473598008652290116305011),(1073,8523418199580178825330),(1074,183624952004678),(1075,121510599205058),(1076,63779392602162),(1077,14020088509751536082989),(1078,1117019166458323040),(1079,8080637785666051260531),(1080,3449209),(1081,62871522002217068389302406),(1082,2170465435547780508135207559380998),(1083,977399330331181209),(1084,1139547605325471858),(1085,1261591),(1086,12765583798204147130397),(1087,1558304301117038618),(1088,8121016400),(1089,247615514018863101733507317766),(1090,6510280736),(1091,9335065932723790733506),(1092,71032509456158976296632434),(1093,13356005718149116157999),(1094,995413728706117746),(1095,15101239504),(1096,12081004715),(1097,3481959),(1098,139102986346610),(1099,12550619250),(1100,544992185599787022),(1101,1711436585663029340),(1102,563008783401017429),(1103,8486340029207381065789),(1104,463903200903553035),(1105,139102516387954),(1106,102816485294194),(1107,247607957346974727824092749850),(1108,1139544861915750605),(1109,1040450275608043655),(1110,1360145915297783822),(1111,8634085085595334041626),(1112,53332219731985),(1113,138555110105300),(1114,4237642543515028428393852107909265964690407458),(1115,1135035763588563019),(1116,118211527385238),(1117,1040450275608019079),(1118,986406525491798130),(1119,544988887064903712),(1120,139104596893867),(1121,1013430877135847578),(1122,139103925870706),(1123,284754017687187866719820685337),(1124,311),(1125,1932092074401251350),(1126,14429659278),(1127,14429667481),(1128,1139547610023592130),(1129,84672663699510),(1130,4612167953619322380314),(1131,7674746338161263214731),(1132,6715272446999947296814),(1133,14831853656),(1134,226507516346456),(1135,623992510225402329864874975258),(1136,3514721),(1137,3481935),(1138,381),(1141,3449143),(1145,1134987379708313724),(1146,1008886590141939808),(1147,837749804301860922),(1148,837755852756664378),(1149,129205166882955),(1152,1139534415615557826),(1153,16980345005),(1155,3481903),(1156,14429937811),(1157,15101296841),(1160,139104597319899),(1161,14765744323),(1162,9298140877039728304144),(1163,202318528970829),(1164,76472860111866094232944834),(1165,3449175),(1166,3383639),(1167,1053969317941829770),(1168,563016481593196636),(1169,12550815901),(1171,3547439),(1172,120410617782426),(1174,1139532216458084546),(1175,9150593984536427307062),(1176,9335151509363584729282),(1177,3416445),(1179,193520556769312),(1180,14315123807345938333762),(1181,12550766745),(1182,10537345171),(1183,12550611091),(1184,120409073827982),(1186,102814740168794),(1187,102816082477195),(1188,14430003350),(1194,14698602643),(1196,3383631),(1198,309521583849251543470790049826),(1199,3416411),(1203,8486484121853924925523),(1204,9298212978622351540266),(1205,1612355193964904486),(1206,1117016417008984216),(1209,8634112177563386011744),(1211,8302030247998388715677),(1212,99516339667084),(1213,1135030266030686301),(1214,16913375441),(1215,94905289007684416478355482),(1217,1657391190238830609),(1218,8486484158686758821927),(1220,100067638165520),(1221,2028466291749552949036331521163270),(1223,1532061),(1224,1396146124410445865),(1231,1053921483749416976),(1233,13651153631026661179442),(1234,1008926723457204320),(1236,911161652310393251678770331682),(1237,9335151502766045298844),(1238,111829918476942290041921591),(1240,120960977617083),(1241,12765561280205473407005),(1243,13208332681418425950255),(1245,123709823754385),(1246,1396179110363324454),(1247,8389484641),(1248,84672664125494),(1249,1666466560019808306),(1250,8486511163792654278743),(1251,14497276099),(1252,13651108582383788974135),(1253,9298167939323382210648),(1255,15705268371),(1258,98967590404112),(1260,29922832695026112912244742),(1261,995412625906122888),(1262,126455918223462),(1263,8634040080387332194393),(1264,166029410222097),(1266,136904298914000),(1267,14698438810),(1269,10335953035),(1270,1711436585058926652),(1273,202318528995408),(1274,3449191),(1275,8302030249098034733250),(1276,995413729243398294),(1277,1585320401322639377),(1279,1013429227600052418),(1280,1121520016837673154),(1281,9335065930524633211074),(1282,1139534413803233425),(1283,1013431426891710658),(1284,123708816728212),(1287,136904768684149),(1288,1121530463070650568),(1289,14429839495),(1290,11543978119),(1291,139104060383445),(1292,1396198905330753591),(1293,12148129936),(1295,1013429227600052344),(1296,9335110970919087694018),(1297,9298212941231439978587),(1300,98967590502428),(1301,86321730297995),(1302,1504258906900848714),(1303,123709823754443),(1304,680124364347875382),(1305,1121520016703504534),(1306,1053963273782313164),(1308,14698373298),(1309,1630371791766306890),(1311,1013429226861772953),(1313,1163291),(1314,15680200893645053157423),(1316,14698127502),(1318,111829881506892948957519927),(1319,221199),(1320,873797295770296466),(1321,14698430651),(1322,1121515618656944322),(1323,1062978719843696715),(1324,16979501165),(1325,102266662387770),(1328,12987070831177098764368),(1330,9335110970919087521945),(1332,1261583),(1333,9298212975316300472413),(1334,2039979),(1335,1135035764394033254),(1336,120409074057386),(1337,5608458770086332391440),(1338,120956816359563),(1339,120957890175124),(1340,1013431425616593053),(1344,14429593735),(1345,1035946675981140168),(1348,129665780637790831972638742),(1351,15033565265),(1352,15101296721),(1353,1228827),(1354,66526963793945),(1356,623992510225402346361575964719),(1357,183623139598350),(1358,120410617757883),(1360,13651730146204790308914),(1361,37783396502000237560561704),(1362,12618009843414642122777),(1364,100067639132214),(1366,11745280135),(1367,139104932823221),(1369,1117015860943978528),(1370,2028466291749516060051783729364998),(1371,139102986576077),(1372,981886983818403975),(1373,981904030141407378),(1375,1228815),(1378,95667579125894),(1379,1666466560019808338),(1381,120960977551547),(1382,12550643854),(1384,221207),(1385,139103993299149),(1386,1630361895557619754),(1389,842273196279382070),(1391,3039579),(1392,102814673133707),(1393,118211594018951),(1397,118761684885575),(1398,9150598488137263153296),(1399,11745304711),(1401,118761685926041),(1403,1139532215182966941),(1404,10066550799),(1406,8080376546100734115868),(1410,8634062595088545005674),(1411,1053962719596781674),(1412,16979337304),(1414,14429659151),(1415,1053945129088696492),(1417,127005807689782),(1419,6369300612288459218998474782474287),(1420,11543978038),(1422,12619077197077225750535),(1424,1474731),(1425,1049465171511795922),(1428,118207567044679),(1429,130307833028751),(1430,1630361895557636173),(1434,8264843959346414444571),(1435,15101263953),(1436,13020651674),(1437,238047421874190),(1438,112160656171146),(1439,8265109701964690702432),(1440,873796744135131270),(1442,1504325430508339214),(1443,62871669594184056575180936),(1444,120410684416142),(1445,139102919409821),(1446,1035946125889290374),(1449,100615448510550),(1450,1540287703315832914),(1452,14429569159),(1453,108203104088588605979025455),(1454,1360145915297783835),(1455,963870386017198219),(1457,8486511180284925698087),(1458,8264830478787793731680),(1459,11585118260682304167978),(1460,981868841540862042),(1463,6369256027706776000641441565368346),(1464,1013430877135847611),(1466,247607957310063223079140941863),(1468,194069171617862),(1469,14698094739),(1471,47153715432770366409023521),(1473,6715105786323058212893),(1474,1753174),(1478,873797845257437327),(1479,1013428676837523613),(1480,139103993290957),(1481,995415378779332754),(1482,103371643899063401802555474),(1484,1008891537675518010),(1485,963870386017124486),(1486,14497276039),(1487,6862891440531216744481),(1489,9150287705671201398812),(1492,8264979100320718872634),(1494,282281160255261575416230772770),(1495,1504261105521393734),(1496,1053921484755820559),(1497,14429692051),(1499,96217066496016),(1501,968374534997622918),(1502,16711516295),(1505,54407454853935372958834831),(1506,1135026963334570077),(1509,6774587281134563412350251209130054),(1510,8633733831765856927850),(1512,102816485294234),(1513,247615514129579597174290006026),(1515,247615514129579596624601300998),(1516,139104597393580),(1520,1135028616763613340),(1521,1135030815786868892),(1522,15100223569),(1524,1013426478418247825),(1525,1013428126678753425),(1526,7969898747490334834833),(1527,1896078671618916402),(1530,16644907233),(1531,13355929156955920621615),(1532,13208413748961638539311),(1534,9150422813659485626426),(1535,9150548930945954291766),(1537,74959009283906837427200087),(1539,1117015867252736089),(1540,84122774093878),(1541,6641535016349532831889),(1542,14295900304),(1544,104581381609640741120475162),(1545,972895727415115923),(1546,1417262),(1547,8634085150470546735193),(1549,16644472984),(1550,136904902541418),(1551,9298167934925336166493),(1552,100067638911030),(1553,1013430325702008986),(1554,1013428127618662594),(1555,8301989711202286420140),(1556,10268844167),(1557,886440030163260558108099764314),(1558,6510313560),(1559,202318260527184),(1560,130307833036971),(1562,226507516338264),(1563,13208386729564038815782),(1566,139104597393589),(1567,1135033558256771143),(1568,118761685377159),(1570,11437373171306787553299),(1571,15100256337),(1572,1504258906229186574),(1573,10537255051),(1574,11745337483),(1575,11745280145),(1576,1612355193965043750),(1577,8634112156672665083962),(1578,1135030266232520905),(1580,1117021365884239977),(1581,563008783468159035),(1582,136351522848888),(1583,194072191787088),(1584,14698029195),(1585,14698274955),(1586,15705358383),(1591,15235186860),(1592,123709555286161),(1594,9150404784419448447030),(1595,837765748294303802),(1598,1013424278791012509),(1601,103367622207080622914215958),(1602,84672664182919),(1605,1612345298024849446),(1606,1396179110363324438),(1607,14698127495),(1609,98967590469656),(1610,128654941454442),(1612,968380584526274698),(1613,1008926170479853643),(1614,8633913996085943459883),(1616,1121520016233693378),(1617,67707889381477186628796509),(1618,123157383315552),(1619,47153494062834282639663137),(1620,702645114417979425),(1622,623996741465771012956850684001),(1624,126455918198886),(1626,9150620988537844391975),(1634,8634112112688173015079),(1635,13356005718149585920047),(1638,9150688561780017922200),(1641,96217603448967),(1642,122408351372412926619615298),(1643,13020651677),(1644,15906685155),(1646,1360145915297783825),(1648,11745312913),(1650,10537279627),(1652,8633783371911648034922),(1654,1013428676434567313),(1655,1013416579323601041),(1658,119858848432218),(1660,9150422813660022513722),(1661,64684246752438998931751055),(1665,111230326025554214737682522),(1668,1013424279059447961),(1669,1013430875457790097),(1672,4422095188154644224748008728879250),(1673,16980345013),(1674,6641602571443454615585),(1675,1360143716006092817),(1677,1121520016233611421),(1681,9298122867041077305433),(1682,981863889644150799),(1683,11142815284410213326886),(1684,68725987041368),(1685,76170370100764090078830625),(1687,12550750365),(1695,8265123232005697019962),(1697,15906226320),(1702,7896044216647773003834),(1705,8264848490437457002592),(1706,118209782104209),(1708,6641535016349532831883),(1709,12323438469908307566606),(1710,8043618171440365453455),(1715,9150598488137800417432),(1719,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576113 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5a34dc95f0851 0x2eec3c448e78712 0xa7c33d828691d3 0x1c6a143c125089e) (w 0x894211467b853e 0x9f425b853691db 0x20ac1ef88348a6f 0x23c635587ea91df)) (q (w 0x30da47ec6ab0fb9 0x2d6c3e648ff89e2 0xf12482c7f30fe2 0x2a046a9490d887a) (w 0x249644287ec921f 0x126a495c225021d 0x250e2b989358afe 0x22c43de8a810e55))) (q (q (w 0xf121b8c7d706e2 0x4c43b4894b82ee 0x10143eb874d06e2 0xdc61ea843d07fa) (w 0xf5421e8c2d0fad 0x253e1e787e2929b 0xffc23989518fc2 0x1f44163894d07aa)) (q (w 0xdc433a83cd0756 0x25321b8c675079a 0x1f340dc87e30d86 0x1f5409881450ed2) (w 0x46c1b880510796 0x1f843e88867087a 0x221c51f8d1086e3 0xcdc3eb846108e6)))) (q (q (q (w 0x10f43e883710176 0x1da43e681b90fc6 0xf2a19bc43d0fc2 0x234c3a643ab824a) (w 0x221c3eb83c502ee 0x1f8419b81b90fc6 0xed41ea843d0fa2 0x1f5a19bc7cd0ed2)) (q (w 0x101c1ff874d1296 0xf5421e83371297 0x10f44a543378ed2 0x24324a5c76907aa) (w 0x1f4444387d707aa 0x1d3427b872a921b 0x1f5c486817702f2 0x1e5a486c7d1110e))) (q (q (w 0x24344a7494d82ee 0x1da41ea894b0fc2 0x252e1ea8884921b 0x1cac5408adb119d) (w 0x252c0bb81790e9a 0x26ec395494f8ed2 0x1a5c3ee495382ea 0x1f541a5878911f6)) (q (w 0x2dc4257890900fa 0x1a5e3e88adb02de 0x23ee07f87bb02e1 0x1f5c3e8869716e2) (w 0xcdc34bc90d129e 0x243622987e0866f 0x12bc4868a030fc5 0x24363e8833707fe))))) (q (q (q (q (w 0x252a1d6c3ad058d 0x1da448687d702ee 0x255e22b81b8929f 0x2c624adc2171631) (w 0x1f8c19b85d90a7e 0x21dc20387e112ae 0x24343eb894f0e9a 0x1da43e886970f9a)) (q (w 0x2dec6308788866f 0x5e43a6872b1852 0x252c34bc1770a7f 0x21de3b484450faa) (w 0x1da41ea86970789 0xb543e6490d90ee 0x21dc48687d50756 0x21de19b80510ed2))) (q (q (w 0x1e1c3ec865b0e99 0x1e7a32dc0510046 0x11241f7865b14ca 0xb543e683ab024a) (w 0x1a7436586eb0916 0xf543e887d506c6 0x1f5c19b80510ed2 0xe9431f444990ee)) (q (w 0x217c488463f8866 0x112423087d10cb7 0x18fa224c8770fae 0x1f44500845f145e) (w 0xd8c34e86eb0faa 0x1e7e19b805107aa 0x1f5c4a6853f0f2d 0xf5437587d50f3e)))) (q (q (q (w 0x1f8c1b1869d0ed2 0x14fe19b80510892 0x10228fc3d50a3d 0x2dbc3c4879f8126) (w 0x2dc402d811b027e 0x19443e8817102da 0x21de090860108be 0x113c486ca930795)) (q (w 0x147c50088770faa 0x1da43e8853f01b2 0xcdc02884490fc6 0xcdc1e787e0866f) (w 0xcde1ea84490fc6 0x1f4414f8a530f99 0x28fc55b8c7c8a3f 0xcdc3e8841114f2))) (q (q (w 0xccc22382b88a7f 0x2ac07485870c3a 0x1bac24589a30046 0x1f3c3c387d906ea) (w 0xc642008051020e 0xd8c365869d147e 0x13e42ef80f50de6 0x14fc3f18c750b36)) (q (w 0x1f441ea81fd0dfe 0xe4a055c4130fc2 0x4c421a815f0172 0xc9c19880ab0faa) (w 0x28fc2058a7918fa 0xcdc3e884010822 0xb1c19881628157 0x2e41d781608173)))))) (q (q (q (q (q (w 0x4c4231890b095e 0x46c4c583ee81d3 0xf0401180dd02c2 0xdd434e86cb04ca) (w 0xfdc1d7805106c6 0xf543c387d9072e 0x2ac07487d50e9a 0x3d2011c3370fa2)) (q (w 0x37637580ab9236 0xc9e06c80ff00a2 0x107c3ed84ef06f9 0xbc3dd80510cae) (w 0x12bc1a58171005a 0x3a43ea87bd064e 0x2e41ea83370fa2 0x1f4448584af0046))) (q (q (w 0x346c4a84023866e 0x1f44011886708ee 0xf42011c33707aa 0x3cc3e8886705da) (w 0x276c02488cc8173 0x1f4407980b9058e 0x5dc3eb4327865a 0x1f4457b89010ed2)) (q (w 0x2ecc67287888667 0x2a543f043939502 0x5ec3958c2104e2 0x1bfc23f43f7887a) (w 0x2aa446281fd0a8e 0x85c6388449110e 0x1da40ba872b0cbe 0xccc1fb87d708ee)))) (q (q (q (w 0x48a199c7d10e9a 0x49410887b300ea 0x118413787d51552 0x256c39581790fae) (w 0xccc21e82d50f9a 0x11cc612412380a2 0x1cac19381790fae 0xccc3e8812312b6)) (q (w 0x101445d87bc8247 0x14446987db01e6 0x1f841ae827b1102 0x2bdc199843d04ea) (w 0x1da423b87d70fa2 0x33c3c443278246 0x30221fbca2b17da 0x1f4457b83f719ca))) (q (q (w 0x3bc0ac8bec87ef 0x1f4457b83f7190a 0x3214046815a87ef 0x2940378c0882b7) (w 0x22c4e0406f82d6 0x219c0ad87bd00de 0x1f4457b804707ee 0x48c3b483270e56)) (q (w 0x344c61040478666 0x45c60d406f808e 0x175c50485bb04a2 0x240c58c4123895a) (w 0x48c3eb415b8e9a 0x1cac023815b02f6 0xeb4256412380de 0x5ec0ad416b9216))))) (q (q (q (q (w 0x1f44091816b0fae 0x48e037872b008e 0x48c3b4817502b5 0x11e023806f0e56) (w 0x1be02386b10fc5 0x13c43ed85470fba 0x104c3f081fd11ba 0x12bc1ea874d0696)) (q (w 0x48e3b4820f12a6 0x1f5c0bb8b190e99 0x5e4395815b842e 0x48e3b481230fae) (w 0x1f44685815b0ed1 0x3084120807a82b7 0x180c1cb834b0fc2 0x5dc3eb8553095e))) (q (q (w 0x1f3c3c3815b0e9a 0x1da402387e30fa2 0x1f5c51f84ac82b7 0x1cac0ba81790e9a) (w 0x48c3b487d102b6 0x1f5c34b84808247 0x56e3b48123008e 0x30820b5c26f1841)) (q (w 0x8c018896d04e2 0x256c091845f041e 0xd2c03d432782b6 0x1e1c2428397111e) (w 0x48c02387e30f9e 0x3084120832702b6 0x6943ed407b8fc2 0x178c10187b50b4e)))) (q (q (q (w 0x7f44e789070e1e 0x1e1c0d787cd08d6 0x147c329838f0f9e 0x1e2402387e30fc2) (w 0xff4052807d011a 0x31c41b08b3d05fa 0x281c22e8c6105c2 0x48c21e87d100f6)) (q (w 0x256c3a6815b0ed2 0x9c410a87b3064e 0xcb41b2407b9842 0x5c4604814317c2) (w 0x1ec39581750e9a 0x1da4091804702de 0x6be58987da834b 0x12c41ea81cf08ce))) (q (q (w 0x46c0a187d5034a 0x5bc02880d91812 0x11c3f188cd02e2 0x1ec39581750e9a) (w 0xdca0d2c76902b6 0x2b1406c83c117a6 0x1f64001804d0122 0x16943ed404d8f0e)) (q (w 0x21fc3ee83278a8e 0x30240b6811b087a 0xd8c34e86cb009a 0xf5420087d500a2) (w 0x3424258831908be 0x1cac0ba874d0fa2 0x1da4091815b00f6 0x6ba026c1a500fa))))))) (q (q (q (q (q (q (w 0x1f84028806f1132 0x6941a5807d04ea 0x1cac0ba874d009a 0x234a037c76900f6) (w 0x1bc1da80f30166 0x134433804904de 0x1cac0ba874d034a 0x1da409187d100f6)) (q (w 0x2343c4404982b6 0x29dc58c404d8116 0xc940d7406f8092 0x8443d980851102) (w 0x1f5413a8b190fc2 0x11c3f1836708c6 0xd2c0b5872b0092 0x11d4684407b80de))) (q (q (w 0x312c02b815c8247 0x105a0adc049025a 0x276c13a83710062 0x1b4c0128c550232) (w 0x30243c4816d02e2 0x1ec091893d02b6 0x12402387d100de 0x183445d805080df)) (q (w 0x2a3c44087d70fb6 0x9d408b87e1095a 0x564067878902d6 0x11c3f1816d00de) (w 0x12460486d30faa 0x4b4089816c80f7 0x1be037804900f6 0x15ca03dc7d118f9)))) (q (q (q (w 0x1bc13b40cf8436 0x29e405b8aa88233 0x1f4408c840f0812 0x2e3a08cc06f0092) (w 0x56625881238c82 0x1443d980750b49 0x1cac23180310422 0x151c3ed85dd095a)) (q (w 0x46455487d102b2 0x283a0acc0470092 0x29e4499889b05ee 0x27cc25686e3087a) (w 0x19e43ee415b8696 0x1cac02387e302b2 0x4643e8804919da 0x262208cc06f04ee))) (q (q (w 0x1d3408c87d702f6 0x2ffc1e7411980de 0x12c453c84630c8a 0x11c3f187d1095a) (w 0x12413887e100de 0xf3a0acc0230232 0x5643eb815d87e2 0x11c3f182710fc2)) (q (w 0x56608c806f0e9a 0x301c0238d290fc5 0x12408c82710726 0x1bc3a6817b0e56) (w 0x274524416b8fae 0x5ac3ea409d8262 0x5ec395824f013a 0x1bc3a680490fae))))) (q (q (q (q (w 0x7143ee409d8232 0x249c0d985470c16 0x48431887db09f6 0x189c31487830f52) (w 0xe4c0c087b317fe 0x1e1c3ec8097042a 0x1254120806f029a 0x12408c82710fc2)) (q (w 0x1f44354406f813a 0x464128824b02b2 0x30945c9857282d7 0x1e4238816b184e) (w 0x93c504806f01a2 0x1243e8824b04a2 0x2740ac8119033a 0x1e60988c2280df))) (q (q (w 0x27402487d100de 0x2b34097809e8093 0x1f446768be9075e 0x1f8461a87da80df) (w 0x222c0ec409d83fa 0x27c30487d4813f 0x1b5c04e85470fba 0x8c3e887e308d6)) (q (w 0x2fa403788a30f9a 0x17746778bff05ea 0x1f44676802317d6 0xd2457c82f280df) (w 0xddc06c80e11106 0x2e5416681cf06da 0x1a243a687870fb2 0x1f6c1b186cb0d3a)))) (q (q (q (w 0x27e0288bff0a8e 0x1f8c04f8c5b0fb9 0xb8423187d508ee 0x1bc257843d1ace) (w 0x1f446778beb0bba 0x2b34046856a81a3 0x1b2c43f811b06fe 0x1f5404f87dd06c6)) (q (w 0x10f46b382e108c6 0x2fac2ee806f095e 0x8c06887cd19de 0x1972037c7d119da) (w 0x19242f682290252 0x163401b80cd0c2a 0x1e1c24d8111021a 0x7f430f80490f9e))) (q (q (w 0x3340864037829a 0xa6414e81970c36 0xf041b68377006e 0x1e1c3ec80dd0072) (w 0x7f430f814d0092 0x220201bc3630d3a 0x1f8401cc4af0696 0x2f5c1a4409f8fb6)) (q (w 0x1a740b88b5500fa 0xd8c06c80e10d12 0xb8402882cd039e 0x1e1c3ec8a7912ee) (w 0x1f541ea874d0fa2 0x27e2a387db013e 0x34604285490f65 0xd8c34483590c21)))))) (q (q (q (q (q (w 0x1bc39587d5013e 0x16a204fc7d101d2 0x3fc1b180510d3a 0x5c40b780d90f7a) (w 0x27c03e80850f66 0x27e037872b07aa 0x3fc0288bff006d 0x5c40b780d90f7a)) (q (w 0x1cac03e8acd0f9a 0x118c3ea87e100de 0x1d3425686170fc6 0x2ffc2a3809c806f) (w 0x2743228030813b 0xd2c1b186890c22 0x12b453c84630faa 0xde01b84b10fa2))) (q (q (w 0x1e2204ec3270c21 0x1ecc5778c4d02d2 0x274070c07d010a 0xdc34480b900a2) (w 0x118c1a587d506c6 0x1f4425684b114f2 0x1f6a01bc06f0e56 0xd8c2d2868904be)) (q (w 0xd2c07080790faa 0x1044200807b00a2 0x1cac3e88037013e 0x2ad41b9403780de) (w 0x2040b880d90782 0x1a2434e809d00fa 0x5c3c387d906c6 0xcc40b180510f7a)))) (q (q (q (w 0xffc50088670632 0xd2c037872b07aa 0x1e43ea80371a36 0x56c3ee40178fa2) (w 0x346c30b87e30a8e 0x1ee01b80170fa2 0x21242d280d10fb9 0x27403d87da813b)) (q (w 0x5c256803100a2 0x346c1a580790faa 0x1bc39587d1006e 0x8c30b8122802f) (w 0x1f4401b8d1b002e 0xde2318030802f 0x9dc2ec8539147d 0x1be23b84ad09d2))) (q (q (w 0x1ee3f68d3f0329 0x21a204ec0850dd9 0x15e43bf409f86ea 0x20aa05cc195117e) (w 0x9bc00640d1966a 0xf2c5688422801b 0x11c3a782250eaa 0x1faa070c98f00a6)) (q (w 0x46621180dd044a 0x46464683e10fd9 0x11c07181210cb2 0x7dc070805305aa) (w 0x38621e847708da 0x29401482fd0791 0x108c06c89f88053 0x2a044c788f7044a))))) (q (q (q (q (w 0x2ecc1ca847b19ca 0x23d2091c46d08f2 0x2d640b881298ec6 0x27e4571812882b3) (w 0xe5423d847702b2 0x48c23684791766 0x48e0708053008e 0x312c02b89791ab1)) (q (w 0x3845d98123025a 0x48e07c8b3e81c3 0x7dc1e58ad101b9 0x10f42ae83d513fe) (w 0x14d44a4412988e6 0xb5446385b882b7 0x14c023843d03ee 0x249c36e866e82d3))) (q (q (w 0x4842f485470382 0x16e41358b0f051e 0x11cc0ad821b044a 0x3c15d8009042e) (w 0x1dbc3a881690026 0x11c07081290576 0x38c08c412980a6 0xf544ff81f705aa)) (q (w 0x4a440087550aba 0x11cc2308053008e 0x1dcc0ba87548233 0x231c39641298e6a) (w 0x14c02381f705aa 0x1914612415b82ea 0x1cc4480815b02d3 0x4a4239843d02ea)))) (q (q (q (w 0x5a20adc0e108c2 0x3843b7846108e6 0x7ba0b4c15b085e 0x7dc16a876b044a) (w 0x11c0ad816902d7 0x56e070811900a6 0x7dc16a83ab0e9d 0x4a40ad80690e8a)) (q (w 0x1184070843d0232 0x14c21180468233 0x30b2094c76b044a 0x23c3b385f30212) (w 0x3e43b5817100fa 0x5dc3b687771212 0x50406c812882b7 0x19cc045816f02e2))) (q (q (w 0x14c0238a8102b6 0x10f40bb816b02ee 0x38408c8053008e 0x38c47687ec8253) (w 0x14c02381f705aa 0x23d20adc1190252 0x5a65408c6112aa 0x22bc0b5c5471699)) (q (w 0x23d40b6811b0186 0x5a44158a810246 0x1d9c0fd85f2834b 0x200c41c8053008e) (w 0x2e6406c8215035f 0x22c0b781710236 0x4a40ad8a81034a 0x4a60708119087a)))))))) (q (q (q (q (q (q (q (w 0x9c40adcc071859 0x4a402587571926 0x38408c843d042e 0x1d5c0ba87748253) (w 0x4a40d2cca90e6e 0x2d92070c0e10232 0x21bc0b6816f00be 0x46c068811996f6)) (q (w 0x2852094c2d50fda 0x24ac206883d0f46 0x3bc02287bf0492 0x2dec08c89a515de) (w 0x2014232892d08d2 0x11609482d50fda 0x1fb402283ab1055 0x38421e81f705aa))) (q (q (w 0x1163ba8053008e 0x5b44668ae31731 0x24ac41e411981e6 0x9bc652879d0f46) (w 0x46c33a811904ea 0x38402280f302da 0x28a2022c053008e 0x21d208cc9d502f2)) (q (w 0x1fbc3f981a30352 0x1614100821f044e 0x1f42118c8d04b6 0x5b40b780d901e6) (w 0x1a740908659124e 0x5e4396412986c6 0x5e439e41b38ed6 0x6cc112810f0ef6)))) (q (q (q (w 0x20cc02081290236 0x9bc08c82110f46 0x14c023804504ea 0x1e8c281404581c2) (w 0x4a62008af2808f 0xeac0ab81f706d6 0x33d45148a5b024a 0x9bc2bb8047087a)) (q (w 0x114230827508de 0x15dc023893b01c2 0x11bc070827504de 0x13142764045808a) (w 0x1b9452c867c808f 0x21c42a387db09e2 0x12421e82b70d72 0x2f43a941fb8fc2))) (q (q (w 0x2f633484eb045a 0x27fc3f0822f0fad 0x1f4402483d514aa 0x24a426086df0afe) (w 0x87e1c48437087a 0x1241aa8b790669 0x118465085c88453 0x188416482290fae)) (q (w 0x10f418082fb043e 0x10dc2d88929058e 0x13041c487d10b6e 0x2f41c489b0843f) (w 0x1e2435e821e8453 0x24a452a86db0f8a 0x13ac11b83890fa2 0x51405e422d817a))))) (q (q (q (q (w 0x13b40fd821e845f 0x1b6c01a803307aa 0x11843eb875305e2 0xe242ff822d0b92) (w 0x1e2439f86768067 0x2f427582370066 0x172a019c229045e 0x13043d387d706aa)) (q (w 0xf4c16482d705b6 0xcc1c487d10092 0x1b6c1ea83690602 0x4fc3c4403581fe) (w 0xda421b8063006a 0x15fc06740358712 0x10f402481da80c7 0xd43e889f70fae))) (q (q (w 0x2ec0a18788819f 0x1394260851d111a 0x33c36d86210c7a 0x2212019c033006a) (w 0x1f5c1ea80358092 0xe8c2cc40238046 0xd43eb40cf86de 0x7ee1ab84dc806b)) (q (w 0x37441b83cf1069 0x10f438b421f81c6 0x8b637980f48453 0x11145e286f10ed1) (w 0x10a41e5843d1752 0x1fb46a68924845f 0x93e53987368493 0x23da12fc64b1081)))) (q (q (q (w 0x1bd216bc13f0286 0x171443442f1889e 0x8941ba871b0796 0xbee47289ec85eb) (w 0x27aa180c5290a6d 0x232c1b143198282 0x77c0ce823c864f 0x2182196c2930522)) (q (w 0x8945f743318fd2 0x19bc47b84b701ea 0x11144fd43338d22 0x1f5c39587d50ed2) (w 0xd9e11289a286c3 0x2cea1b7c3950061 0xdc612381210a82 0x326a1b9c0e304b5))) (q (q (w 0x23c5a288f5139e 0x1a2403e80910126 0x210a048c83d06c6 0x19e464686cf0e02) (w 0x32c0b880d90176 0x32943f680530fae 0x85410888eb0e6e 0x20aa05dc83d01ea)) (q (w 0x454097814511be 0x24405d437f8236 0x2440b740bb86fe 0x10ac1a340918176) (w 0xdfe21e875c8177 0xaa402081cb107d 0x27221c9c7e5055a 0x8b611682ab055a)))))) (q (q (q (q (q (w 0xe5615682a7136d 0xeb61a586c31005 0x20342a383951011 0x1a1436a89f51476) (w 0xebe15682a90d06 0x51421e81570ffd 0xd2c0b784af0236 0x21941a1807d1006)) (q (w 0xaa415383af0692 0x221c25743af8556 0x200c1a5872f0aba 0xd244328343010a) (w 0xaa4153827d11c6 0xebc40b82d5054a 0x293c1e142a58f6e 0xd8c47186cb0692))) (q (q (w 0xaa415387ff04fa 0xeb440b43af8556 0x1a2423588650686 0x20241ca86d11126) (w 0xa9c1d780bd097e 0x20343db82530552 0x1f9411682a50726 0x2cdc401422d854a)) (q (w 0x994432834307aa 0x3d413e891b11c6 0x1fec15582a9054e 0x1524285422d845a) (w 0x1b5c26b83430a9e 0x3d413e89f511c6 0x8b415682a9054e 0x8b6116854b1012)))) (q (q (q (w 0x8b611680530f9d 0x210a152c07d1491 0x121c51a42a785aa 0xaae17e8b468553) (w 0x1d1c3298299091d 0x8b454a874f0ec2 0x2ecc54086ee8533 0x8940f78b85055b)) (q (w 0x5ec3a080530092 0xa6614c87f70ebe 0xf1217ecbb31aa9 0x10fc373439387e2) (w 0x27fa1cac22d0882 0xce44ff43ad9376 0x17b21d7c3891112 0x21e1168089010e))) (q (q (w 0x12b21fbc36b0ae5 0x35343f644059406 0xf0c02786a08817 0x8b444183f50692) (w 0x62c64587a0809f 0x271441043c3830a 0x103620084ac87eb 0x10462b88255077d)) (q (w 0x4c0028a050129 0x6ac1b944138016 0x10ae19e84ac882f 0x10fe6128473095d) (w 0x17d21f1c22d07c5 0x8b422d4441845a 0xae611682b8888f 0x24e2224c22d0cd9))))) (q (q (q (q (w 0x8b42f6445b845a 0x11be116849088cb 0x1e4222ac22d08a9 0x8b44ae4471845a) (w 0x11e611686d888eb 0x542240c22d19a9 0x8b41904151845a 0x12161168b748643)) (q (w 0x1622093c22d024d 0x8b44d4448f845a 0x12fe11687d28923 0x229a226c22d0899) (w 0x8b401e44e5845a 0x140e11685f2807b 0x12c2063c22d018d 0x16d2116c4010856))) (q (q (w 0x86c211450b87fe 0x14de07f816c8a3f 0x108a29cc0310959 0xf1c031c49b00c6) (w 0x1b3a29fc0d907aa 0xdbc5c9454180a6 0x153e303891886df 0x2da27ac60709e9)) (q (w 0x14c5cd40b7833a 0x15de0058d588aa7 0x1fb22c2c9f310c1 0x8fc42187750f6a) (w 0x16261c484368b0f 0xeec23784a1097d 0x157c41643bb81ca 0x38c24d842306c6)))) (q (q (q (w 0x1cec0bd875888df 0xa2429d81fe897f 0x520ffc2710dfa 0xd5c13d4315862a) (w 0x157e23285f08a77 0x166e3b08d290ea9 0x78a2d4c5290d55 0x20020f1c54b0a8e)) (q (w 0x67448f45b9953a 0x6dc31245cb8a8e 0xabc15d81930a96 0xbca0dbc053031e) (w 0xc1408d85d9087a 0x30c41b182910d96 0x204411e85470d22 0xacc0c98799036e))) (q (q (w 0x78c029818f057a 0xac41598a9d0b96 0x25120dbc1e3031e 0x1a44294832d0d56) (w 0x1aac3cc423d91e6 0x8f42f0828b062e 0x151c2a586910a52 0x78c02981b711e6)) (q (w 0x63c15981930382 0x1f4332825c836f 0x3d447586430356 0x15242d4869083c7) (w 0x279c3cc81e30082 0x176401882d4847b 0x279c15e85491862 0x86c145823d1032))))))) (q (q (q (q (q (q (w 0x19bc42e87890bc2 0x64c15981c1036e 0x78c020423d831e 0x1e2410d828b047a) (w 0x64c0e0885d0bc2 0x6dc337818f0566 0xa2e0d58246847b 0x1040db866f0382)) (q (w 0xcb618285b88523 0xa442a5c0530fa1 0xcb441f4291831e 0xa442a48691096e) (w 0xac415981c1047a 0x8f60db866f031e 0x15fc2b282250a95 0x3d440c86f31182))) (q (q (w 0x19bc0e084b70602 0x63c34888f7036e 0x78611e854903c2 0x784148c0530f8d) (w 0x78a0f0c23d031e 0x1e2411288290236 0x784020829100a6 0x63c0e0823d11ee)) (q (w 0x19ca0dbc1b70cde 0x46c0988709053e 0x181c47989e703c3 0xacc54e88f70382) (w 0x2c820f1c18f0562 0x1e2441485750ac2 0x121c24e821b00a6 0x279c489811b0262)))) (q (q (q (w 0x70454e88f703c6 0xac415f82b30326 0x22520f1c18f057a 0xc740ca423d88c2) (w 0xd8c344834d068a 0xc0619085568523 0xc7624a8ba31395 0x1e62190c3550675)) (q (w 0x339454088f30886 0x1d02196cbb3122a 0xcb419083f1055a 0x1ad40bb817b063a) (w 0x17c0c9431d83fa 0x323c66b843b017a 0xe2402981311492 0x2a0457e434d92aa))) (q (q (w 0x2554389834d1952 0x2bf218ec177063a 0x345224eca8112aa 0x85c24e8031112a) (w 0x127618e81771952 0x344c2b9834d06dd 0x15043e388a30ac2 0x12745d9898f1836)) (q (w 0x306a18ec053063a 0x1276070836f9a26 0x1d0435983f10935 0xab40ae88f28a97) (w 0x12742a58a8119ca 0x57618e817b1766 0x1e042bf80e10bad 0x2e8c3bf83cf0936))))) (q (q (q (q (w 0x5760bb831d02ba 0x3452156c3f90b2d 0x296a18ec21704e2 0x9c410b88911a5e) (w 0x302a18ec15d063a 0xc822a5cbb304e2 0xdac2f088ed0212 0x1ad4029804902ae)) (q (w 0x2c24196410983fa 0x4c43cc81090932 0x1d94637854b0236 0x9c45d9821719ca) (w 0x57418e8a8102f6 0x9c410b8a288213 0x426084817702ba 0xc760b88c4b0ec5))) (q (q (w 0xe141fc81670799 0x27540f980b70766 0x2de0188bb304e2 0x7ce18a805b0aed) (w 0x9c405b83218f76 0x424654831d1766 0xc5205bc17b02ba 0x2dc0988c8f0aee)) (q (w 0x42465482711766 0x6ac4de40b782ba 0x55a0aec6590213 0x92c2b9438586d6) (w 0x12c654425184a2 0x263c14c404b892a 0xc8214cc49d1a56 0x1254168829904e2)))) (q (q (q (w 0x12c141831d1766 0x31040f94299816e 0x9c4141831d1766 0xc520f9c0b70096) (w 0x35453a8077177a 0x9c40f983f914aa 0xb4414c80310ea2 0x12c1418bb3092a)) (q (w 0x16c0b140d5816e 0xf54620831500ae 0xc406a836f0b36 0x2ecc141831d0532) (w 0x125405b82d10096 0x1a603487568097 0x15da05bcbb3121d 0x5bc091805712f2))) (q (q (w 0xc41b7405782da 0x151c3dd828901ab 0x10403e86ed1076 0xd6c41e41638126) (w 0x1bb441d41f38fda 0x58c42181f30a8e 0x564049807d0082 0x4bc098812d11ea)) (q (w 0x1cdc5d980530092 0x12c02b804b016e 0x2e644f588f480af 0x56654082791212) (w 0xa7c227871b0e95 0x1fb4068882b0eea 0x16f42b089aa82c7 0x1240b18843035e)))))) (q (q (q (q (q (w 0x12c3f680d100a6 0x5d439b82150a82 0x7c402580690eea 0x364005815902d2) (w 0x5d439b808b02e2 0x12c03480570eea 0x2a6443c87ae82c7 0x6be06182630a8e)) (q (w 0x6bc495816b1079 0x5b404780c30082 0x58c09188f502e2 0x5a40ac87ed01a2) (w 0x1dd40ba87371502 0x1a4029804900ae 0x221c1d640578096 0x13342f840d18aba))) (q (q (w 0x70c0e4856508ca 0x1fe2091c187044a 0x5ae3fb8163879e 0x70c0e489d90245) (w 0x80c0d481a302d6 0xf5449386f30402 0x48407a82410062 0x28c00884af0962)) (q (w 0x30c51980d1042e 0x1f40b38013014e 0x482051c5330296 0x1a442a3866f02ba) (w 0xb5c0c980bd1256 0x48e08d804912aa 0x72406f80db08c9 0x287a0aec82911da)))) (q (q (q (w 0x12b42bf83d50936 0x189c0ae80370aea 0x60c0c985410566 0x2fac38f88f90302) (w 0x48c051814d1766 0x1a402980490236 0x2a0404b80570096 0x12b41e385e08147)) (q (w 0x64c06c88ed0062 0x3e42a08a8111ee 0x48c47680bc8247 0x36407c819311ee) (w 0x14c02480a302da 0x3262051ca8100ae 0x29c40b6812393ce 0x6dc147415d828a))) (q (q (w 0x1d920b3ca811212 0x28c10b81670496 0x1fdc04482728147 0xb242df834702d6) (w 0x14941e4871d09c2 0x1a2436589f30fe6 0x1fac3f7878b0dc2 0x23b40fe83630ff2)) (q (w 0x10f401886750762 0x25f45f489ff095a 0x36446b834b06be 0x504030805917c6) (w 0x27ac06881710236 0x18dc0458ce518c2 0x14c02480a3001e 0x18602b804b00d2))))) (q (q (q (q (w 0x28e39681750ed5 0x29e20b3c0850a05 0x90a0b5c4630c8a 0x1e0422f803107fe) (w 0x10fc61284af0962 0x1de42a3877a8303 0x2143c086ed06b6 0x1dfc49a8930835f)) (q (w 0xffc4ff832f035e 0x60439283d507fa 0xcf402281ae8497 0x1c940c0824b095a) (w 0x28c02b80530092 0x606025806900c2 0x156c3a181b90e81 0x12c421e833d008a))) (q (q (w 0x6040ba850b095a 0x184051805703f2 0x1dba0c0c04b00d2 0x6040d7c73102ea) (w 0x606030804b00d2 0x1ce424e83cf1031 0x271c1ea83ff143e 0x14c15a82b3057a)) (q (w 0x142a125c0571766 0x156c2da426383f2 0x98c25684b1006e 0x1840fc80570302) (w 0x1d0c0ba87808303 0x7e42d685b484c7 0x6dc0ae427380c2 0x5bc57081450a6e)))) (q (q (q (w 0x1d020aec909028a 0xd920bac77f02ea 0x83c25883e917c2 0x1a40ba83ff095a) (w 0x6040ae80610096 0x15da0aec27300ae 0x207404a805d17a2 0x7e40ae8acd025e)) (q (w 0x18aa02ec18100c2 0x18615e83b5143e 0x1a410a824b035d 0x174020826b0096) (w 0x6060cd827682bb 0x2ecc02983ff1426 0x5ac01b41af989a 0xde0d784ad0962))) (q (q (w 0x156c0ba81b90485 0x28c19e80e104c6 0x104135815d006e 0x12c4025806900ba) (w 0x5ae02b84ad087a 0x5c406c88ed0a7d 0xffc0ba826b0146 0x1240258069006e)) (q (w 0x5ac02e804100a6 0x104105805702ba 0x174020821500ba 0x12b463882808097) (w 0x1761d684ac80af 0x3232034c2430f01 0x65a051c3cf0d02 0x8d4090415d8902))))))))) (q (q (q (q (q (q (q (q (w 0x5d641e87ed02d7 0x65e04a88bd0061 0x65c0a280cb0179 0x233402d80530062) (w 0x252065c04b119e 0x32c481820b142a 0x12c46788cd00b6 0x6be6a185da8197)) (q (w 0x8d607982750752 0x19d4022847b13f1 0x9bc07988cf046a 0x233410580cb0096) (w 0x1bb433740458096 0x89408786910a8e 0x1bfc24c84508197 0x317465281fd02ae))) (q (q (w 0x34467a836b0afe 0x13ac2f081cd0d4e 0x23dc11c80cb0f8e 0x85c02080110326) (w 0x1146278a8109ee 0x3cc029804904de 0x46c466805b00fa 0x1782022c04b119e)) (q (w 0x32e0c9815706d6 0x23d42758cf50886 0x440c988f30322 0x2a04467811b00b6) (w 0x3cc46689490002 0x6440d64235842e 0xcec41541ad8326 0x45c03b897b02ae)))) (q (q (q (w 0x7f435a83d5151e 0x22f44a4822d0236 0x8d40cb802f0f2a 0x24c07988cf00b6) (w 0x23346208ae306d6 0xe142ba4077942a 0x33d422182751166 0x23cc0c888f509d6)) (q (w 0x233402d80110326 0x8b41fd88cf0236 0x11403b80f31292 0x16ac2b940938096) (w 0xe340608635080e 0x16c03b80930332 0x252402288cf119a 0x12a03bc04b01e6))) (q (q (w 0x1de03b809384de 0x4410b82110129 0x24c46788cd00b6 0x1e340a540958096) (w 0x103447a40c1836e 0xa7c104843d08ae 0x3040a282d7044a 0x4a2060c11b0ce6)) (q (w 0x1b4c4a48beb0952 0x2b7c4d1411781e6 0x114c1e64129861a 0x23d4221812906d6) (w 0x1e6447b8225022e 0x46c06086d30d4a 0x24c13a867f11e6 0x14c024804500ee))))) (q (q (q (q (w 0x233c466805b012a 0x310204ac04b01e6 0x19ec3bf40c188a6 0x30608d80c10fee) (w 0x1eea08bc4010165 0x210c0bc87810da6 0x2a0402280770e86 0x233404a8025022e)) (q (w 0x12c46780f30126 0x24e3dd88cc808b 0x51409882750181 0x11404988cd119e) (w 0x1240258077012a 0x1a4c1e9404580a6 0x19d40b6404b87a2 0xac407484ac80ef))) (q (q (w 0xf32049c463086a 0x1ab442d407780ee 0x267c1a440958ff2 0x4043e340c19536) (w 0x12b41af84d913fe 0x48c53840e9895e 0x6dc5e88bc28203 0x4bc07f8ce502de)) (q (w 0x45e21889090d4a 0x1e6408d85410195 0x2a046728bb30262 0x66c0d640cb865a) (w 0xc43e3836f0247 0x23dc3c488ed017a 0x7fc06541298326 0x4a42a5813111da)))) (q (q (q (w 0x1e2407980d9012e 0x2a045d988f705fa 0x85402040cb99ca 0x1c240f5806c8253) (w 0x11040e4830700aa 0xf406f80db0c1e 0xc0201ec3630522 0x13940f383e7074e)) (q (w 0x80444283550e4e 0x7f43708203115a 0x23842468121124e 0xa0c13a867f06c6) (w 0x5340228503007a 0x199c17e8789012e 0x2a045d98ce50306 0x1f404787990082))) (q (q (w 0x5b40b8811b0262 0x2ecc67288f70196 0x45c05b803d9502 0x1b6594834680ab) (w 0x1ea2014c02910e5 0x323c582408f87be 0x32e0158bcc812f 0x9bc06dc2171929)) (q (w 0x2d446d815e81bf 0x125460b812b02da 0x5ba05ac0df008a 0x29aa065c16d0196) (w 0x1afc64a833b015a 0x29605282170696 0x234052802702e1 0x2384065812d0d22)))))) (q (q (q (q (q (w 0x25c41880dd06c6 0x14c3ee80e3016a 0x12540228c1703ee 0x250a013c0df0eb6) (w 0x108c42c821b08de 0x14c3ee80e3183a 0x9a41b5802700e6 0x1d6c60b83630d3a)) (q (w 0x1f740fb849501be 0x572013c04500a6 0x8440d740738b1a 0xcec21e807310b6) (w 0x15fc1ae84f909f6 0xf7c22887a903ca 0x9d41378859192a 0x7f43ad88e10dfe))) (q (q (w 0x9c39e817b06c6 0x1140fb88470f4a 0x3610b800c804f 0x2c1c41884451859) (w 0x5e439e81770eb6 0x216204bc0270ef6 0x1d6c04b83df04ea 0x7dc013877b02ee)) (q (w 0x11140ca8027808a 0xc6434840979062 0x208a052cc29127e 0x220c2818af301ce) (w 0x5c4627807d0082 0x3434880a701d6 0x198443e836b0732 0x25c17383630d96)))) (q (q (q (w 0x14c3ee88470f4a 0x2943f983d51852 0x363bd8b071062 0x296614893d19d1) (w 0x1dec22283c5001a 0x9c5838831014a 0x1cf401381fa801b 0x30c348400d801a)) (q (w 0x2bcc4678c4100b6 0x21641ef8823119a 0x3600683d504ea 0x16e1c580f90799) (w 0x3252056c0271109 0xfc442c82710422 0x2d6056800d0eb6 0x9c24a8c171109))) (q (q (w 0xb0c3e240c3801a 0x192065ca550c76 0x216c21c85890e66 0x1a443938071087a) (w 0x5140fe86b509c6 0x2b41ea8cd70ef6 0x203c0138053028e 0x19605a854d0186)) (q (w 0x130442781090179 0x1fcc06180530fba 0x104090865900ca 0x28642c440ad816a) (w 0x138c34881430946 0x1c9c1ea843d00b6 0x1964056893706aa 0xd8c09086b50d12))))) (q (q (q (q (w 0x14c3ee802703fa 0x16e03287f30186 0x25a032c12d0aed 0x16c032877b06aa) (w 0x11143934097801a 0x16c41881fd0d6a 0x3fc036405b804e 0x1a4404283571162)) (q (w 0x1dec02a8bb30e7a 0x1a24138809700b6 0x1d6c24a80c306c6 0x16e05a8041001a) (w 0x1c22036c00d1836 0x70c0668423015e 0xae403985c50c32 0xc7c1d181bd088e))) (q (q (w 0xadc374859505d2 0x1bfc0868111050a 0x7f41f8861f0d6a 0x9c42387a5083a) (w 0x16c42c80b50082 0x14c3ee800d0eb6 0xe52039c06d0482 0x1ba42ca82eb11da)) (q (w 0x1bfc0888509056e 0x20c40fe861f0d6a 0x1f74013884700e6 0x16c42c83f100a6) (w 0x1b4120800d0eb6 0x1fcc4c7877a80db 0x22c439e406d80da 0x1b4071882300aa)))) (q (q (q (w 0x14c3ee84950ef6 0x1d6c02d885907e2 0x109c42d4055801a 0x21641f880270f2e) (w 0x343ad805500b6 0x7c0108570801b 0x860e88040803f 0x24b202ac2cd07e9)) (q (w 0x16e3ae88250a02 0x1c0c12e821b04b1 0x195c3ed406d8356 0x59403140738faa) (w 0x17ba04bc0e306c6 0x38c0e740ad870e 0x38c48d87b8815f 0x12ca039c07301ea))) (q (q (w 0x1c9c1aa83d707ba 0x1fbc4928a2d059a 0x52414940b58fe2 0x812061c67f03ae) (w 0xd206fc187030a 0x3dc4924117925e 0x5261bc8326828f 0xf12047c4f1011d)) (q (w 0xd54424414b92f6 0x57641a885310b2 0xd545aa82cd0075 0x1f7201dc83510a6) (w 0x57e3e6876904da 0x59625e84410d91 0x2eba0bdc7851095 0x132c327418395d6))))))) (q (q (q (q (q (q (w 0x12d40e641878992 0x21ac297857f0a1a 0x27dc3e24197838e 0x196a0d6c45d08be) (w 0x21820d7c4610c0e 0x20aa0dec859198e 0xd5461741d1915e 0x71c297850c83af)) (q (w 0x79e62c8558838f 0x20ec3ac8a050e75 0xf5421e888883d7 0x24da0fdc9370e4e) (w 0xf8c36241ff87be 0x32540858cf4840b 0x1fac1d387f88413 0x6541bf87f8846b))) (q (q (w 0x90e3f58355074e 0x1f1202dc63900b5 0x92e16082c30806 0x18e412ccb230b7d) (w 0x2b1a12ec3890afa 0x98e5418a1106d6 0x9b62568c71140d 0x32e1c485cf0195)) (q (w 0x20d2139c0910081 0x9de2b288370b02 0x9e6456802702e9 0xdf2141c46f0e9d) (w 0x2a6c0d084ef0592 0xa1639682030d3e 0x9b4301840f140d 0x12bc48583648523)))) (q (q (q (w 0x9e013883c8533 0x20f2160c36b00c5 0x11b42ec400d801a 0xb4613789dc8587) (w 0x32d20b2c18b02c9 0x23c0fb418b83fe 0x14642ba408f808a 0x11dc44a806e85d3)) (q (w 0x9b4396406f80a6 0x1c2c3f542eb87aa 0x2ae05582fd8fe2 0xc063f881d30e59) (w 0xaae22f82ab140d 0xc363f887830fed 0x1d5218ac43d0329 0xc664c28b6906e6))) (q (q (w 0x24ac08d8a1902d9 0xc7e609816c863b 0x6ac0da848910a9 0x204406285408643) (w 0x72c12340c58d4e 0xcbe5ae81e8848f 0x10f44818aaf14b5 0xd5444087270fee)) (q (w 0xcf61b188e10fe2 0xd262c18aad0cfd 0x1c9c16681871795 0xd761ee83d706aa) (w 0xf544aa8b9d0cdd 0x9d41fa435f910a 0x10f41c1835f103e 0x6ac44283550e4e))))) (q (q (q (q (w 0xcf44de85490082 0xd8c09088e10cb2 0x5b455689a4867b 0x2d8c020842301b2) (w 0x8940908659137a 0xcf6029833d0fda 0xd7e337810911ed 0x5c434583d51881)) (q (w 0xde664780ff1502 0x31841c18a8f0629 0x25541bc835e862b 0xcf418a81210cb2) (w 0xd7a1bec5490082 0x1c45bd8779191e 0x6ac42a888507ea 0xdf45c280b5137a))) (q (q (w 0x107428385490082 0x19641b188e10d12 0x2d619e83150242 0x14c4de8b630205) (w 0xcf63f681210cb2 0x1c140b640b5816a 0x196447d835f01f2 0x6740ee437d8242)) (q (w 0x33e449241dd9642 0x48432c8c8d06ff 0x34fc5578064870b 0xe144768727087a) (w 0xdf438c80d901e6 0xd8c47085490082 0x23cc1d38798870b 0x2f141968bb306ae)))) (q (q (q (w 0xdf61be8040870f 0x8d21c5c0b50a92 0x364476423586aa 0xe2c38c8235071b) (w 0x2e21c2c0b5070a 0x28541af40b986aa 0x2e40958d131836 0x1c9c21e81210cb2)) (q (w 0x26f205cc36311c2 0x5b406c82fd0316 0x1a7402987a30172 0x48432c836311c2) (w 0x1fac4c289bc8173 0x62e090865900a6 0x4ac4818bbd06bd 0x46c37a822f087a))) (q (q (w 0x19641b186cb00a6 0xbf2095c18b0242 0x5b4117c0d911da 0x152402080b90256) (w 0x2e65c283630d3a 0x1a7405c822f0e31 0x215205ccb8506c6 0x26f40c581ab023a)) (q (w 0x48432c836311c2 0xe1405c8103046a 0xb5a05ac33d016a 0x21ba05cc16d155a) (w 0x2e00581430626 0x221205ac5470169 0x1c9c12f812b87be 0xdac0518b848287)))))) (q (q (q (q (q (w 0x8942c089a3013e 0x3d437981210cb2 0x8945268276813f 0x6ac05c80408147) (w 0x1fdc1bf88ff01e6 0x4cc3a440b98fe2 0x19bc1b5841b110a 0x318c1a48a130666)) (q (w 0x196405c831d0082 0x3407a89f50242 0x82c0b840b9816a 0x51c2a688ed01b2) (w 0x2e605a89cf0172 0xd541bf8b0d05c5 0x106c17f41338fd6 0x8be2b4866f0cfe))) (q (q (w 0xf5411780f9063d 0x1c6207cca13110a 0xc7402080f9071a 0x19641b186890266) (w 0x57207cc00d0242 0x2e407c8b850256 0xc7402040b9816a 0x13bc28981b081f3)) (q (w 0x16b412c85bf06d6 0x16640c185c28363 0x1a3437b81b10afe 0x98c170845b0572) (w 0x1c9c1ea83a1165a 0x1fbc629892506aa 0x1bcc1b188e10d12 0xed421486d501ea)))) (q (q (q (w 0x12dc4e182588307 0x318c199866f06d6 0x8220d8ca1312aa 0x8442f3822f8592) (w 0xe1a08fc11f04e2 0x6c408f8bc5189a 0x22141aa872707aa 0x3d4379836311c2)) (q (w 0x89418e80411426 0x2e409086590306 0x2f6205cc0b5001a 0x7c0a4411f8422) (w 0xf741dd84a10612 0xb3451681390e4e 0x1fbc3f8892506aa 0xf0c1b188e10d12))) (q (q (w 0x323200fc0f513ea 0xd540c387270776 0xd8c4708689110a 0x7f437081210cb2) (w 0x2e45c283c3003e 0x2d407a89f5001a 0x1045b18246803f 0x3402987ed0122)) (q (w 0xb5a00fc0b5003e 0x4cc1ea88cf1156 0x2e6492837f028e 0x1964099c31d03b1) (w 0x1a2400f80b90242 0x2e605a800d06c6 0x318403e82850081 0xb5c47b816f18ee))))) (q (q (q (q (w 0x23e4534414792aa 0x51c3f5807b05c6 0x249c1b1868909c6 0x1ee0fe86e10242) (w 0xf5403d82750491 0x1ee006892506aa 0x48432c81330019 0x7c05a80b900f6)) (q (w 0x1fb404880f8803f 0x340908659003e 0xd745c2401f816a 0x23840fd407b83f6) (w 0x75c65840b586c6 0x2d401888951206 0x25ea05cc1fd0dc2 0x3e63938983065a))) (q (q (w 0x3e441783a710a9 0x2e1405a80b906aa 0xd8c470801f0256 0x15e205cc1fd0dc2) (w 0x1a2428386c100f6 0x1c9c1aa81fd0dc2 0x317203dc36311c2 0x19fa07cc8951206)) (q (w 0x97c18a8135191e 0x10f403d877f01f2 0x2e455988530e4e 0x1ee1b188e1003e) (w 0x2e60b48a8f083d 0x3e65c284db0205 0x329205cc83b0172 0x4ae01888951206)))) (q (q (q (w 0x1fc3ab826f0f39 0x2e1416684db026b 0x4ae41d80b90256 0xc0c05b87930e6d) (w 0x21b409580b901f2 0x27d403d883b1082 0x7c1b180f50d3a 0x15840798c1a80f7)) (q (w 0xda42b9846913f2 0xe244aa851d0a82 0x32c205cc053017a 0x336437e40f984de) (w 0xde40c940c5818a 0x2212095c0bd12aa 0xd8c470868906ba 0x22120a3c1fd0dc2))) (q (q (w 0x2e1413a814707ea 0x1ec283841d016a 0xc8441740b5803e 0xf404286ed0406) (w 0x14c393897b065a 0x484493836311c2 0x39c0368326828f 0x1c0c4508c4502ca)) (q (w 0x196428381ab059a 0x52607a89f50242 0x20bc42a8355074d 0x90c0a38b850292) (w 0x3142a48041016a 0xc0a05ac01f00f6 0x99c5c280b702d2 0x1fb441d8b630292)))))))) (q (q (q (q (q (w 0x249c02080c5016a 0x14c03d81210a92 0x1c9a03dc547003e 0x13043168a35087a) (w 0x137205ac0bd0712 0x10f4481835509fa 0x2d41b188e10e4e 0x2314029836311c2)) (q (w 0x2d600f807b0512 0x306c079822f07a1 0x240c1aa888507aa 0x1fd205bc8c50062) (w 0x2dc393843d1206 0x51e462836311c2 0x7c03d8289016a 0x1cdc0428174816b))) (q (q (w 0x2440f8804102d3 0x1ec00f88c5016a 0x31840798228816b 0x4ac26088630622) (w 0xd8c47080bd0712 0x13744df83308257 0x34029812b06aa 0x4ae00f807b016a)) (q (w 0xe24260862d0551 0x14c156834d017a 0xca4456804082eb 0x249c524807d0416) (w 0xd5425241838242 0x340c18275030f 0x2d400f812b02ea 0x31041c3412b80f6)))) (q (q (q (w 0x120c46788cd025a 0x1c9c1ea897b007a 0x2e141b188e1110a 0x4b61b188e10286) (w 0x9d40328b9d070d 0x2a3c26e819507aa 0x1c9a01ec271007a 0x1961b188e1178a)) (q (w 0x2e1413a8355104d 0xd8c4708065007a 0x2d4095803d825a 0x180408d897e80cb) (w 0x234090877502de 0x273c63088f5191e 0x1cdc4b4812b8fda 0x210c02081f30396))) (q (q (w 0x2d403287ed0122 0x91a032c07b001a 0x246020807b8356 0x2d64678d5d1199) (w 0x2aa2096c1491709 0x65421e89031a26 0x14c03287d706aa 0x1e24518816c82eb)) (q (w 0xc543b48c8f0262 0x14c3eb803500e2 0x6c61d387d480e3 0xd540ba87e300e2) (w 0x1c603280530fae 0x1f5c1aa88810fc1 0x75e3998aa882eb 0x10f448187db02ea))))) (q (q (q (q (w 0x14c3eb8355032a 0x138c38c878882eb 0xd43eb81170f92 0x240c0ba81d700a6) (w 0x65421e8023139e 0xd602987d706aa 0x1ef41f780ff1709 0x1f40b781710236)) (q (w 0x17ec18286110ed2 0x1a2436580350faa 0xd5400687cd06c6 0x19403880530fae) (w 0x14c4df87d6806b 0xd43f18071001a 0x2da01ac05300ca 0x1f8445f8b850066))) (q (q (w 0x14c3eb83550512 0x45e1ad872a816f 0x292464788d9009a 0x1c9a026c053139e) (w 0x1343ea844318be 0xd5405b87e302be 0x3402987d70f9a 0xd60328071006a)) (q (w 0xd540fe86e10aad 0xac415a85250a4e 0x2400781b7100a 0x10ea026c0350026) (w 0x28d40a3406583c2 0x10f415e82b30512 0xd8c47088050e4e 0x7e00f8035009a)))) (q (q (q (w 0x10f400f84330079 0xacc1b188e10e4e 0x7e01a88050562 0xf63928d170ef1) (w 0x1361b580e30781 0x1d0c39282870e69 0x4600880b480e3 0x2de3f38a050601)) (q (w 0x2dc4de81ab1961 0x445c285490082 0x9bc26981210cb2 0x12b20a3c7a309ea) (w 0x57e30384611442 0x12c425686450501 0x57e0af878307aa 0x280c06c80770959))) (q (q (w 0x1fdc030843f11da 0x303445c82d280ef 0x3234068843f01b2 0x1dc0af87f11016) (w 0x18fa03bc1210cb2 0x12b442f85d30a2a 0x2e520afc60708c2 0x14c0d589bd17fa)) (q (w 0xd8c34e818b06ea 0x11ba0bac1210cb2 0x1d6442981d787ca 0x1524020815f02ea) (w 0x1de0a38077170a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8302003213752079622258),(3,12081004679),(5,1058466323317743731),(6,15705309290),(8,65894390106717483410096281),(10,657604719695413264),(11,123707273224246),(14,9187577556224219463794),(15,123157785010208),(16,102815948431406),(17,119309226369078),(19,128657893703713),(20,532377693172773447768952897670),(24,121510666362994),(25,986406528108871734),(26,123158322954272),(27,8302003213753556115608),(28,123709823066215),(29,58492969225639655408986755856090202199),(30,91282385585819119482429468),(32,1425454),(33,13356284967166818476130),(34,1761313),(35,8634121188616502034547),(36,12214255649),(37,8043748798918967836787),(38,12618523254323059023897),(39,2121223767992764310939437550431490912765405526086788464646),(40,14362787926),(41,183),(42,69521499733040088539127879),(43,1035951623850614929),(45,76473745609625927532691570),(46,1013430876867412113),(48,123709488128120),(49,7748177509190992322582),(50,4442367699072356643938626420826154),(51,542278793642921171429886263318),(52,1135043456009134108),(53,9777116656828877479946),(54,886458763679773548573985464342),(55,9335169517712699531378),(56,63145348291008882482235112238170464272),(57,69521278227975674916429849),(58,11610218511),(59,626472621950224192373114429495),(60,123709756555421),(61,481941788937347119),(63,12618117929805699014681),(65,940939013525403965817992208413),(67,1751926095852224527),(71,66527366488097),(72,783685165947248695),(73,1013430326775750810),(74,76170960549685838515396634),(75,4464625524579582271513),(78,56628540203025),(79,4612231017210325721143),(80,100953940049995807582715918),(81,7505115550092362003010017387044919),(82,1053928634736320618),(84,2089335806503787954629580826001414),(85,69521278245990073358565398),(86,1121520566727778418),(87,463919145969704985),(88,13097638680886774136866),(89,68010047157495888950247560),(90,8043748792322300780690),(91,5132019150150884123401994839187503),(92,76473708734152178623004786),(93,6774572423133787505701352387002382),(94,8338914727845095194738),(96,12323478962721729855502),(97,74961481332280641000095864),(98,1139547610358956146),(99,255045873415242229076319330314),(100,126034796605192810220724249),(101,75264155680203047049904242),(103,517967839459205205),(104,1139534415212855441),(105,563016481593188412),(106,9335169513865818079346),(107,63173790476715710720655495),(109,128654941233258),(110,517963990832963606),(111,166029410197518),(112,1139532211961094177),(116,8302025743297303158898),(118,846826250805483333048840445974),(120,9335174026811965923522),(122,420),(123,9150593984536695742522),(124,126455381172326),(125,129205167079563),(128,66196621566119241565003914),(129,1925166),(132,11437499296285878313007),(133,58829979648070),(135,481917599077490714),(138,16980074671),(139,55011438017767637053259823),(140,6641602571442917744673),(142,1585335794821455904),(143,139104597393583),(144,432),(145,76171477094560799264915570),(147,14942272559708702466054),(148,1187886),(149,4746638510587642195353851503837231),(150,71032287622289998031020079),(153,11438021720442944315447),(154,846818691181642986500177453102),(155,1630361895557357579),(156,1504258906900848654),(157,120409073991837),(161,871585959134137421896736235552),(164,71028598223926864126599215),(165,76170591758937147069628448),(168,247605841542286926641138581510),(171,50583642456090),(172,1008924526581522528),(173,9150593984534414106716),(174,74962034928281274018439255),(177,9297996749208476647482),(178,4206335084793312657414),(179,3689614557359649243153),(180,8634085135076846993455),(181,58827831894030),(189,206724829847640),(192,74960558972546313001975942),(193,76170960698338717589135457),(195,9298122869241979609120),(196,203417369329699),(197,69521278245990073559867439),(198,9298140883638609731611),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,53332488618016),(203,940943844211168035737010921517),(204,873793445264703622),(205,873797843311214726),(207,13087703212),(210,1008892088639684641),(214,69823768112993932739625074),(215,139103322202227),(216,65893172346843405402685472),(217,6862891436133170233377),(218,8486322008206566809616),(219,94018043199622),(220,4612231017210392829981),(222,896344759919890009514989543471),(223,123709017759847),(227,13356005718149585920045),(230,134155586650226),(231,56630755123222),(232,8634085152665811779610),(233,463918594066341905),(235,544998782669348889),(236,1892398),(237,6510313504),(238,12483674283),(239,1053937981860438154),(241,986382336437338246),(243,13577920659616114229328),(244,1414190210337841178),(245,76473044466653610939449360),(246,1558366973212639306),(247,47832447205401),(251,14362001441),(254,413),(255,1585333595798167584),(258,299615947804081201478028157004),(259,7158178969947227603058),(260,8634058110182426804294),(263,15101264077),(271,623996741243946144036853047321),(272,139104597401773),(277,9150639022727563444238),(278,1013428126678720626),(280,517946396431998991),(281,12550791307),(283,102816350888050),(284,837769598330101906),(285,136351187067000),(286,1139534415481184370),(287,1135035763991093344),(290,1040400240580452369),(291,58827831894054),(293,9187519000632232583282),(295,8264825971336050040848),(296,14094344306),(299,13651694059682874056754),(302,76473745605122327905321074),(304,102814740168732),(306,1540279456911474758),(307,11142842306008380203046),(308,12618009843415447429145),(309,14429937839),(310,1013430327178707089),(313,128657893621806),(316,747786514153796188837108785166),(317,544988887400505424),(318,424),(321,460559638259936846350322712631),(324,139104932937842),(325,56628540203050),(326,102816283836569),(328,1121520016971808913),(332,123709823746192),(337,117270416639030957860732957),(338,14698127375),(339,1008923976825536608),(341,37389020336256495052013238713985384586),(347,1585320401323098144),(348,1805998431794724936),(352,4464625524579313836054),(353,139104060399773),(354,70730462473201303583596658),(360,126455582498918),(362,16980295867),(363,986390583378493498),(364,1013430325701976209),(366,117661167575174),(367,136904633884774),(369,1504261105521393678),(372,73753219811644692762083442),(373,68010157901027764125253648),(375,1139509665663934479),(376,104576695600647841765367834),(377,1558296054712582170),(378,37783175023969513712836634),(380,68727262240860),(381,68726658138172),(382,846820508149446098104359534614),(384,69520097465202776488730671),(390,1117019163908046906),(395,1053962723422060682),(396,51512250330671198783976553429850316847),(397,12765628834750780629021),(398,11437499298484901568559),(400,479159447971953443945520577449015306936352),(402,563008783400960014),(403,47834259308566),(404,1135035761440858170),(405,76473745582602679091675250),(407,94911819164120097998889005),(410,1585320401323032608),(411,977381185167450166),(412,1058469622188753101),(413,1585320401323098192),(417,183623811153990),(418,183623811153934),(419,183623811121166),(420,9150553430696888713336),(424,13356005722548236771419),(429,563008781253206033),(431,6288116485770526789270304882876463),(432,871577495546406289803884019744),(433,428),(435,111830250545370408382062647),(439,139104865714328),(440,1035927979517403178),(441,1396163716931960857),(445,111829881547431942942285874),(446,569518312461381640636190318647),(448,12470512453668838203410),(449,129207382007947),(452,120410953375858),(455,120410684416114),(456,121510397894811),(457,544988887400054809),(469,4243165518152532975645),(471,71032693928104962286960754),(479,1540278906820018198),(480,1540279456911474710),(481,196828017123363),(485,517964540790104090),(487,68727597850712),(492,70730241085215083955568755),(502,9335174021313870708850),(503,12765664862997775466522),(507,134152364900435),(514,9335065932173900652738),(517,8265105217606919069754),(520,6936868843000473018281953585455155),(521,9335065906880971956367),(522,481918149437308975),(523,11437445244293988343833),(527,852048),(529,3691397142),(530,68727262109773),(532,416),(533,8302007728900337582194),(534,12765664871794137030682),(535,1139534415615557660),(543,1139534415212970178),(548,1824012830304206920),(550,14942313110800872046621),(554,36272091640008665385730100),(562,1751918947952836614),(563,563008783400542234),(565,3473533),(567,4464630028179209642009),(568,37782953631507184999530530),(570,37783396465973088802471970),(572,37783396502004084039286818),(574,569483249037360864517907693574),(575,13873068562595370434614),(578,30225322453892447301099559),(581,12618090910408166268998),(583,284382826427598206187929266003379983757773406944378909),(584,111225787635546051230203938),(585,1504258906229702670),(587,1013378643756212317),(589,8121122904),(591,4612172457219889520669),(597,104580385368306145383096346),(604,194620672491619),(605,194621209362531),(607,8486186900221437157409),(608,15705358563),(609,15436898419),(610,15705333875),(617,9335169517711760007283),(618,145657470238023674397888280710453490106374),(621,13208337187767973240879),(623,414381198463688733),(626,30225359365397192252907546),(627,13208413755560050876503),(628,139103926231197),(638,9150593984536293769305),(639,36271648796553706417479720),(641,3689614557359649243150),(642,12765561280206010277917),(649,68726658236496),(651,614087780985137541250898649135),(653,69521499588920502886522927),(655,12012937238),(657,8670992152169519997106),(662,100954603745421208274419759),(666,10133889074),(668,1013429777423065202),(669,544988887400505361),(670,183624952004622),(672,12483715218),(679,9335065931624279081170),(680,1121522766153703619),(681,117657945882758),(682,102266662166586),(683,24696946768),(684,24696914000),(685,75263934301257564599484531),(686,1139534415279964305),(687,247603725516224686323537100806),(689,1666451723256750181),(691,70730646931578211273465906),(693,7158178958401281769586),(694,134155586912370),(695,134704335839346),(701,7158178972145177116786),(706,13577938681703823138896),(707,940910600817609865638993199196),(708,990912328974418034),(711,13724918087124272185396),(712,13724936101522781667380),(713,13355929156955450859567),(717,9298140881437774774296),(718,206716307144808),(719,1711436585126035516),(720,1711436585663037500),(721,335),(722,56630687440910),(723,1711436585662906428),(725,1135043461982658740),(727,7158178969948368552070),(728,986406529451376754),(729,1017928977057505394),(730,136351120031888),(731,1017933926604423282),(740,9298276030116244635762),(742,139103322153074),(744,846825948315481241548315213846),(750,1121520015293784209),(752,124258908258418),(754,963865988104913040),(757,58830046847058),(760,14315123789751604543522),(763,15089887040847405711394),(764,986399381619105906),(766,3481969),(768,3547451),(769,1121520017038917777),(771,139103322202307),(773,14647165183078376472610),(774,4612231007314721300560),(776,100953939833753197487767566),(777,3514641),(779,139103322177693),(785,3514649),(791,3187043),(793,11745312907),(795,13624287371),(797,616563962963247941515067539570),(799,8117553800061971415155),(800,1135044009322422387),(802,981902930294153331),(803,68727262249052),(806,3285347),(808,8670983144970533838963),(810,1139534415279792280),(811,517970588104065111),(812,3547447),(814,32989308665882),(815,1139547610023477393),(817,4612095886679368613917),(821,119311240405195),(823,1035908187906162790),(824,1121520564580032626),(826,121510196109427),(828,8389484561),(831,1116972981198831736),(835,1630371791766306907),(836,3514703),(840,1053922586415644778),(842,74961665939320318536138784),(844,107212048482320),(845,347),(846,3514711),(847,24696913937),(849,3383643),(854,481918149437284378),(855,1504261105521123345),(856,8389484624),(862,1058466323049701515),(864,436899197002973213),(865,139103322202320),(869,3514715),(870,1135033558055673944),(873,14698127510),(874,3416427),(875,3481963),(882,1693419988130259032),(886,56628540203022),(888,1032518465439183130984138104887),(889,3449203),(890,12765664863547799822362),(893,9298172441276762521714),(897,13208332681419566800943),(899,202318260568105),(901,12618090917005437362198),(902,11585118278274758623261),(904,1612355193965133894),(906,1693419988130127897),(908,1228939),(909,517946946456313882),(912,8486466127797655748697),(915,193520556802080),(916,9150548933144977547322),(921,139104932937909),(924,8338874179505261527154),(932,684627416971264024),(937,986406526230118514),(942,139104932823154),(946,12081062060),(958,8338910223695174844530),(961,8121016408),(966,842273197957398643),(969,851985),(971,563003285641101341),(972,981864992377716826),(975,9597673518),(979,581901340000777810078749704306),(980,8121024600),(981,963870386151424146),(982,1035946675981140177),(984,138550546104444),(986,14020088505352482938909),(988,103371644061172647422779414),(992,76473745668182069678317762),(993,3579082722150455705617),(995,107214867447922),(997,563012631691485213),(1007,9187537010630480781426),(1018,981902378591944818),(1032,1139547610090717298),(1033,16376160370),(1043,871585958027008451779867836448),(1060,481941791085092944),(1064,66194370657973198062354454),(1067,8744810645413869043827),(1085,1261591),(1087,1558304301117038618),(1088,8121016400),(1093,13356005718149116157999),(1096,12081004715),(1097,3481959),(1099,12550619250),(1101,1711436585663029340),(1102,563008783401017429),(1103,8486340029207381065789),(1104,463903200903553035),(1106,102816485294194),(1108,1139544861915750605),(1110,1360145915297783822),(1113,138555110105300),(1114,4237642543515028428393852107909265964690407458),(1115,1135035763588563019),(1121,1013430877135847578),(1122,139103925870706),(1124,311),(1126,14429659278),(1127,14429667481),(1128,1139547610023592130),(1130,4612167953619322380314),(1134,226507516346456),(1136,3514721),(1137,3481935),(1139,8634062633022300176498),(1140,968354193495605302),(1141,3449143),(1142,63225878470678),(1143,9150593986729276547159),(1144,8043618145048864440362),(1145,1134987379708313724),(1146,1008886590141939808),(1147,837749804301860922),(1149,119861196939379),(1150,8633895941007986835498),(1152,1139534415615557826),(1153,16980345005),(1154,7261682063565781206096727329161263),(1155,3481903),(1156,14429937811),(1157,15101296841),(1158,675603172198932567),(1163,202318528970829),(1165,3449175),(1166,3383639),(1168,563016481593196636),(1169,12550815901),(1171,3547439),(1172,120410617782426),(1177,3416445),(1178,16442663000),(1181,12550766745),(1182,10537345171),(1183,12550611091),(1184,120409073827982),(1185,945853786403782744),(1186,102814740168794),(1187,102816082477195),(1194,14698602643),(1196,3383631),(1199,3416411),(1203,8486484121853924925523),(1204,9298212978622351540266),(1205,1612355193964904486),(1206,1117016417008984216),(1209,8634112177563386011744),(1213,1135030266030686301),(1214,16913375441),(1218,8486484158686758821927),(1221,2028466291749552949036331521163270),(1223,1532061),(1224,1396146124410445865),(1233,13651153631026661179442),(1238,111829918476942290041921591),(1240,120960977617083),(1241,12765561280205473407005),(1246,1396179110363324454),(1247,8389484641),(1250,8486511163792654278743),(1251,14497276099),(1255,15705268371),(1258,98967590404112),(1262,126455918223462),(1263,8634040080387332194393),(1264,166029410222097),(1266,136904298914000),(1269,10335953035),(1270,1711436585058926652),(1273,202318528995408),(1274,3449191),(1275,8302030249098034733250),(1279,1013429227600052418),(1282,1139534413803233425),(1283,1013431426891710658),(1289,14429839495),(1290,11543978119),(1291,139104060383445),(1293,12148129936),(1297,9298212941231439978587),(1302,1504258906900848714),(1308,14698373298),(1311,1013429226861772953),(1313,1163291),(1314,15680200893645053157423),(1316,14698127502),(1318,111829881506892948957519927),(1319,221199),(1320,873797295770296466),(1321,14698430651),(1323,1062978719843696715),(1325,102266662387770),(1328,12987070831177098764368),(1334,2039979),(1335,1135035764394033254),(1336,120409074057386),(1344,14429593735),(1348,129665780637790831972638742),(1351,15033565265),(1352,15101296721),(1357,183623139598350),(1358,120410617757883),(1360,13651730146204790308914),(1361,37783396502000237560561704),(1362,12618009843414642122777),(1364,100067639132214),(1366,11745280135),(1369,1117015860943978528),(1371,139102986576077),(1372,981886983818403975),(1373,981904030141407378),(1375,1228815),(1381,120960977551547),(1385,139103993299149),(1386,1630361895557619754),(1398,9150598488137263153296),(1399,11745304711),(1401,118761685926041),(1412,16979337304),(1415,1053945129088696492),(1419,6369300612288459218998474782474287),(1422,12619077197077225750535),(1429,130307833028751),(1436,13020651674),(1440,873796744135131270),(1444,120410684416142),(1445,139102919409821),(1449,100615448510550),(1455,963870386017198219),(1457,8486511180284925698087),(1459,11585118260682304167978),(1469,14698094739),(1471,47153715432770366409023521),(1473,6715105786323058212893),(1474,1753174),(1478,873797845257437327),(1480,139103993290957),(1481,995415378779332754),(1482,103371643899063401802555474),(1487,6862891440531216744481),(1494,282281160255261575416230772770),(1496,1053921484755820559),(1499,96217066496016),(1502,16711516295),(1515,247615514129579596624601300998),(1521,1135030815786868892),(1522,15100223569),(1525,1013428126678753425),(1530,16644907233),(1531,13355929156955920621615),(1532,13208413748961638539311),(1535,9150548930945954291766),(1537,74959009283906837427200087),(1539,1117015867252736089),(1544,104581381609640741120475162),(1546,1417262),(1549,16644472984),(1551,9298167934925336166493),(1552,100067638911030),(1554,1013428127618662594),(1556,10268844167),(1557,886440030163260558108099764314),(1558,6510313560),(1566,139104597393589),(1567,1135033558256771143),(1570,11437373171306787553299),(1571,15100256337),(1572,1504258906229186574),(1575,11745280145),(1576,1612355193965043750),(1580,1117021365884239977),(1581,563008783468159035),(1582,136351522848888),(1584,14698029195),(1585,14698274955),(1586,15705358383),(1591,15235186860),(1601,103367622207080622914215958),(1607,14698127495),(1610,128654941454442),(1614,8633913996085943459883),(1616,1121520016233693378),(1617,67707889381477186628796509),(1619,47153494062834282639663137),(1620,702645114417979425),(1622,623996741465771012956850684001),(1624,126455918198886),(1626,9150620988537844391975),(1634,8634112112688173015079),(1635,13356005718149585920047),(1638,9150688561780017922200),(1641,96217603448967),(1646,1360145915297783825),(1648,11745312913),(1650,10537279627),(1654,1013428676434567313),(1655,1013416579323601041),(1658,119858848432218),(1661,64684246752438998931751055),(1665,111230326025554214737682522),(1668,1013424279059447961),(1669,1013430875457790097),(1674,6641602571443454615585),(1677,1121520016233611421),(1681,9298122867041077305433),(1682,981863889644150799),(1683,11142815284410213326886),(1685,76170370100764090078830625),(1687,12550750365),(1702,7896044216647773003834),(1709,12323438469908307566606),(1715,9150598488137800417432),(1719,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576113 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b402e84010b69 0x2e401885490f8e 0x10ca05cc07700a6 0x333450b83a505d2) (w 0x2e4411c8a3f058e 0x12b448588c3027e 0x14c3038461047a 0x96c1dc849a827f)) (q (w 0x1fd428282210afe 0x1b2c13784ad087a 0x51e090865906c6 0x28fc454857f0dc9) (w 0xf4693814707aa 0x152402080b70356 0x4844938a05170a 0x40a0a3c1fd0dfe))) (q (q (w 0x2e140a3874103a6 0x1dc03780b9027e 0x11943024147940a 0x13ec00c803f01ca) (w 0x26c28181c909f2 0x10404283710ab2 0x7f430986e105a2 0x2114429835906c6)) (q (w 0x51c39d87f10f42 0x1f1c5c28107140a 0x7c03b80530172 0x57e04485028033) (w 0x228462280e302ca 0x13244b587f70ebe 0x1040d584db0e06 0x19644fa82cd0a92)))) (q (q (q (w 0x2e14283812101ea 0xbcc22686f882eb 0x6c1cf8bd70b22 0x4440868b9506e6) (w 0x1a74365865909f2 0x48410e87a90c46 0x38c0f7849b06c6 0x214c4178d6f0e42)) (q (w 0x1de43d088450eb2 0x1bc00c81750fe2 0x2e45c2813f0f8e 0x7c03b85c100a6) (w 0xc7466289bc8033 0x104a05cc1210cb2 0x233405a80110422 0x139c62e401184de))) (q (q (w 0xc0205ac211192a 0x2d416841118172 0x10405c80b6816b 0x134c0088b85016a) (w 0x6bc07a89f504de 0x6bc3228900816b 0x101421f41e1887e 0x13c448241e183c2)) (q (w 0x14c05c87f10fee 0x10ba0f8c0f513ea 0xa64182843d1366 0x1f9c400880f042a) (w 0x1dea0f9c2bb057a 0x185c21e83ab0bd6 0x2e541ea8729095a 0x7845c28c2b06ea))))) (q (q (q (q (w 0x2d40f8804103e6 0xd8c365869d035e 0x2d602980f513ea 0x9942a682cd05a1) (w 0xf542a7841906d6 0x2f4256890b170a 0xd8c34e84c108c2 0x306a0f0c5cd00a6)) (q (w 0x78427488c50022 0xd644244011816a 0x32544ea8cf503f7 0x80a105c21105a2) (w 0x48449382471762 0x6d466e884e8443 0x10405b82210356 0x14c09089270416))) (q (q (w 0x85c0cf8a04816f 0x1ca418640b7816e 0x216403f875a833f 0x2de05b8c1a8453) (w 0x23140f08011170a 0x4600f8019016a 0x3c200cc3ed0655 0x156c19540f18c0e)) (q (w 0x27941ff80d1095a 0x2b4c14c422f8aa2 0x90e08d83ca846b 0x152402085e50316) (w 0x2e140788235087a 0x6432f8275045e 0x3c61af81028033 0x2400780130f8e)))) (q (q (q (w 0x14c09086590032 0x8d61128aa08033 0x1cc3a786f10ea9 0x92602984ad07aa) (w 0x9663a780e305f9 0x24042a182f70f81 0x844214824908e6 0x159c2bf81110082)) (q (w 0x9d45c28259044a 0xa240d7869d0cbe 0x641b188d1045e 0x8941bd8b848223) (w 0x202c4008061101e 0xa240d781110fce 0x16b400c80f50de6 0x1bea008c01f0022))) (q (q (w 0x9261d787a708c6 0x16043c982eb0dc9 0x1fe43f887f709e2 0x27fc3d68c2484bf) (w 0x21544d1836b0672 0x152402081ab196a 0x14c12f8225137a 0x7f437f81210cb2)) (q (w 0x1fda12fc0f50de6 0x35a131c7f117f2 0xd7c50d8365191e 0x1d645bd82d91a12) (w 0x8944de81ab03de 0x19442a4804104c6 0x196412f8b850016 0x2e07a89f50242)))))) (q (q (q (q (q (w 0x24007801301e1 0x2e09086590016 0x2e1406bc2630205 0x1c8a078c0f513ea) (w 0xb34278869f00fe 0x3d44fa8bf884bf 0x9940e9874084cb 0x73c073816484cb)) (q (w 0xf5413bc8a10e06 0x6ac622826504da 0x2e1428385490082 0x3d44fa81210cb2) (w 0xa06005824901e2 0x13940a984790b4d 0x2a6c04c81bb05ca 0x2142ac85570406))) (q (q (w 0x1a24309873b06b2 0x1b84090892706c6 0x21143d081fd0e1e 0x80419f849082a7) (w 0x126c10e84850b16 0x1c840f7807f06e6 0x1040a982d90eb2 0x21543bc889f0a92)) (q (w 0xa043d0884510a6 0x249c32c86e101e2 0xd8c09081fd0d3a 0x2c1248b8500f2) (w 0x7320a9c01f0022 0xafc00988b30a82 0x440058153056a 0x16044d64153803e)))) (q (q (q (w 0xf441768364850b 0x3cc200820f0962 0xaa65f287a8850f 0x7f437084f10ab2) (w 0x21840418834855b 0x25f429242bb8fee 0x18dc33a80590052 0xc02e89eb0116)) (q (w 0x3cc2da871901e6 0x15241be81dd0e32 0xd9c42a40298986 0x1663f8885312ce) (w 0x1524020810904c5 0x19640148b8500b2 0x3d437989f50242 0x3a411685b48053))) (q (q (w 0x22e01480310a92 0x3a607a89f518a1 0x218441a87cb0efd 0x9940d58cef01d2) (w 0x27d402082630052 0x3a60458b8501ea 0x20bc67787cb0ef1 0xc8c386806a81e7)) (q (w 0x6ec172801b007e 0x155c0e184850392 0x26c1018a9b0132 0x2141ac83710d3e) (w 0x20bc42a80f30e76 0x14c08380e9108a 0x249c1b186890c26 0x7f437081210c02))))) (q (q (q (q (w 0x152402082630052 0x22c5c280f513ea 0x6e00f801102a6 0x33430a80870a05) (w 0x6a4165847d0cc6 0xdb42c68485021a 0x7bc1b9807f06ee 0x1d645ca849b01c6)) (q (w 0x214c41788550e42 0x6c1e18175108a 0x2e142a4804104c6 0x19644fa80290116) (w 0x48407a86230d3a 0x54c00f805306c6 0x7d42a2401b8022 0xac415e81b70a4a))) (q (q (w 0xad4004800f0026 0x6e008801b007f 0x6ac12382ad10b1 0x19bc273867e80d7) (w 0x1046318aef0d22 0x2dec07a89f503e2 0x22e1ac8512810f 0x1a4433f809989e2)) (q (w 0x318c577801511e6 0x3360d582208137 0x27d404d804104c6 0x29bc04dcb7b01ea) (w 0x42616c8287170a 0x54479808b0d21 0x8541a48a1309e2 0x25540f8804118c6)))) (q (q (q (w 0x5602984c1017a 0x97c43086790e81 0x4340358128821b 0x2e140cf82cd0452) (w 0x1b841b1869d002a 0x24a00ac10903fa 0x268c44f836b0262 0x1ae3f8822501a6)) (q (w 0x15044a1836b1729 0x2f44e78b850e42 0x214c427885500d6 0x1a742608109002a) (w 0x14c07a86f306c6 0x433a8af2802b 0xa1c20088cf00ba 0x216c142883080d7))) (q (q (w 0x1fda049c7f310b2 0x24c25b84e70146 0x8143884093970a 0x316448b82cd11ba) (w 0x1b84423885910b6 0x1fe4045872c8147 0x20dc1ac810a8117 0x6fa069c743187e)) (q (w 0x13c406985130696 0x20d40fd87408213 0x7f410a80a30212 0x1ac5c280f513ea) (w 0x91c62c84da8147 0x28c02082630356 0x3d437989f50126 0x28e0358b85002a))))))) (q (q (q (q (q (q (w 0x222c084c2d10081 0x1fc4417884f10aa 0x5421486d50146 0x83c1b284b08147) (w 0xaec36683d502a7 0x85401b8be300d2 0x48430083630d96 0x16201bc1fd0e1e)) (q (w 0x10401b8b850126 0x3d437989f503e2 0x161201bc0a3002a 0x7f437081e7055a) (w 0xdc01884af0696 0x1ac442a4093802a 0x12bc1a58093109e 0xde01b80150062))) (q (q (w 0x8a437082150219 0x2e1405181fd059a 0x2441b1869d006e 0xd8c34e82cd0452) (w 0x28c01b8b85033e 0x2c7416584d48123 0x1fc5ca844b0a1e 0x1c8462d83050a52)) (q (w 0x20bc42788550eb2 0xf0c048884510a6 0x28c01b8b85033e 0xd8c34e8689002a) (w 0x10a436a80f513ea 0xaa4289401580a6 0x202c40c880f09e2 0x7c00d8015102a)))) (q (q (q (w 0x274396401b8022 0x2460d589bd006f 0x48432c85490082 0x52418040938522) (w 0x9242a48b850082 0x295a049c2910126 0x8c42ab83450a4e 0x130c2a4804103ba)) (q (w 0x7f437083630d12 0xa4439d83590fe2 0x38c0b3409d8126 0x15245c280a38082) (w 0x1d6439d809d0492 0x9d404987f1108a 0x156c25640938522 0x15a04ec3ff13ca))) (q (q (w 0x9d412c8b8507fe 0x2e1202bc3630d3a 0x26f402b809d0602 0x19642a480410356) (w 0x1fd2086c0930242 0x77613881bf842e 0x14e20f3c6030062 0xdc09681f187fe)) (q (w 0x4342a4804103ce 0x46c17a40378126 0x9d404e8b850bca 0x152404187790bba) (w 0x48430083630d96 0x20bc3f881fd0e1e 0x43601b88550126 0x1d645c280a30e75))))) (q (q (q (q (w 0x9d40f881e70a92 0xdc3f88845021a 0x18fa01bc03f0126 0x12b425784090cd6) (w 0x117c3208ca0807f 0xa4404e803f140e 0x5b467d816e807f 0x7342dd84ad0722)) (q (w 0x15344e785410e72 0x24e2608053017a 0xfe01b8275007e 0xd4c1a782a108a9) (w 0x17ac4f982fb073a 0x1fcc02b876b05f2 0x1b842d687f90fd6 0xdc01f85dd03fa))) (q (q (w 0x36a02bc603087a 0x1040d5824704e2 0x15e01b8057042a 0x1a1c26883590685) (w 0x1fcc045872d060a 0x822045c7f90fd6 0x9c468d82110696 0x1dec38688308147)) (q (w 0x13cc24740bd90b6 0x71c26b87730a52 0x2f425b837b01a6 0x6140d382cd0146) (w 0x26f45c285630082 0x196404e80b9044a 0x7f438781210c02 0x22c07a86f313ea)))) (q (q (q (w 0x10a436a803f00ae 0x2e601b83630d12 0x96a051c2cd0145 0x20407181e5018e) (w 0x1d6c05e8c950b4a 0x154a040c8470e7a 0x3122063c16f1572 0x20403880c700fa)) (q (w 0x33402080a304e2 0x22c05c81f1170a 0x1b2c344805704ea 0x484300865906c6) (w 0x10a436a81fd0e1e 0x277202bc03f006e 0x2154445804104e2 0x15c3f8882f109e))) (q (q (w 0xdc21486d5007e 0x1cc41ac89f2807f 0x1ec020821500af 0x1f9c4058819101e) (w 0xdc0fe86e1007e 0x4600f80110036 0x2e1439482830fed 0x2060fc81de8037)) (q (w 0x862045c20d0081 0x7e450d40a383f2 0x33652880408173 0x10206dcaef0081) (w 0x2e34020410d976e 0x69e6278040825b 0x1020e3c6330081 0x338402041df928e)))))) (q (q (q (q (q (w 0x7d60fc8b0e83cb 0x16d20fdccd30081 0x8ec020420583f2 0x8360fc85e48413) (w 0x102107c5af0081 0x9ac0204207840e 0x85611980408423 0x10208ac1150081)) (q (w 0x2ab402042138426 0x30e06180408433 0x10208fc11f0081 0x7cc020422998c6) (w 0x106105804083e7 0x7da074c1f901d1 0x328c17941f7808a 0x26f40d5805883f3))) (q (q (w 0x1fb404787f680b3 0x42608484be811f 0x694105c46d06dd 0x30a45fc867e834b) (w 0x9da119cc6116f6 0x26f46228233180e 0x3d432c89f504c6 0x7c0fb80450242)) (q (w 0x7c0fb82650356 0x19ba119c1030a0e 0x8ee6308b7b1852 0x1d640bb820b0ef1) (w 0x11b408981608417 0x5e43bc81310da6 0x20ec105823b0e76 0x3172089c01f0466)))) (q (q (q (w 0x11413784fd0f06 0xea0b0c217003e 0x246c4fa868917f2 0x7f407a83630d6a) (w 0x99201dcc070a2e 0x114029803b02c2 0x2c2201dc01f03ee 0xec41d885307be)) (q (w 0x7c0fb81030226 0x10dc05f866e8077 0x1de40988c8f02da 0x30b421e84570706) (w 0x20ec429885507be 0xec00f81f70466 0x594073815e8227 0x27d44508703098e))) (q (q (w 0x19640d58c4501ea 0x196402c81318242 0x16607a86f30242 0x44c283808f0206) (w 0x23e00f81f70076 0x20bc42a83550c19 0x44c047883b10a6 0xee00f81f70076)) (q (w 0x24f43cc860d11e5 0x1fb2047c27b12f6 0x44e00f81f70262 0x3144de827114b5) (w 0xec0d581210cb2 0xec10b810305be 0x48432c809082bf 0x58613a84be8123))))) (q (q (q (q (w 0x40c28d80c50122 0x7c0fb805302be 0x3bc16b40c58076 0x2a940b781710e9e) (w 0x1fb409c82cd00fa 0x57c4de813082bf 0x3d448d81210cb2 0x7c0fb83630d12)) (q (w 0x40c16f85070356 0x24409841658076 0x3d448d850702be 0x7dc08183630d12) (w 0x20ea048c165003e 0x7c0b2809102c2 0x49c17a40918076 0x6a425c88550d8e))) (q (q (w 0x5864de8a4d0356 0x1fe406c84431219 0xdd40c481610156 0x1bcc09086590316) (w 0x9d46a6416181ea 0x1fe41aa84430676 0x5960fe86b50fd6 0x5840b2814905bd)) (q (w 0x26f408941498a0e 0x14c3f6883b16c6 0x40c09086590a0e 0x6ec29884fe8227) (w 0x107c2ab83470406 0x215439d8a61010a 0x52454781650262 0x249c344811302c2)))) (q (q (q (w 0x4841b186b50dc2 0x314048810303fa 0x114283803b0b5a 0x8d201dc01f03ee) (w 0x82c0cf80e1096e 0x3d43798045010e 0x57c3f8408783ee 0x237427880f88123)) (q (w 0x4a40d28c5d09fa 0x30540fe8087118a 0xec139800d008a 0xa946544087803e) (w 0xd8c344809b0926 0x36c337409b83ee 0x4a4547809b097e 0xec1398087139e))) (q (q (w 0x329a043c01f0452 0x32c204dcca901b6 0x305408f822504ae 0x3d437987330512) (w 0x273c0c1809a818b 0x1a2404880c50252 0x21c07a83631236 0x9cc00681f70452)) (q (w 0x139a043c03b003e 0xdba048c0f513ea 0x42404888c50082 0x4a4547827b087a) (w 0x9cc00681f702ba 0x10601d801f010e 0x5c406c88ed0155 0xa241aa80a100fa)))))))) (q (q (q (q (q (q (q (w 0x1a2413980450082 0x7c0fb808706c6 0x85c5de40418076 0x28654789f28123) (w 0x1b84006812901a6 0x7dc01d808703fa 0xec6328041003e 0xea020c5470077)) (q (w 0x53c32e408783b2 0x86c20a40ab82aa 0x14ea062c29d032e 0x5f425d8bf70b8e) (w 0x182c2f886290c5e 0x196420a81ef1322 0x18045b384290daa 0x34e0e581f70242))) (q (q (w 0x23da070c44510fd 0xf8410f40f99852 0x323c02f88f68213 0x3e2089cb4b1492) (w 0x2dec08981b318c2 0x5b408d842c81f3 0x7dc3f580dd01b2 0x37407c816281bb)) (q (w 0x3dc3f687f70036 0x10a432c895f063a 0x10400680450242 0x2e7a07bc01f010e) (w 0x3e63f6811301f2 0x13f463789350399 0x44e10b804518ba 0x28e45680750145)))) (q (q (q (w 0x48449380f90226 0x21c00689cf0472 0x1044628053003e 0xbbc171411381ee) (w 0x47e3f687eb06aa 0x1143fa80751159 0xd8c4938689023e 0x3446281130242)) (q (w 0x3dc00f80870082 0x44e19487ec80eb 0x9e208fc04100ea 0x4844938a4900fa) (w 0x47c020801f010e 0x1ab40aa87808263 0x30b40b7811b137e 0x48c614808d180e))) (q (q (w 0x1f1c043804518c2 0x1d4098811f00a6 0x3400f80f7139e 0x48449380a30082) (w 0x21c020800d023e 0x210c06288b48263 0x91c0c281311082 0xec07b84cf023e)) (q (w 0x1b540fe870f0dc2 0x10400680750852 0x222c3cc40c5810e 0x339449e8c2911e6) (w 0x52602287aa8263 0x9a41b582511835 0x1140988c070b36 0x1b5407a891b01ee))))) (q (q (q (q (w 0x7dc08f80c50852 0x7c020800d00ea 0x5440694131810e 0x1444265832f116e) (w 0x249c0de8bf7026e 0x10a436a81210c02 0x15043be40d38396 0x34ac19d4137927a)) (q (w 0x34c25a8137180e 0x133c0228131151e 0x7f435a80f70076 0x68c0d48185018a) (w 0x3403a811f048e 0x534043801f0082 0x47c0e580c512d2 0x21c020800d00ea))) (q (q (w 0x161c1aa827a8077 0x180458b81fd0e1e 0x7c0fb80410242 0x1d401d897b010e) (w 0x2cac161403b818a 0x10408940759696 0x292403e807504f2 0x21c0208121124e)) (q (w 0x273c07c4075803e 0x19640068289063a 0x21c020803b0242 0xd544f940c5803e) (w 0x2dfa069c7ed0ff2 0x28c63082750122 0x5a2048c121124e 0x273c04888430256)))) (q (q (q (w 0x3403a80c501a6 0x10401d81fd0dc2 0x102a03ac01f010e 0xa2418e80dd04ea) (w 0x48432c800d008a 0x10401d842912be 0x24603a801f010e 0xcec127835b1a45)) (q (w 0x6fc54782751a56 0x34c0e5831d12d2 0x3402282710122 0x19640fe86e10d6a) (w 0x21c020803b0242 0x7e03a801f03ee 0x7c3e880490069 0xa6c0a8401f80a6))) (q (q (w 0xbcc08780950616 0x213441b818d0f02 0x67a01ac3630d96 0x11400f87f1028e) (w 0x2ac282403b8022 0x140c1018255077a 0x211441780851536 0x28140a381eb007a)) (q (w 0x1bc0fb8495020e 0x440228077027e 0x1b2c3448103003e 0xec090892706c6) (w 0x1f407185028083 0x5d406388450eb2 0x1bc0fb803b0082 0x440228077027e)))))) (q (q (q (q (q (w 0x169a01dc103003e 0x80c23c84e5029e 0x21427c84fb0aae 0x40c39d869f06b2) (w 0x7f438786e10476 0x21143d08121124e 0x116415c404190aa 0xe04238868f0f6a)) (q (w 0x1ea41ce82cb09f6 0x126c03f8223043a 0x1c843ac8b9503de 0x21543bc889f0082) (w 0x1e43d0884510a6 0x1074005828101e2 0x7dc022801f00a6 0x7f4387803b0022))) (q (q (w 0x7da005c3630d3a 0x108a020c01101ae 0x5fc313846501ca 0x13ec16781510e1a) (w 0x21454d81c90386 0x3cc39d83710d3e 0x21144298855105e 0x41c08180e90f42)) (q (w 0x440fb849500a6 0xd8c34481fd0dc2 0x7c01481210c02 0x3d44fa800b0082) (w 0x38c160406f8076 0x214c3908759172a 0x104037810300b2 0x1a744fa800b0052)))) (q (q (q (w 0x141c029836301ea 0x440fb8045003e 0xda005c5470076 0x1552014c01f0222) (w 0xee00f809d04e2 0x89c256898b03d9 0x108c07682cf07b6 0xdd407183270782)) (q (w 0x1fac3a7803b00a2 0x7c029878b0fde 0xee1b186cb0d3a 0x2e00585470051) (w 0x7c02980770f8d 0x11ac52281028053 0x205427880291032 0x440fb800b1016))) (q (q (w 0x6400f400b8a8e 0x151c005801f006e 0x23140f080b68017 0x7dc00f800b016a) (w 0x1f428140118022 0x7c00580148033 0x26434c40158022 0x202c40c807b0252)) (q (w 0x243f3880f102a 0x460058011002a 0x118411e890314b5 0x4200ac01f035e) (w 0x34400d402983b2 0xa4357872d140a 0x1fcc00f83630d12 0x6fa00dc7eb0016))))) (q (q (q (q (w 0x2314357872d01a2 0x543f5801b03b2 0x441b186890fe6 0xa6200ac01f0016) (w 0x118436182c5156e 0x6e00f800b035e 0x1a7c16484ef008d 0x14201bc73d0182)) (q (w 0x3441ea875b08de 0x20c401b855d140a 0xa4118831d10b2 0x7f437089bd0342) (w 0x48432c83630d12 0x7c005801100a6 0x157a020c01b002a 0xa6c14b830701ca))) (q (q (w 0x21427283450a06 0x1dec39e812506b2 0xd8c34488471062 0x11e0d181a9030a) (w 0x17da02ccd251159 0x49c08781e9043a 0x132c25d86c70d92 0x72c02c859315aa)) (q (w 0x6140d481a3008e 0x1ac50280510442 0x1b540908601124e 0x5426780530852) (w 0x10427481d90036 0x306c00f800b0022 0x560058041118a 0x203c39c831d0051)))) (q (q (q (w 0xad415980130fce 0x2c0908659002a 0x125c490401580a6 0x10633c872c8037) (w 0x1d3c4a1804d00a1 0xb6416283d513ee 0x273c2a0804104da 0x14c00d83630d3a)) (q (w 0x1fe43fb87f30a52 0x11e00f800b002a 0x342c551843d0c8d 0x7643838041038a) (w 0x1fdc0fe86e1099e 0x1fac343852911e2 0x1fe400f84290daa 0xfcc224404d8fe6))) (q (q (w 0x2a8c24d842507d6 0x1d3c0148707038a 0x1a1c25d86c7009a 0x6c02387eb11e2) (w 0x1fe43f987f70a52 0x1b540fe86e10fde 0x4400a84cf0852 0xf3a023c01f0016)) (q (w 0x1cf454d89a3076e 0xc74118885910b6 0x1ac16c805103b2 0x1bcc1b1868900a6) (w 0x48432c822501ea 0x16740648474809b 0x1d6c0dc801b0736 0x10a4026807900d2))))))) (q (q (q (q (q (q (w 0x268c0c281fd0dfe 0x160407a86f3044a 0x76418e885910b6 0x1360908659137a) (w 0x216c026809f1061 0x19640ec831d10b2 0x2c00880150242 0x14d2026c047003e)) (q (w 0x46c100816d090a 0x88439e84e5010a 0xa7c4238121124e 0x2c3bd801510b6) (w 0xb8427d847880df 0x281c3d4849b0f6a 0x9b416283d5087a 0x216442d877b00de))) (q (q (w 0x540fe870f0f4a 0x7640058079008e 0x1be026801f0022 0x48449382d90145) (w 0x440ec804700de 0x129c1554075803e 0x9b41628c6100fa 0x1d460d80b90402)) (q (w 0x1e40ec806f0396 0x2c0088121124e 0x1be0268047003e 0x1c3c0ab827f0b4d) (w 0x1084272407583fa 0x2f5c23c80750b8e 0x8041a2855709f2 0x68c0428359083e)))) (q (q (q (w 0x1b84110873d0352 0x249c1b1868903fa 0x2c3d288470242 0x2943e5877a80eb) (w 0x14c035805100ea 0xa40268047003e 0x216c037883110b2 0xf0203ac0150016)) (q (w 0x38c10d857f07ee 0x1444ef81ef0e2a 0xd8c34e81fd0dfe 0x2fac10240778eb6) (w 0x216403a80770052 0x7c005804d00a6 0x288c23c87b480f7 0x1ec27c84fb0ef6))) (q (q (w 0x12b41ea87a90936 0x216c03a80770062 0x1c3c3d288591062 0x5400f805303fa) (w 0x1bc02680470016 0x16425a8ad480eb 0x1ac0e58cef026e 0x12d46634077803e)) (q (w 0x2fd421e84ed006a 0x6a46148d0b05ba 0x1dc5f1806b0346 0xa403a82470342) (w 0x1b540088047009a 0x7c2148121124e 0xd6005806f002a 0xd402c86af00e1))))) (q (q (q (q (w 0x1a240fe870f00ee 0x180449383630d96 0x5421486d50242 0xa403a806f009a) (w 0x8740584035808e 0x2b540f7852b0976 0x72c41b87610b26 0x143c1a088ac80b3)) (q (w 0x20d43aa852900fe 0x14bc5d640778396 0x2d9c03b859315aa 0x1441ea817b00b2) (w 0x7f437f8beb19da 0x180449383630d3a 0x72c21486d50242 0x68c0c28053040a))) (q (q (w 0xc402e4059848e 0x1f404280c700e2 0x1d401a8059115a 0x11c026806f0052) (w 0xd8c36581fd0e1e 0x7c0908601124e 0x4600a8011099e 0xad4294801b0b91)) (q (w 0x206440a82bf0566 0x54008880f0037 0x762008c01f0016 0x1fcc39687eb0d5e) (w 0xa241b18689035e 0x2c008865f0222 0x7bc3ad4015803e 0x196400a82250266)))) (q (q (q (w 0xa2404e812100a2 0x2c32f811104ea 0x56008801f00a6 0x7c00882910081) (w 0x2c3f980150ff2 0x4413a803a8053 0xa842c740358052 0x10f43b582fb1136)) (q (w 0x16b400f86030bba 0x12ec32686f70082 0x10a438786d50d0e 0x7c4028889d03fa) (w 0x1fcc01487eb006a 0x133c029800b0ff2 0x7c0088015007e 0x46c10681d88053))) (q (q (w 0xd613a809d0e36 0x83408d84e50441 0xa7c01a81d90196 0x2c423885b0ef6) (w 0x1e40148015007e 0x7c008829104ea 0x48449380a2806b 0xa4401a803b83b2)) (q (w 0x7c0088015007e 0x177401b40358052 0x8c44de80bd0342 0x1b8434486590c02) (w 0x8941b1812103b2 0x4400a803f03fa 0x2c4188029003e 0x640634037806a)))))) (q (q (q (q (q (w 0x211c01481290bba 0x2c13a875b01c6 0x4401b81f100a2 0x66029801f006a) (w 0x6439e816703b1 0x7c43ad805101c6 0x2c423803704ea 0x4400a803f00a6)) (q (w 0x6601a8029003e 0xde09086590639 0x7c4063807d02d5 0x17740ec803704ea) (w 0x7c0088015007e 0xec00c80350052 0x5401f80290032 0x7ca00ac011003e))) (q (q (w 0xad43038811006e 0x1b2c40787e70566 0x2c00a801106c6 0x1944004011803e) (w 0x15c09481cb1116 0xacc00480111032 0x1f9c1588013001e 0x1b540fe86e1101e)) (q (w 0x2e00580150852 0x12c4370834b0ab1 0x14c00b833703fa 0x2814068847e8023) (w 0x7f43c986ff0e56 0x1f843ed84f10fa2 0x5600f800b00a6 0x1f4412482d908fd)))) (q (q (q (w 0x1e4c39581fd0dfe 0x13c400a801f0022 0x14c00587db0fc2 0xa63e587d48033) (w 0x4400a87e30032 0x5c3b487cd09e2 0x2c3f087db003e 0xc6c3ea401180a6)) (q (w 0x10f40dc87e3035e 0x5c3b48337095a 0x27b200cc0530fba 0x1f8c14f8513188e) (w 0x1da43e684f1002a 0x1f843ed801f002e 0x440fe870f0fba 0x1692008c00b00a6))) (q (q (w 0x1cac0288015810a 0x197c081822f006b 0x443ed801f0fa2 0xd201bc00b00a6) (w 0x1f5414881030ab6 0x1c3c36586010106 0x12b425883630242 0x1f443e6833703fa)) (q (w 0x1f6c00f80170ed2 0x2c01b87e30022 0x92401a403b80a6 0x14c3ed87d10522) (w 0x1f8c01d81030052 0x5c3b487cd006e 0x4400f80530016 0x14442487d48053))))) (q (q (q (q (w 0x234411781af0696 0x1f6c00f87d10512 0x14c01487dd0022 0x10f417d40358016) (w 0x14c00b8337095a 0x1f5409288d4806f 0xdc13a80930077 0x5c3b487cd053e)) (q (w 0xa43ee80350fc6 0x7c00880530016 0x62014c5470023 0x240c55440198d36) (w 0xd6462805308c2 0xc1447e8b8309bd 0x327401a87d50fba 0x4400b876903b2))) (q (q (w 0x1f343f080290032 0xd600f800b00a6 0xbec395843d0589 0xa7c3ee87d1048a) (w 0xec02980170ed2 0x6401a87e3053e 0x7c00b87690f9a 0xa43ee87e10022)) (q (w 0x2aa200cc0530016 0x14c13a82710caa 0x1f8c14f82fa806b 0xcdc256843d006a) (w 0x14c3ee80170ed2 0xa4408b81d8806b 0x127a01bc0530fa2 0x14a401b87d5060a)))) (q (q (q (w 0x1f7401a82890fc6 0x1da400880190052 0x7c00587cd002e 0x974018400b80a6) (w 0x10f412140118eba 0x661ba85ea802f 0x73200fcb930eb9 0xa640981930322)) (q (w 0x1e6201ac1b10fc5 0x21ec42840378e16 0x1ee416687208077 0x1c2c3ac403f8ba2) (w 0x2a241b140418eaa 0x7e00f8810808f 0x2a026c13b0015 0x75400540578526))) (q (q (w 0x1962bd800a80b3 0x2a037c1450015 0x4bc00540718282 0x1de09e800a80eb) (w 0x2a03cc28f0015 0x84005407b852a 0x1fe11b800a8043 0x2a041c93f0015)) (q (w 0x251400540879276 0x24e2d9800a8123 0x2a04ac5230015 0x17e400540999246) (w 0x28e338800a813f 0x2a052cb390015 0x1af400540ab9212 0x2d60ef800a8163))))))))) (q (q (q (q (q (q (q (q (w 0x2a05bc2610015 0x15ac00540b9931e 0x3063c6800a817b 0x2a062c0fb0015) (w 0x2b2c00540c79362 0x32e529800a8193 0x2a069cd2f0015 0x215c00540d783ea)) (q (w 0x3a654e800a81bb 0x2a076ca390015 0x229400540f1912e 0x3de146800a81e7) (w 0x2a07cc2d50015 0x29c400540438086 0x41e107800a81f7 0x2a087c2070015))) (q (q (w 0x85400541118422 0x45608a800a8227 0x2a08bc2a70015 0x30c005411f9282) (w 0x406080800a8187 0xd2005c1590015 0x22c5a4403586aa 0xc5c02b83d90117)) (q (w 0x444081811300de 0x14408a8142824b 0x444093c1fd0d6a 0xdec1ba84108257) (w 0x20ac41e812f859a 0x1bcc09587d71076 0x40c02880f51236 0x329a095c111024a)))) (q (q (q (w 0x20c05a816d00ea 0x166c06c81a701b6 0x1440248109008e 0x126400c40478222) (w 0x14408a804711de 0x444081812b004e 0x4bc4154019824a 0x246c37980191076)) (q (w 0x4ac013804901ea 0x44402881250206 0x301c0fd80c28033 0x11e037811107be) (w 0x47c05a879f0245 0xe3c023885101b2 0x1442db81150b92 0x1bc08184c10222))) (q (q (w 0x40c13940478032 0x462023c047016b 0x78c47a8199009a 0x1364e7879f025a) (w 0x11c11481e502de 0x41a023c06f0206 0x11c09340c381d6 0x3ae08182730222)) (q (w 0x264547808f1951 0x71c104879f00ca 0x44402881e502de 0x3ac08a80470032) (w 0x2dc23380908033 0x36c0ad408f8236 0xd8c3658c11011e 0x1d44bd811b0222))))) (q (q (q (q (w 0x11c00c8103004e 0x4d200cc0eb022a 0x21041b182cd0d3a 0x3ac02480191076) (w 0x66029811100a2 0x208c40d80e10ee1 0x41c0458316808f 0x40c03780570226)) (q (w 0xc9c02a88508117 0x47c1b580d900a2 0xc3cf81fb062e 0x1bc08881030116) (w 0xf840394003816a 0x104061807a80ab 0x44c0b680d91682 0xc02a83630d3a))) (q (q (w 0x19ba039c11100a2 0x1cc0874037806e 0x10602a804080e7 0x7c41381e5151d) (w 0x7ec0b980d90082 0x1ad434e80050f3e 0x13040fe836300e6 0x44402880190206)) (q (w 0x328c37a40058006 0x1c403a811b0122 0x3bc020407380ee 0x1a74045c21901b2) (w 0x141b186cb00e6 0x26608880510006 0xd5c3aa8c290e69 0x7c4bd81da816f)))) (q (q (q (w 0x6408184c10132 0x1dc03a80030222 0x33c0274003800a 0x39c07180e505ce) (w 0x42c2f586890d96 0x20f41b18973064e 0x1f5c08183750cae 0xb34415879b1072)) (q (w 0xc05a40059076 0x5bc081804c8007 0xc037822903ca 0x36413a8040803f) (w 0x16b4028800502da 0x10608883630d3a 0x1b2c020808b00e5 0x16b400283630d3a))) (q (q (w 0x3452002c11100a2 0x1df403280db0426 0x26c08184c10146 0xc00f80050222) (w 0x1dc03880750032 0x119c0134005814a 0x1dd441588430206 0x29408d8075000a)) (q (w 0x14c0018115003e 0x3dc13787648007 0x9c44484005982a 0x1401f40198042) (w 0x5b40b780d90412 0x1625680170222 0x86404780770d21 0x122c06c8c3f02da)))))) (q (q (q (q (q (w 0xdd400283d50782 0x14408a81131856 0x9f444983630d3a 0x49400181110206) (w 0x4342d2866e800b 0x5bc4e7807d0f3e 0x144081806f0452 0x41c03d40178222)) (q (w 0x1e7c57680650106 0x44c0b780b917c6 0xc0f28111022a 0x2122002c017000a) (w 0x1a44337887f188e 0x14400180db0122 0x1dc038811b0222 0x2f8c0948aec803f))) (q (q (w 0x19ba010c111022a 0x9e3a48c03015e 0xd8c365801f0041 0x1d408180170006) (w 0x6402b4003800a 0xd443d840058006 0x305467a8cb1192a 0x5c066877c802f)) (q (w 0x454138827d0dae 0x130403780770222 0xe00280030206 0x36407e803716a5) (w 0x7640298002800b 0x26141908b628007 0x35c1268c3c802f 0x1b41df4019833a)))) (q (q (q (w 0x21846418760803f 0xb6c0254021906e 0xfe0e08370806f 0x23d2020c08d02dd) (w 0x12e3cc88f3023a 0x3fc03b806f006d 0x1f5407087dc806f 0xf8405b404d8ed2)) (q (w 0xcd415b80470796 0xd8c47086cb03a2 0x65400b8266808f 0xd8c470897b06c2) (w 0x5e5478121124e 0x1e2027c9f3022d 0x1dc0388191031e 0xfc060406d814a))) (q (q (w 0xc0298a8104e2 0xfe052806d006e 0x7f437086c11a05 0x1cdc5b189e080e7) (w 0xd8401e803f00e6 0xd8c4708075151e 0x1bc0018121124e 0x2a0402980a5006e)) (q (w 0x654415403780da 0xf66148a8f0796 0xf2c41580550ea9 0xfc2a38046807f) (w 0x3e4028897b007a 0x1bc03a806d006e 0xde02980a50236 0xf2c3b981790e69))))) (q (q (q (q (w 0x30a43aa403d83ee 0x20ac3b9803d02ee 0x1d44bd83cb0122 0x3e4052811b00de) (w 0xde01b804503ee 0x1f543aa81d71069 0x1a4404788f2807b 0x81201fc07700e2)) (q (w 0xc07c80d1013a 0x29b40604047806e 0x30202ac05304e2 0x1dc038818f0336) (w 0x82036c053014a 0xf434e86cb05e2 0x14406c806906c6 0x1b40468a8102e2))) (q (q (w 0x1bc02380530236 0x8602a80a500ea 0x29403b80710301 0x2bb201ec05500a6) (w 0x8401e806f11f6 0x1bc01b804717c6 0x8602a80a500ea 0x8401b806b01f1)) (q (w 0x285402c80c0807b 0x84137805300da 0x1bb42768a6e808f 0xb4059802317ea) (w 0x9d403e802f004a 0xfc0778c2902e2 0x9bc01e8047098a 0xdc00180530042)))) (q (q (q (w 0x8e02d8021814a 0x960e0811b00ad 0x2c407f81e30201 0x1bc1c480ab0ea6) (w 0x239c02f816e805b 0x1c8a017c06f0b62 0xde071875903a6 0xf6020810502d9)) (q (w 0x11e01081ad0b11 0x105a02ac02103e1 0x1fc0a440599192 0xc202dc06f01da) (w 0x8e010875d0046 0x18ea02fc29103cd 0x8412583891252 0x3ec2b780c680d3))) (q (q (w 0x1484056801d090e 0x271200ec51d061e 0xdc03383bf059a 0x146c19a86b5123a) (w 0x3ec0c78041151e 0x10f41b587df018a 0x7406480e9013e 0x8405c800300de)) (q (w 0x76029805101f2 0x106010802d01a9 0x2a033c02d03e1 0x7f400b86b50e4e) (w 0xb4035c97b00a6 0x151c05c80030022 0x77400b406d8042 0x151c03680f9003a))))))) (q (q (q (q (q (q (w 0x8405c80530006 0x1042a3806a803b 0x8405c8003005a 0x16441d406b803a) (w 0xec02840598eae 0x1640a5806f00a6 0x3e40288c070a8e 0x14c001801d00d6)) (q (w 0x1bc034401d8172 0x74401289688077 0x22dc296402583b6 0xa454080a080b3) (w 0x24cc608889b0afe 0x1aec35b86a30bfa 0x1c403b87270d6a 0x25ec00680a50236))) (q (q (w 0x8c01080b90076 0x1cdc04283248053 0x210c415800b151e 0xc011803b0052) (w 0x3e40c34023801a 0x112416583268053 0xe8c60f845906d6 0x68c15185a10b3e)) (q (w 0x12ec12d86c70c5e 0x1dd411f80e30086 0x1d5c41c879b1086 0x133c05c806f0052) (w 0x7f438780f90042 0x10a436a80f511d6 0x34029802300a2 0x92014c003003a)))) (q (q (q (w 0x8c07c802912f6 0xc632801d0172 0x1abc39b4023803a 0x2e34a87270016) (w 0x2c4bd80191835 0x7f435a80b9005e 0xc006827d11c6 0x2e00e80230042)) (q (w 0x2acc0ff80970ead 0x14401081fd0d6a 0x8c0058c0700a6 0x6628f80788017) (w 0x14402f803714da 0x14c001854700ce 0xec0f8401d8042 0xac05e40238042))) (q (q (w 0x840b6816f16be 0x119c3aa402580a6 0x2792014c7610e8a 0xae01083ff0856) (w 0x6407180290eb5 0x9408d806f14da 0x7401580f900a2 0x11a00cc0b900a6)) (q (w 0x174102401d80de 0xc00e802b8062 0xaa00ec0190042 0x640108003005a) (w 0xb46328002805b 0x3cc3fa401d803a 0x2f8c57682170102 0x151c012807100de))))) (q (q (q (q (w 0x3e401080b90006 0x2ec2498844805b 0x1f401e80df014e 0x5bc1068b5f0632) (w 0xd2c029805102da 0x214c2488854805f 0x90407981c10516 0x2bb410b83c3000e)) (q (w 0x14c02880f90042 0xb1c1cb8d670696 0x27d40fe86e112da 0x74016800301ea) (w 0x1c403b80270032 0x23ac48388e3005e 0x14400180f504fa 0xe5c6b3802d00a6))) (q (q (w 0x2e40658be3058e 0x6400e896d01f2 0x132005c00b000f 0x25643518611149e) (w 0x151c1aa83350d6a 0x1f5c01987d5088a 0x14c01080b90ed2 0xcc00880348033)) (q (w 0xd2008c0530042 0x2c01980110082 0x3082008c02100a6 0xc143e1401d80a6) (w 0xc051801d0e56 0x1f5c01987d5088a 0x14c01080b90ed2 0x9c1c987e0804f)))) (q (q (q (w 0x64008800d0982 0x1d3401987d5088a 0x1f5c01080b90ed2 0x1e5a008c00b00a6) (w 0x3e402887e307c2 0x1da43a687d70022 0x4602980b90016 0xc01980230055)) (q (w 0x2c02980210022 0x1bc23387d48033 0x3e401287e30236 0x1da42a387dd0032) (w 0x6602980b90016 0x1f843ed80310071 0x84005803300aa 0x8e02980190022))) (q (q (w 0x9c400e80150e55 0x14400c87db0006 0x5600580530046 0x238c06c8abf068d) (w 0x359c13e81cf0696 0x14416680f917c6 0x54065805317fe 0x2c3ed80110172)) (q (w 0x2e00c80530046 0x1fc05f80950bc1 0x46037814902da 0xc0ee8ca90a35) (w 0x4405c81f7008a 0x151c01080530016 0x145c0228cac802b 0x11407c81f70006)))))) (q (q (q (q (q (w 0x14c00580110172 0x1c00a85470042 0x46029800b0092 0x2c029802100b5) (w 0xa41f08c2c802b 0x34078811b03a2 0x3e401080b912f6 0x7dc0088015008a)) (q (w 0x2c02480070016 0x64c3be400780a6 0x84038806f00ca 0x460e988528017) (w 0x560da8c510e75 0xc40038903010d 0x6607c80210196 0x5a00ec5fd009d))) (q (q (w 0x5e001801900a6 0x27aa011c02103b9 0xd8c470804b00e2 0x32c00380831852) (w 0x6540e840258032 0x64065897b0a8e 0x233c08d8a8f0172 0x2e400b8007004a)) (q (w 0x72013c0250196 0x25ec006827d032a 0x2a3c05c80190196 0x5a00ec027004a) (w 0x32c012801d0a8e 0x27ac09140178172 0x8461480230016 0x2e02280070106)))) (q (q (q (w 0x17f402786b100b1 0x341b1827d0d12 0x2a3c02280030a8e 0x6400b80cb0016) (w 0x7613a8006801b 0x7413d80110e81 0x2c547800d0a36 0x7dc02480cb12f6)) (q (w 0x640298003002e 0x43fa400b8172 0x1c005826f042e 0x1cf2000c0cb0042) (w 0x1b543a187350d0e 0x15b425a85470852 0x2aec13a826f0b56 0x2e407c8be302a6))) (q (q (w 0x411680830196 0x3600380210016 0x22dc00bc4790935 0x8ac06f82cb09f6) (w 0x2a6c34f8557068a 0x3e40658359010a 0x249c1b1868900a2 0x8b413e85fd0242)) (q (w 0x2c13a80530042 0x151c1ea8003000e 0x2e407c8be302a6 0x2c000822d0196) (w 0x3600680070042 0x27d402880150e81 0x84116800301ea 0x2c000827500a6))))) (q (q (q (q (w 0x5a00ac00d000e 0xd6454d85570596 0x1bb410188550346 0x9f42fe83630d12) (w 0x3e45f1815307aa 0x5400880cb0172 0x249c06f800d00a2 0x9d4029822d0242)) (q (w 0x2c00180070002 0x21400140018042 0x31243ed4003802a 0x3400a80030002) (w 0x8b41b1868900a2 0x1c00580530042 0x2001c2b50003 0xacc00040078012))) (q (q (w 0x2e15780008013 0x2006c00f0001 0xac4000400f8026 0x4e15e80008023) (w 0x200ac78f0001 0x3c0db4017900e 0x14f200cc00d000e 0x151c40783050b46)) (q (w 0x3742ea401d8002 0x126c031857f0036 0x271c2d680d907aa 0x203c3fe806107a6) (w 0x400982530a8e 0x15a005c00b0012 0x2c1da80f9007e 0x201400380190a8e)))) (q (q (q (w 0x40748801003a 0x2012009c0110012 0x10f429e82e31522 0xdd41b185eb0d12) (w 0x23a43e887fd0126 0x151c40783050026 0x1c00080e91002 0x3400780090006)) (q (w 0x34c65140138022 0x3a44028355032a 0x3c003800d0032 0x6600080110012) (w 0x5bc08d807503f1 0x203c18283630d96 0x1f407488010a8e 0x3c003800d0026))) (q (q (w 0x6e00880090002 0xed40b780f9007d 0x1f42a3801b0016 0xfba005c0070026) (w 0x24c1b186cb1486 0x2c47487d10ffa 0x203c182801300fa 0xc07488010a8e)) (q (w 0x3c00380010012 0x2a2005c011001a 0x1f4044817101b2 0x1a2400c81f70272) (w 0x2c405880506c6 0x5c00a80e91002 0x4e00880090002 0x25ac376833f1101)))))))) (q (q (q (w 0x27d400987fd00c2 0x2c40581ab01ea 0x36400f40158002 0xb34376807d02e2) (w 0x19641b1869d002a 0x202c07a89f50242 0x356a00ac0010016 0x1432b83d5157e)) (q (w 0x23a43e887fd0126 0xd8c344869d002a 0x2004005880b0026 0x3c003800d01d2) (w 0x4400080090006 0x46c25581ce8007 0x1a640d381e501b2 0x28b41a58359100a))) (q (w 0xc1442486890d96 0x44440787fd06c6 0x3a440080030206 0x4003800b1016) (w 0x90022 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h39 h55 h56 h59 h61 h79 h80 h94 h95 h96 h111 h114 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4084,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),Z2256,Z3339⟩,⟨(R u39 Z304 39),Z1464,Z2378,Z3680⟩,⟨(R u79 Z557 79),Z1852,Z2681,Z3859⟩,⟨(R (R Z801 u15 15) u32 32),Z2089,Z2966,Z3960⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4118,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1242,Z2285,Z3433⟩,⟨Z386,Z1519,Z2458,Z3725⟩,⟨Z626,(R u34 Z1922 34),(R u119 Z2742 119),Z3886⟩,⟨Z917,(R u34 Z2128 34),Z3004,Z4005⟩⟩,⟨⟨⟨Z172,Z4139,Z172,Z172⟩,Z1288,Z2331,Z3539⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),(R Z2537 u114 114),Z3765⟩,⟨(R u79 Z658 79),(R u39 Z1971 39),(R (R Z2800 u114 114) u120 120),Z3916⟩,⟨Z1023,(R Z2193 u59 59),Z3177,Z4026⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4167,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u92 Z1370 92),Z2358,Z3594⟩,⟨Z521,Z1799,Z2623,Z3826⟩,⟨(R (R Z720 u80 80) u94 94),Z2055,Z2932,Z3939⟩,⟨Z1074,Z2230,(R u63 Z3265 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4091,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u88 Z1161 88),Z2261,Z3353⟩,⟨(R u39 Z319 39),(R (R Z1473 u31 31) u61 61),(R u63 Z2385 63),Z3686⟩,⟨Z572,(R u39 Z1868 39),Z2710,Z3864⟩,⟨(R u18 (R u1 Z838 1) 18),Z2102,Z2972,Z3984⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1259,(R Z2302 u61 61),Z3471⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2482 u111 111) u128 128),Z3738⟩,⟨Z638,(R u98 Z1936 98),(R u56 Z2755 56),Z3900⟩,⟨Z934,(R u98 Z2151 98),(R Z3016 u114 114),Z4011⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4147,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R Z1311 u28 28),Z2336,Z3553⟩,⟨Z471,Z1746,(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨Z664,(R (R u39 Z1984 39) u55 55),(R u127 (R u119 Z2847 119) 127),Z3921⟩,⟨Z1037,(R (R Z2217 u111 111) u123 123),(R Z3198 u61 61),Z4032⟩⟩,⟨⟨Z255,(R u92 Z1424 92),Z2363,Z3620⟩,⟨(R Z533 u15 15),(R u34 Z1812 34),Z2636,Z3830⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z2062 u103 103) u120 120),(R (R Z2938 u59 59) u61 61),Z3944⟩,⟨(R u18 Z1083 18),Z2236,(R u63 Z3270 63),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4097,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 (R u88 Z1210 88) 96),Z2267,Z3392⟩,⟨(R u79 Z340 79),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u63 (R u39 Z2396 39) 63),Z3704⟩,⟨(R Z590 u28 28),Z1887,(R (R Z2726 u55 55) u61 61),Z3874⟩,⟨(R u82 (R u65 Z864 65) 82),Z2112,Z2990,Z3992⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1268,Z2320,Z3495⟩,⟨(R u1 Z424 1),(R u98 (R u65 Z1692 65) 98),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3749⟩,⟨(R u79 Z648 79),(R u98 Z1944 98),(R u56 Z2767 56),Z3905⟩,⟨Z938,(R u98 Z2160 98),(R Z3092 u59 59),Z4016⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u92 (R u82 Z1329 82) 92),Z2341,Z3574⟩,⟨Z491,(R u39 Z1765 39),Z2597,Z3791⟩,⟨Z676,(R u39 Z2016 39),(R u56 Z2873 56),Z3927⟩,⟨Z1051,(R (R Z2221 u111 111) u123 123),Z3220,Z4037⟩⟩,⟨⟨Z281,(R u96 (R u92 Z1433 92) 96),Z2368,Z3637⟩,⟨(R u79 Z544 79),(R u98 Z1828 98),(R u56 Z2652 56),Z3835⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2068,Z2958,Z3950⟩,⟨(R u82 Z1109 82),Z2242,Z3319,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4102,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u88 (R Z1231 u84 84) 88) u120 120),Z2273,Z3417⟩,⟨(R Z377 u24 24),Z1507,Z2448,Z3719⟩,⟨(R Z613 u80 80),Z1905,Z2732,Z3882⟩,⟨(R u82 Z902 82),(R u34 Z2119 34),Z2995,Z3998⟩⟩,⟨⟨⟨Z158,Z4133,Z158,Z158⟩,Z1282,(R (R Z2326 u111 111) u125 125),Z3506⟩,⟨(R u65 Z441 65),(R u34 (R Z1729 u2 2) 34),Z2511,Z3760⟩,⟨Z653,Z1955,Z2787,Z3910⟩,⟨(R Z966 u84 84),Z2174,(R u92 Z3112 92),Z4021⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2349,Z3579⟩,⟨Z512,Z1782,(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨Z704,(R u56 (R u39 Z2021 39) 56),(R u56 (R (R Z2884 u24 24) u55 55) 56),Z3934⟩,⟨Z1064,Z2226,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4042⟩⟩,⟨⟨(R Z296 u66 66),Z1447,Z2374,Z3661⟩,⟨(R u79 Z551 79),(R u98 Z1838 98),(R u56 Z2664 56),Z3848⟩,⟨Z792,Z2080,(R Z2962 u123 123),Z3955⟩,⟨Z1129,Z2252,Z3331,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4085,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),Z2257,Z3341⟩,⟨(R u39 Z307 39),(R (R Z1469 u31 31) u61 61),Z2379,Z3682⟩,⟨Z558,(R u39 Z1854 39),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3860⟩,⟨Z830,Z2091,Z2968,Z3981⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1247,(R Z2297 u61 61),Z3437⟩,⟨(R u88 Z389 88),Z1520,Z2459,Z3733⟩,⟨Z627,(R u34 Z1924 34),Z2745,Z3895⟩,⟨Z922,(R u34 Z2134 34),(R Z3012 u114 114),Z4006⟩⟩,⟨⟨⟨Z174,Z4140,Z174,Z174⟩,(R u18 Z1293 18),Z2332,Z3540⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),(R Z2538 u114 114),Z3769⟩,⟨(R u79 Z659 79),(R (R u39 Z1979 39) u55 55),(R (R Z2802 u114 114) u120 120),Z3917⟩,⟨Z1025,(R Z2195 u59 59),Z3194,Z4028⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1375 92),Z2359,Z3595⟩,⟨Z522,(R u34 Z1801 34),(R u119 Z2626 119),Z3827⟩,⟨(R (R Z721 u80 80) u94 94),(R (R Z2058 u103 103) u120 120),(R (R Z2933 u59 59) u61 61),Z3941⟩,⟨Z1075,Z2231,(R u63 (R u56 Z3266 56) 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4092,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u119 (R u88 Z1165 88) 119),Z2262,Z3368⟩,⟨(R u79 Z328 79),Z1490,(R u63 Z2388 63),Z3688⟩,⟨Z574,Z1872,(R (R Z2721 u55 55) u61 61),Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),Z2103,Z2977,Z3985⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1260,Z2307,Z3488⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1668 1) 34),(R (R Z2483 u80 80) u111 111),Z3739⟩,⟨(R u79 Z645 79),(R u98 Z1937 98),(R u56 Z2757 56),Z3901⟩,⟨Z935,(R u98 Z2154 98),(R Z3017 u114 114),Z4012⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4149,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u92 (R u82 Z1316 82) 92),Z2337,Z3560⟩,⟨Z472,(R u39 Z1751 39),(R u34 (R u18 Z2560 18) 34),Z3784⟩,⟨Z669,Z2011,(R u127 (R u119 Z2850 119) 127),Z3922⟩,⟨Z1038,(R Z2218 u111 111),(R Z3199 u61 61),Z4033⟩⟩,⟨⟨(R Z272 u2 2),(R u96 (R u92 Z1426 92) 96),Z2364,Z3632⟩,⟨(R u79 Z539 79),(R u34 Z1815 34),(R u119 Z2639 119),Z3831⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2064,Z2946,Z3945⟩,⟨(R u18 Z1093 18),Z2239,(R u63 (R u56 Z3272 56) 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u88 Z1211 88),Z2268,Z3397⟩,⟨(R u79 Z343 79),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u63 (R u39 Z2399 39) 63),Z3706⟩,⟨(R u92 Z594 92),Z1898,(R u119 Z2727 119),Z3875⟩,⟨(R u82 (R u65 Z866 65) 82),Z2114,Z2991,Z3995⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1274,(R (R Z2323 u111 111) u125 125),Z3496⟩,⟨(R u1 Z426 1),(R u98 (R u65 Z1694 65) 98),(R (R Z2487 u80 80) u128 128),Z3756⟩,⟨Z650,(R u98 Z1948 98),(R u56 Z2768 56),Z3907⟩,⟨Z941,(R u98 Z2161 98),(R (R Z3093 u28 28) u59 59),Z4017⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4156,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1341,Z2343,Z3575⟩,⟨Z498,Z1770,Z2598,Z3799⟩,⟨Z680,(R u56 (R u39 Z2017 39) 56),(R u56 (R Z2880 u55 55) 56),Z3929⟩,⟨Z1057,(R (R Z2222 u111 111) u123 123),(R (R Z3224 u125 125) u128 128),Z4039⟩⟩,⟨⟨Z287,(R u92 Z1436 92),Z2369,Z3639⟩,⟨(R u79 Z545 79),(R u98 Z1829 98),(R u56 Z2653 56),Z3837⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2070,(R (R Z2959 u123 123) u125 125),Z3951⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2243,Z3325,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4114,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,Z2275,Z3418⟩,⟨(R Z378 u24 24),Z1508,Z2453,Z3721⟩,⟨Z618,(R u34 Z1906 34),Z2733,Z3883⟩,⟨(R u82 Z903 82),(R u34 Z2122 34),Z2997,Z3999⟩⟩,⟨⟨⟨Z159,Z4135,Z159,Z159⟩,Z1283,(R (R Z2328 u111 111) u125 125),Z3515⟩,⟨(R u65 Z443 65),(R u98 Z1730 98),Z2512,Z3761⟩,⟨Z654,(R u39 Z1959 39),Z2788,Z3912⟩,⟨(R u18 Z974 18),Z2179,(R u92 Z3113 92),Z4023⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4161,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2354,Z3589⟩,⟨Z515,Z1792,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨Z706,(R u56 Z2027 56),Z2912,Z3935⟩,⟨Z1069,Z2227,(R (R Z3229 u94 94) u128 128),Z4044⟩⟩,⟨⟨(R Z298 u66 66),Z1452,Z2375,Z3665⟩,⟨Z554,(R u98 Z1839 98),(R u56 Z2665 56),Z3849⟩,⟨Z795,Z2083,(R Z2963 u125 125),Z3956⟩,⟨Z1141,Z2253,Z3333,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1155 u31 31) u55 55),Z2258,Z3351⟩,⟨(R u39 Z310 39),(R (R Z1470 u31 31) u61 61),Z2380,Z3683⟩,⟨Z562,(R u39 Z1866 39),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),Z2093,Z2969,Z3982⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4121,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1248,(R Z2299 u61 61),Z3439⟩,⟨(R Z401 u80 80),Z1659,Z2460,Z3735⟩,⟨Z628,Z1929,(R Z2751 u125 125),Z3896⟩,⟨Z924,(R u98 Z2145 98),(R Z3013 u114 114),Z4007⟩⟩,⟨⟨⟨Z176,Z4141,Z176,Z176⟩,(R u18 Z1297 18),Z2333,Z3542⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),(R Z2539 u114 114),Z3771⟩,⟨(R u79 Z660 79),(R (R u39 Z1982 39) u55 55),(R (R Z2805 u114 114) u120 120),Z3918⟩,⟨Z1027,(R Z2196 u59 59),Z3196,Z4029⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),Z2361,Z3596⟩,⟨Z528,(R u34 Z1802 34),(R u119 Z2632 119),Z3828⟩,⟨(R (R Z723 u80 80) u94 94),(R (R Z2060 u103 103) u120 120),(R (R Z2934 u59 59) u61 61),Z3942⟩,⟨Z1076,Z2233,(R u63 Z3267 63),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4093,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u119 Z1171 119),Z2265,Z3375⟩,⟨(R u79 Z331 79),(R (R Z1494 u94 94) u95 95),(R u63 (R u39 Z2390 39) 63),Z3697⟩,⟨(R Z588 u28 28),Z1877,(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨(R u82 (R u65 Z859 65) 82),Z2106,Z2978,Z3986⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4125,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1262,Z2309,Z3491⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3741⟩,⟨(R u79 Z646 79),(R u98 Z1942 98),Z2761,Z3902⟩,⟨Z936,(R u98 Z2157 98),Z3071,Z4013⟩⟩,⟨⟨⟨Z194,Z4151,Z194,Z194⟩,(R u82 Z1323 82),Z2338,Z3564⟩,⟨(R Z484 u2 2),(R u39 Z1763 39),(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨Z671,(R u39 Z2013 39),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z3923⟩,⟨Z1039,(R (R Z2219 u111 111) u123 123),(R Z3200 u61 61),Z4034⟩⟩,⟨⟨(R Z273 u2 2),(R u96 (R u92 Z1427 92) 96),Z2365,Z3633⟩,⟨Z542,(R u98 Z1826 98),(R Z2644 u123 123),Z3832⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2065,Z2947,Z3947⟩,⟨(R u18 Z1094 18),Z2240,Z3317,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4100,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u96 (R u88 Z1216 88) 96),Z2269,Z3412⟩,⟨(R Z349 u103 103),(R (R Z1499 u95 95) u125 125),Z2435,Z3716⟩,⟨(R u92 Z601 92),(R Z1900 u103 103),(R u119 Z2729 119),Z3880⟩,⟨(R u18 Z890 18),Z2115,Z2992,Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1277,(R Z2324 u111 111),Z3498⟩,⟨(R u65 Z434 65),(R u98 (R u65 Z1695 65) 98),Z2488,Z3758⟩,⟨Z651,(R u98 Z1949 98),(R u56 Z2769 56),Z3908⟩,⟨Z963,Z2170,(R (R Z3094 u28 28) u59 59),Z4018⟩⟩,⟨⟨⟨Z218,Z4157,Z218,Z218⟩,Z1355,Z2344,Z3577⟩,⟨(R Z509 u66 66),Z1780,Z2604,Z3803⟩,⟨Z687,(R u56 (R u39 Z2019 39) 56),(R u56 (R (R Z2881 u24 24) u55 55) 56),Z3930⟩,⟨Z1058,Z2223,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4040⟩⟩,⟨⟨Z288,(R u96 (R u92 Z1439 92) 96),Z2370,Z3641⟩,⟨Z547,(R u98 Z1836 98),(R u56 Z2654 56),Z3842⟩,⟨Z788,Z2076,(R (R Z2960 u123 123) u125 125),Z3952⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2249,Z3327,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4115,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1236,Z2276,Z3427⟩,⟨(R u88 Z382 88),Z1509,Z2456,Z3722⟩,⟨Z624,(R u34 Z1910 34),(R u119 Z2738 119),Z3884⟩,⟨(R u82 Z910 82),(R u34 Z2125 34),Z2998,Z4000⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4136,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1285,Z2329,Z3536⟩,⟨(R u65 Z446 65),(R u98 Z1731 98),Z2513,Z3762⟩,⟨(R u79 Z656 79),(R u39 Z1962 39),Z2789,Z3913⟩,⟨(R u18 Z986 18),Z2185,(R u92 Z3117 92),Z4024⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1367 u31 31) u59 59),Z2356,Z3591⟩,⟨Z516,(R Z1794 u103 103),(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨(R (R Z718 u80 80) u94 94),(R u56 Z2031 56),Z2920,Z3937⟩,⟨Z1070,Z2228,(R u63 Z3235 63),Z4045⟩⟩,⟨⟨Z300,Z1453,Z2376,Z3670⟩,⟨(R u79 Z555 79),(R u98 Z1840 98),(R u56 Z2666 56),Z3854⟩,⟨(R (R Z798 u15 15) u32 32),Z2086,(R (R Z2964 u123 123) u125 125),Z3958⟩,⟨(R (R Z1150 u24 24) u31 31),Z2254,Z3335,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u88 Z1158 88),Z2259,Z3352⟩,⟨(R u39 Z316 39),(R (R Z1471 u31 31) u61 61),Z2381,Z3684⟩,⟨Z565,(R u39 Z1867 39),Z2700,Z3863⟩,⟨(R u18 (R u1 Z836 1) 18),Z2096,Z2971,Z3983⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4122,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1251,(R Z2300 u61 61),Z3469⟩,⟨Z406,(R u34 (R u1 Z1663 1) 34),Z2472,Z3737⟩,⟨Z637,(R u98 Z1932 98),Z2753,Z3899⟩,⟨Z926,(R u98 Z2148 98),(R Z3015 u114 114),Z4008⟩⟩,⟨⟨⟨Z185,Z4143,Z185,Z185⟩,(R u18 Z1306 18),Z2335,Z3543⟩,⟨Z460,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨Z663,(R (R u39 Z1983 39) u55 55),(R u127 (R u119 Z2843 119) 127),Z3920⟩,⟨Z1032,Z2200,Z3197,Z4031⟩⟩,⟨⟨Z249,(R u96 (R u92 Z1421 92) 96),Z2362,Z3613⟩,⟨Z532,(R u34 Z1810 34),(R u119 Z2633 119),Z3829⟩,⟨(R u79 Z761 79),(R (R Z2061 u103 103) u120 120),(R (R Z2935 u59 59) u61 61),Z3943⟩,⟨(R u18 Z1081 18),Z2235,(R u63 (R u56 Z3269 56) 63),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4094,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u119 Z1174 119),Z2266,Z3380⟩,⟨(R u79 Z334 79),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 Z2394 63),Z3703⟩,⟨(R Z589 u28 28),Z1886,(R (R Z2724 u55 55) u61 61),Z3873⟩,⟨(R u82 (R u65 Z862 65) 82),Z2109,Z2989,Z3990⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1265,Z2311,Z3493⟩,⟨(R u1 Z423 1),(R u98 (R u65 Z1689 65) 98),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3745⟩,⟨(R u79 Z647 79),(R u98 Z1943 98),Z2762,Z3904⟩,⟨Z937,(R u98 Z2158 98),Z3085,Z4014⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4153,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u92 (R u82 Z1328 82) 92),Z2339,Z3572⟩,⟨Z486,(R u39 Z1764 39),Z2594,Z3789⟩,⟨Z675,(R u56 (R u39 Z2014 39) 56),(R u56 Z2871 56),Z3924⟩,⟨Z1043,(R Z2220 u123 123),(R Z3201 u61 61),Z4036⟩⟩,⟨⟨Z275,(R u96 (R u92 Z1432 92) 96),Z2367,Z3635⟩,⟨(R u79 Z543 79),(R u98 Z1827 98),Z2647,Z3833⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2067,Z2948,Z3948⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2241,Z3318,Z4057⟩⟩⟩,⟨⟨⟨⟨Z88,Z4101,Z88,Z88⟩,(R u96 (R u88 Z1222 88) 96),Z2270,Z3415⟩,⟨Z353,Z1506,Z2446,Z3718⟩,⟨(R u92 Z607 92),(R Z1901 u103 103),(R u119 Z2730 119),Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),Z2117,Z2994,Z3997⟩⟩,⟨⟨⟨Z146,Z4132,Z146,Z146⟩,Z1280,(R (R Z2325 u111 111) u125 125),Z3501⟩,⟨(R u65 Z437 65),(R u34 Z1723 34),Z2499,Z3759⟩,⟨Z652,(R u98 Z1950 98),Z2778,Z3909⟩,⟨(R Z964 u84 84),Z2172,(R (R Z3096 u28 28) u59 59),Z4020⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4159,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2345,Z3578⟩,⟨(R Z510 u66 66),Z1781,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z688,(R u39 Z2020 39),(R u56 (R (R Z2883 u24 24) u55 55) 56),Z3931⟩,⟨Z1063,Z2224,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4041⟩⟩,⟨⟨Z293,(R u92 (R Z1444 u84 84) 92),Z2371,Z3644⟩,⟨(R u79 Z550 79),(R u98 Z1837 98),Z2656,Z3847⟩,⟨Z790,Z2077,(R (R Z2961 u123 123) u125 125),Z3953⟩,⟨(R u82 Z1121 82),Z2250,Z3328,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1239,Z2281,Z3432⟩,⟨Z383,Z1510,Z2457,Z3724⟩,⟨Z625,(R u34 Z1916 34),(R u119 Z2739 119),Z3885⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u114 114),(R u34 Z2126 34),Z3003,Z4003⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4138,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1286,Z2330,Z3538⟩,⟨(R u65 Z447 65),(R u98 Z1732 98),Z2525,Z3763⟩,⟨(R u79 Z657 79),(R u39 Z1965 39),Z2799,Z3915⟩,⟨(R (R Z995 u24 24) u28 28),(R Z2191 u59 59),(R (R Z3118 u123 123) u128 128),Z4025⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u92 Z1369 92),Z2357,Z3593⟩,⟨Z520,(R Z1795 u103 103),(R u119 Z2621 119),Z3823⟩,⟨(R Z719 u80 80),Z2052,Z2922,Z3938⟩,⟨Z1072,Z2229,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4047⟩⟩,⟨⟨Z303,Z1455,Z2377,Z3671⟩,⟨(R u79 Z556 79),(R u98 Z1841 98),Z2671,Z3858⟩,⟨(R (R Z800 u15 15) u32 32),Z2088,Z2965,Z3959⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2255,Z3337,Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
