import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2521806 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 933942) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046897705) (lf 6510223377) (lf 3383707)) (node (lf 3154239495) (lf 1450033) (lf 12765570287955624935450) (lf 3440975)) (node (lf 119307280490633) (lf 3825541145) (lf 1941733) (lf 3449251)) (node (lf 10551960966121102950414) (lf 6912811079) (lf 132506990739664) (lf 10603487262))) (node (node (node (lf 9597689991) (lf 835651) (lf 9597689991) (lf 9597689991)) (lf 58827831861259) (lf 63228026183699) (lf 3522847)) (node (lf 792713258540826760) (lf 132503030849681) (lf 68725718605853) (lf 3391835)) (node (lf 32437673615371) (lf 103366643826842) (lf 58830516477995) (lf 10939924496)) (node (lf 2214830105) (lf 15638012103) (lf 13724904574675183108148) (lf 11677319203))) (node (node (node (lf 1006739467) (lf 14630568026) (lf 1006739467) (lf 1006739467)) (lf 1417261) (lf 16443416787) (lf 3522863)) (node (lf 14161207443) (lf 102266662445218) (lf 6510338139) (lf 3408231)) (node (lf 120409073885339) (lf 103916399665309) (lf 68726792478765) (lf 86871619387416)) (node (lf 1466531) (lf 128656552321162) (lf 68726792364093) (lf 1335398))) (node (node (node (lf 86321394720907) (lf 16107044965) (lf 86321394720907) (lf 86321394720907)) (lf 8707709976289488486540) (lf 53332287348821) (lf 3277117)) (node (lf 30238650327059) (lf 16443220149) (lf 106390194929471084095537184) (lf 3309933)) (node (lf 121506572230797) (lf 1441222253529661472) (lf 9298240007368016167084) (lf 10469269532)) (node (lf 56628540153895) (lf 14832738445) (lf 8658067553) (lf 15369355310)))) (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 62128917192721) (lf 3277077)) (node (lf 87420906365063) (lf 7583703087) (lf 121510733373595) (lf 3277139)) (node (lf 972878684850667668) (lf 101716906541208) (lf 1612345848116068390) (lf 3391869)) (node (lf 10671571094) (lf 56630687883271) (lf 1085497268139327664) (lf 102265185058846))) (node (node (node (lf 13355835527) (lf 14630469718) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 14228807826) (lf 3260709)) (node (lf 936845489248239752) (lf 1466419) (lf 53332555702301) (lf 3539291)) (node (lf 50031738707979) (lf 4094124085) (lf 1630361895557480490) (lf 9664225296)) (node (lf 6509830173) (lf 14564270217) (lf 139104664330421) (lf 12482723875))) (node (node (node (lf 2885902347) (lf 138553095848026) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 14832803989) (lf 3309875)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 6376087639) (lf 3178857)) (node (lf 120407194820747) (lf 139100906021021) (lf 110016824868412175078228012) (lf 10200989720)) (node (lf 1417379) (lf 7315497035) (lf 14020102025498287898684) (lf 16107462768))) (node (node (node (lf 112710479126669) (lf 16913309820) (lf 112710479126669) (lf 112710479126669)) (lf 26941189316623) (lf 53332287234073) (lf 3522881)) (node (lf 47830836371463) (lf 31339772698647) (lf 63229100089443) (lf 3457393)) (node (lf 846763051944411276) (lf 680003) (lf 1974385) (lf 102265050841116)) (node (lf 56628540137479) (lf 5436432399) (lf 1056865) (lf 11677876270)))) (node (node (node (node (lf 1105927) (lf 12483084346) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 1728595) (lf 3277083)) (node (lf 96217938911367) (lf 3288670225) (lf 120960977551514) (lf 3424599)) (node (lf 17044376608787) (lf 33539064422427) (lf 62129454243881) (lf 3408255)) (node (lf 18144022470681) (lf 5436416071) (lf 63228563054643) (lf 10603986974))) (node (node (node (lf 7305658333200028598407) (lf 835670) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816082649227) (lf 6241820755) (lf 3309863)) (node (lf 5570224147) (lf 63225475784723) (lf 121510733455517) (lf 3375457)) (node (lf 87421711769747) (lf 68723570860085) (lf 129758144315562) (lf 9664503824)) (node (lf 6509830161) (lf 7181393995) (lf 1908921) (lf 14630469667))) (node (node (node (lf 13624254603) (lf 15704342624) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 48934106587159) (lf 3473719)) (node (lf 99516339658901) (lf 7852204085) (lf 6376054815) (lf 3342697)) (node (lf 1286173) (lf 1135011022429913260) (lf 132507057873069) (lf 10201333784)) (node (lf 1876137) (lf 7315628109) (lf 139104127525053) (lf 16912769148))) (node (node (node (lf 25840603766799) (lf 16912449638) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899384334) (lf 14564270233) (lf 3227973)) (node (lf 87421443301523) (lf 1396146674501828630) (lf 15302680738) (lf 3473779)) (node (lf 990895282651824268) (lf 1745097) (lf 62129454063665) (lf 10469769244)) (node (lf 95668787273890) (lf 1504253957957566478) (lf 3260675) (lf 704566)))) (node (node (node (node (lf 4764852231) (lf 138550948364346) (lf 4764852231) (lf 4764852231)) (lf 58827831877675) (lf 63227623530515) (lf 3408159)) (node (lf 82209907429036952849072136) (lf 97318524526737) (lf 53332555817045) (lf 3178841)) (node (lf 32437539397651) (lf 1414162721943142426) (lf 16175145129) (lf 3539327)) (node (lf 53328528793625) (lf 7047094345) (lf 1666395090623021106) (lf 128653464518686))) (node (node (node (lf 92919001391241) (lf 16912449622) (lf 92919001391241) (lf 92919001391241)) (lf 6862972516324592599178) (lf 5973385237) (lf 3359023)) (node (lf 10134659219) (lf 63225878437907) (lf 139103053717661) (lf 3539297)) (node (lf 102814874558611) (lf 4094009373) (lf 68727060930667) (lf 131951059927056)) (node (lf 417827) (lf 99740291233316286277107722) (lf 2072701) (lf 1876003))) (node (node (node (lf 11476885643) (lf 835685) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 12617996333166656897046) (lf 3359035)) (node (lf 1237015) (lf 16443154611) (lf 53332555735073) (lf 3506539)) (node (lf 86322065875085) (lf 4094042145) (lf 139104396091565) (lf 131951596797976)) (node (lf 1026919682631073954) (lf 13758980237) (lf 139104060407996) (lf 11677646894))) (node (node (node (lf 2080497675) (lf 16107061360) (lf 2080497675) (lf 2080497675)) (lf 96768768688294) (lf 51133398278171) (lf 3162443)) (node (lf 1253401) (lf 3825655861) (lf 893029) (lf 3277173)) (node (lf 17044242358287) (lf 1876181) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 3825541159) (lf 6510223437) (lf 3449251) (lf 1876022))))) (node (node (node (node (node (lf 1138823) (lf 16912449590) (lf 1138823) (lf 1138823)) (lf 11879653543) (lf 7583965201) (lf 3326217)) (node (lf 3154370575) (lf 3288719405) (lf 12765570287405265141786) (lf 3457359)) (node (lf 119309428007061) (lf 11511025036863824265240) (lf 2007269) (lf 3187075)) (node (lf 10551960965571011592206) (lf 6912925767) (lf 132506990739632) (lf 10940039198))) (node (node (node (lf 11208302727) (lf 15704342595) (lf 11208302727) (lf 11208302727)) (lf 90067113590792198824411146) (lf 102157552558725185994768402) (lf 3178789)) (node (lf 936828446616682632) (lf 132503030833297) (lf 68725987057749) (lf 3440987)) (node (lf 50029859659787) (lf 103366643761306) (lf 1630362445917470794) (lf 95667175669776)) (node (lf 53328528777241) (lf 14564335817) (lf 13724936101521842143284) (lf 11678277678))) (node (node (node (lf 1812062219) (lf 128657491050586) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 14832836821) (lf 3178801)) (node (lf 12013756563) (lf 98968060313746) (lf 6510338135) (lf 3424615)) (node (lf 102815008776339) (lf 139100906021045) (lf 68727060930637) (lf 10200834072)) (node (lf 1859747) (lf 1679437) (lf 14020102025498824900700) (lf 15704342563))) (node (node (node (lf 95117487743115) (lf 16108003440) (lf 95117487743115) (lf 95117487743115)) (lf 1433647) (lf 53332287348809) (lf 3350935)) (node (lf 47830836371475) (lf 9002857885867424759956) (lf 106390194929471084095471648) (lf 3342701)) (node (lf 121508719730843) (lf 1441222253261226016) (lf 8855504637150434525356) (lf 10940022812)) (node (lf 30239724199943) (lf 15906480269) (lf 1056893) (lf 11677777966)))) (node (node (node (node (lf 1335435) (lf 12483035194) (lf 1335435) (lf 1335435)) (lf 12416589993) (lf 132505178579089) (lf 3162391)) (node (lf 96216999387271) (lf 62125695688721) (lf 120410684874907) (lf 3293523)) (node (lf 972878684850667656) (lf 1531963) (lf 1612345298024710182) (lf 3416479)) (node (lf 10671571086) (lf 1638599) (lf 64329148555347) (lf 10603749406))) (node (node (node (lf 11208417415) (lf 786518) (lf 11208417415) (lf 11208417415)) (lf 129204361732267) (lf 119860996235410) (lf 3309861)) (node (lf 1204243) (lf 32439284441139) (lf 68725987057693) (lf 3244381)) (node (lf 85231410240267290920763402) (lf 4094124077) (lf 130307900137643) (lf 9664380944)) (node (lf 2214797329) (lf 8560262142083443769480) (lf 2007273) (lf 12483584058))) (node (node (node (lf 5033385995) (lf 827488) (lf 5033385995) (lf 5033385995)) (lf 3288702989) (lf 16443416725) (lf 3359031)) (node (lf 46732801187861) (lf 7852171315) (lf 778331) (lf 3211625)) (node (lf 120409073901723) (lf 139100905971869) (lf 110016824881924623227781164) (lf 102264782405656)) (node (lf 1482915) (lf 6241787981) (lf 139104664527069) (lf 933923))) (node (node (node (lf 112711552966797) (lf 15704342630) (lf 112711552966797) (lf 112711552966797)) (lf 25841409253391) (lf 12691760790363645214744) (lf 3547567)) (node (lf 47832447049751) (lf 30239992635415) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 990878240020267148) (lf 811075) (lf 62129722695761) (lf 10469531676)) (node (lf 88859811084653856798556166) (lf 5436399631) (lf 3162371) (lf 138550143057966)))) (node (node (node (node (lf 4764803079) (lf 128655343566906) (lf 4764803079) (lf 4764803079)) (lf 1400875) (lf 50033618231379) (lf 3293467)) (node (lf 711647915559436422) (lf 7583703081) (lf 990912328639266970) (lf 3473751)) (node (lf 17044376608779) (lf 1414163272303001642) (lf 13282128667113555558440) (lf 3441023)) (node (lf 2214846493) (lf 5973286983) (lf 1666395641519816786) (lf 10604027934))) (node (node (node (lf 9740205152083657170950) (lf 15704342614) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167055019) (lf 7852433491) (lf 3162411)) (node (lf 3422773267) (lf 32439284424723) (lf 139103053766861) (lf 3408225)) (node (lf 87421711769739) (lf 68723570860061) (lf 1062978719843958954) (lf 15369109520)) (node (lf 1335331) (lf 6107521035) (lf 16443580633) (lf 14631067738))) (node (node (node (lf 10403045515) (lf 16107044960) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 48934106488855) (lf 3506487)) (node (lf 117108525703317) (lf 7852236853) (lf 778271) (lf 3391851)) (node (lf 85837127663781805736280084) (lf 1135011022027194524) (lf 139104127639757) (lf 10201374744)) (node (lf 1482925) (lf 14027432139) (lf 139104597410012) (lf 11677384750))) (node (node (node (lf 2080514063) (lf 131957099724906) (lf 2080514063) (lf 2080514063)) (lf 1360112928808026126) (lf 119311240331416) (lf 3260741)) (node (lf 87421443301511) (lf 1396146674501730326) (lf 1876069) (lf 3539315)) (node (lf 1302559) (lf 1876169) (lf 13577380161132188991568) (lf 10469810204)) (node (lf 92370185240710) (lf 1504253957957533710) (lf 3293443) (lf 14630469686)))) (node (node (node (node (lf 2617434119) (lf 704579) (lf 2617434119) (lf 2617434119)) (lf 32438747488267) (lf 63228026216531) (lf 3440927)) (node (lf 79724190736521) (lf 132503030849709) (lf 53332555817037) (lf 3211609)) (node (lf 50031738724379) (lf 103916399583387) (lf 132506789159081) (lf 83572547584016)) (node (lf 2214846481) (lf 7047159881) (lf 2007157) (lf 131951999451166))) (node (node (node (lf 110511187435657) (lf 14630518874) (lf 110511187435657) (lf 110511187435657)) (lf 8633913991695816810658) (lf 7852499029) (lf 3408175)) (node (lf 12013707411) (lf 92484965266054652776169490) (lf 139103053652125) (lf 3162467)) (node (lf 120407060603027) (lf 8389107757) (lf 62129722712141) (lf 9664610320)) (node (lf 811043) (lf 129207314784459) (lf 68727329366109) (lf 1335397))) (node (node (node (lf 13624369291) (lf 1876070) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 12617996333166656798742) (lf 3391803)) (node (lf 30238650343447) (lf 12685090997) (lf 70925010280529) (lf 3539307)) (node (lf 103914386186389) (lf 3825606689) (lf 132507057627309) (lf 10201481240)) (node (lf 1368103) (lf 14832771277) (lf 1056863) (lf 119858445107246))) (node (node (node (lf 3154239499) (lf 138554572243056) (lf 3154239499) (lf 3154239499)) (lf 96768768688270) (lf 51133398212635) (lf 3342667)) (node (lf 84122774184073) (lf 3825655849) (lf 958565) (lf 3309941)) (node (lf 52228882915351) (lf 125358554317000) (lf 132507057856721) (lf 131951865233436)) (node (lf 7046766631) (lf 7583965261) (lf 3482023) (lf 835638))))) (node (node (node (node (node (lf 1204359) (lf 12482797626) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 62128917192781) (lf 3178765)) (node (lf 87420906365067) (lf 3288719401) (lf 121510733439179) (lf 3490127)) (node (lf 828746454143238280) (lf 12416622745) (lf 1612345848116297798) (lf 3219847)) (node (lf 87421510402190) (lf 5839052807) (lf 132506990543024) (lf 95668115193886))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (lf 90068884478223274941366282) (lf 102158438002440724053245970) (lf 3195173)) (node (lf 936845489248256140) (lf 132503030800529) (lf 53332555767837) (lf 3473755)) (node (lf 50031738740763) (lf 102816283967642) (lf 1630362445917470762) (lf 9664118800)) (node (lf 2214830097) (lf 15638077641) (lf 16980549845) (lf 442403))) (node (node (node (lf 2885804043) (lf 131956025983066) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 16443449557) (lf 3211569)) (node (lf 14161240211) (lf 1482805) (lf 794719) (lf 3457383)) (node (lf 120407194820755) (lf 103916399599773) (lf 68727060930605) (lf 10939990040)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 14020102025498824900668) (lf 15704809578))) (node (node (node (lf 112711552835723) (lf 933989) (lf 112711552835723) (lf 112711552835723)) (lf 26941189349415) (lf 53332287348761) (lf 3375425)) (node (lf 47832446984211) (lf 31339772796967) (lf 106390194929471083827036192) (lf 3285391)) (node (lf 121508719730837) (lf 581699) (lf 9298226494919463764140) (lf 95667980976156)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 8657969249) (lf 128654538260526)))) (node (node (node (node (lf 1335443) (lf 12483076154) (lf 1335443) (lf 1335443)) (lf 11879653513) (lf 132505178546321) (lf 3162395)) (node (lf 96217938927759) (lf 3288702993) (lf 120960977617098) (lf 3359063)) (node (lf 972878684850651272) (lf 33539064487979) (lf 1908841) (lf 3359103)) (node (lf 10671538318) (lf 1630342) (lf 64329148555315) (lf 10603905054))) (node (node (node (lf 13355901063) (lf 827478) (lf 13355901063) (lf 13355901063)) (lf 102815948431499) (lf 1744981) (lf 3326245)) (node (lf 1812127763) (lf 63225610018867) (lf 105181121517887267174711324) (lf 3342685)) (node (lf 85232590831888008332066826) (lf 4094124061) (lf 129758144512202) (lf 119856431841296)) (node (lf 53328528744465) (lf 1663051) (lf 2007257) (lf 704547))) (node (node (node (lf 5033517067) (lf 1876064) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 9003002018649834406036) (lf 3408183)) (node (lf 10182981059645284720658) (lf 4094107701) (lf 6376087583) (lf 3260777)) (node (lf 120409073868947) (lf 139100905906333) (lf 139104396091627) (lf 10201251864)) (node (lf 1417385) (lf 7315529805) (lf 139104664527037) (lf 1335410))) (node (node (node (lf 1171471) (lf 16107044966) (lf 1171471) (lf 1171471)) (lf 1360113478899417126) (lf 12691792317210304249880) (lf 3178821)) (node (lf 47832446984199) (lf 11437233557518980268054) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 990895282651873428) (lf 11953940565911115726914) (lf 62129722695729) (lf 10469687324)) (node (lf 88859811120682653817520134) (lf 5033746447) (lf 3187075) (lf 12482723894)))) (node (node (node (node (lf 1543626759) (lf 131953878499386) (lf 1543626759) (lf 1543626759)) (lf 32438747504683) (lf 63227757764691) (lf 3490077)) (node (lf 783705509597364358) (lf 7583703057) (lf 120410617757850) (lf 3490135)) (node (lf 32437673631771) (lf 1414163272303001626) (lf 13282160193960214593576) (lf 3473791)) (node (lf 53328528793629) (lf 7047028807) (lf 1666395641519816754) (lf 15369224222))) (node (node (node (lf 84122371432583) (lf 16107044950) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 6241853525) (lf 3244331)) (node (lf 5570256915) (lf 63225878470707) (lf 121510733389981) (lf 3490145)) (node (lf 102815008792731) (lf 4094074909) (lf 129207784521898) (lf 9664512016)) (node (lf 319523) (lf 7181262859) (lf 16443449529) (lf 786467))) (node (node (node (lf 11476787339) (lf 933984) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 47834326425623) (lf 3522871)) (node (lf 954862087519248530) (lf 12416622771) (lf 53332555800657) (lf 3441003)) (node (lf 85837127663781805736280076) (lf 4094107697) (lf 139104127639725) (lf 10201382936)) (node (lf 1876141) (lf 14832738507) (lf 139104597409980) (lf 102266258800686))) (node (node (node (lf 3154255887) (lf 15704408170) (lf 3154255887) (lf 3154255887)) (lf 97318524510351) (lf 1794139) (lf 3293509)) (node (lf 83573018345606) (lf 1396146124410372118) (lf 827491) (lf 3178869)) (node (lf 18144022454295) (lf 1745101) (lf 13577380161132188991536) (lf 15369207836)) (node (lf 1384489) (lf 1504253957554880526) (lf 3326211) (lf 786486)))) (node (node (node (node (lf 4764917767) (lf 786499) (lf 4764917767) (lf 4764917767)) (lf 58827831894059) (lf 50033618214931) (lf 3473695)) (node (lf 114908697059469) (lf 97318524493969) (lf 68725987057755) (lf 3293529)) (node (lf 32437673615379) (lf 846779546229620890) (lf 1925227) (lf 85771570872336)) (node (lf 53328528793617) (lf 5973286921) (lf 68727329415253) (lf 10604134430))) (node (node (node (lf 110512261177481) (lf 14630559834) (lf 110512261177481) (lf 110512261177481)) (lf 8633859947400709554314) (lf 14564368595) (lf 3457327)) (node (lf 10403111059) (lf 92487031319405306755432466) (lf 1135028616763703500) (lf 3309923)) (node (lf 102814874558603) (lf 8389107741) (lf 62129722712109) (lf 138548129792016)) (node (lf 1368227) (lf 129207314768011) (lf 68727329366077) (lf 1876131))) (node (node (node (lf 13624500363) (lf 15704342629) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 12617996332616565440534) (lf 3506491)) (node (lf 47830836387863) (lf 16443187381) (lf 53332287299617) (lf 3178861)) (node (lf 121506572230805) (lf 1441222253529727024) (lf 139104127393965) (lf 138548666662936)) (node (lf 30239724216359) (lf 15906513101) (lf 25636634718) (lf 11677728814))) (node (node (node (lf 25840603750407) (lf 16912449650) (lf 25840603750407) (lf 25840603750407)) (lf 96768768655502) (lf 12765570287955625001034) (lf 3359055)) (node (lf 101715094462613) (lf 3825655833) (lf 1876195) (lf 3342709)) (node (lf 10551960966121102983190) (lf 1630279) (lf 132507057856689) (lf 10469916700)) (node (lf 3825606697) (lf 6510223433) (lf 3514795) (lf 15704342582))))) (node (node (node (node (node (lf 1335431) (lf 12482953274) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 62128917192777) (lf 3375377)) (node (lf 96216999387275) (lf 3288719377) (lf 121510733439131) (lf 3162451)) (node (lf 972861642219094152) (lf 12416524441) (lf 1612345848116297766) (lf 3375485)) (node (lf 87421510402190) (lf 6912794631) (lf 132506722107568) (lf 10603642910))) (node (node (node (lf 11208351879) (lf 933955) (lf 11208351879) (lf 11208351879)) (lf 90068884532266470469812234) (lf 120410819158163) (lf 3227941)) (node (lf 936845489248256136) (lf 797232803100295312) (lf 68725987057741) (lf 3490139)) (node (lf 50031738707987) (lf 1548349) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 53328528777233) (lf 15638143177) (lf 16980549813) (lf 1335350))) (node (node (node (lf 5033287691) (lf 14630666330) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 16443482325) (lf 3277107)) (node (lf 14161436819) (lf 3825639475) (lf 6510338079) (lf 3506535)) (node (lf 102815008776331) (lf 139100906021037) (lf 110016382146554406048989228) (lf 95667712540696)) (node (lf 1384611) (lf 6241755211) (lf 14020102025498824769596) (lf 16107044899))) (node (node (node (lf 95118293082253) (lf 1876082) (lf 95118293082253) (lf 95118293082253)) (lf 26941189349391) (lf 53332287332377) (lf 3506497)) (node (lf 30238650327047) (lf 31339772796951) (lf 1859683) (lf 3375473)) (node (lf 121508719730829) (lf 614467) (lf 9298240007367613317292) (lf 10469425180)) (node (lf 56628003266567) (lf 5436432455) (lf 1056881) (lf 131953073193006)))) (node (node (node (node (lf 89070240874630) (lf 15369453626) (lf 89070240874630) (lf 89070240874630)) (lf 15637815465) (lf 114912656949392) (lf 3244315)) (node (lf 96217938911371) (lf 7583703085) (lf 120960977617050) (lf 3408215)) (node (lf 1269787) (lf 33539064487963) (lf 62129454243913) (lf 3383707)) (node (lf 87421510402190) (lf 1646665) (lf 64329148424243) (lf 119857371365406))) (node (node (node (lf 13356032135) (lf 1876054) (lf 13356032135) (lf 13356032135)) (lf 129205167038635) (lf 5973385299) (lf 3162407)) (node (lf 3422740499) (lf 63225878454323) (lf 139103053766869) (lf 3318163)) (node (lf 85232590957988797898440714) (lf 8389107771) (lf 129758144512170) (lf 9664462864)) (node (lf 6509830169) (lf 6107537483) (lf 1908953) (lf 1335382))) (node (node (node (lf 9597722763) (lf 835680) (lf 9597722763) (lf 9597722763)) (lf 7315365933) (lf 48934106587207) (lf 3424567)) (node (lf 86321931657363) (lf 3825639445) (lf 778327) (lf 3309929)) (node (lf 120409073868939) (lf 851282596235411612) (lf 132507057873101) (lf 119856968712216)) (node (lf 1482921) (lf 5436448781) (lf 139104664395965) (lf 16912449571))) (node (node (node (lf 1140973575) (lf 933990) (lf 1140973575) (lf 1140973575)) (lf 1360113478899417102) (lf 14564368537) (lf 3195205)) (node (lf 84023517438318590189256710) (lf 1396146674501828646) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 990895282651873420) (lf 1679561) (lf 62129722499121) (lf 119857237147676)) (node (lf 96218610196615) (lf 1504253957957566534) (lf 3227907) (lf 548918)))) (node (node (node (node (lf 2617368583) (lf 12483182650) (lf 2617368583) (lf 2617368583)) (lf 58827026571307) (lf 63228026200147) (lf 3359007)) (node (lf 1187857) (lf 91882494582086001678942224) (lf 1810525) (lf 3539287)) (node (lf 50029859676187) (lf 1414163272302936090) (lf 16175145161) (lf 3506559)) (node (lf 2214846489) (lf 5973352521) (lf 1666395641519685682) (lf 10604036126))) (node (node (node (lf 92919001325703) (lf 933974) (lf 92919001325703) (lf 92919001325703)) (lf 129205167022219) (lf 7852466261) (lf 3309867)) (node (lf 5570453523) (lf 63225610002451) (lf 139103053766813) (lf 3514795)) (node (lf 120407194837147) (lf 8389107765) (lf 1941613) (lf 128652524994576)) (node (lf 352291) (lf 58829979607051) (lf 134155989614776) (lf 1335392))) (node (node (node (lf 13624270987) (lf 16912449632) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 12617996333166656897094) (lf 3277113)) (node (lf 954862087519273109) (lf 12685058227) (lf 53332555800609) (lf 3457387)) (node (lf 85837127663781805736230924) (lf 4094107681) (lf 139104396091597) (lf 128653061865496)) (node (lf 1876149) (lf 15906480331) (lf 139104597278908) (lf 11677491246))) (node (node (node (lf 25840603750411) (lf 138554169589866) (lf 25840603750411) (lf 25840603750411)) (lf 792729753094504590) (lf 51133398278219) (lf 3342661)) (node (lf 86871553228934) (lf 1515577) (lf 860261) (lf 3195253)) (node (lf 18144022454287) (lf 1876173) (lf 13577380161132188794928) (lf 10469818396)) (node (lf 3288670247) (lf 1712209) (lf 3350935) (lf 827446)))) (node (node (node (node (lf 4765048839) (lf 1876035) (lf 4765048839) (lf 4765048839)) (lf 58827026554891) (lf 63227757748243) (lf 3490079)) (node (lf 97316510998665) (lf 132503030849705) (lf 53332555816989) (lf 3359067)) (node (lf 50029859659795) (lf 103366643826858) (lf 59930564976683) (lf 86871082516496)) (node (lf 6509830175) (lf 14027399367) (lf 68727329415221) (lf 138549069316126))) (node (node (node (lf 756688309946753158) (lf 15369715802) (lf 756688309946753158) (lf 756688309946753158)) (lf 8633913990596238000266) (lf 14832804051) (lf 3506479)) (node (lf 12013723795) (lf 102816485367955) (lf 995415378645057692) (lf 3342691)) (node (lf 120407060603019) (lf 95509714816837451367415836) (lf 68726792478797) (lf 85772107743256)) (node (lf 1400995) (lf 119860459298954) (lf 68727329235005) (lf 835619))) (node (node (node (lf 9887797121270329483274) (lf 15705350250) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15906218125) (lf 1777753) (lf 3522875)) (node (lf 47832447000599) (lf 12685058197) (lf 106390194929471084095537232) (lf 3244397)) (node (lf 103914386186381) (lf 1441222253529727008) (lf 9298240007368016167116) (lf 86871887822876)) (node (lf 56628003282983) (lf 15906611405) (lf 8658067569) (lf 11677769774))) (node (node (lf 2080497671) (lf 96218677297294) (lf 12765570287955625000986) (lf 3408207)) (node (lf 119309428007063) (lf 3825639449) (lf 1908965) (lf 3252619)) (node (lf 10551960966121102983182) (lf 5839069255) (lf 132507057660081) (lf 138548935098396)) (node (lf 7046832169) (lf 7584096337) (lf 3547567) (lf 16107044918))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c8a43fc4f90a91 0xfba440c2950512 0xdea441c3ff098a 0x1c3c30b48858746) (w 0x1992443c6650c2f 0x4940be48898e1e 0x19a62ff86689117 0x1392446c1251015)) (q (w 0x1ac2447c19f098e 0x224e0c088918c2e 0x1806300870d0bb9 0x2256358870f0e19) (w 0x226627288978bba 0x1b1232cc70f0cb1 0x226e28586c58bf6 0x1b9a31cc8890c71))) (q (q (w 0x188244ec70d0e1e 0x1bfc36f46218bfe 0x15261b685490ce2 0x9b244fc23304fd) (w 0xa241b148a183ca 0x211424f877a9147 0x229e38b85dc914b 0x1c62454c61f0bfa)) (q (w 0x1dea455c5dd0bfe 0x8cc3c448ad865a 0x4940bf48af8f0a 0x22ce10e826e9163) (w 0x66e0cf819b0e5d 0x199245ac32f06b9 0x15342c048b78cb2 0x22ee2a6852c9173)))) (q (q (q (w 0x3a45ec3490641 0x230604788bf8f5e 0x1f4c3d3808f001d 0x1ad635b86b49187) (w 0x231e27188c58cce 0x1e42341c6eb0d05 0x17a43a848c98bd2 0x1a1635b86849197)) (q (w 0x17e4327463f8c7e 0x233e44884e2919b 0x1a7a468c4c90f1d 0x234e358869f8e1e) (w 0x196a46ac5fd0cb9 0x235435348d78e16 0x23662f4880a91ab 0x20ea46dc5e310ad))) (q (q (w 0x1ecc00748dd8bd2 0x231e46383608f67 0x3a46fc7d1001d 0x1eac00747b78f6e) (w 0x238609881330f57 0x18b41b685f70ced 0x1c4e38985dc91c7 0xd82455c8ab0ca9)) (q (w 0x133c41448e5918a 0x17ec31e48e78996 0x1314267882a91d3 0x134c267878c91d7) (w 0xdec3de800e91db 0x5140a4800e8f7b 0x132c26787af1052 0x192e387864a91df))))) (q (q (q (q (w 0x174a478c2f30cca 0x1a42479c5010a06 0x23d630d86918e02 0x3a346c70f0d19) (w 0x1bac38a47a78f4e 0x9c431ec5dd0c7a 0x19062ff864091ef 0x1a4434048f984e2)) (q (w 0x23f6259837a91f7 0x1c2247fc68d0d61 0x17f430f49018e16 0x187e0a3800e8bfb) (w 0x240e41787af03b1 0x1752482c66d06d9 0x762483c5010a06 0x18b23e8c8690fa2))) (q (q (w 0x19dc2fbc1c50bee 0x62a167c36d059e 0x3c40c4462d811e 0x187a484c14310d3) (w 0x52c0c7461f8f5e 0x51c0a187b28f5f 0x235c326490b8296 0x243e26184e2921b)) (q (w 0x1ac433ec70f0cf9 0x244638586a08e1f 0x1a0c30e49138d1e 0x2346468878c922b) (w 0x234426884cd1051 0x245e20d884091a3 0x2466197832d0efd 0x17741b088890e19)))) (q (q (q (w 0x1dda444c33d0e1b 0x205a48dc811065a 0x1faa48ec77d065a 0x3a48fc765067a) (w 0x13a43cc47a38f46 0x2142491c79d1243 0x45c41d492589d2 0x8c413d49278ee2)) (q (w 0x1c5e35b87169253 0x161a495c8a90301 0x1ba2496c3a3074e 0x128441d45fb8bf6) (w 0xc5a374c77110ae 0xa1c1b1492f843a 0x24ce38086ee9263 0xa9a49ac5370b05))) (q (q (w 0x8140f849378416 0x1fcc0f288409273 0x159628085649277 0x24f616a82db0641) (w 0xd7c45bc8b70629 0x250638185ea927f 0x250e0e280010c46 0x1bb24a2c217043e)) (q (w 0x1c2c36049478e16 0x17ac00046c18dda 0x4dc0c545eb8bda 0x2526128823e8bdb) (w 0x9f231dc70b0c75 0x9fa4a4c27f1292 0x25244a5c1bd037e 0x7c60de81f09293)))))) (q (q (q (q (q (w 0xc624a6c14b091d 0x17fc32f494f856a 0x197e17e874c8bff 0x13c24a8c1e50a15) (w 0x14d24a9c1c309fa 0x103a4aac05900b6 0x255e2c18585074a 0x256602a80570a69)) (q (w 0x174a4adc54d0a5d 0xcb449f495d8b36 0xc9c2eb45db8bb6 0x15342e9493f8b36) (w 0x176e15a85da92bf 0x23f24b0c2b50b31 0x3040c448fd895e 0x18ee31d86ec92c7))) (q (q (w 0x1bb62c9853712b9 0x1b5a4aec14d091d 0xb842e946d78dd6 0x96413d46eb8bb2) (w 0x95c13d496584aa 0x25942ec896784a6 0x25a6101827a92cb 0x9fc101802b03e5)) (q (w 0x16413f420384f6 0xad418a496b9292 0x1b4e38586d292db 0x13a441b496f8c9a) (w 0x14dc2ec49719062 0x1b524bac32712e7 0x164c29186ef0e02 0x25de2ff83128ddf)))) (q (q (q (w 0x17e62fc864f05dd 0x622327c14b0649 0x1c0c3434979821e 0x19e24bdc66d0d0f) (w 0xa1c39c46798e06 0x98c144897d8fce 0x2206440897c92ff 0x15da4bec5390b91)) (q (w 0x1c0436149818a72 0x1c0602c818a8d87 0xbc24c1c44306f5 0x1bb4291490d921a) (w 0x261636b85268ddb 0x3a4c3c8e904dd 0xad448647458e8a 0x2504336490d929e))) (q (q (w 0x250a336c36d0002 0x3a4a0c2ab0566 0xe941bd41c7838e 0x2626042818a929f) (w 0x1762471c8e30389 0x11142e9498b864e 0x20a408d876c931b 0x74401e837a931f)) (q (w 0x3d606080f4807b 0x13924c8c8e509c1 0xeec24849938812 0xf5424749958966) (w 0x1c2c30c4997892a 0x266e44b84e09333 0x11f44cec9110e21 0x178424e899f8bba))))) (q (q (q (q (w 0xecc33649a18982 0x16c1e049a3875e 0xd7a02dc48f091a 0x148a4d2c5e3067a) (w 0x23fc27249a78a72 0x266435048ff88b6 0x1a8609284811116 0x266620e84130cd9)) (q (w 0x26a616c82e1063d 0x5f2448c89109c9 0x127424049ab822a 0x25a64b4827e935b) (w 0x234e23f88d309c1 0x15da4d7c5530a59 0xffc27149b187fe 0x22ae45582f09367))) (q (q (w 0x17724dac0850309 0x22a40be47158e2a 0x26de19383229153 0x5f24dcc0731255) (w 0xffc2b948919122 0x177438b86949377 0x17724dec45b0e2f 0x12ac4cd49bf8e22)) (q (w 0x270e1a487649383 0x1c424e2c49d1335 0x170c2ee87090e16 0x19de33b836c8e13) (w 0x1712388c0eb1379 0x6bc47f49bd8e0e 0x1adc34a49c781be 0xc642ff87188d2b)))) (q (q (q (w 0x19ac32a49c98bba 0x19ae0d7899a8cab 0x6224e5c3330629 0x1c2c4df49cd81b2) (w 0x273e1c184568e17 0x17724e8c0eb02f9 0x19c41b6489d913a 0x196e385865a8ce3)) (q (w 0x494240470b862e 0x19d633a836c93a7 0x14524eac4cd0bb9 0x275e282850b03f6) (w 0x1a9a4bdc97b06d9 0x53c24a46a78d6e 0x276e07582f093b3 0x14bc296805d077d))) (q (q (w 0x196e32d831493bb 0x12744ea889509c5 0x225e44b84e2912b 0x26762ee899d08fd) (w 0xfba4eac0bf0311 0xe0c44149df8706 0x2786039817e9107 0xb0a4f1c2fd06c5)) (q (w 0x6fc11c42c38382 0x8ee0df823a8473 0x8f211fc1bf047d 0x6f40f9423d837e) (w 0xb060e082c083e7 0x159a2b1c5010ac5 0x14042af45678a02 0x158628085608abf))))))) (q (q (q (q (q (q (w 0x13c249cc1bd1271 0x6dc11244f18386 0x223e2f4888e844b 0x89a1dcc3670771) (w 0x13dc2894227836e 0x145627b85148a27 0x16822d1c4fb0b45 0x6e415e45a189f6)) (q (w 0xaee0dc82ba857b 0x151a2a5c4f90a95 0xda4211454789f2 0x10961b484248847) (w 0x7b2111c1b70445 0x6d40f541ed836a 0x13b60dd84ec83d7 0x13ba275c1bb09d5))) (q (q (w 0x133444544ef8376 0x26b626089ac9117 0x264a101c94b0405 0x6dc4a2494b8bca) (w 0x23fe26188fe928b 0x26424c9c3671345 0x13044e249918bd2 0x26661b489989347)) (q (w 0x234a448c4c71121 0x178c44448d38982 0x225626388949113 0x24e2c465138d) (w 0x17d400045f38be6 0x17be2f780008beb 0x712000c5f10001 0x18940e245f18c46)))) (q (q (q (w 0x189631381c48c47 0x712313c6290389 0x19bc1b641c58c56 0xdb6339836c8c53) (w 0x18522eec7190bb9 0x1c0c35d46158d6e 0x182e381860a8c57 0x18ba306c7030c19)) (q (w 0x1c0c319462f8e06 0x19be38286f68c67 0x18a2311c7050c45 0x1bfc2f746298e0a) (w 0x189637f86248bdf 0x1b32338c6ff0ce1 0x1b9400046738dca 0x189e37286268003))) (q (q (w 0x184a1b6c6e506d9 0x1abc34546138d5e 0x1a76357869c8d17 0x19d22f9c6af0be5) (w 0x198c30146758d5e 0x17d633185f48c07 0x3a0dec1bd001d 0x70c00741cb8396)) (q (w 0x6ce0d9800e8387 0x3a0dfc1bf001d 0x72400741c18382 0x198e3dd800e8393) (w 0x3a357c783001d 0x1f3400746b78f82 0x1b363e4800e8d77 0x3a372c763001d))))) (q (q (q (q (w 0x1c8400746f78f8a 0x1e00381d8801f 0x762005c00b03b1 0xdac276400d801a) (w 0x13ae1b584ea83b3 0x762276c36b09dd 0x13d427541d989ea 0x13b627a84ec89d7)) (q (w 0x2742277c5e31169 0x133435046ff89a2 0x1c0e2f089a28d43 0x2252382c4d10e21) (w 0x5e41fa47118bc2 0x1a44341848308ba 0x26fc38987151222 0x1c861d889de8e33))) (q (q (w 0xc523b1c9110cfd 0x1c0e0478391ae 0xec424147bb8016 0x1f16196835e8f83) (w 0x267a3e4c911137d 0xf7c2c247cd8762 0x22d602c823c912b 0xc9419082530479)) (q (w 0x268e00480c5133f 0x15da4e3c6010cc9 0x17cc32449d1913a 0x1e0e3c186188c93) (w 0x158a4efc10f0315 0x17d24f2c5d704ba 0x279e0c080e901c6 0x15ca4f4c33b0bed)))) (q (q (q (w 0x15411e489d913a 0x27b64e3836293d7 0x27424f7c21911c5 0x24cc34049f18a72) (w 0xfca4fac59313e7 0x264a037c06f070e 0x1d8c23e44218842 0x27e606c845c93ef)) (q (w 0x11f4363c6a70d8d 0x27ee1d883830a0a 0x16124fec9c706bd 0x240414085c90a6e) (w 0x247e48f89bf1112 0x175a4ffc58f0b8d 0xd242eb44418882 0x280e01381bc9403))) (q (q (w 0x1b42502c6750d9d 0x19d43704a078bea 0x1b5c3494a098a8e 0xe0c27484570a46) (w 0x632505c41b0762 0x52c2484a0d8112 0x15142a188e2941f 0x5240a287a28a87)) (q (w 0x284629c85728a8b 0x16944f2c9e50ba5 0x2856087848e9427 0x123250bc5a50ba5) (w 0xfbc50cc411075a 0x229c348868508ba 0x43c37f4a1b8e26 0xb8617085d8943b)))))) (q (q (q (q (q (w 0x14b250fc50d0b01 0x25ec2124a2187aa 0x11f41f384de92f7 0x1a4448886b508ae) (w 0x288e38989bf114e 0x288a512c07f0cd9 0x12ec1bd4a238836 0x95c2ec4a278972)) (q (w 0x28ae2fb86e29453 0xd7a4c6c4431319 0x93c2a34a2d835e 0x151a517c5c30b8e) (w 0xe7c2c04a318dbe 0xe942c143a18742 0x541fa4a338b0a 0xfba51ac38508b6))) (q (q (w 0x17d251bc3cb078e 0xfcc1f78047002a 0x28ee1eb83c09473 0xaea51ec137091d) (w 0x3043d142bb85ce 0x62402b8089147f 0x29060c5848f0922 0x1aae33886ab0959)) (q (w 0x16542c980b70845 0x153c1dd852c816f 0xfbc02383b89487 0xf1c29143b987e6) (w 0x6a43b24a4587a2 0x29262fb86d0948f 0x28be33a86e1145d 0x292e19283470479)))) (q (q (q (w 0x160250fca1f0a09 0x1e43364a4d87ee 0xc8c16b82c2949f 0x5f2529c32514a3) (w 0xe9c45c48cf919e 0x4f419143a78746 0x295e332836294ab 0x296624880c50851)) (q (w 0x264a52dc32f0e19 0x117423e811f01d2 0x31c4d14a5d88fe 0x116a52fc4291347) (w 0x10442cb4a618706 0xf042484a63891e 0x10a400480c514cb 0x3645304a6780b6))) (q (q (w 0x43405c80d494c3 0x262c1b040d58216 0x243e35a890e9317 0x115c3b284111479) (w 0x1c4c4cd86910956 0x10444fc4a698706 0x272a4fcc48f0312 0x4dc3ea8765056a)) (q (w 0x1f4c4fc810f0296 0x1c4c4df869111ae 0x1fa43f187850706 0x3cc51f49f98fd6) (w 0xef41f8806d030e 0x4dc2478491075a 0x6a40d787650e8e 0x29ae17b835e947f))))) (q (q (q (q (w 0x6240c680890a89 0x275c2c5845d01b2 0x19d451787230d9e 0x118c27183f90802) (w 0x1b0c48086b508c2 0x26fc453899b0d22 0x15a43f183830e26 0x14743c287d70fbe)) (q (w 0xffc48788a68a8b 0xdea2a2c5450fce 0x116a2c5c4b50962 0x1b406c83f309ba) (w 0x1d9409b818b0312 0x1c5434886830352 0x1e143f183830e26 0x1fa43f584970a8a))) (q (q (w 0x8922a2c7dd13f2 0x225a487c6250c6a 0x15143ec49f987fe 0x28cc14083608a8b) (w 0x169419383bb06f6 0x15344af85d90a5a 0x19e44824a2f8fc2 0xe0c1e386798772)) (q (w 0x10d41ff888308c6 0xffc27184e50fb2 0x1ad43348a2f0fce 0x1c5445385dd0d06) (w 0x1f5c3ef87e312a6 0x8e2517c51d0fb6 0xef412981a91386 0x15342ec852d0a5e)))) (q (q (q (w 0x1f9c1ff8a3e9387 0x254c38a86831386 0x270e3ed8785145e 0xffc3f385171171) (w 0x6a42714a2f87ee 0x1d9445386b5145e 0x270c24b88fd096e 0x1f6c3ee87e10a8a)) (q (w 0x16ee2dd85228a8b 0x1a1c24880b7075a 0x1d944828a69026e 0x1f7c25584a309aa) (w 0x24cc27487db0fae 0xff44df86d30e26 0x4dc520468787f2 0x1d9448f87ea9387))) (q (q (w 0x100439186871386 0x1a1e3f587db07ee 0x10441d685bb0b25 0x1d9409b848f0922) (w 0x1a1c3f3491f8956 0x1ad448f84e307fe 0x26fc45389330da6 0x1f6c3f184e90e26)) (q (w 0x1a1e3f587e50f0a 0x275c48fc3830fb1 0x1f7c25186750d9e 0xfe41ff83fd0fae) (w 0x1f642328746945f 0x9404287a301e2 0x28bc4cd81890316 0x1c8c38986c30fd6)))))))) (q (q (q (q (q (q (q (w 0x247c1f947a38802 0x4dc48fc18b00da 0x1a1c3f44a2f8f0a 0x1d92343c5450fba) (w 0x100439181a91386 0x28bc52347238f0a 0x1c8c3f187150d06 0x1a1e3ee87db0d0e)) (q (w 0x1bb2391c5570ba5 0x123c2488411075a 0x270e15a87d28ddb 0x270c18a893f0b29) (w 0x1bb4087814b0faa 0x26fc49988d70da6 0x1fa43f184e90e26 0x1e1434387db0fca))) (q (q (w 0x270c4e546878a8a 0x52c09b87d50eca 0x138c3d186ed821e 0x1ad44df88d70fd6) (w 0x29840c447a3914e 0x6a43b281370fb2 0x1e123eac78509ba 0x1e8c3ea86ed123e)) (q (w 0x1c5434888d70d06 0x1f8c2748713137e 0x125c3f287850fd6 0x16dc17b83628ddb) (w 0x16042c385cb0502 0xffc22f87e70a2e 0x125c271899b07ee 0x177433488a70d6a)))) (q (q (q (w 0x23f425b87650352 0x1f842a286870dda 0x15163ed87dd0fd2 0x1a1e20f80e308b9) (w 0x293a376c51706f5 0xfd420a83fd07f2 0x28d4343845707de 0x118426f47658706)) (q (w 0x11bc1bd47a38946 0x285437f47d588e2 0x286c22e84dd0822 0xe0c3e980eb0e0a) (w 0x17f438986910fb6 0x15143ee87d9114e 0x1e451247058fc6 0x1a1c3b283f508c2))) (q (q (w 0x1d961fc83fd0706 0x1f6e22183db1109 0x116c1f484dd1255 0x1f6407583830eca) (w 0x1e843eb87df0fa6 0x1a0c38986910fd2 0x138a3b2c7e30e2a 0x1ad424b8765033e)) (q (w 0x151438287dd114e 0x1c1652c848c8a8b 0xd823b2c32f06bd 0x16ec05b47e1865e) (w 0x2de4eb838307ce 0x175a2ddc3bb135d 0xb0a48fc5a70686 0x24fe18f83230186))))) (q (q (q (q (w 0x19ea4d7c3ad0e09 0xee403c807f0bea 0xee61c1868707e6 0x19ee2f886330445) (w 0x270e38989330b25 0x1f8c1c189cd08b9 0x1a54353847f021e 0x151424e841b114e)) (q (w 0x264a4e5c7850fd2 0x297423f8385023e 0x26844e586950d4e 0x106c3d087df114e) (w 0x1274511846108c6 0x1f743f485450fd6 0xd342ec47eb8fb2 0x3943e949cb8aaa))) (q (q (w 0x135423186771472 0x106c1c1845708ba 0x126c3d087d70fbe 0x1a143ee87d90932) (w 0x1fa42a288a70d2a 0x143445c4a158fc6 0xfdc1ff85090fce 0x19dc4c98a390036)) (q (w 0x118c23080ad075e 0x288c23f847d08ba 0x1f5c3ef841b0706 0x1a9c34a86850f42) (w 0x151438986c3114e 0x1f8c50a87d90fd2 0x14ca3d0c7dd0fd6 0x106c3ec4533875a)))) (q (q (q (w 0x1f943f48a150f9a 0x10822a2c5450f42 0x106c4e74421882e 0x1c4a38bc7170f43) (w 0xa8c2c447df9266 0x1f9612e85d68fc7 0x12323f3c0db02f9 0xdea3f5c3df07ae)) (q (w 0xffc50849cf87b6 0x285603380a09423 0x8e250dc5590ba9 0x7dc4714a2384aa) (w 0xa5c3118644944b 0x166416585a28c8b 0x284c1bd4a2f8b26 0x23f450b837a9427))) (q (q (w 0x28d62cd85b6942f 0x17da51fc58b0921 0x602520c28f0526 0x1bec2d04a4781d6) (w 0xb4c21b8a4f8cea 0xdea169c5c90b86 0xe9e2a683a7131a 0xdea52cc0eb1115)) (q (w 0x106c22c4a5d87ba 0x29a6098818694c3 0x1172536c41b08ad 0xc5a489c47d1226) (w 0x37c1794a6f91aa 0x1f762f487dc94e3 0x27de1d889f70e41 0x1512539c57b0ba5)))))) (q (q (q (q (q (w 0x10f402d45458fba 0x16cc2c047dd86f6 0x17ca53ac5570ba6 0x84c2924a77876a) (w 0x29ee08d847e94f3 0x29f62f88633044d 0x127c40183490ecd 0x10e41674a7f893a)) (q (w 0x54c0fe824b079e 0x4c43d3415382aa 0x2561318094859f 0x6fa1e7c2330649) (w 0x271c277443980b2 0x2a0619985c8938f 0xb3a541c3b10901 0x8dc19242cf8266))) (q (q (w 0x2a1e23287f0950b 0x17d2544c0f10e92 0x171a545c11d0242 0x2a3619b835f05a2) (w 0x2a3e14182850be1 0x2a4608f81230be5 0x2a4e19482ff06bd 0x2a5614182850389)) (q (w 0xc9254bc14b0929 0x2a6e1918a9985ae 0x1fe4006800b0f4d 0x2a7e0a08322953b) (w 0x176254ec0071539 0x22c13e4aa18692 0x2a96150827a9547 0x175a553c2330645)))) (q (q (q (w 0x3142464aa985ae 0x8fc13c4aab8922 0x2abe150827c955b 0x265c24a82330781) (w 0xec42944ab1864a 0x14bc1eb83be9567 0x1fe454e43bf8a6a 0xd2409c816c953b)) (q (w 0x2ade2f488a6956b 0x2ae612b82590bb1 0xc7a104c20903e5 0x1612061c3230186) (w 0x1ac42704abb84ae 0x287e3628a1e957b 0x164a55fc8fd091d 0xb641614ac18d82))) (q (q (w 0x2fc01281c09587 0x2b1e320826e958b 0x103a564c9a710ad 0xb5c1a94acb87a6) (w 0x23c64788362959b 0x273a567c0bf0381 0x273e24a8491087e 0x294a568c2451285)) (q (w 0x6f413f4ad38462 0xbf44784ad5837e 0x14d4511852c91e3 0xdf61be850a9447) (w 0x77e0f381df1285 0x17c256bc6590629 0x14342834ad98c66 0x2b764a3859695b7))))) (q (q (q (q (w 0xbba56fc64104d9 0xa244f14ae1856a 0x18e631c826c93c7 0x250e1b584f51285) (w 0x63a571c9470b31 0x1242572c1450182 0xc82573c137096e 0x10fc2484a4b9496)) (q (w 0x10a24ecc9d90852 0x7944274ae9887e 0x12bc2208abe95d7 0xcc4189444186e2) (w 0x13a442143318556 0x2bb62748594957f 0x14d2577c5170b01 0x1c7a578c52f07ae))) (q (q (w 0xfca579c0750106 0x18f41394af58706 0x2bde041892a8c7b 0x1fd247bc1e511ed) (w 0x100c3974aeb95d6 0x2bee19e877095f3 0x1dea57ec1350311 0x2bfe40a879b022a)) (q (w 0xfc2580c5510a5d 0x17944dd4b0387fe 0x25de4bb85dc9377 0x17cc31b4b05865e) (w 0x1c35d4b078446 0x9e2584c8670016 0x6f40058007037e 0x632585c00b000e)))) (q (q (q (w 0x2c3e0798b0d8122 0x1ffa588c14510d1 0x14c5014b138b0a 0xc8a029c27b04f2) (w 0x30c0294a03828e 0x2c2e0068b0a962b 0x8a458acb150645 0x2c661c18796962f)) (q (w 0x10ae243843f0855 0x1e54003800b0d5d 0x1592243c795001a 0x15962c1858707ba) (w 0x2c6e0788143031d 0x72e04780910395 0x9e258ec2db063d 0x24fa58fc20b040a))) (q (q (w 0x265c1e04b21868e 0x1f942e94b23892a 0x8ac2aa852e8fcb 0x1556048818e8457) (w 0x259e11489670645 0x1dfa58ec2d51639 0x1eda592c49d093e 0x2c9e40581470286)) (q (w 0x160a594c375081d 0xec41f74b2b8a9a 0x25ae4b5818a965b 0x3a597c3b107e1) (w 0x2cc6048808d011e 0xc82599c14b0645 0x12ac4244b358586 0xc8a592cb250ede))))))) (q (q (q (q (q (q (w 0x51c0c58b3780aa 0x2cee16183249673 0x2b160c58ac50641 0x2b1259ec4e90ff5) (w 0x1d43924ac59672 0xecc1d789989673 0x158e1ef8562875f 0x14d259fc233077d)) (q (w 0x258c5914b418466 0x2c943744b438012 0x2d1629c87988dd3 0x158e2ea85630bad) (w 0x6fc24381ef1545 0x6f2551c2290462 0x9ec13c808b010e 0x22c13b4aa39546))) (q (q (w 0x9f25a3c29d03de 0x121a5a4c0250056 0x12fa5a5c29f0536 0x111c51383db11fa) (w 0x2ca61b88b28888f 0x8fa5a6c38313ad 0x73458f827d00aa 0x121a5a7c20b040a)) (q (w 0x41a5a8c2a3054a 0xd2454f4b538076 0xb1c05782ba953f 0xe7400980328577) (w 0x100404c84e507e6 0x1534170895e8027 0x175422385d88067 0xb86036827a8133)))) (q (q (q (w 0xe762d383430ba9 0x17a438989330b31 0x248c171841b0552 0x161c2d8878d0f3a) (w 0x11d425f84490f2e 0x1d7c3c8815111d6 0x145c47e8a270f1e 0xd0c2d387950b0e)) (q (w 0xe742a6891f07be 0x6bc232889885c7 0xc143c687410bd2 0x1f6c2db88eb0f22) (w 0x111e3ca83f70af6 0x18040d784651579 0x23ac18287410bd2 0x23ac2f4866a897f))) (q (q (w 0x19ae505878e8b63 0x2af63ea85b10e81 0x1e3425f85b708be 0x1e4424b85a70f2a) (w 0x111c171857d097f 0x169c48f839d07be 0x172c10585b685c7 0x111e28c85810b0e)) (q (w 0x2af25aac3f7112d 0x117c3ed85810aae 0x1e4424b85190f2a 0x1ae457988f8957b) (w 0x6c40f285e909c6 0x2d445a5871f0f0a 0x23e61fb87870502 0xc1c3a084650b61))))) (q (q (q (q (w 0x23e42c185cb0b6e 0x1e343cb8abd088e 0x146424b88eb0f22 0xdec22585d6888f) (w 0xd2401c8307021a 0x1c7c3af8741081a 0x1e540d881a9035e 0x28bc22789d68897)) (q (w 0xdb433a86f90d9e 0x22641e3843508c6 0x1ac4291844b09c6 0x180436286d7128e) (w 0x1e2c2f48715137e 0xfdc2b485b90f26 0x161c2c183dd0a6e 0x2cac3cc879d1246))) (q (q (w 0x1e3426187970a32 0x1b141be444b8f22 0x155c1bd87150756 0x1e5445c85811246) (w 0xe0c4e2874086fb 0xfdc2bf8aa101aa 0x23ac3c885e906fa 0x1e142db81e50b4a)) (q (w 0x112c5a5820b041a 0x1e343c384470a32 0x17a44fe40d58f2e 0x23ac3c881a905fa) (w 0xd243ea875f0e82 0x174c2eb8557064e 0x1e543c380d50b5a 0x1f7c2ca40d5888e)))) (q (q (q (w 0x354243437d9246 0xdf43ce40d585c6 0x1745a5823885c7 0x1534297852d1656) (w 0x1e1c3cb82b505c6 0x14640e7879509e2 0x3543c4879d0b36 0x22aa171c8eb0bd2)) (q (w 0x1d0415a85e901be 0xbdc183878d0f3a 0x1e1c3c482e30b6e 0x1e4447580d50a32) (w 0xdf62ab84be85c7 0x16dc16d85d50bae 0x15342ea444b8b4e 0x16641938923097f))) (q (q (w 0x1a8c2ff8933062a 0x106c08d8a7b0d52 0x23f4513878f0ebe 0x13c63ce8795092e) (w 0x11344df841115c5 0xb7c2ab837b0bd2 0x257c2eb85d31246 0x1e743ca84c309e2)) (q (w 0x1e343ce82b50f22 0x1e5c22585170f0e 0x1e2417184870b4e 0x112e2d782e381aa) (w 0x1752226c5d10b01 0x1f6c22685a706fa 0x111c243437d8f2a 0xdf622582e306fa)))))) (q (q (q (q (q (w 0x6c40f285e911e1 0x2d2c06f871f0f0a 0x161c3c3828116a2 0x1e343a087910f2e) (w 0x1e542e985570faa 0x239427244478b5a 0x23b43c881b10bd2 0x117c3ca8099064e)) (q (w 0x15fc38f83a307ee 0x1136223828116a2 0x1e5c3ce805b0cd5 0xdec3c688eb087a) (w 0x2cac29b85570f32 0x117c3ca844d0b06 0x112c17184470746 0xbf4455444786fa))) (q (q (w 0x1e1c3ce80df056a 0x1d043c888eb0bd2 0x1bac2ab87d50f1a 0x1e24171837d088e) (w 0xdea06ac79501aa 0x2b0428242e3881a 0x177c29c889c86fb 0x112e1a585d6888f)) (q (w 0x1e3a226c21d0a49 0x18fc13844f1893a 0x19ae2f488da8b5b 0x6bc2f482fd13d9) (w 0x13a444d87148d53 0x1f7e1c185088f0b 0x1b0628286c10b31 0x1d5a44dc3b110ed)))) (q (q (q (w 0x215244ec85108ca 0x9e246dc75b08ca 0x1592472c27d00aa 0xa544e848f98a32) (w 0x6443f349238bce 0xc8c1188ace8323 0x6c43c847e78642 0x15da0cdc19b0e3e)) (q (w 0x2716373849712e6 0x4324e8c3ff0ffd 0x20c0c04aa181a2 0xcb40d488c6957b) (w 0x1f541828aa0918f 0x3c407987a69583 0x316062842a95c7 0x1f82017c02f03e5))) (q (q (w 0x13344e9442b8bc6 0x26062ef89808fc3 0x25f23ddc00d0f75 0x1324530497d8bbe) (w 0x28360798a0c93a7 0x2782390c4cb0e41 0x130c3d149e189a6 0x22c626688b08f47)) (q (w 0x1a1a3d0c4cb0f41 0x1344523468789a2 0x29862638ab6948f 0x26ca4a1c1bb1285) (w 0x17a451649b38bca 0x25ee1b4897a945b 0x2842527c4fb149d 0x132c38b4a118bca))))) (q (q (q (q (w 0x2ade0db8b068e2f 0x2d0a220c3790881 0x73447c4b07828a 0x2b060eb8ac091f3) (w 0x244a2a1c4f90a85 0x178c54649138992 0x77e0da81de951b 0x27ea268c4d113cd)) (q (w 0x134c38c49e7899e 0xee626983b88e33 0x1e8a009c4c50025 0x132453647a38bc2) (w 0x29b62628b0293f7 0x2b4a4d9c4c51365 0x179c4f14ad38012 0x1f3626587cc93c7))) (q (q (w 0x296a4fbc4cf13ed 0x178c5824a5b8bc6 0x282e2678a0a9607 0xfca582c32d0e19) (w 0x130c1c1840100ea 0x2d0e24b848e8987 0x1c725a5c4e90a0d 0x95411f4b578802)) (q (w 0x160c5acc27911ca 0x2d6e28281db0a1a 0x13f41bb850113b9 0x13fc280858296bb) (w 0x2d861c1887096bf 0x2d8e472809304f9 0x2d9604781330315 0x9ea5b3c49f0e59)))) (q (q (q (w 0x17411c4b6980ae 0x144a11cc52f0a5a 0x2340c645139492 0x14bc578856696d7) (w 0x2dbe58381ca96db 0x20aa5b8c00d15a9 0x2dce42a883b13a6 0x17625bac0bd0641)) (q (w 0x106c2c94b778ab2 0x2dee119852e96f3 0x6dc02682450cf5 0x1986313866096fb) (w 0x2c525bfc50d0b6d 0x4442fa4b818466 0x1ad44d941118226 0x2e160a084909707))) (q (q (w 0x55a5c3c08b04fd 0x290433b405f80be 0x2e2e04586ae9713 0x227a5c6cb490d5d) (w 0x9642974b8f92b2 0x106c4f34b9196da 0x2e4e1d6849493cf 0x14a5a1c4111685)) (q (w 0xe0c2854b95829a 0x2e6615a82f0972f 0x30a5cdc3430641 0x1c0df4b9d8452) (w 0x4543b74b9f801a 0x279e27489e69743 0x18ee2ca863b04d9 0x20ea5d1ca050a29))))))))) (q (q (q (q (q (q (q (q (w 0x4945d04ba58762 0x11344b782ee9743 0x25be15a84e903ca 0x14541e484331409) (w 0x16642ca839503fe 0x9b4283850b0a52 0x23a4274821d12de 0x251c32886d70d8a)) (q (w 0x79415a82ef0c9a 0x3ac06d874c8c9b 0x1fb410e87fc81b7 0x1edc24f87b292df) (w 0x1c3db4a058dca 0x9ea5d3c00b001a 0x2ea60018027047e 0x1f02596c4cb1659))) (q (q (w 0x2ea40f947c18996 0x1fc249cc2051272 0x36e06d874901ba 0x3a597cb2f0ff9) (w 0x21345d3400f8016 0x3400386b6974f 0x2c2242dc85b0016 0x18fc1f84b09801a)) (q (w 0x2b7c2ee463f84de 0x26cc041889295bf 0x2eae2ef87149127 0x2b425d6c0eb05e5) (w 0x2ebe138826d008a 0x1e420c8c1150321 0xa241b04bb18106 0xbf40cb835e9767)))) (q (q (q (w 0x2ede15982f4976b 0x1241124bb9815a 0x159a5ddc313062a 0xb440e2456787c6) (w 0x19aa5dec4fb03f2 0x1a425e4bbf8b4e 0x175a25ec16d02d2 0x20e4414876d096e)) (q (w 0x23b408a865a9783 0xec44354bc38f1a 0x2f161f983f10706 0x2a924e3c5e3138d) (w 0x29bc2404bc7811a 0x97c12c80a494df 0x2f2e1ff88349793 0x27a25e6c4a30ce9))) (q (q (w 0x4cc45f49e9866e 0x62a5e8cb0f179f 0x8cc54f4bcf979e 0x2b16562818897a7) (w 0x97458a4bd5826a 0x2f66109852697af 0x19da5edc045044d 0x14d25eec4a70946)) (q (w 0x2f6c1384bdf877a 0x129c5e64bdb84da 0x2f8614487d8979b 0x9b4137801703d9) (w 0x2f8e15f832083db 0x1e325f2c01b03d5 0x4e445f4be78106 0x2fae098886897d3))))) (q (q (q (q (w 0x7b62f8862f03d9 0x15225f6c08d0315 0x21c494454987a2 0x2fbe36b85249253) (w 0x22fa5f8c1331311 0x4842f54bf38122 0x2fde1ff889897eb 0x2eaa518c6251461)) (q (w 0x240a5fcc53917de 0x27f25fdc29f0536 0x24d24fec4c7033e 0x19c48149358a1a) (w 0x153c1dd853097fb 0x2e640bd831497ff 0x178c32586590c02 0x5ee41b82b5065e))) (q (q (w 0x23b432d81751155 0x2eea600c66506be 0x296c12186250c6a 0x1774581819f0bfe) (w 0x1eb441688eb1056 0x3002312c32f0bc6 0x1e3419785e302f6 0x5ee3f88837056a)) (q (w 0x5ec17d82f90c49 0x20dc15a878d04c6 0x27f4415417b8fe2 0x108a312c32f0bc6) (w 0x1664313859d0d12 0x86408e81250b2a 0x26fc581865b128e 0xbe4476832f0bc6)))) (q (q (q (w 0x20c4274862505f6 0xad43c687ad105a 0xd7a312c7f1106e 0x196c455866502ea) (w 0x18940bd41758c02 0x67c415417b900e 0x196c17388a88c4b 0x2344092865a85cf)) (q (w 0x1db231ac78d1052 0x6ac0d2874d17d6 0x244047872b117e 0x16445f48d1811a) (w 0x25ac101802b00b3 0x6340c5896b817a 0x29a60788a689777 0x18024fcc9f91069))) (q (q (w 0xd7c3328c0191d6 0x301619785e31807 0xa0429a8b69077d 0x239c5818a5b0426) (w 0x23c58888be96d3 0xa0413d4c078122 0x30265818a5b0426 0x302458788ef0315)) (q (w 0x2da64a98b69180e 0xfd42f883870bd5 0x49c094821900da 0x196c5818c090d06) (w 0x20a447383b10e2a 0x178c3d6882d1036 0x20cc4188807065e 0x30246038bba9813)))))) (q (q (q (q (q (w 0xbec41b82b516d2 0x301417e874d05f2 0x1caa5b4c7f1100e 0x2c3c32f4bbb8802) (w 0x255410988bf121a 0x80c08780bd12d6 0x23440c6818b01b2 0x254c5b488070fe2)) (q (w 0x1620bdc17b106e 0x16605e827b1692 0x147e2e4851f0901 0x6943a68bd10ed9) (w 0x6340c580bd0356 0x239c455465f91a2 0x23460c685ed01b2 0x17aa473c08d0e55))) (q (q (w 0xd34481490d81ce 0x33c07b496b8696 0x8245aa858696d3 0x2f462028b8896ab) (w 0x23f2602c9e10e55 0x9c1044c079466 0x302e01d80a69813 0x1c3253dc49f14f5)) (q (w 0xa04475882b0bd2 0x303e21985a2981b 0x17aa317c62f0be1 0x272407080e7008a) (w 0x3046092888b1162 0x20d439584091245 0x964481829f053a 0x2f042d385d90a6e)))) (q (q (q (w 0xd8c17d85f11822 0x29842ee85fd0cd2 0x206c475882b0bd2 0xad441c87ad105a) (w 0xa040a887f1106e 0x1e34194832b064e 0x39c17a4923981a 0x17c441885eb03d2)) (q (w 0x47409083130486 0x196c46b865505f2 0x26fc2ee870d02ea 0xad43d6882d1036) (w 0x20aa0bac1f5106e 0x5d60ba8c0d8bd2 0x5d60ba896b0bad 0x196c4a3810f14c5))) (q (q (w 0x20dc15a8635137e 0x5d4606859b0fe2 0x5ec41c88ed0f1a 0x22c20bac8070fe2) (w 0x27242fe821305c2 0x14a170c125114e 0x1234247852b0276 0x25c441982e11052)) (q (w 0x251c2ca85970822 0x175c2cd85d9137e 0xc9c3f88837056a 0x201c0bd8839181a) (w 0x201c476892302ea 0x2f0a029c78d02f6 0xcb43f88837056a 0x201c029876d181a))))) (q (q (q (q (w 0x201c15a883680a7 0xf1433641758fe2 0x39c02382e1885e 0x11fc27084e301c2) (w 0x1ad444588b10fc2 0xc5432e85fd0d4e 0xe3c41581250bd2 0x23b425b8a271052)) (q (w 0x1eb4417882d1036 0x22da31ac4970f1a 0x1042f548b7822a 0x26ac0bf80e101ce) (w 0x55412585f1022a 0xc5432e86150bfa 0xd841af82fb05f2 0x1fc43d6882d1036))) (q (q (w 0x22dc6068115092e 0x1e343f886350eda 0x114170404191d6 0x138427180e101ce) (w 0x5fc18c87e108fe 0x196434f86b502fa 0x49433286670c2e 0xc6446a87e082ab)) (q (w 0x39c2f58045008e 0x4940be817f01c2 0x138420b846a85c3 0x185c48886b108fe) (w 0x1a7441b82e10c32 0x206c17d85f1038a 0x3e43f887ad105a 0x18d62f48125071e)))) (q (q (q (w 0x1cac41a840d1815 0x1b42f882910526 0x20b440d817f05c2 0xb8614081250f5a) (w 0x19d431b83b10449 0x138c026842f078a 0xc643f0847f09c2 0x185c46b89110d62)) (q (w 0x18d41b182e10c32 0x20ac09285e902aa 0x12dc5138829071e 0xcac19683290eda) (w 0x20bc416881b0082 0x1e3413187f10f5a 0x2892020c8eb092e 0xbb4270832b085e))) (q (q (w 0x2a4c1b183c508fe 0x244446686b1176a 0x186c30b8155119e 0x222c35085e90c32) (w 0x20a41c7882b024a 0x20b440d84b7144e 0xbf424b87ad105e 0x4543c18190809b)) (q (w 0x36c026876d065a 0x14c47580410e9a 0x20e43f8880702ea 0x1e34312878d02f6) (w 0x2c3c02b88be8083 0x1365738b110bda 0x6240c580f11181 0x17c42f5801100a7))))))) (q (q (q (q (q (q (w 0xc4c17d82f90486 0x43c094812706be 0x1c3432d86690bfe 0x13441484cb0bba) (w 0x201c3d6882d1036 0x1040bd88390fe2 0x25e418a404d82ea 0x1fc440382f101b2)) (q (w 0xd7c332864b0cb2 0x5d4026874d05fa 0x196a026c0410fe2 0x344265816d021e) (w 0x2b5a0aac5ed1052 0xbf41ae866513be 0x240c15a81550e9a 0xa6414e883712d6))) (q (q (w 0x1cac0468c0d0502 0x2c3c5e741558cbe 0x1640c5417594d2 0x197c395808d16d6) (w 0x104606804d02aa 0x201c3f8817b1072 0x23c09888be809b 0x166587817500a6)) (q (w 0x4c45f941558082 0x5b20bac189031a 0x22fc0ba81310172 0xad44688091011e) (w 0x5543a682fd106e 0xc9c0208c0d0fe2 0x15da026c807009a 0x25b441b40b98812)))) (q (q (q (w 0x5d60d4882a82ab 0x62c247802501e9 0x3d6087898f0312 0x14c08788ef0cb5) (w 0x176c32d4053961e 0x14c3a680f505fa 0x1043f88837056a 0x201c026876d065a)) (q (w 0x1343b68c0d02ea 0x14e15a865a809b 0x138c35c85ff02a9 0x23ac415898f0352) (w 0x161451983f711fa 0x3d63b68497105e 0x1cac109808d04f5 0x1c342ff82950626))) (q (q (w 0x55641b82b50bba 0x5d6475828113d9 0x1643a6882b035e 0x145c49c85b68323) (w 0x172c2a6855916b2 0x20bc513892d1466 0x1643a682fd0322 0x20e4020804d0fe2)) (q (w 0x1d340d789f902f6 0x10402c88eb1056 0x2eea0c8c04d092e 0x125c47588c70542) (w 0x6443b6882b009a 0x231c5e58281100e 0x13424b88eb1056 0xa0440381910eda))))) (q (q (q (q (w 0x2d645d48b5485c3 0x20d407a854d0ab2 0x5ec41c87f102aa 0xcb402684970082) (w 0x6a447582e1100e 0x30340c8876d1056 0x13624f88968083 0x17ac03e80e70301)) (q (w 0x2a3c2fe811d0242 0x27f43868a6105ce 0xbe44fe40f5833e 0xa2452d40f581ea) (w 0x23ac07a882a82ab 0x1fc43d6882d1036 0x20e419785e30fb2 0x5ee02088070f1a))) (q (q (w 0x9cc285821d09d9 0x182c0778015003a 0xaac1598a8f0c56 0x79417782f315c2) (w 0xfcc1fe85148323 0x99c077801d0a12 0x25b458182f51772 0x182c3688837056a)) (q (w 0xbe417e8a8f0bee 0x296c1af82850506 0x5cc19787ad105a 0x19a4453868503ca) (w 0x1b0c2ee85ff0caa 0x196a077c5e30e26 0x17ac41482b3024e 0x1b404085f10bda)))) (q (q (q (w 0xbec17c821b042a 0x206c4e3826d04e2 0x79419787ad105a 0xaae2f185dd0c82) (w 0x1db4155835b0321 0x1eb441681a9035e 0x177432a864102e6 0xaae2f187130d86)) (q (w 0xaac52d828901dd 0xe5428a40ef9062 0x196a155c5070a16 0x177432a82b31772) (w 0x20ac07788388567 0x1f643f8880711d6 0xdea077c17b0082 0x5ee2c2892d07be))) (q (q (w 0xb86139817905e9 0x17c4173c11d17e9 0xc66070890c85db 0x25da2edc49d0b8d) (w 0x28b40c8460b843a 0x20d20c8c5e906ba 0xa04144850d1656 0x5400e82710a12)) (q (w 0x86c10a81c50be6 0x182c18982f51066 0xbec17c8837056a 0x190432a86c30322) (w 0x1c4c15988d70cd2 0x206c4df80f50bba 0x17a447587ad105a 0x201c3f881e51056)))))) (q (q (q (q (q (w 0x3d607780410fb2 0x16620c8c26506b9 0x13ac159c595181e 0x17c42fb862b0dfa) (w 0x18d617d82f90c4b 0x85431a819105dd 0x251c33486550626 0x182c4df85dd11ae)) (q (w 0x1eb44168837056a 0x1043ec87f1100e 0x17a447580ef0b72 0x234a07ac0f51056) (w 0x168c5e084370876 0x17cc05885970b36 0x1bf410d8311002a 0x7142fb826d04e2))) (q (q (w 0xbd417d835706aa 0x195441b82b515c2 0x26fc2ee89470c82 0x1eb4416881b03ca) (w 0x20ac2f488eb0b72 0xcb4194832b064e 0x1fc440380f51062 0x10607780410fb2)) (q (w 0x3be03e80770be5 0x161207ac21504d9 0x36c3c641918a9a 0x5ee221817a8b47) (w 0x240a31ac5e913f9 0x1a6c23546598a32 0x964298446b8c52 0x156c376462984a2)))) (q (q (q (w 0xb8a32ec5850b0e 0x197632e82e38816 0x240a32fc21d0625 0x175234dc2a50546) (w 0x166234ec2dd05b6 0x239455646a189d2 0x1e0e03a872a8ddb 0x152a403ca2b0a95)) (q (w 0x125c4d9488b8792 0x230637e82b2916f 0x13a44df86d30a51 0x234636882aa918f) (w 0x4dc0c448d58bee 0xaf632482bc91db 0x1592324c073148d 0x8c452a48ef8452))) (q (q (w 0xc941298352921b 0x183c09749238642 0x14643ff412f8bde 0xda422e4939953a) (w 0x9f42a2496b86ca 0xa0403681db04d2 0x6e405982bc92ef 0xbec14883628167)) (q (w 0xaf6330833e8523 0x1b0c19fc38312a1 0x25e617c85f08cc3 0x263e03c807f025d) (w 0x23fa4d5c233170d 0x271e1bf846307fa 0x277e20083ff0e71 0x24c630086651261))))) (q (q (q (q (w 0x1d024f6c0830f0d 0x1c324fcc0db01be 0x2c5cf49fd8512 0xdec2ab85d8944b) (w 0x11e422c4a2b944e 0x229c4cd88a90d2a 0x7941c1878494ab 0x298e4338b0894c3)) (q (w 0x2dda556c0750e75 0x14ac51d4ad7868e 0xa244d84a3b80ba 0x1cf424e872c9363) (w 0x13c6278879e9613 0x2d563bd833d10f5 0x23164d988c51145 0x2d6625484a50ced))) (q (q (w 0x120423e80b50bd5 0x2e1e040807b07d2 0x2bd25cfc1251151 0x2dda2d6c1e50b5a) (w 0x28cc5654b77869a 0x20a407587f29773 0x2f062a685d89777 0x225c48883c50901)) (q (w 0xc8a5e1c49b137e 0x4f45f4422d845a 0x2f2e1fb80a2827b 0x2f725e7c06702dd) (w 0x2d7c4314be993d2 0x1c006800e97e7 0x2fd609287ec801f 0x5b25e7c34d179d)))) (q (q (q (w 0x422605c0d10696 0xe645274c0f81a2 0x304e16885c49823 0x4aa4fec5e713f9) (w 0x1c72095c5ef0c1e 0x11fa2f7c1a90362 0x1f7a210c4810842 0x2240c2460f83ca)) (q (w 0x17ca3efc0f3030b 0xd042434c15808a 0x1f6c0b54c17868a 0x306e1a089029833) (w 0x2c124dac1331369 0x12dc2ec4b058352 0xad420d8598983b 0x2c162f48b04983f))) (q (q (w 0x1f1c430882511c5 0xd4412d816a9843 0x309612c80a09847 0x309e09381290be5) (w 0x124a614c4970925 0x105433644938822 0x48c1db84828cdb 0x30ae1288a24876f)) (q (w 0x7945a54c2d841e 0x205410e8872985f 0x2064458879e9863 0x30d60d787589867) (w 0x1d060cf81af0e81 0x37623280dd14a9 0x2d5a52ac38310d9 0x3a5abc40116ce)))))))) (q (q (q (q (q (q (q (w 0x12ac3bd400f8e66 0x119441c4b6790f6 0x11943aa4c378eba 0x1d640d1877a9873) (w 0x8e62a682389877 0x842619cc331091 0x4944244c3d8a32 0xffc43c4c3f9032)) (q (w 0x310e200873a9883 0x101420384670ced 0x311e1ff879a988b 0x2602624c1171011) (w 0x14e43844c4b8812 0x1d642328834989b 0x31460a4818a989f 0xf745e44c53810a))) (q (q (w 0x159a2afc5610abe 0x6d45de425f84be 0x159e2678af48ac3 0xeda260c4c114f5) (w 0x2fc5ba43b7899a 0x13362f388a2817f 0x19ea289c4f70a25 0x13e4504467b836e)) (q (w 0x282627c8a309147 0x201a2a4c4f90a91 0x131c467480789f2 0x13262648bc4898f) (w 0x2502262c4c51125 0x75432e48938372 0x23162f488c48cbb 0x2982269c4d315ed)))) (q (q (q (w 0x132c5c344cf899e 0x176e2f085da919f 0x26c24a0c4cb1505 0x177c4f849b18bce) (w 0x5ee5af817a93e3 0x108232ec2a30cb9 0x10041f844218996 0x28c620085668997)) (q (w 0x2992530c05713b1 0x2c8c214843f06ea 0x1cb424f871c887f 0x299612a8a248e3b) (w 0x214253dc11b0ef1 0x245304a838a72 0x2bd6286858894c3 0x210257bc6830acd))) (q (q (w 0x2dd622d89d30706 0x206a201c4030acd 0x9745b6496b92d6 0x1ddc08d884084bb) (w 0x19603283e4970f 0x28925dec1db1291 0x6fc5b64bc58452 0x31561ff85669793)) (q (w 0x2cc262bc1471311 0x6bc3a54c598362 0x31761a48bd498b7 0x1b960a181350dc9) (w 0x41231cc63906c1 0x8d45ef4c5f819e 0x6a40cf875e846b 0x318625b848e97bf))))) (q (q (q (q (w 0x29aa631c19f0f2d 0x5460a4a6b864e 0xb1c5c44c15838a 0x2f0c32d8407085e) (w 0x134260835f1336 0xcb424f8b050236 0x229c35386010cca 0x1806609835e8983)) (q (w 0x2e260dc81bb0b31 0x8e2350c41b0d41 0x292a609c95b04a6 0x174460341c18382) (w 0x2aa2632cb5f180f 0xf41d542d985b2 0xb6c1a7403d8a36 0x6c40d7871a9553))) (q (q (w 0x319e4a087988e37 0x1e52634c4e91565 0x107c3364c6b833e 0x9fc1058bc48cdb) (w 0x53c4ec4bc584fa 0xfc1d549d98012 0xdd41eb8704807f 0x168e4fc85a298db)) (q (w 0x2b12471c53d11c5 0x7245e449f98296 0xcf44be4ac58386 0x1db441988351072) (w 0x50c0a386cc9793 0x13fc18485b698df 0xc260eb81d10a06 0x62a638c2f70b6d)))) (q (q (q (w 0x2772639c95512b2 0x25044244c758a9a 0x1f343cc4c7790ee 0x67c4284c798f1e) (w 0x1cb60d8872c98f7 0x1e3a63ec1b10e6d 0x31ec3cc4c7f833e 0x296e4758a5a98f7)) (q (w 0x1d5a3e4c8eb0f91 0x31f44284c81835e 0x1d440d5872e98fb 0x79431e41ab8e36) (w 0x31fc41d463d91d6 0x14642a884868e37 0x22522a8c5870b0a 0x22561ea862907b6))) (q (q (w 0x1e6a63fcbf10ded 0x23ac44b4b45968a 0x2a0e5418852912f 0x2142641c3ff1089) (w 0xcb45374c819902 0x1dc45d2821d0236 0x1e42537c8eb10a2 0x2f7e5ef87710326)) (q (w 0x1dba642c54d1465 0xa241ae4c878352 0x1c36475870c9913 0x322e39a81e50e49) (w 0x6fa541ca8310ad 0xc9c58a4c8d8462 0x1ffa647c35f0502 0x1c4a648c86d03ca)))))) (q (q (q (q (q (w 0x323c1b1471391d6 0x1fd40cf8786991f 0x2676475899c9927 0x5f264ac5190b01) (w 0x23ac0c0417d91d6 0x115e47584568303 0x1382272c8eb09c9 0x23ac0bf44e191d6)) (q (w 0x60e475818282ff 0x11fa240c8eb0901 0x23ac23e447f91d6 0x138e47584e288fb) (w 0x116a26fc8eb09bd 0x23ac22e445b91d6 0x1166475845888bb 0xfc2241c8eb0905))) (q (q (w 0x23ac1f943f191d6 0xfbe47583ee87e7 0x24aa1fac8eb07e9 0x23ac444492b91d6) (w 0x266e475899a9113 0x252a4c8c8eb1321 0x23ac455494b91d6 0x177647585dc9157)) (q (w 0x229a4dfc8eb137d 0x23ac38a48a791d6 0x28e64758a388e2b 0x22a24e4c8eb1391) (w 0x23ac03748a991d6 0x28de4758a3680df 0x151233cc8eb0cf1 0x23ac44c454591d6)))) (q (q (q (w 0x2c0e4758b029133 0x1e12223c8eb088d 0x23ac4e1478591d6 0x1aa647586a89387) (w 0x18fa597c8eb165d 0x23ac384463f91d6 0x196e475865a8e13 0x2fe25d5c8eb1755)) (q (w 0x23ac28f4bf991d6 0x182e475860a8a3f 0x5524f8c8eb13e1 0x23ac026415591d6) (w 0x231e47588c6809b 0x23da56fc8eb15bd 0x23ac2d648f791d6 0x25de47589768b5b))) (q (q (w 0x1c2a5e1c8eb1785 0x23ac4dc470b91d6 0x2c164758b049373 0x27f206ec8eb01b9) (w 0x23ac02949fd91d6 0x31364758c4c80a7 0x132a5bac8eb16e9 0x23ac4e044cb91d6)) (q (w 0x25ae475896a9383 0x2fda498c8eb1261 0x23ac5cf4bf791d6 0x2af64758abc973f) (w 0x1512260c8eb0981 0x1a5422d48eb978a 0x36c2d18786978b 0x23d647a845c8b47))))) (q (q (q (q (w 0xfa64bc38308b9 0x841d5403f871a 0x9c0f940218052 0x7cc5b1438d84f6) (w 0x3266036856696c7 0x302613c8c0904f5 0x13261d884c91065 0x326e42085671051)) (q (w 0x60264ec2291205 0x8a41304c9f80e6 0x328e24e88469943 0x119e23384690ced) (w 0x15da652cc4309c5 0x1ac437384e307a2 0x20c1f943d1880a 0x1962ad8064880b))) (q (q (w 0x329e1fc849b09c5 0x5c2654c49712f9 0x24541f94cab944e 0x32b608a817e922b) (w 0xfc45ee804b0be9 0xffc2724caf89c6 0xf8c1ef81709963 0x7e413643e386f6)) (q (w 0x6c0fc8ad09967 0x9c413780ad0092 0x1884320818102fe 0x27a43004ad1859a) (w 0x2aea300cbdd0bee 0x1c3c2714abb8ab2 0x144e1008512996b 0x14dc2e085d910f9)))) (q (q (q (w 0x7b265bc497064e 0x2b441b041ed9966 0x1aea568c66906c6 0x2834659c1890262) (w 0xca41ae4cb9936a 0x86c2f981c505f2 0x9bc0ee81e3042a 0x32ee334864104e2)) (q (w 0x32f604480850d75 0x1cea65fc2e30145 0x6a43be81b11972 0x67c3ce81af0eb6) (w 0x3ec0698cbe9983 0x3cc5f886ba81f7 0x1cec6608cbf81e2 0x6c43ce875b0efa))) (q (q (w 0x33060cf81af0352 0x330e07980f10d75 0x2a2662c0830305 0x584051416782ce) (w 0x332631085dc998f 0x1c1a542c1471509 0x2152665c5c91802 0x32fc65c4cc19982)) (q (w 0x5ac08080a89973 0x8cc4b4410180d2 0x333610e89c8997f 0x27a2667c2490bed) (w 0x33461b1835f03ee 0x334e0a680c11645 0x2a654c3271951 0x3356118896712d2))))))) (q (q (q (q (q (q (w 0x23ee2b388fb0f41 0x285a66bc41b1339 0xfba66cc40d0816 0x106c2414cdb87ee) (w 0x95c12d80a899bb 0x2b96572842884b7 0x7cc011802f0755 0xfbc50c845c8047)) (q (w 0x194432986830d2a 0x2c0038b70805f 0x1cc48a8c9e8017 0x194e2f48ba68ca3) (w 0x214a48ac32d0ee1 0x1fd25b8c5e90bce 0x213c42888550c9a 0x19362f4884b103a))) (q (q (w 0x754329481d8a8a 0x194a5d3c1d703a2 0x19ac1ce85d5068e 0x213a670c51919bf) (w 0xc145124ce38bd2 0x17a44284ce5860e 0x33a658e893e99cf 0x33ae17b864d11b2)) (q (w 0x2c7c1c6c38d04f1 0x33b62b48ceb0a8a 0x13a4677c5e910a9 0x339c10e8ce30a4a) (w 0x17a43fa4cf191b2 0x1bac55d865299e7 0x205267ac66b0bb2 0x2d3c40e4cf7856a)))) (q (q (q (w 0x60240ec2f711b2 0x2d3e0cd88c90b46 0x33e65df83050b6d 0x33ee0cd817f1191) (w 0x29ea67ec27f0a89 0x1a4a32fc8430cbe 0x282c3d08537143e 0x152a50fc4e90706)) (q (w 0x10ec3774a7b8dba 0x1b544998479145e 0x17a442544798a46 0x117c50f8c0c8ddf) (w 0x287e46e8cef16e2 0x1f7647e8a750fb9 0x1b0c459833f1671 0x33c436d86d50c82))) (q (q (w 0x2dc4152829f0a8a 0x338c67784e90616 0x281a59cc28119ce 0x5c0da8369083e) (w 0x9b422b89d700f6 0x190434886c31166 0x87467886db0daa 0xc2c3778b710ad2)) (q (w 0xe0c6738cef09d2 0x2dbc0c646db99c6 0x188a503c0d90b46 0x6d40fd86cb0432) (w 0x141428589d70a4a 0x116c34986c50dae 0x2ce432982c5140e 0x13a43778b710ad2))))) (q (q (q (q (w 0xe0c2388ce719de 0x303436d854519c6 0x156422f838f0502 0x1f744968aef0a6e) (w 0x2dc43358ce7143e 0x22e236dcce3174e 0x2dc433586db0b5e 0x32542d98cde8b5f)) (q (w 0x2dc4335854d1172 0x16042d98ce08db7 0x282c6774a1f96e2 0x2ce6606845f11ba) (w 0x7ec36582170c45 0x142c4eb8525036a 0x7ee36286d70a0a 0x168c59989eb0f5d))) (q (q (w 0x7ec349845b01b2 0xaa415941fb8a8a 0x1b2c109866f063e 0x1b5c4a389d70a4a) (w 0x116c349868f0d8a 0x16e416281fb140e 0x1bbc5b8856908be 0x19ac1c78c0d0706)) (q (w 0x7ee6738cef09d2 0xe3e11e805d13b1 0x7ec329893f053e 0x156429b8a670ba2) (w 0x19ac5b885570faa 0x299a0fdc371174e 0x7ec49646238b96 0x287c29b8b390fba)))) (q (q (q (w 0x16bc46c86db19ce 0x2e9c5b8866b19c6 0x79415a863a83f7 0x18ee2f4872e8b5f) (w 0xa8c329466f80ea 0x33bc47d88dc8d1f 0x2dc43358cd919c6 0x338a365c3f7174e)) (q (w 0x102c1d38ce71672 0x303436585370cd6 0x7ec5b8845f174e 0x102c21e83a700b6) (w 0x1f6c5b8866b05c6 0x2362365cba703f6 0x17fc67d8a0f125e 0x13a42c986f30c42))) (q (q (w 0x104408783270b36 0x273c04c85d319ce 0x2b2c5d38a43091a 0x2dc4677840f07ba) (w 0x23ec60646db8cd6 0x338c4a986db11ba 0xfdc22f86cb19de 0x7ec1d18ba70fb6)) (q (w 0x14dc5058ce28d97 0x23746738c0d08be 0x1f6c20583a700b6 0x7ec171843d19de) (w 0x26343358ba716e2 0x19ac5d381fb05c6 0x1b2c33786db96e2 0xa7c37586528d97)))))) (q (q (q (q (q (w 0x1bce5b8866b0536 0x1bcc2c185b30e45 0x151436d840f07ba 0x7ec3ed83a30d96) (w 0x7ee3358b71174e 0x106c39084e913e9 0xfbc3b1847c87bb 0x1942207c3830836)) (q (w 0x106c60645b381d6 0x19745dc465199de 0x16941a78abb04ae 0x19ac2e986eb0bb2) (w 0x155c2a6805a8d97 0x123c4a681370d96 0x16b202dc66b091a 0x1a742db46cb8cde))) (q (q (w 0x1a760fd866b177e 0x151460686cb19c5 0xa045b8829f0d97 0x338c27485ae8db7) (w 0x15146778ce7043a 0x16544f983f08b5f 0x14c427383ad0ec7 0x19bc2cd85af12b6)) (q (w 0x95c12885450baa 0xad436d86530536 0x33cc1fb840d0502 0x33bc46c8aef1466) (w 0x16c47e85170d3a 0x194433588dd174e 0x2c8a298cb710822 0xd1c599805d045e)))) (q (q (q (w 0x2cea3eec14b092a 0x1b6a47dc00900ba 0x22e464283f7081a 0x194c67988fb1646) (w 0x14c40a584950fba 0x16c47e85170d3a 0x104432888dd174e 0x1512298c66b16e2)) (q (w 0x15c675818f0406 0x12cc24483c100ba 0x8c13f42038cd6 0x33b42a281cb0afe) (w 0x207411f864d0ca6 0x5140a5814911b2 0x16dc17b8203092a 0x15642a685d10b96))) (q (q (w 0x16c47e85170a62 0x10443288ba711ba 0x2dc42b481fb0cd6 0x8c0e589488a63) (w 0x20742a2857f0ca6 0x8fc2db8ceb19da 0x15a42ac85d10b96 0x72e33581fb0a2e)) (q (w 0xa6c2ea859b0b5d 0xa0436d865304ae 0x28cc67983f7081a 0x145c0e5869d15de) (w 0x2dc45d3805b11fa 0x23640a481450cd6 0x254c29641cb8296 0x12540e5854d0aff))))) (q (q (q (q (w 0x1d8a0e5c66b16e2 0x166c15a866f09ce 0x175446c854512b6 0x95c3ee829b04a2) (w 0x103467986db0ca6 0x22e4642869d07ee 0x23f428b8cef0a9a 0x19ac5b88ba700b6)) (q (w 0x18fa326c1cb075a 0xfdc20682810cde 0x236410e8aef1466 0x2e9c5b8805b11fa) (w 0x339c0e583ad0cd6 0x122447d46518c9a 0xa7c00546db80b6 0x194451985450536))) (q (q (w 0x23f428b869d0db6 0x19341e08057174e 0x19ac5b8805b0966 0x80c2db46518396) (w 0x193432885d10b96 0x16c47e85170396 0x2dc42b481fb0cd6 0xdc4214405b974e)) (q (w 0x15342ab83c10012 0x23ec40e41cb8cd6 0x11042db82db0ca6 0xf040e5837b0b4a) (w 0x15645d385690916 0x19ac0fd854d0aae 0x175c55485b68397 0xdec47e85a5141e)))) (q (q (q (w 0x19ac5738ba703f6 0x10a406289628407 0x80c1b8854d14ce 0x72c33585590aae) (w 0xe0c15a86c0818b 0x13a46798c0d11b2 0x194c6718cef123e 0x143428b851911fa)) (q (w 0x15642a68ce7018a 0x19ac5d3853116e2 0x16ac39140c580b6 0x2e9c28b8a1711fa) (w 0x95c2c141cb8cd6 0x12cc220c5d90407 0x1104335448b8cd6 0xa6c31485ae8883))) (q (q (w 0x166c5198cf30502 0x110424282030baa 0x19ac5d3848b142e 0x15fc2d7420391b2) (w 0x28cc2cd8281053e 0x121425b834f0baa 0x33cc46c8ba711fa 0x19ac34e82030ca6)) (q (w 0xfc433785448883 0x160c1fb82e30de6 0x1bc41d686830b02 0x16941a7859715ce) (w 0x11042e985d90b36 0x23641018cf3056a 0x72c677869d174e 0x2dc4298805b018a)))))))))) (q (q (q (q (q (w 0x1bcc36542038cd6 0x160c1fb82e30502 0x16945d38b710b02 0x72c679866b0ba6) (w 0xc92220c0c516e2 0x2b9452f80c704ea 0x160c4a9852d0852 0x52c2208485095e)) (q (w 0x16c06281cb0406 0x275a02dcb710cd6 0xe0c3908673072e 0x11e460686f91416) (w 0x1a14353848308fa 0x148c36a86d90d86 0x2dc42b485b909d2 0x19ac67783b10dde))) (q (q (w 0xf5464a8cf4818b 0x19ac2968c7507a6 0x95c57a837c8397 0x30342cd86530706) (w 0x19ac2ec85d30dd6 0x72c67384e90a62 0x16c6778ce312a6 0x166c1ee420396e2)) (q (w 0xfdc13ac5d3181a 0x338c46e866b0406 0x33bc4a981cb19ce 0x19aa101cb7100b6) (w 0x339c67188dd04ea 0x16c67789530396 0x80c28c8a4d16e2 0xbac3fa420396e2)))) (q (q (q (w 0x27ec285859909b6 0x244c36286911266 0x1a94351838313ee 0x80c24b847d181a) (w 0x72c67383b109d2 0x254c67188dd0a62 0x72e5b8805b19de 0x14dc2a680c519cd)) (q (w 0x16c46e8ce30396 0x16e2988b710cd6 0x120a062c0430bd5 0x2bba0e5c5050d8e) (w 0x5e422e42038ab2 0x1a0448886910906 0xec41c187210cfe 0xdf64a98c7484eb))) (q (q (w 0x339c1d8840f19dd 0xfdc1ed8ce306fa 0x125c5b888dd0cd6 0x339c4f38cee86fb) (w 0x161c0c88ce30a1a 0x2374335849706fa 0x72a1becb710542 0x494677841b09d2)) (q (w 0x194c1d8891f11b2 0x14642ac8ce70706 0x16140c88ce30a1a 0x23245b8866b0b0e) (w 0x106c67741cb80b6 0x257c6718ce704ea 0x72c1fb82e30b4a 0x151431d82a106fa))))) (w 0x232446e808300e6 0x16c5b8866b174e 0x1cb981a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,810742502202146832),(9,3925385817382702776461945483433600377925279758),(16,8560262142083443318919),(17,8560262142083443523751),(23,94002100028766003055345686),(25,1139543212648267957),(30,4888595568657767060404891605606545),(31,574469467897426488086081175686),(32,1523798),(38,4722803382066648186909),(41,4722884429816101527578),(44,788217356501590102),(45,1302657),(47,386605299826214757733571640212996262854666),(50,72845898136035275971076235),(55,1504258905759424519),(74,648596970684858415),(76,9335115476167445512380),(89,282270278373146871828672757766),(91,152227352245898735853438920788771769869130442695315312653034463304),(92,111225898279994891748900881),(95,103366643605651),(97,103366643761299),(98,117570471080877648846643206),(106,1139543208419901470),(109,10200801303),(110,38689205305893830237872153),(119,122406174417886809864421391),(122,11142099159290017587238),(125,4888625262593950509262858871750796),(128,4462667441652123926058495919726737),(136,123615100178952994481725446),(149,1338782645162543749576811622776838),(151,1825580289944514897476308764278790),(158,842259452384034902),(169,212523165492200682788326650029407069528578917757329434),(170,563012079788089376),(179,66800826230520022209536136),(186,97315369451552),(189,1085489020795486384),(190,1288047087694594070),(191,1288047087694594062),(192,1288047087694561294),(193,1288046537603203086),(194,716157013214765191),(200,1139543212648169648),(205,10604380193),(213,10201727009),(217,80273610948643),(222,91819019944070),(223,94018043199622),(224,626468388938715869480406302854),(225,124804368777350),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,14630789135),(236,194621209362531),(239,2089335797133173826439968242941962),(245,10847144907794660253702),(246,411078048925822023393198867443441444667426),(248,11678318759),(249,11275657350),(253,1777793),(257,1139543210836172973),(260,15637733510),(273,10994520702001000833034),(274,10994736874783114616842),(275,10994736881380184383498),(277,1139539913509036205),(278,846779545893945483),(282,1058470171944280203),(284,76473450479738993033724076),(285,1053944579064430763),(286,1053937981860438154),(287,1053944578930204810),(301,936852637952909448),(302,76171182140359338062487722),(303,138554573168781),(328,11806492698165737947153),(341,108816532138533191453835302),(345,112443752373284640605503538),(349,1378133375638200343),(350,2515266397298923014271456770277404),(352,12483723443),(353,12081062034),(359,716158662817660982),(361,517250467903342506548398626695164291776578),(364,139102986346675),(368,6288294709540321106910483858055195),(369,1085492868750647441),(371,117570471193471488694116358),(374,16616688732437931716369072554770653190),(388,15369699480),(396,117570471175457090184601610),(408,11585118260682304167978),(415,13208332681419566800943),(438,14794739153262386675778),(454,96768768688296),(455,8634062617630479843499),(462,139104060137653),(464,132506990485703),(467,9335137998015148269772),(471,247615514129579596624601300998),(475,12765628834200420605963),(476,3813882065300745560858799776979027927192846367),(479,1058470171877130378),(487,1058448728716075162),(488,124524082295749764014538784),(497,71637267482337474939953300),(503,183623811153990),(504,183623811153934),(505,183623811121166),(506,183623408467982),(513,12322934004626560786446),(514,1504246260704862239),(528,7017998479299053705291418459914246),(529,12470404365078758055954),(530,12470512451469814947858),(533,1441220604195110944),(540,94018647244934),(543,1053962719663898762),(547,563012083009781840),(549,1139544860908757149),(550,13355929156955920621615),(555,1540279456911474758),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(563,123314123386405014953541657),(565,247614909629780805311978291224),(574,1558296054712647754),(575,1558296054712647706),(576,1558296054712582170),(577,1558295504352788506),(579,810742502202261534),(585,990912328102002771),(606,623987674079266906143974391953),(607,1139544862318485692),(608,21269940092461194271025220169612132381),(609,12322888965331752443921),(610,34155733486820580227538966),(611,316941969902744220258676195350),(612,12323478933583933562894),(613,1504255606821888014),(614,1441214006924009504),(615,38689869460746877603864623),(616,8296213655892576140887563882840074),(617,576486592974413846),(623,12987084341976316444752),(624,12987084341976316444704),(625,12987084341976316379168),(626,12987084341976047943712),(629,194620672491619),(630,194621209395299),(631,1441220604195176496),(632,9298140884736309698590),(649,31738066224965565326655522),(650,1621357445551554600),(655,63145347830456800377835441619514777626),(665,1062978719843696715),(673,2535581007851665260734022372622370),(674,1425454),(675,13429734148749316948012),(676,307042076882487431396084695084),(677,13429788193594314162220),(680,72846451538343741617324062),(682,788217356300238983),(687,9298240007368015487118),(688,1819518574713471015),(689,9335151511563211866284),(690,9298244509318241452204),(691,1504258906229702670),(709,1026942225773822109),(720,1675403390463148084),(721,10604445719),(726,31133049948863736691679246),(728,53332488683545),(729,26297088370952190711554065),(733,1139539913509396685),(749,14020088509750865256508),(750,3539072),(757,14351864145614343323654),(758,120407194837134),(759,85771571437601),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,1896046233139953702),(765,3481969),(766,3514655),(767,3547451),(768,284378990019264941660099769285159261259874253878345760),(769,3350793),(773,4722848401019082522671),(774,3186971),(775,13208337187767973240879),(777,3318043),(778,3514653),(779,3383583),(783,6899798441130074357846),(784,3547423),(785,76473598062703182226292940),(786,503638508409663170661393010583121042931746),(787,14794739135668052885538),(789,3187043),(790,96217939001483),(791,10884029392041627942946),(793,3186987),(794,53330340937759),(796,38687840053155602192711712),(797,9664733200),(798,4722830383870988599310),(799,2951812344557387202574),(800,3547439),(802,2271877479334687806636249575604240),(804,10551929453568162258961),(805,3383607),(807,986391134678106271),(809,98967590600833),(810,3547447),(812,1085495615381930070),(813,576493741612089370),(814,132505379643537),(815,52176945458194211648724393209652174875),(816,15532622434706970304559),(817,80273610948709),(820,3547457),(821,2064513),(822,19109680895795185690677187267669344262),(824,14647165200672710262850),(825,3285353),(826,14942313105852063088706),(827,15052993570294320398402),(828,55497419007053436558229601451265015874),(829,247605539200129040543652315146),(830,3383631),(833,3481935),(834,3514703),(835,12618090908207934595091),(837,3318099),(838,3383639),(839,8892141388778985103489),(840,3449175),(842,3514711),(845,1085466478122246230),(846,129757942816897),(847,3383643),(848,111829881547431942942285874),(851,3514715),(852,53330005327897),(853,2515266406971510306941989988876316),(855,711649014735487006),(858,3514721),(859,80273610948710),(861,80273610948722),(865,3449191),(866,3481959),(870,1080944184179867760),(873,3416427),(875,3481963),(882,6899798441129537486876),(884,138553096110173),(885,139104060407989),(886,8633913992795529773222),(891,1053922586415644778),(895,10551929453568162258970),(896,94018915647627),(897,563003285842886688),(898,120960977633482),(900,576529479565672540),(901,576493741612023834),(902,70372771102752),(903,2892111),(904,4612122917624390877215),(905,3440768),(906,3473536),(907,4722884453457749278807),(908,38688983926947801253593119),(909,119857371365409),(910,8043483056850581823504),(912,12322906983029065572432),(918,981863890114265121),(928,86871619936289),(930,684627416971264024),(946,11806492736649853075488),(961,79170608947215),(962,4722884455657577693222),(976,12618090917005437370455),(977,12987070831177098764368),(979,80273610948662),(981,837749804301860922),(983,986391133402873998),(985,981864992377716826),(987,80273610948704),(989,1026919683100868776),(990,7822338331537795268742),(992,1558304301049856026),(994,11806492700365767835677),(996,2842752),(998,576519582350270546),(1000,1135006073687965820),(1002,125358889861273),(1005,125359158403281),(1007,716157013416091783),(1008,12765561280205473407007),(1009,8892393620597372199057),(1010,139104597278893),(1011,6936818041062713122950),(1013,130306826453197),(1027,307042983687456028022492430370),(1069,98967590600806),(1076,87421510426771),(1087,13429788191944845393964),(1088,131953073455153),(1089,12322934004627232448586),(1090,1026940026280878284),(1091,2629919),(1092,68722698223645),(1093,13429788193594314154028),(1094,837722313356206107),(1095,1585320401054597151),(1096,316941969755170267668999782422),(1097,2028404386284037923462673126735878),(1098,1085496717645291693),(1099,576514084792041504),(1100,576514084523606048),(1101,1135035757280059467),(1102,1053925882802675799),(1103,1058448728514674830),(1104,11142297321521979711530),(1105,277331515939597768003812868140),(1106,8855419025868775497821),(1107,3506304),(1108,576478346570055702),(1109,576491542320398358),(1110,1080949679992578107),(1111,8670739917045080899614),(1112,10551947470165694996494),(1113,11142315338119512449038),(1114,1053937981860438171),(1115,1585388572453380128),(1116,1139543212648366288),(1117,1139543212648317130),(1118,1139513522008596634),(1119,80273610948694),(1120,123324084749816303177859122),(1121,5866722219609307922478),(1122,4169401060403506962464),(1123,4722884455657577725994),(1124,10604257310),(1125,10201604120),(1126,3449143),(1127,7890714018136336801451453955981327),(1128,123323641973908741550309414),(1129,316941969902793790644325449754),(1130,59485224696296469153607600217912557602),(1131,3416379),(1133,83570534850647),(1134,14630789210),(1135,1134987379708313724),(1136,6862904954082770862138),(1137,153825742750172195953045889649568328777762),(1138,96768768655499),(1139,788217355561517072),(1140,3481903),(1141,68915671633582328581832750),(1142,120407194837142),(1143,623994626214584604382704558251),(1144,38687655585709916623675414),(1145,16980418780),(1146,1292580927314640918),(1147,4722830383871055749134),(1148,1135039612953428137),(1150,1139536064883155144),(1151,316941969755201819257287737366),(1152,3416445),(1153,98967590600790),(1154,14315123807345938333762),(1155,16980418748),(1156,102815008759955),(1157,842260551895662682),(1158,846779546028187787),(1159,2150183021712667094620374800023562),(1160,3416411),(1162,85768349917243),(1163,981847947531182163),(1164,138548934582331),(1165,102265051201597),(1166,102265051299901),(1167,139102986395829),(1168,8633787858466026315806),(1169,9298001285247925452954),(1170,1053905541636317280),(1171,981870487116439579),(1172,842269899086766219),(1173,576478346570022926),(1174,132505715417264),(1175,11585037196439035699226),(1176,576491541783379985),(1177,3449203),(1178,132502963200105),(1179,833263249520951440),(1180,1049437680767467574),(1181,119852807610407),(1182,102816753819802),(1183,103366643843242),(1184,1558304301117038618),(1185,29922832695026112912244742),(1186,2170465435547780508135207559380998),(1187,3416435),(1189,12987016787981636993041),(1190,990912328639144095),(1191,1049464071731683532),(1192,13208332681418425950255),(1193,227),(1194,129207784136843),(1195,1085497266260017296),(1196,129207784038539),(1197,1139543212648317098),(1198,990912328639144083),(1199,1139544862318485724),(1200,13651108582383788974135),(1202,1139531663749259406),(1203,842269349196808334),(1204,96218677321870),(1205,22951780374),(1206,11585073225236054728730),(1207,1053944571010342955),(1208,7181459542),(1209,139102986403949),(1210,139102985756733),(1211,3288653839),(1212,117269494108169190139822114),(1213,282280555275775397087943393298),(1214,14020088508102268911676),(1215,131951059410991),(1216,13577366650333239574576),(1217,1026942225639637192),(1218,1914089222441615402),(1219,1914056233065988110),(1220,87421510361227),(1221,96723400684642097938432032),(1223,1825580289944514910987658006249487),(1224,3579082729847909646368),(1225,247615514018863101733507317766),(1226,1139539913039519898),(1227,120410617782426),(1228,2028466291749516060052333485178886),(1229,576514084792107040),(1230,576511335945879578),(1231,8633918497494601515146),(1232,563003285842837578),(1233,1053958323832209555),(1234,1441220603993653277),(1235,13356005721448725102666),(1236,134702725243050),(1237,8670811983992216232071),(1238,12765709902292852490266),(1239,120960977633355),(1240,1657386792527863855),(1241,1585329197751697440),(1242,716158662482206859),(1243,102815746965565),(1244,576478346570022929),(1245,1657386792527921249),(1246,15200693646216236204092),(1247,3408000),(1248,4722929486155286315037),(1249,576524531696156754),(1250,1020139063865796266407922106416),(1251,4722803379867155169302),(1252,576493191252230170),(1253,1139539913106366621),(1254,10671570967),(1256,131947905556534),(1257,12618090910408166268950),(1258,98416962257043),(1259,891425031278863905493223014470),(1261,11437373169657520209951),(1262,1062978719844090060),(1263,131951059804241),(1264,1288047087694594065),(1265,11806425144171730042905),(1266,9335151511563212128460),(1268,15089999657227509891106),(1270,86865042857999),(1271,145657470096019569166547312004427082432546),(1272,563012083009585200),(1276,120409141239967),(1277,12618090910408166268998),(1278,62126433886240),(1279,940873120095320660024565923891),(1280,1139544860908806301),(1281,846779545692659851),(1282,8043483057952845250653),(1284,277331515939561726010775109666),(1286,87421443252359),(1287,990912328102273183),(1288,13577366650333239771233),(1289,76473413581748347780825288),(1290,6494033123002691993736),(1291,9335115476168116633800),(1292,120960976576587),(1293,1139544862318100653),(1294,10552235715936553009183),(1296,1062978719844114637),(1297,8670987639222433071242),(1298,1026919682631098536),(1299,1139536064882999453),(1300,1139540462862213293),(1301,76473450448206100000374941),(1302,1441205211099496473),(1303,112443752373284640605765714),(1304,12322888965331752198158),(1305,132506990485680),(1306,127557845844085),(1307,183624683593798),(1308,1012735900393173226457181380626),(1309,15906463915),(1310,990912328638914717),(1311,8412701696994047139994),(1312,15089945614031377539106),(1313,1085496717980950733),(1314,1630361895557636173),(1315,10551929453568162258958),(1316,13318999609771288756258),(1317,76473192009122789901680778),(1319,35365286459720864111280180),(1320,842271548018737298),(1321,102815746965650),(1322,131948912238663),(1323,1855553418979311648),(1324,86441553801713007995387935),(1325,68723436552224),(1326,1067478470241165512),(1328,986391133067272331),(1329,98967590600818),(1330,1067478468093370536),(1331,1053963273782329548),(1332,716158662683549838),(1333,1441255797023572000),(1334,1504264404458881038),(1335,579421830598543513088061562927),(1336,11437373169657520111641),(1337,9335151512112900833489),(1338,9335137989768072790221),(1339,122407687177019236001398790),(1340,1630397080600928354),(1341,14315231909132372639788),(1342,2150183023526277184971203076702218),(1343,6973711486325084610614),(1344,114852675792881974466011165),(1345,1135039063197065312),(1346,1058448728715944075),(1347,53332287078425),(1348,5866744739803985289270),(1349,123615100291544634567647238),(1350,14020966716625668972576),(1351,14315123789751940145186),(1352,122407096840658888262115334),(1353,11806492700365566509081),(1354,14905419600110645796898),(1355,986403780672577695),(1356,851283146058317978),(1357,102816485294234),(1358,98967590600758),(1359,1139531114798727325),(1360,7969822201690302128264),(1361,463043982848657011876903919646),(1362,1085463728873414798),(1363,1058449279075868826),(1365,120960977551507),(1366,79172487995407),(1367,1085463728604979342),(1368,66196437098682903925309578),(1369,1630361895557619754),(1370,9335043396029929128083),(1371,163425616307353245215308726278),(1372,139102986313901),(1373,1139543210836074669),(1374,1288055334098952214),(1375,8634058074443668545626),(1376,918833840323240072),(1377,16443138194),(1378,9298240006262598221958),(1379,1950085030084952078),(1380,109417084343102678267330634),(1382,1135011021960085660),(1383,98416425255046),(1384,71947061667895795938931637699494535182),(1385,102816082509963),(1386,788210208669253766),(1387,1139543211641364653),(1388,11031603344631304355874),(1389,1612416766616289318),(1390,1878064824006098994),(1391,576487143736950822),(1392,11437499272096421175334),(1393,716156463526002742),(1395,1139531115805270173),(1396,14832787602),(1397,6442836007),(1398,13651113095330943262770),(1399,132506990543049),(1400,129207784546474),(1401,86871082655759),(1403,1914086472320417806),(1404,79172421288017),(1405,85770296361021),(1406,102815008792726),(1407,8855274911783164182555),(1408,1085496717980573866),(1409,68723436568618),(1410,53330273763357),(1411,128657558593683),(1412,9298140877039728304144),(1413,8412526042313250930856),(1414,96217938968711),(1415,96217938993287),(1416,120407194804371),(1417,1062963873080803382),(1418,846779546095444138),(1419,846779546095444141),(1420,86867257647134),(1421,842260551761551502),(1422,102816753819818),(1423,101716571013289),(1424,1139513522142945450),(1425,1053962723422060682),(1426,1135026963334570077),(1427,716157561896435770),(1428,14295900304),(1429,1139543212648366256),(1430,1504261105521393734),(1431,12323478933583933390862),(1432,788217355763310608),(1434,846779546363707538),(1435,846779544618786955),(1438,63229100056630),(1439,8670987648018593210506),(1440,1058470170803527855),(1441,120406858768467),(1442,8855491084563197567006),(1443,788223404620783751),(1444,96768768532615),(1445,13208386729564038815782),(1446,891425031278863905493223137352),(1447,10552249262475536506894),(1448,8892141388778314014750),(1449,7969898747490334834833),(1450,1135039057962598461),(1451,8043483056850581823569),(1452,123314123386407213708361757),(1453,59487841451501625295229686656497401895),(1454,15772459226),(1455,16175112368),(1456,138546787311687),(1457,6494042136250133119110),(1458,96217939026059),(1459,9298239962829606887517),(1460,5829878276556489662598),(1461,96217938968721),(1462,9298240006267967209642),(1464,1966209),(1465,1540350925771309078),(1466,12618554794363924963350),(1467,1139543211641249949),(1468,13651113095330339184727),(1469,1062978719843836079),(1470,247610677466957843638193053736),(1471,134154915610729),(1472,1058449279075877039),(1473,1932106369059225632),(1474,990912328102273181),(1475,981870487519322139),(1476,203417369329699),(1477,52896334436872588398510110),(1478,53199193135121246081597470),(1479,8670987630975357599883),(1480,9298240006267967250602),(1481,120410617364555),(1482,8080516174183870578843),(1483,1612345298024849446),(1484,11437499272096421175318),(1485,1139513522210095258),(1486,846779546028318867),(1487,4722776342873476685846),(1488,981870484633411611),(1489,277330306792417224490123542568),(1490,119853948862539),(1491,1876097),(1492,70729023428980979902242951),(1493,28455182449),(1494,11437373169657520111647),(1495,3367548648892260790728930442054176270729756678),(1496,86867861430287),(1497,11806492730052850343968),(1498,11806492700915456532505),(1499,11437247068317056942099),(1501,119852807479319),(1502,8633913992243559088167),(1503,16443154561),(1504,1139543212648267964),(1505,4722803382066446860314),(1506,1932092624492609558),(1507,1085463728873529489),(1508,114857251103395485110206550),(1509,653100020690649169),(1510,122408351372412926619615298),(1511,9335043388333347782801),(1512,18777373921608059924081185396179214370),(1513,9335110967618539217053),(1514,103366643671197),(1515,8744598960837414461610),(1516,1630397080600928330),(1517,747805852612901954708832616486),(1518,123315045737123898500644930),(1519,10604478497),(1520,95665095622705),(1521,846779546430816403),(1522,10847144907794660253719),(1523,86867190341647),(1524,2535548817784198423396314847182882),(1525,87421711753363),(1526,96217939001489),(1527,1914089222441812010),(1528,87421711687819),(1529,15369371760),(1530,837719562094108699),(1531,576522881220673568),(1532,563012083009732650),(1533,1085466478122491990),(1534,6641584557594231545942),(1535,1085496717511073962),(1536,3383424),(1537,70372771168288),(1538,10552186175789352607770),(1539,76473450448211049077776560),(1540,128104917229738),(1541,9335043392731394293913),(1542,1056854),(1543,7969822201690302128278),(1544,289712427452832603640900894772),(1545,76473450479738993235148974),(1546,16616688715104353277841031299877453839),(1547,6973711525362110013470),(1548,68916778546300497022845068),(1549,6973711527561804357718),(1550,1139540462795194525),(1551,111829881506892948957519927),(1552,594245071879327059109264850984),(1553,623988277693617491513252724884),(1554,8744535893397986181256),(1555,122407096840672632358789126),(1556,986403780672307293),(1557,1026919682966642856),(1558,1049464069583937707),(1559,108203104088588605979025455),(1560,8855491099955487432747),(1561,708177872841491411418101317646),(1562,1080947480969617441),(1563,1134990677303369817),(1564,684603224963620951),(1565,8855139800492855271457),(1566,8892159402627806052488),(1567,9298140900131283918875),(1568,131949046538321),(1569,79172488405073),(1570,1010193227901060130431339872281),(1571,1080950778497736734),(1572,8043618117555973234715),(1573,111225787599529899735777297),(1574,4722929496602325114972),(1575,1080947480969617497),(1576,120407194714251),(1577,120407194738827),(1578,12322934004627232448526),(1579,102815008694411),(1580,6457076578413041164321),(1581,837753100084658209),(1582,139100771573917),(1583,6789108968389319221384),(1584,1139531116342124698),(1585,86868264493089),(1586,9335137990317962666160),(1587,104580717184511244448808986),(1588,13355960682153648021546),(1589,125904685375521),(1590,130306893635789),(1591,8855279415932480438384),(1592,134155989614649),(1593,129207784169611),(1594,9335137998015014060236),(1595,104581381609640741120475162),(1596,70730203939511060128219166),(1597,128653464518689),(1598,128652524994593),(1599,70728027219216661935603818),(1600,128653061865505),(1601,1080983763846643793),(1602,1139543212648112304),(1603,981870487184031777),(1604,11806492730052850417711),(1605,79167991635984),(1606,842269349062525062),(1607,96720965439677303217389600),(1608,131948911910951),(1609,10603642913),(1610,132506990543017),(1611,1540287703248683030),(1612,1504280897536057424),(1613,1504322128349626382),(1614,6899893027719043416150),(1615,1288047087694561297),(1616,71333560175304735186067596),(1617,981853445894709341),(1618,106390785364904026701529120),(1619,12987084341976249245728),(1620,14020520895449146466411),(1621,76472970706746196960116876),(1622,10551803340134145040398),(1623,2158003661704575226965985580134662217414191362693488820230),(1624,12987084350772745011232),(1625,5866771763053768786034),(1626,12359895043470191624224),(1627,62679478411325),(1628,716158662683533426),(1629,589390329183402363656569190938310137233422),(1630,716152614832693362),(1631,1058448728514699406),(1632,933921),(1633,716156463526002802),(1634,1288055334031802390),(1635,66800826086393288456257672),(1636,2351232),(1637,576529479028670524),(1638,4722848400468722704410),(1639,123616354679158742884614178),(1640,8296297848208914210847673874137120),(1641,8634062617628936134794),(1642,68915671611061580860604555),(1643,4722884447410435317786),(1644,76473450484243694387601553),(1645,183632468197446),(1646,12765664862997775466522),(1649,1056870),(1650,1026922431410167961),(1651,15704531050),(1652,103366643884202),(1653,70729097256486919721582639),(1655,1056882),(1657,1056822),(1659,8855274888140710928435),(1660,1044953872953712769),(1662,93469629595694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521806,get4 s2521806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec2d28c711759 0xfdc66c82e3005e 0x247c5d4402f81d6 0x64428c82091616) (w 0x76c1c1802f0b0e 0x9f46798ce3181a 0xa845d3806d12ca 0x20c2a280730c76)) (q (w 0x19ac0fd81cb1192 0x161a017cb7100b6 0x12bc47e82e30a2e 0x151431d82a1005e) (w 0x2e9c464808300e6 0x16c5b8866b0396 0x33ac1c7823a805f 0x2efc34e85b70ba2))) (q (q (w 0xa8c15285450ca6 0x161c45c85690542 0x12cc257837b0a2e 0x19ac0fd8b71174e) (w 0xeac31183a08397 0xa9c49b820d0b6e 0xdec28b85871172 0x2dc45d384b3095e)) (q (w 0x80c0e5866b03f6 0x2e9c25984af06f6 0x29e2104c66b16e2 0x8430c827f0da6) (w 0x338c274803f169e 0x194c29b8cf90046 0x82414f829b15de 0x22e467385870396)))) (q (q (q (w 0x145c677802f00b6 0x2e9c25984af06f6 0x8633581fb16e2 0x338c60683830b65) (w 0x18ec02d88c919e6 0xdec01083f7081a 0x12dc2578ba717be 0x19ac02d8b710966)) (q (w 0x117450c83f48043 0x186c30e86910d06 0xe0c6798a4701d6 0x2324010802f19c6) (w 0x232a011cc0d00b6 0x2da201fc8c9032e 0x844086810b0056 0x146415283070072))) (q (q (w 0x194c5df844a8397 0x2ddc01f81cb0413 0x7ec011819b17be 0x84335805b16e2) (w 0xbc5238cf28043 0x19ac02d81cd01aa 0xec4673402396e2 0xfd41fb88b911ba)) (q (w 0x8c30e86830ace 0x84017866b0706 0x30346718b710a32 0x2f7c0e5803e8047) (w 0x16c5b881fb0336 0x1a3c2c340238046 0x289c28b840d19f2 0x8c5b881fb0cd6))))) (q (q (q (q (w 0xfc5ef819b174e 0x2ddc104403f80b6 0x2dc43358bdf007e 0x23d2011c02300b6) (w 0x291c075841b0706 0xbc6778cf3181a 0x237402d88c90046 0x16da010cce30042)) (q (w 0x300452b402394e6 0xfe20d847e805f 0x117202dc8fd0bad 0x1f143b841fb8836) (w 0x262104c0211016 0xf4c4ee420d8a9a 0x46c497423b8a5a 0xdf614d8b1684eb))) (q (q (w 0x256c44a82530bb1 0x8cc647438f8ab2 0xf562fd87148743 0xba1edc69508b9) (w 0x13241f843dd8512 0x110656e89be881f 0x112e0db81bb0a51 0x120c0c183ed08b9)) (q (w 0x694473878c8307 0x8438644798326 0x1c5223cc479090b 0xeb41f8848b8d06) (w 0x1326143870c8967 0x29a26dc2f71805 0x2f8a298c08b006a 0x22fa2bdc8bf027a)))) (q (q (q (w 0x15fe5068bf11212 0x24245068c57117d 0x16be02081930f1a 0x67c3a6857f0f19) (w 0x1d322d9c82b035e 0x1c522d7c1a10b5e 0x16cc3b645cb930a 0x20aa2d7c0410b5e)) (q (w 0x16be2d7872b0362 0xd822d9c1350081 0x186e1438669136e 0xd24414849d1071) (w 0x188e24b816f141e 0x84271861b0d71 0x15c20086230b5e 0x3cc45f804f00aa))) (q (q (w 0x15fc0c4818b0e56 0x1643ec80411212 0x412027c5b31056 0x220202cc5af09b6) (w 0x84405082770a32 0xd7c1b082f70502 0x940be86170cca 0xdc02c80d90056)) (q (w 0xc6c0af80211206 0xc9c1a2834102b6 0x4f4087878d0b5e 0x56e24e84e080b3) (w 0x17f413bc021114d 0x3642bfc17d09b7 0x43c027878d0b5e 0x117c0ad882a8b67)))))) (q (q (q (q (q (w 0x186e35880210b5e 0x186c311c3070215 0xdc0a088290c2e 0x18a62d98041027a) (w 0x172231dc0790631 0xcec1b0864d849a 0x24042f98a8d038a 0x1ae435980470cd2)) (q (w 0x20ac0ad849d135a 0x42c22f861b0d3e 0x5fc0be80e1060e 0x1eb441680210c52) (w 0x13c3c685af1036 0x7d43f88011021e 0x20a42d9813d006e 0x1e32314c0410282))) (q (q (w 0x2a2328c5af180a 0xfdc329c8350d36 0x20ac3ec888f1362 0x19ae027878d0116) (w 0x20ac2ab894b1069 0x117c2d7882f0faa 0x1ac4335872b0cdf 0x5fc30e86170bf6)) (q (w 0x43c3c685af00da 0x42c22f8159039e 0x4140ae85d90a6e 0x4f401b85b3060e) (w 0x13c02c86291072 0x1ac4337466b8082 0x19bc30b86508cdf 0x1764085810f0e56)))) (q (q (q (w 0x16cc183810502ba 0x13c02c813d006e 0x194602086291072 0x194405183a314b9) (w 0x5640ae85d90cd6 0xc1c082810b01a6 0xdc2d986291072 0x10402c813d105e)) (q (w 0x30944814037809e 0x2a21d1c0d102b2 0x240c12c855d110a 0x96641780d102b2) (w 0x111412c847107c5 0x12ec3ea4259905e 0xd441782590bae 0x163c1774259827a))) (q (q (w 0x17c41b1842503ee 0x10cc19d82f70d12 0xe8c08280010632 0x11c2e18a8d0b92) (w 0x240403680d901c2 0x5fc0be84810cd2 0x192c34f86b90d66 0x186c0ad88d30c2e)) (q (w 0x117c12c8839093a 0x16bc40d87ad105a 0x504414810f0f1a 0x1fc402780590022) (w 0x10409e8035006e 0x96629b80211056 0x1b406c83a3020d 0x43c2d7817f02fa))))) (q (q (q (q (w 0xa14298854487c7 0x27a417d83630502 0xfdc1cb83c50cee 0x17240ad84e3085e) (w 0x109624e848108fe 0x29c0ac8025020d 0x20d2222c0350152 0xb8c045855d97c2)) (q (w 0xd441780d30746 0x5c416e8bfc8b1f 0x125c2eb858f021a 0xa0422283f709c6) (w 0x5c601080350b5e 0x42c08680250745 0x20e40b8836305ee 0x240433286b1084a))) (q (q (w 0xf8c30c86171222 0x1eb4416853704b2 0x43c3c685af1036 0x13c02c81411052) (w 0x4f401a80370fe2 0x5c6010882b0082 0x3640128bcb098d 0x138c0368bca84b3)) (q (w 0x199c30b86b502fe 0x42c17b83630cca 0x176441c849d04b2 0x43c2d7815902ba) (w 0x4f401a81411052 0xd8c443817c84b3 0x43408382f701b2 0xd408785af04b2)))) (q (q (q (w 0x1ad40ad4259827a 0xd8c2ea86671072 0x842d782f70b6a 0x5842ec42dd88be) (w 0xfdc30d80a31072 0x940be88910c2e 0x43c3c685af01b2 0x13c02c81411052)) (q (w 0x20ac020813d006a 0xe8e22f81710042 0xd8c18c82fb0be1 0x5f44d68669008e) (w 0x1a7c35c833702fe 0x186c0ad89910c2e 0x17641208839093a 0x414068815d1206))) (q (q (w 0x96422f82dd0746 0x16bc40d87ad105a 0x504414810f0f1a 0xdc3f8804f00b2) (w 0x20ac020813d006a 0x15720adc1710042 0x240c0548ca105c6 0x20bc06980d102b2)) (q (w 0x966140813d006a 0x28416ec0690fa9 0x186c30b817f00da 0x4142da85d51072) (w 0x43c3c685af0746 0x4f401a81411052 0x56c12c8281105e 0x13c02c803702e2))))))) (q (q (q (q (q (q (w 0x176441c43a38082 0x2842638161093a 0x111406c802507ee 0xa0412c83a3020e) (w 0x16bc010817102b6 0x504414810f0f1a 0xd401b804f00b2 0xde4158041027a)) (q (w 0x306202cc3451835 0xc1c086415b813a 0x33c07b862282c3 0x188a0b8c03902c2) (w 0x5c601c8171004a 0x1a6c12cc1010fa9 0xfdc1ff8497106a 0x2b4435c84e509c2))) (q (q (w 0x20bc40d87ad105a 0x840e7882b0b5e 0x30f21a2c45f006e 0xa041448835060e) (w 0x22c01387d9068a 0x2a2013c06d0072 0x1f541d1c0690816 0xf8e0b88039105e)) (q (w 0xb760b8882f05b9 0x19a40438bb30fb1 0x33c35c8327038e 0x1f6c0ad888f02de) (w 0x20d416e80a907ee 0x20ac2d7882f07c6 0x117c01b80210072 0x9e3c68171004e)))) (q (q (q (w 0x1f62043c0cf02d5 0x9c140829d068a 0x9e3c6806d02e2 0x8441585af1961) (w 0x5c60418ad082d7 0x1eb4416816b0d72 0x1e3401085af1036 0x5ae14e87d90502)) (q (w 0x16bc5d983271669 0x33c16ec0210082 0x16bc26682f7021a 0xc407e8210868b) (w 0x71c1d2839f03de 0x58406980cf06f6 0x73c41783450a8a 0xfdc44786b90cd2))) (q (q (w 0x28403080690faa 0x20ac417816b014e 0x9c3c680370072 0x7be41787d482d7) (w 0x81406c8abd11d5 0x18840f7810d020e 0xb8c44780d30d72 0x1a6c1d180a707ee)) (q (w 0x16bc417816b106a 0x10401c81cf1056 0x5820b5c0270f1a 0x5860b5845f0072) (w 0x71c1bd839f0061 0x814050806100d2 0x34c01c80fd0416 0x1a44a740fd819e))))) (q (q (q (q (w 0x2af2050c0a10422 0x1f6416e86650c2e 0x3dc01580a1053a 0x20d407e810b01b2) (w 0x73c2d7882f05c6 0x9c3c680370072 0x33c069816b08be 0xb41d540a182c2)) (q (w 0x1a408581c706f6 0x28c105820f00c2 0x34c06780a1014e 0x9c0b5845f02c2) (w 0x9e0278039105e 0x2a8424b845f1335 0x1642d7893d02da 0xc8416180d10082))) (q (q (w 0x9c02c80211056 0xdc01a80050082 0xc8c2bd8c9c805b 0x16401b802d121a) (w 0x2312016c041004e 0x8b445f40a185ee 0x1640338169019e 0x3f601b8041004e)) (q (w 0x3440b480610af5 0x9c02c80371206 0x240a07ec0fd0082 0xf8403381619582) (w 0x9c02c816d02d2 0x3f401a80370082 0x125c262883482d7 0x240c033816f01f6)))) (q (q (q (w 0x20bc06c816b01a2 0x13c3c6882b0b5e 0x1f64020802700b2 0x20d207dc02d006e) (w 0x1f6c171810b0142 0x19c0b780a3092e 0x20bc06980d11206 0xf843ea40a18b5e)) (q (w 0x2840b68169020e 0x20bc07e803501f6 0x10401380591056 0xb601680370fb2) (w 0xf84033809b02c1 0x3dc067816d02d2 0x1640278025027a 0x2860168041004e))) (q (q (w 0x117c07dc0211335 0x5a424b809b020e 0x16441585af02da 0x2840168041004e) (w 0xfdc1ff86528137 0x2a417188348143 0x1ae456882810512 0x22c3ec80a109c6)) (q (w 0x206c3d6882d006a 0x28603685af105e 0x840508b37117d 0x240c033816f092e) (w 0x26c06980cf01a2 0x13c3c6802d006e 0x104415802700b2 0x5fa016c74d004f)))))) (q (q (q (q (q (w 0x1b5c38a40378106 0x177c60089bc80b3 0xc9c601409b8a72 0x283430f818a8143) (w 0x311427140fd9636 0x1d3406c88f08217 0x2f9c2d780fd031a 0x1b401082890f06)) (q (w 0x1f643f881e50082 0x8414488f681fb 0x20c407e87d90fe2 0x1db417e802c81fb) (w 0x1fc42d78889005e 0x4f606382c2805b 0x138a0b0c1710bb9 0x125c44b416b8812))) (q (q (w 0x71e03a88f682e3 0x32c441541ef8e56 0x3002102c5af08be 0x254c5b6420b8042) (w 0x24fc12b838c8423 0x8cc10881d3039a 0x10407e85690423 0x20c44b88ada845b)) (q (w 0x2f3441542dd8b6e 0x15dc2ba81c50732 0x31342e283550676 0x1c4c36182dd0b36) (w 0x20b411688330a72 0xbdc010881b0f5a 0x1b9c3f882f905f6 0x81441c820b0e0e)))) (q (q (q (w 0x81610586b10042 0x1b8c43f87851061 0x26ec2bc824d1482 0x1394235839b0726) (w 0x20b425284a907fe 0xbe42d7881b0f5a 0x1ac410285b90dce 0x1fc417e88370416)) (q (w 0x16bc41589b30042 0x8b63b6820b0d62 0xaf412780b91055 0x9c395829506c2) (w 0x8142dc822d02a2 0x1d3410586650dce 0x20b417e82fb05f2 0xc2c3f885af0f5a))) (q (q (w 0x17e205cc0210082 0xa4c15e87130592 0x19941af83630492 0x1eb441681511802) (w 0x8162dc830b0b5e 0x52c3c6863b02fd 0x43c2d7881b0f5a 0x2acc2c88482845b)) (q (w 0x84c11688290762 0xaa4190831f021e 0x24442fe82ef05e6 0x26fc45388cd0dae) (w 0x20cc2f887130e2a 0xc9c12483350526 0x19941af83630742 0x1db42d787ad105a))))) (q (q (q (q (w 0x8441b80b9040a 0x300402087f101fa 0x2bf42d142058042 0x1cac179802701b2) (w 0x269414a86550eda 0x3004332802f0bba 0x8405c82051072 0x2e602087f10b5e)) (q (w 0x1db441c84ab1791 0x20c427482b2840b 0x20ac10285b9106e 0x1d3439586fd004e) (w 0xbe417282951482 0xc9c1af836105fa 0x1fc42d787ad105a 0x199428e80b90ad2))) (q (q (w 0x8438989330e0e 0x20c42cd8aec845b 0xb7628e81cd0ac6 0x125c017856f09c5) (w 0x14dc16e85d905ca 0x84c11485251206 0x15a43f885af127e 0x1c5436b80b901fa)) (q (w 0x8402087131266 0x169c2b142dd906e 0x25c416e434583a6 0xb762b4851d068a) (w 0x1392085c10b0b61 0xb721cfc40708d2 0x312a116c22d0d62 0xe7c30042dd852a)))) (q (q (q (w 0x3344149828f0216 0x9c3a682fd0d52 0x81429c82dd0e56 0x1eb4416822d1072) (w 0x15a43f885af1036 0x199428e80210172 0x20ac38386e70d62 0x1db2085c0211802)) (q (w 0x24fc193834908f2 0x9e4140889f123e 0x2e40ed80410466 0x81607e810b1066) (w 0x15a4116c9531721 0x20cc0ed823304f2 0x10407e80b90216 0x2a9c2448b3e873f))) (q (q (w 0x14bc29a8b8f0ba2 0xe7c10289530466 0x2e40ed804101fa 0x256a05cc10b1066) (w 0x19642c140fd8466 0x8a42928537073a 0x1f542db410b8426 0x17341cfc74d040b)) (q (w 0x2c7c2c182fd0aae 0x2c541c68c09191e 0x20bc3f885af0216 0x1b5c60086650082) (w 0x2e441a80210e2a 0x155c2be839e8217 0x169c1ce82f705fa 0x42c1408bfb06c6)))))))) (q (q (q (q (q (q (q (w 0x20c42748c010cca 0x20bc3f885af0082 0x2e441a80211066 0x20d4020883701fa) (w 0x2f5c2b2410b8172 0x1aa43a6439f8b06 0x15f42db882b0faa 0x2bc42978b1d1352)) (q (w 0xe865fd8281105e 0x1b441d2c2e50555 0x24cc17d89e90b2a 0x1c4c017870d0d8a) (w 0x20b441984e90e2a 0xeae41885af0f5a 0xa041d582330741 0xfdc25943ab906a))) (q (q (w 0x23e42c3806d0a6a 0x20d41c68c0904f6 0x29dc0e243e18172 0x7c0f08541056e) (w 0xb1428385250b2a 0x1b1436b89330a0a 0x1c54389850d1206 0x159447c84e9118e)) (q (w 0x84c11982291066 0x20b401083ab07c2 0x20dc3f8881b0f5a 0x20e405c88350082) (w 0x19da00fc8310216 0x150429f85f70702 0x1414283852503c2 0x1c5428686c50dae)))) (q (q (q (w 0x8a4419856509d2 0x1041f082130466 0x1fc440d87ad105a 0x167c41880b9106a) (w 0xeae41c80210b3a 0x1c3436b85bd0a49 0x8cc41984e90e2a 0xf8641885af0426)) (q (w 0x16f42918b7d0a49 0xbc38686d705f6 0xe8441984e90e2a 0x841d5828107c2) (w 0x20e4418801f0b3e 0x1fc42d7882d0216 0x2e441a80410616 0x7e4a98263106e))) (q (q (w 0x15342ea85a71205 0x240c1a180b9106a 0x27a4516410b8082 0x9c3a682fd08ce) (w 0x20b425384ab0eda 0x9e3f8881b0f5a 0x16942eb8a6b0045 0xa1401380239072)) (q (w 0x20bc17187d90b5e 0x125c05c88351056 0xb4011402788be 0xb8c6008665004e) (w 0x117c44b8497105e 0x2e441a882b1132 0x8e00f83f70b5e 0xa1c14886a90025))))) (q (q (q (q (w 0xf1c1c986770c06 0x20ac44b8899086a 0x1cac03a83f107e6 0x181c35886850046) (w 0x20b460088a70cca 0x1f643f885af1036 0x42a009c3f7003e 0x64445c822f041e)) (q (w 0x2e441a804112b6 0x1e0c137402392a6 0x1d3401a8030804f 0xbbc17a82fd01b2) (w 0x250c05582b7117e 0x1d414282830e56 0x141c036807b0102 0xe2c0f882c504da))) (q (q (w 0x145c48181e50c7a 0x1fc428685191062 0x190441b80b9106a 0x1c5436285dd0caa) (w 0x9a018c01f0fb2 0x161c1408027805a 0x84c11b822f0062 0x20e405c88350082)) (q (w 0x1f642ee86410046 0x1f62085c013003e 0x292013c01f004e 0x1cac018895900a2) (w 0x9c14082870b0e 0x177432080231072 0x2c04009801f0fb2 0x42c29a80b9106a)))) (q (q (q (w 0xd54177402792a6 0xf2c38485c90b1a 0x99c54a83f10cea 0x177432a8c010e0e) (w 0x7ba018c8a70d0a 0x10b41c08031005a 0xdec16285090a0e 0x20c428b890303ca)) (q (w 0x1eb4416850d0a32 0x20d441787f11036 0x1c5436288370172 0xc641c801f0fb2) (w 0x1d34568804f0f19 0x1cac3b682fd00ea 0xa040168889005e 0x9c018802d8b0e))) (q (q (w 0x16bc40d87ad105a 0x177401188390fe2 0x2c04009801f0fb2 0xeb457880b9106a) (w 0x42c29785370a6a 0x15f4102402392a6 0x247c2d3839d07be 0x1d447b8830804f)) (q (w 0x1d34013869b0e56 0xa0401782f705fa 0x9e41a882f0b5e 0xc62868c2f1061) (w 0x1fc402080270b0e 0x4c41b80b9106a 0x8c38a86c51066 0x1fc2013c01f0fb2)))))) (q (q (q (q (q (w 0x1b143ec88370062 0x20e4016801f0e2a 0x8c41985dd004e 0x16bc40d87ad105a) (w 0x1f6405c88350fe2 0x4e0108013003e 0xc7a00fc3b10b95 0x225a011c321116a)) (q (w 0x842ee4027893a 0xc61d683f0805b 0x1f02027c8ef073d 0x1463f987fd0836) (w 0x2e623084630ced 0x225a085c48b0e41 0x7ca0f7c5e10956 0x12120f8c27f12d2))) (q (q (w 0xa460d28205865a 0xe2e1c18bc5114d 0x1fca1cfc69504ed 0xeae27483a19566) (w 0x106c22e83830ff5 0xf8e010871287c3 0x1ffa1f0c39f07c1 0x2d2454382a117ee)) (q (w 0x1d9c3d387490346 0x6342f680bd15c6 0x840468bed18a6 0x8444c440b8fea) (w 0x102c3928401084b 0x230c2f644458fea 0x1d243b38b11161e 0x1fd413181ad034e)))) (q (q (q (w 0x230c62887a688d3 0x2a1c3a48b11161e 0x102c3928469088a 0x622205c7f504c6) (w 0x127c66b4445859e 0x11a608782cf0ece 0x11a223ccae30311 0x3640c681890122)) (q (w 0x8420587f307c2 0xe2a1f0c0130fea 0xf84400440b8042 0xec04f8caa87c3) (w 0x11a61978cca813f 0x12ce27681e70a15 0x1de2262c021137d 0x14a2263c8770942))) (q (q (w 0x2eec3c7405980b2 0xba29fc9fb08b6 0x3304523455d8042 0x29422b1c8010f3a) (w 0x17aa2b2ca85046e 0xad44e4457b808e 0x9b6144826c8b1f 0xd9c1b585231045)) (q (w 0x171421d85a08b63 0x3004383832f08d2 0x21d410e8ade8b43 0xbb40bf45b3902e) (w 0x39c17c82fb0656 0x24ac017870d0c42 0x17c2176c0210bba 0x5e418c83150652))))) (q (q (q (q (w 0x22ac17389788b7b 0x17fc44985bd1152 0x1fc2dec0210bba 0xbb419582fb00f2) (w 0x3004332836106c6 0x268c59142ed8042 0x22e22e1c009029a 0x14ba107c191041e)) (q (w 0x117c2db45cb92a6 0x177e14f88788b9b 0x41408483a91305 0x8de11b8a028753) (w 0x15122fcc08307e9 0x1f6c0bd46018106 0x180e14d87ba82f7 0x1d043a881970f21))) (q (q (w 0x181e492884e832f 0x1a444cd8b4308b1 0xa244c046198e26 0x7ee1c181fa8c37) (w 0x210a1eac3d50af1 0x2bb43bc461f95da 0x18a662788528c47 0x284a31dcbc504ed)) (q (w 0x1a545ba464b86ea 0x194e5aa83608ca3 0x1e5a32cc4f10f21 0x31ac426466b8106) (w 0x277c57c88528cdf 0x1a0666488b08cff 0x1c92347c3990a25 0x37c22d469b80e6)))) (q (q (q (w 0xc6c5ca469d88ca 0x199c35a8ca48d3f 0x1a960e98b208d47 0x16e1b885a500b5) (w 0x161a359c2a10b0d 0x2fc0c746b98a32 0x1b1e2808a648d83 0x1b92365c2891861)) (q (w 0x8bc58046d5828e 0x1b6e2f187648db3 0x5aa372c5e71765 0xde402d416b8bca) (w 0x1bbe2f28cb080b7 0xf42378c3df18d9 0x2466943d18bca 0x5ee5af817a8de7))) (q (q (w 0x243a04cc9070131 0x66406e4723836e 0x1cae2f089c081bb 0x335201ec3710079) (w 0xda43364763828e 0x159600485648cdb 0x20ea329c0210ca5 0x6a4260476594de)) (q (w 0x1db62f08cae8983 0x11a23c1c02106c1 0x53c53044698bc6 0x17962f28bf68bc7) (w 0x1d8a01ec40d0079 0x17a42604763811e 0x155607985548983 0x325a3d6c0d908b1))))))) (q (q (q (q (q (q (w 0x13dc28347bb81d6 0x146e28d85888f83 0x3122207c40f1935 0x122c20145899742) (w 0x1f6657b87148807 0x119461b849d0e9d 0x202a3eec4e509c6 0x30b42c0481d98b6)) (q (w 0x2bc42a7823b0b0a 0x208e611816c8477 0x24e00280090125 0x2122414c659112d) (w 0x1f24633482f9136 0x225a3e4c78f0cb2 0x25ea0cec19d0802 0x5bc5ef442f885e))) (q (q (w 0x221611d8c7490ff 0xde45385fd006d 0x22263cd82950e3d 0x1e6a414c8290f21) (w 0xcf440c48918106 0x180a449c9190ed2 0xe0c22b4603853e 0x12445748494912b)) (q (w 0x1fec07587969137 0x76c0f28cfc9163 0x1fec06f8754916b 0x1cba45fc89508b2) (w 0x6962f78771034a 0x1ae2461c3ff1029 0x153c64a46b9853e 0x232601a8106918b)))) (q (q (q (w 0x19e61e383670cf1 0xe0c45848cb87de 0x1c32469c45908ae 0xff45ee48819102) (w 0xa5a46cc4e109ca 0xff41ff8bdd0c9a 0x2a3412685f0852f 0xd841af81fd0b92)) (q (w 0x12412187228c9b 0x54a391c3150626 0x92c0ab4153872e 0x19dc30485f7019a) (w 0xa7424340cd86da 0x106c63c41578532 0x125c25b878f0f1a 0x2e040678ab50f3a))) (q (q (w 0xe2c3cb424b8692 0x43406c878d08be 0x8401c830718be 0x55c5518bdf019e) (w 0x8b2086c197039e 0x98c4578b810542 0x13643c8422d8616 0xd5c4f8897d0533)) (q (w 0x41406c82f106b6 0x1c4c01a8901119a 0xb543c386af137e 0x34401082a9057e) (w 0x1e3c00f8798853b 0xc7c19082130282 0x843cd8b45053a 0x243411687990f3e))))) (q (q (q (q (w 0x65c5ef810d182e 0x43c0a087c8853b 0x2e341d443078042 0x24f40b68069057e) (w 0xa8418381690642 0x65c3ca80d1053a 0x2f7c60b890d045a 0x2e2c2af429d821a)) (q (w 0x19c1308b9d06fa 0xa740ab84870452 0x43460b822d121a 0x305c1a2422d97be) (w 0x41401589aa853b 0x22bc0618b1d0d5e 0x27c14e830b04c6 0x305c48687950542))) (q (q (w 0x2e041a2409f81a2 0x14c412580f6853b 0x289c0bd82e316a6 0x34401087950972) (w 0x1abc171853082f7 0x5ec5008ab50b52 0x1e54068809f053a 0x285204fcc17121a)) (q (w 0x2e74357808b006a 0x243404f8157090e 0x4345ef8c17045a 0x2224386409f832e) (w 0x1d414585ac821b 0x5ee1d883f082af 0x3ac2fe89e10e49 0x1c2a116c8a9114e)))) (q (q (q (w 0x1fc4cc424b843a 0xbf43a7428b80f2 0xc1e5fa87f2853b 0x43225cc41b0f75) (w 0x64c3bd410d8042 0x1a8443641938f36 0x20d443c884510e6 0x16a614485768abf)) (q (w 0x138c447846316b1 0x266c5ab88988b5b 0x1eee1c986768c13 0xbec54780f50be1) (w 0x1ec31e40f585f2 0x3945db47c98436 0xf141e685229113 0x8040fc8506878b))) (q (q (w 0x8ee521823a879b 0x1d42457c5e10e11 0x1dc246ec73f0352 0x68646e81af0342) (w 0x239e40984e91021 0x1872475cb3d0ff9 0x327c200807315ee 0x23be10e88a08c3b)) (q (w 0x2f1c58780f10871 0x145221ccb6b17da 0x8424548f18da2 0x64410782a691eb) (w 0x1c4c2908660841f 0xe0c24583f50c7a 0x23ee31b82268cc3 0x240e2a68a2118e9)))))) (q (q (q (q (q (w 0x5dc1f9839309bd 0x229c44b86830d6a 0x2262483c3fd0e2a 0x2b420d6c401035a) (w 0x2b22038c28700e2 0x243642988510c0e 0x20f44328b791059 0xd42416c4fb09ea)) (q (w 0x1c42ee425b84b6 0x214c0aa885680e3 0xf7c0b743519016 0x11a2035c06b04c2) (w 0x5be52d88970ade 0xf7e1e78acd154d 0x17142bb82cd199d 0x97612e852e921f))) (q (q (w 0x1f9c3b182311531 0x244e61c884e8ec7 0x6dc0dd8ab30f85 0x9e2f080269233) (w 0x29042c686fd0b41 0x14e419885251606 0x17742ff8bab0dae 0x15d22d0c32f0136)) (q (w 0x2c0c2d0858d1822 0x1b5c2fd83310a4a 0x10ec2ee85ff1756 0x11a41e5832f0136) (w 0xe644f743318a72 0x15d417d83cb0662 0x2eac2fd84ef13e2 0x26c21d85dd0cd2)))) (q (q (q (w 0x26e29c8469065e 0x2e02198c1470d75 0xe66119825d1722 0x266c2c6c8db106d) (w 0x62a2d0c8550042 0x242465e8a0d0662 0x178610983be8663 0x2e12492cb110d75)) (q (w 0x794538492f896e 0x20dc400886f05fa 0x843f485dd0caa 0xff433b49378eb6) (w 0x119c4cd88990932 0x24f645386b5194e 0xc061428301005d 0x252645480b10905))) (q (q (w 0x209c3e5828902c1 0x330401087e910ca 0x1a9c08f894882c3 0x219c12c4949914e) (w 0x17744138ad10502 0x5fc08788650f96 0x24dc2fe87e90106 0x138424b889907ee)) (q (w 0x8445386b510aa 0xbdc05042599982 0x298a050c10902da 0xdec0148067007a) (w 0xd41d180a70152 0x156c1f2402990ce 0xec01c837b14c6 0x18405280a900ae))))) (q (q (q (q (w 0x34c06880290d76 0x125c12c80a1019e 0x219c44c84e107ee 0x1ad40b0887910aa) (w 0x2b4414084d301b2 0x21943e585dd104e 0x1fa4041817f021e 0x8445385fd1982)) (q (w 0x594032403d926e 0xe41bd8a6300d6 0x2a402a80570076 0xa435d8061014a) (w 0x33c06980d105c6 0x10b433b402990ce 0xc9c1fc89e9097a 0x300c44b890710fa))) (q (q (w 0xbdc24b858b144e 0xa45a981090142 0x24dc433803d08be 0x3640b0887910aa) (w 0x2b44142828109a6 0x21943e585dd104e 0x1fa4041817f021e 0x8445385fd1982)) (q (w 0x32c19a805e8053 0x19dc5ac8a950c0a 0xfe408885f30bd6 0x17e41f88391003a) (w 0x44c05682830106 0x171c21b80cc807b 0x142a02aca8d067a 0x200202bc2730a42)))) (q (q (q (w 0x21d4437805703ca 0x15443e88fd190a 0x225c48383f907ce 0xeb424884971336) (w 0x1df408b8847007a 0xa1408780ad0052 0x134c568817f0502 0x23a448086650106)) (q (w 0x18542fe86850d86 0x1c544df8c010bba 0x209c3e588a70e26 0x843f4886710ca) (w 0x24dc660885501f2 0xa60b08879012e 0xeb424b8cb507e1 0x1c201ec495091e))) (q (q (w 0x1fa443288270f96 0xa439d8cc10042 0x644514820e8053 0x330424240558a9a) (w 0x15340b885d880af 0xfdc66088550042 0x125c4b985a880bf 0x21e438a88970bf6)) (q (w 0x215401087e900be 0x238a02fc3f71982 0xf542d4839b0402 0x21f2032c7150bf6) (w 0xbec400406792ea 0x7640f2830280d7 0x113435f86570b66 0xaf42fb86270616))))))))) (q (q (q (q (q (q (q (q (w 0x3e401088650f96 0xb343f48875126e 0x2f5440b407180d6 0x1df403380710656) (w 0x225c36b8497093e 0xc9c02f87151262 0x843f4828700ae 0xa43ce8cc110aa)) (q (w 0x32ca02bc87d07ee 0x32e449b405f9986 0x1df2033c0290f3a 0x15c39d8067009a) (w 0xfdc66088550042 0x28346298924809b 0x15e014879d126e 0xf658884290079))) (q (q (w 0x4dc40b82910ef9 0x2ab4594803d0296 0x24dc66088550042 0xa1c1fb80290f3a) (w 0x13442380570e76 0x2f543be403d8fd2 0xc9c197833d102e 0x1cea026c0290f3a)) (q (w 0x1fa403380718992 0x1df204bccc10042 0x330442a809703de 0x328a050c03d07ee) (w 0xcbc40b889713f2 0xfdc01e80a1064e 0x1e7466088550042 0x134386403d8052)))) (q (q (q (w 0x25a050c0211982 0x1a8c1b04097809a 0x1fa402b873b050e 0x12ac0268cc10042) (w 0x29642a80970efa 0x7bc601861502a5 0x29e25588a70e56 0x1cec19888170236)) (q (w 0x29442380a1050e 0x1f2c02680970efa 0x843f48865104e 0x1e7449b8cc110aa) (w 0x9d440b404d8052 0x19c2ff83310efa 0x64439d88750bba 0x24dc0108281050e))) (q (q (w 0x21f401e80290f3a 0x27f443c8847009a 0x8438687e91982 0x145c47e40979982) (w 0x1c202ac0551172 0x843f4809700ae 0x55c40040719982 0x21e4204883710de)) (q (w 0x219c01e887d00aa 0x1cec3f48855009a 0x25cc43e405580ae 0x125c0388327009a) (w 0x252c21a8064812f 0xa1c20483d102d6 0x19660086b11262 0x286100839b1745))))) (q (q (q (q (w 0x17642ab805b14cd 0x21e41938897092e 0x1c449882cd00ca 0x15c39d805510ea) (w 0x1fa401088551982 0x21f43e5882710ca 0x215402b8c43009a 0x19c198891c80ab)) (q (w 0x1c4014879d126e 0x310c556817a8053 0x1a14014884710aa 0x8402a87e9114e) (w 0x16ac25f405590ea 0x25c2d440579172 0x102460088970dce 0x1cec02a805710f2))) (q (q (w 0x21f403883270052 0x2154660803d009a 0x2712014c7e90042 0x102401088971802) (w 0x21546608327052a 0x247201ec8790e76 0x2dac661833117e2 0x247201ec029007a)) (q (w 0x1361938bf1046e 0xa0402ac2fd005d 0x13435d8b491002 0x2fb4010818d017a) (w 0x1366608029011a 0xa542f380551001 0x134660873b10f2 0x255201ec03d0eb6)))) (q (q (q (w 0x1c12026c62d12a6 0x296442384b700b6 0x17743108cc1106e 0x205c48e88010042) (w 0x1e7419380291682 0x176202ac953007a 0x12dc45a80579476 0x2964187884705ea)) (q (w 0x1b45538817123a 0x3ac37f8563021e 0x195402a88371002 0xa401085dd0c42) (w 0xf43ce83271982 0x2d9402f403d90de 0x1cea02ac029161e 0x17940d68879155e))) (q (q (w 0x20dc46d80210052 0x330401480910056 0x1cea02fccc30eb6 0x20dc46d81ad17da) (w 0x1d6c02f86bb0286 0x17e01080291986 0xc01488670ec5 0xd8202fc05f028e)) (q (w 0x26cc1ff8577196e 0x2a9449488790502 0x199435886e700da 0x26e4600892b0e76) (w 0x1e7401080d91982 0x196014823100be 0x2b3c18e832706c1 0x9ec13f82810056)))))) (q (q (q (q (q (w 0x24ac332810f00da 0x3640148c011152 0x266421740678042 0xe5c03f8ca70f9a) (w 0x211c3888703093a 0x1ac443a88650f96 0x22a449580431802 0x2ac3798cc10042)) (q (w 0x1e7406c80650d76 0x15bc293407180be 0x125c1d68879112e 0x211c4ae8495180e) (w 0x1c343be8281022e 0x21f43f383270692 0x1c5445486d700e2 0x219c35d80bd0182))) (q (q (w 0x21d401080d90052 0x1e7403280670426 0x21e2038ccc100be 0x225c62189b30542) (w 0x30043588cc10052 0x14dc4c540978042 0x125c24883ad0a4e 0x199436b810f012e)) (q (w 0x36460087151152 0x19c10988750042 0x330402f879d00ca 0xa40388b490502) (w 0xff41c08b2c814b 0x1af402c890503b2 0x2a4424c847b0bd6 0x1f2c423811f0936)))) (q (q (q (w 0x1a1443a8865104e 0x1c32054c021114e 0xeb429380cb8b82 0x2a4052849110fa) (w 0x1b5c0878043092e 0x1c54454892b012e 0x1c40088b490502 0x21d401080d90052)) (q (w 0x1e7403280670426 0x227a02fccc100be 0xf3a015c02b004a 0xac35d8acf017a) (w 0x2154014806500be 0x17e1ff81ee8057 0x1612032cc850419 0xfba033ca330132))) (q (q (w 0x38c0c1407188ee 0x114c1f94097883a 0x21d204cc5e507fe 0x1542c6401f803e) (w 0x1fc4a485f4814b 0x1a0c1d8817b00f2 0x1a0c59687bb0e2a 0x209c3e588750e2a)) (q (w 0x1e7424d843510ca 0x225c24f877d014a 0x2a666080211132 0x205c092803d0e15) (w 0x2f601482130466 0x1b40bf847b14d9 0x1e7405480bd04f6 0x1c543418029014a))))) (q (q (q (q (w 0x15a444c88a70bfa 0x127c3be849d10fa 0x2960108cc1112e 0xeb438283710c95) (w 0x219c43788371106 0x225c24b87150d06 0x211c2b480211982 0x28d448740a5814a)) (q (w 0x3ac4bb82f305ee 0x200402a879d0ac6 0x21943e5883711b6 0x1c1c3738713119a) (w 0x117c45385fd1802 0x7bc3be80211132 0x143429c80a99982 0x225c44c839b17ba))) (q (q (w 0x260422381ff104e 0x29443e8c010dce 0x2194660802110ea 0x33040658576814b) (w 0x2f643e8c010dce 0x2f40ff856d0151 0x225c4138bdd0a1a 0x21f443280211982)) (q (w 0x300c17c88008153 0x141c43740bd9982 0x93405e85f703ee 0x2a42b985790b82) (w 0x2f345ee86bd09da 0x1b0c43288270f96 0x225c60086e70e26 0x29428e80211982)))) (q (q (q (w 0x118c41b40a990fa 0x8466088990152 0x2e41e388828153 0xa3c14982f90bee) (w 0x209c3e5870d1806 0x21bc38a868310ca 0x226444b88371002 0x2a401e8cc10042)) (q (w 0x257a01ec569014a 0x21ba052cb2b0b56 0x1af436784ed169a 0x118c052887d179a) (w 0x1c4c3618865104e 0x330444b84971132 0x147401e88790042 0x16945bf40a5906e))) (q (q (w 0x33940ed87050a12 0x9ec13e8965075a 0xe0c036884707de 0x21bc46d85670216) (w 0x1c4c3618867106e 0x226422f87150d06 0x846608897092e 0x2a605288750052)) (q (w 0x4416382e70165 0x76c0f98bad05ea 0x1bfc036804304fa 0x24143ce856301d6) (w 0x236c231880100aa 0x219441387cb106e 0x233447c8cc10052 0x10d445385fd0e26))))))) (q (q (q (q (q (q (w 0x29401e88791132 0x21f40f7877d094e 0x8466088970152 0x15dc2ef8a628023) (w 0x2ae42eb85370b4e 0xbec5f4887d0bb2 0x1f2c41b84631002 0x840148865104e)) (q (w 0xbc1938281092e 0x225c00882810e1a 0x30043738cc11132 0x84443a40118042) (w 0x21e41e882d30a72 0x1c1c0148865104e 0x199443e842b102e 0xe5c66080211802))) (q (q (w 0x298a01ec01109aa 0x1ae42d0837d181e 0xc9c1fb8029007a 0xcf43be802f05ee) (w 0x10ac40b802b0e1a 0x84600866510fa 0x4426a845f1982 0xc8c5ec88748057)) (q (w 0x2e140a083ad154e 0x266c42384970b82 0x1df440b802b0e06 0xa443e833d0856) (w 0x1c5436b8c010cca 0x3304010870d064e 0x298c35c8c408057 0xf61fb8029123e)))) (q (q (q (w 0x54403582bd0482 0xb3400888650f96 0x3304010802f0e1a 0x10e015830b0b72) (w 0xf42ec8255127d 0xac3868327123e 0x84660899b092e 0xbb43ce403d8022)) (q (w 0x2004354875b00aa 0x205c43288270f96 0x1c3401e806b923a 0x1c3201eccc10042) (w 0x1ae660802100d6 0x1bfc0878aa7003d 0x9141278847106e 0x15415e84b70f3a))) (q (q (w 0x21943e581510086 0xc9c45385fd0052 0xc2c2dc870d059a 0xbc17d802b00d6) (w 0x1aa43ad8cc10042 0x2e441b401f9002 0x1df419c85f707f2 0x1f2c40082fb003e)) (q (w 0xb340088865104e 0x3304010802f0e1a 0x161c43c401f807a 0x158c0468c428057) (w 0x76c4bb827d106e 0x84c29383e70a12 0x14dc43a886f071a 0xa435c85850322))))) (q (q (q (q (w 0x1c5436b87130d86 0xfdc01088a70bfa 0x4462082810022 0x14342b8802a805f) (w 0xa0400883f7005e 0xe0c41b402b803e 0x190c14b402f90de 0x250c2f585f50492)) (q (w 0x5fc495804b0036 0xb1435d879d0156 0xfd4363808b011a 0x25dc13c88e504fa) (w 0x142428281db03ee 0x14346218401005e 0x1ae42c2858710de 0x98c43288270f96))) (q (q (w 0x1c1c38986c31982 0x17f438a86831802 0x441fb8021114e 0xac43e801f0502) (w 0x460088c410052 0x22aa00dc0650321 0x844548c03061e 0x460088854803f)) (q (w 0xc8a014c57d1811 0xeb410984911952 0xae29c89a70a4a 0x19c415884190b31) (w 0x201c36e86df0bd6 0x9340ff856d0a96 0x2b7c1ca80470032 0x17743208b4b04e6)))) (q (q (q (w 0x26fc4a387150d8a 0xbe27480590792 0x71a01ec48b1659 0x4c40df40438042) (w 0xebc1f740558266 0xe2c22e846309ba 0x229c34a86850706 0x135c228847e80cb)) (q (w 0x2041c283f280d7 0x118426b847d1326 0x2412052c46309ba 0x1aa054c4990936) (w 0x2254052845d015a 0x204032406b8706 0x1ac26e84510ace 0x229c34286950d4e))) (q (q (w 0x1ae03884de80cb 0xfd41d884b3075d 0x1364482862b119e 0x1b1403583fd07f2) (w 0x9dc38a86a70d6a 0x1ae1c184130836 0x4a465d83590e15 0x42038c07b0436)) (q (w 0x1162059c74d0836 0x1a1434a86a7014a 0x2243a288a70156 0x6240c5874d01b2) (w 0x2fb43a387530e86 0x11f41f384de817b 0x741bf85eb0152 0x1a9c052845908ae)))))) (q (q (q (q (q (w 0x1c435886850d2a 0x17a42ee8c01114e 0x1d042f480bc80e3 0x1d32052c74117e2) (w 0x1a5426b818d0f5a 0x1d042f488a7133a 0x4cc09887450112 0x2cc3a080a5021e)) (q (w 0x2960d5875111ba 0x17a403881271339 0x2b84132831280e3 0x1f643aa40b3856a) (w 0x1d5205ec74d09ba 0x3643a680bd0716 0x6242f6806d0bd2 0x23743a88741026e))) (q (q (w 0x55a052c0a50e9e 0x1cbc429884f0cfe 0x37c3ff40bd8fea 0x100447f40cb8eb2) (w 0x37c5b940cd8706 0x115400940d38ea2 0x1ff447583a081f3 0x44e2c880108213)) (q (w 0x4a08bc2631445 0x1bfc009412781d6 0x8841da852882a7 0x5860a4862c82af) (w 0x205445681930e19 0x1c1c4ff416b8042 0x84600865b133a 0xde010803682e3)))) (q (q (q (w 0x32220c1c0df0149 0x841ea41c78042 0x25e08f809683b3 0x7f415a82f90e45) (w 0x83e03a8c8a841b 0xd72108c02106c5 0x8427242218042 0x93e01084e0846f)) (q (w 0x172212ac0210aed 0x842ba42598042 0x9ee01085c484eb 0xd7a13fc02109c5) (w 0x842bc42918042 0xac6010892a852f 0x1c62163c0211155 0x8438a42d38042))) (q (q (w 0xc7601087cc8607 0x2a4a198c0210e2d 0x843c2435d8042 0xd8601089c286bf) (w 0x1c221b1c021112d 0x8432d437d8042 0xe160108bb486ff 0x182a1c5c0210a3d)) (q (w 0x8446343a18042 0xebe0108ade8747 0x134a1eac02111ed 0x845e143f38042) (w 0x104e010870a8813 0x133a20cc021138d 0x8406e441d8042 0x14e010805281bb))))) (q (q (q (q (w 0x24c2216c0211501 0x8431c442f8042 0x115e0108b9e888f 0x31e223bc0210c79) (w 0x84653447f8042 0x12560108ad08917 0x32ea24dc02119ad 0x842c744b38042)) (q (w 0x132601087c4897b 0x42a02cc02100b1 0x8430c410b8042 0x134e01087dc899f) (w 0x100a220c0210881 0x8430444038042 0x8b6010822c89bb 0x300a26fc0211101))) (q (q (w 0x8466644e18042 0x1396010868089c7 0x16b2276c02111b1 0x84414451f8042) (w 0x156e010864c8a43 0x5d22b1c0210f91 0x8418041758042 0x92e010824a8603)) (q (w 0x5ba1eec02107b9 0x840ce416f8042 0x15b60108660833b 0x24f204dc0210135) (w 0x842d4456f8042 0x6b601081ac8ae3 0x2522053c021014d 0x8401745738042)))) (q (q (q (w 0xf6010803c805f 0x1aa032c02100c9 0x84066406b8042 0x33645688148043) (w 0xbd42bac8cd07c5 0x131e1d884c68aef 0x13822bccba51219 0xe2c18b457d85fa)) (q (w 0xc5e08d84a10666 0xbca199c3f704fd 0xad4163438b8aea 0xc0c2748bee8943) (w 0x204c1af88108aeb 0x95434782748b1b 0x164652088c08b1f 0x204c4088c2f0fd9))) (q (q (w 0x101e2038bd08b43 0x16a640a85e51015 0x1fd22d5c6f90565 0x12822d6c7ff0bca) (w 0x16ce3ac87ff05fa 0x11122e2c2b509c5 0x46c24d444595c6 0x17260d4872a8b8f)) (q (w 0x1b0c3fd88eb1699 0x177600987f707c6 0x17721d3ca75074d 0x1fdc1fe86750d9e) (w 0xe9c25284a90fde 0x117c11b83f70ffe 0x1bbc3fc84970ece 0x82c35843a788be)))))))) (q (q (q (q (q (q (w 0x314c3d343a7874e 0x1d243928a0d1622 0x6540d181a70f0e 0x1d9c24f87f3074e) (w 0x6540d480fa832b 0x6563fa876708be 0x1d9c22f85c90fe9 0x2442a241a39006)) (q (w 0x6560ca81a2834f 0x1fea0d1c39f13a5 0x36c267439f8662 0x117c3a481990026) (w 0x36e0ca81410fea 0x28fc21483d9010d 0x11c42378997096a 0x1fe40a080db0faa))) (q (q (w 0x154c3fe40db832a 0x29fc2f585d9076e 0xe4440184970152 0x67c447870301f6) (w 0x1fbc3d287f70faa 0x1ac43fa845f0ff2 0x14fc13b86a70416 0x9dc07480e30d2a)) (q (w 0x117c009841b0346 0x4a0ccc7f30f0e 0x36c3f9874901ba 0x1e1c06d81990fea) (w 0xfdc2f28b1281b7 0x37622f87f5084a 0x6663a481af0fe9 0x1fd21d3c1a90fe9)))) (q (q (q (w 0x33c3d343b78362 0x2b8a1ecc9b516a6 0x289c1ec846f97e2 0x5745a943d98ff2) (w 0x289c1ec87df01e6 0x224663415d8ff2 0x18457143d98fbe 0x11e2238c1870146)) (q (w 0xf641678471010a 0x289c01d815d0fb6 0xedc3928c930ff2 0xee0cc83a70ece) (w 0x22416780870f4d 0x21e0c5809d010a 0x21c04eca0d059d 0x4142da85d6810f))) (q (q (w 0x5640af8ae31192 0x28c2388061059e 0x2242224087810e 0x2a72043c087010a) (w 0xe41678bcf1816 0xec6498087006a 0xee1d387668073 0x1c9201cc1990072)) (q (w 0xe601c8087876e 0x62a051c5c70021 0x27601d8c93013a 0x56604280890f4d) (w 0x5760828ae31925 0x574004808501ed 0x3de04e8105004a 0x33c082c1591925))))) (q (q (q (q (w 0x3de01d809d01ee 0x5a40ad82db04b5 0x3fc57e8131030e 0x5640c6415b8206) (w 0xe43fc8c9302b6 0x56e07b80ff0076 0x3220aeca0d0f4d 0x4c4411816d05ae)) (q (w 0xe4221843d02ba 0xec07f8afd0206 0x40c496837a8207 0x8840e382810ffe) (w 0x1fb4197820b0cca 0x324c5b58afd0fa6 0x1fe40ad806900c2 0xbdc01d80391006))) (q (q (w 0x324a01cc0f701fe 0x272030c03b08de 0x18408380cf020a 0x21a201cc03b0072) (w 0xec6498159059e 0x21c04e8039006a 0x1b1418140358332 0x95c0ea8c068073)) (q (w 0xfdc577403b9436 0x10c2a2406186c6 0x19c021c2810536 0x213c10182e30e5e) (w 0x23f42e784af00c2 0x15640ea84970076 0x18620687e28077 0x145c03081a50075)))) (q (q (q (w 0x12dc2ac81d511fa 0x138417285948077 0x204440988e71696 0x21e1f189330d86) (w 0x14c2cb810f0925 0x694043409d856a 0x2aec32e83d3013a 0xf8c499859b16ee)) (q (w 0x256c28b8a170a1a 0x1764193825312a6 0x16940088ad70ab2 0x160c01d87e503aa) (w 0x156401d85d904ae 0x18c38082608077 0x18e2ac82a3010a 0x21e3b481a91015))) (q (q (w 0x1ddc038806500d5 0x6a43b087730ed6 0xe8432f4065990e 0x254c15a80531826) (w 0xb42ff80870022 0xec0d28bc70a8a 0xd1c129834d064e 0x722035c34d17be)) (q (w 0x4a038c909141a 0x176424b876500ca 0x18c2a28071010e 0xc0c3418bdf0872) (w 0x694151801b0342 0x156401d806b03aa 0x18628b806080c7 0x7540308a2716ed)))))) (q (q (w 0x106c00940618ab2 0xad42ea859b0882 0x156400881b10e4e 0x184396819b18ba) (w 0x19601d806300d6 0x12ec4ab8043109d 0x184032872f16ee 0x289a031c55900c6)) (q (w 0x1965bb81d50406 0x214442787210025 0xc0c1b186831076 0xfdc24b89531206) (w 0x2ddc031803b00ca 0xcb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,810742502202146832),(8,114),(9,86),(13,9335137998015148032176),(15,2176968032515577339926),(16,31133418919791599013773329),(17,8633923006042299809964),(19,563003285842821152),(20,1085497817961980074),(21,7708211984171665776226566818062434),(22,432),(23,1382802750310584181911351040286974821047517218),(24,183632065593358),(25,1139543212648267957),(26,442401),(27,25840670990362),(28,359),(29,1139543211574140983),(30,58829979648070),(31,12765664863547799822362),(32,1523798),(33,8892127875776716922897),(38,129204361617547),(39,76171219020335034714685615),(40,104580717454739866206519322),(41,517946946456313882),(42,770202957992124550),(43,1139531665628430507),(44,58830449360938),(45,139102919499964),(47,563012082338103325),(48,1139543208487002257),(49,1139543208486166561),(50,1139543208487002167),(51,1139543212715114672),(55,1504258905759424519),(67,102265050841121),(73,86871284777103),(74,648596970684858415),(75,104584702257691367991140371),(76,100949475338879189205049358),(77,20771479611373917140677596261791432738),(79,6899870500373311791134),(80,277330306792439746886575341625),(81,414381199336103965),(82,10200817688),(83,20771215915279992792381778674554478618),(84,117269494288334069109948482),(89,6369444173129812637842476311650351),(91,152227352245898735853438920788771769869130442695315312653034463304),(92,123314123386405015691821122),(94,1080943081849282607),(95,103366643605651),(97,103366643761299),(98,117570471080877648846643206),(101,1080947480969535511),(102,1080966175620202557),(105,103371201042066857626624055),(106,1139543208419901470),(109,977383934080737334),(110,1062968820882653216),(119,122406174417886809864421391),(122,7870322672225898957079418149060642),(124,5570617367),(125,53332488683552),(126,9335137998015013806255),(128,4462667441652123926058495919726737),(132,13356496671533005455402),(133,481941791085092944),(134,8855148803290573307934),(136,123615100178952994481725446),(137,6644457523),(139,8670987639222432776239),(147,3691241495),(149,1338782645162543749576811622776838),(151,1825580289944514897476308764278790),(158,14161445043),(169,1288059732145463322),(170,563012079788089376),(171,1630361895557357579),(176,120408268595339),(179,66800826230520022209536136),(181,8855274911783164182576),(183,4612194978517769216032),(184,37783175028475312430604314),(186,11878727712),(189,1504261105521393678),(190,1288047087694594070),(191,1288047087694594062),(192,1288047087694561294),(193,684594975807381527),(194,716157013214765191),(200,1139543212648169648),(201,1080950782457413665),(202,119307481538614),(203,10604445729),(205,10604380193),(206,53332488216593),(208,10470228001),(209,517963990832963606),(210,10470162465),(211,87420772081710),(213,10201727009),(214,53332219731985),(217,80273610948643),(222,91819019944070),(223,94018043199622),(224,626468388938715869480406302854),(225,124804368777350),(226,14905419600110310195234),(227,1441214007192518703),(229,72845750386416459283898513),(236,62129386946608),(239,2089335797133173826439968242941962),(245,10847144907794660253702),(246,411078048925822023393198867443441444667426),(247,563003285104230429),(248,96218677100678),(249,11275657350),(253,12618090917005437362198),(258,32438814507037),(260,11806753962473153822752),(261,413),(262,52174531574135881641439197620817240110),(263,79167991635983),(264,175925618933792),(273,10994520702001000833034),(274,10994736874783114616842),(275,10994736881380184383498),(277,1139539913509036205),(278,648566177244897306),(282,1058470171944280203),(283,1585320401054597152),(284,76473450479738993033724076),(285,8892389114799929794740),(286,1053937981860438154),(287,1053944578930204810),(293,481918149437284378),(295,1585320401323098144),(298,1657386792527724592),(300,1711436585126035516),(302,9298240006267967348906),(303,138554573168781),(310,1360149213027319846),(314,1657386792527921200),(315,428),(317,1711436585663037500),(319,1585320401323032608),(325,2028466291749516060052333485350927),(328,175925887434784),(331,1657386792259289136),(332,711619873851318302),(334,981868287690743863),(341,108816532138533191453835302),(344,17594266599438),(345,112443752373284640605503538),(349,1378133375638200343),(350,2515266397298923014271456770277404),(352,12483723443),(353,12081062034),(355,30790016974870),(359,716158662817660982),(361,3357699279667662995487),(364,139102986346675),(366,13577366650333239713809),(368,6288294709540321106910483858055195),(369,1085492868750647441),(371,117570471193471488694116358),(374,247607957310063221429000994847),(384,25841274978329),(385,424),(387,981886976972283931),(388,15369699480),(395,940939013525403961419945697309),(396,117570471175457090184601610),(398,58830046847058),(408,517970588104065111),(409,1585381974309830688),(415,13208332681419566800943),(418,1139542662825083061),(424,9298239979321207152672),(430,1441184319908610073),(431,517972787932479526),(432,63779392733266),(433,53332488618016),(438,14794739153262386675778),(446,68727262249052),(447,32989308665882),(450,1441184869798633497),(453,30790016876566),(454,96768768688296),(455,9335137998015013953709),(460,9298240006267967332527),(462,139104060137653),(463,517963990832963638),(464,481918149437308975),(465,517972787932512298),(466,7302553856236453104770742550421544),(468,68916926097749931902288020),(469,109415829973512865607761962),(471,26391433527334),(476,3813882065300745560858799776979027927192846367),(479,1058470171877130378),(482,1630361895557537869),(486,1612345298024603689),(487,1058448728716075162),(488,15200626076826045120544),(490,463901001410535438),(493,1932092074401251350),(494,62126165450784),(495,76170997447705630625464474),(496,11745353782),(497,420),(503,183623811153990),(504,183623811153934),(505,25840670990358),(506,183623408467982),(513,508963388580306958),(514,1504246260704862239),(515,2292159902540046377448017102250018),(516,436899196801646618),(517,56630755123222),(519,1504330933032583182),(521,32989308600346),(524,436896997509955606),(526,4243233078744013266991),(528,7017998479299053705291418459914246),(529,12470404365078758055954),(530,53332220182560),(533,1441220604195110944),(534,14020088505352482938909),(535,30789479956497),(540,1085463728135282833),(543,1053962719663898762),(544,63779392602162),(547,2213825487468602114080),(549,199018785882147),(550,13355929156955920621615),(555,409860003831472150),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(563,123314123386405014953541657),(564,68726725247035),(565,247614909629780805311978291224),(567,5866771764703908732982),(571,463901001343385614),(574,1558296054712647754),(575,8634058098082430205982),(576,1558296054712582170),(577,1558295504352788506),(578,4026925088),(579,810742502202261534),(581,1585320401255899168),(586,8782530966338077492384473463119886),(589,517964540790104090),(592,517946396499173398),(601,71946493676244855658828510660783128590),(604,103367400792108542871396383),(606,517946396431958042),(607,1139544862318485692),(608,279804675603064522010156875805),(609,12322888965331752443921),(610,416),(611,9298212941230567546955),(612,1441184320109936669),(613,1504255606821888014),(614,1441214006924009504),(615,66194370657973198062354454),(616,8296213655892576140887563882840074),(617,871585958027008451779867836448),(621,287),(622,8043483056850581782560),(623,1080959577744703520),(624,4026990624),(625,481917599077490714),(626,409860003831472142),(629,194620672491619),(630,1010265462141132823407404531744),(631,1441220604195176496),(632,9298140884736309698590),(649,31738066224965565326655522),(650,1621357445551554600),(653,8892393607402762928297),(655,67797767440828522424378892325744795677),(656,9298140884735168348190),(664,7674638264415126954119),(665,1062978719843696715),(671,103371201069098900751310918),(673,2535581007851665260734022372622370),(674,1425454),(675,13429734148749316948012),(676,307042076882487431396084695084),(677,13429788193594314162220),(680,72846451538343741617324062),(682,788217356300263559),(685,7870515857365382719099762496520224),(686,3758489632),(687,13651671607113128214578),(688,1819518574713471015),(689,463903200903553035),(690,1058448727440834699),(691,1504258906229702670),(694,3948067150367910387726),(695,123314123386406113793802265),(696,1657386792527724591),(697,409868250168680467),(698,517973337956999210),(699,30239925518358),(700,896344759624742158212847722592),(701,117570803266390011985125382),(702,32989040082969),(703,17594266632214),(708,8043618171432042995739),(709,1026942225773822109),(710,8633913959253377761318),(711,7464206541237453734074509424951330),(712,61479310108603576808765418594160222242),(720,108207494769468566795665455),(721,10604445719),(724,1080966171056357408),(725,120906233110587044828446770),(726,131947301355552),(727,704545),(728,199027308986435),(729,8855121765753380364310),(733,1139539913509396685),(734,1115127104275570395223909618900013957127421958),(737,1053962721878720659),(738,4243233054552609906714),(741,15839617194),(742,134155989352537),(749,14020088509750865256508),(752,1058470171876868139),(753,120409073770635),(754,62128917250080),(757,14351864145614343323654),(759,85771571437601),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(766,3514655),(767,3547451),(768,11677196303),(769,8892357563211104788655),(771,128650578780256),(774,3186971),(775,13208337187767973240879),(777,3318043),(779,3383583),(781,13577366650333239574575),(782,31133418915257762749530129),(783,916146359274931756155043266610),(784,3547423),(785,916146356987535491015058538524),(786,503638508409663170661393010583121042931746),(787,14794739135668052885538),(788,131951596798041),(789,3187043),(791,10884029392041627942946),(793,3186987),(794,53330340937759),(797,48384350666774),(799,2951812344557387202574),(800,3547439),(802,2271877479334687806636249575604240),(804,10551929453568162258961),(807,986391134678106271),(808,15828288263189386944534),(809,96723363809133163582980128),(810,3547447),(812,1135026963468754974),(814,132505379643537),(817,80273610948709),(820,3547457),(821,86868264083471),(822,2332724718724998253256490438705158),(823,15369224225),(825,3285353),(826,14942313105852063088706),(827,15052993570294320398402),(828,55497419007054343473973257905394745414),(829,247605539200129040543652315146),(830,3383631),(831,16107307089),(833,3481935),(834,3514703),(835,12618090908207934595091),(837,3318099),(838,3383639),(840,3449175),(842,3514711),(845,79168461332495),(846,12618009843414642122777),(847,8080525187430506422427),(848,111829881547431942942285874),(850,139100771688618),(851,3514715),(853,2515266406971510306941989988876316),(855,711649014735487006),(857,1085495067505189009),(858,3514721),(859,80273610948710),(864,6936818032266620067982),(865,3449191),(866,3481959),(869,8855491099951259574315),(870,1080944184179867760),(873,3416427),(874,842260551895662620),(875,3481963),(876,1085496717980688557),(877,1441220604195176480),(882,1441214007192444960),(884,138553096110173),(885,139104060407989),(886,8633913992795529773222),(887,1585329197751664672),(888,15906595021),(891,1053922586415644778),(895,10551929453568162258970),(897,563003285842886688),(898,120960977633482),(903,2892111),(909,119857371365409),(910,8043483056850581823504),(917,563003285641101341),(950,263428181326936634102202938887421365459705803424514054),(961,175925887369248),(976,12618090917005437370455),(977,12987070831177098764368),(979,80273610948662),(981,837749804301860922),(983,986391133402873998),(985,981864992377716826),(987,80273610948704),(990,7822338331537795268742),(992,1612345298226266150),(1000,1135006073687965820),(1002,125358889861273),(1007,716157013416091783),(1008,12765561280205473407007),(1013,130306826453197),(1027,307042983687456028022492430370),(1038,102264782405665),(1046,24832065637),(1047,1135035763588563019),(1069,98967590600806),(1076,87421510426771),(1087,8117414156033902870561),(1089,12322934004627232448586),(1090,76473450479740095230066868),(1091,2629919),(1092,11437373171306787553299),(1093,13429788193594314154028),(1094,837722313356206107),(1095,1585320401054597151),(1096,1080950779504091151),(1097,138550948626493),(1098,1540287703315832914),(1101,120410080493714),(1102,1053925882802675799),(1103,1058448728514674830),(1104,11142297321521979711530),(1105,277331515939597768003812868140),(1106,8855419025868775497821),(1111,563013732344275036),(1112,86868264411159),(1113,11142315338119512449038),(1115,1585388572453380128),(1117,1139543212648317130),(1118,1139513522008596634),(1119,1540314641350713426),(1121,1080966171660525626),(1122,1085496716772876457),(1125,6774587281134563412350251209130054),(1126,3449143),(1128,123323641973908741550309414),(1129,1540317939885596754),(1130,59485224696296469153607600217912557602),(1131,3416379),(1135,1134987379708313724),(1136,6862904954082770862138),(1139,1053944575104409658),(1140,3481903),(1141,128650578780214),(1142,120407194837142),(1143,91277847448039477437923375),(1144,1837530227665338408),(1145,16980418780),(1146,335),(1148,1135039612953428137),(1149,14905446625006609326090),(1152,3416445),(1153,9335137998015014084826),(1154,14315123807345938333762),(1156,102815008759955),(1157,842260551895662682),(1158,109417084915129651072598090),(1160,3416411),(1161,83569729544279),(1162,85768349917243),(1163,981847947531182163),(1164,199027308847139),(1165,102265051201597),(1167,139102986395829),(1168,8633787858466026315806),(1169,9298001285247925452954),(1171,981870487116439579),(1175,1139531115805499549),(1177,3449203),(1178,132502963200105),(1180,1049437680767467574),(1181,119852807610407),(1183,103366643843242),(1184,1558304301117038618),(1185,29922832695026112912244742),(1186,2170465435547780508135207559380998),(1187,3416435),(1189,12987016787981636993041),(1190,990912328639144095),(1192,13208332681418425950255),(1193,227),(1194,129207784136843),(1195,1085497266260017296),(1197,1139543212648317098),(1198,990912328639144083),(1200,13651108582383788974135),(1203,842269349196808334),(1205,22951780374),(1206,11585073225236054728730),(1207,1053944571010342955),(1211,3288653839),(1215,131951059410991),(1219,1914056233065988110),(1220,87421510361227),(1223,1825580289944514910987658006249487),(1225,247615514018863101733507317766),(1226,1139539913039519898),(1227,120410617782426),(1231,8633918497494601515146),(1232,563003285842837578),(1234,1441220603993653277),(1235,13356005721448725102666),(1236,134702725243050),(1239,120960977633355),(1240,1657386792527863855),(1241,1585329197751697440),(1242,716158662482206859),(1245,1657386792527921249),(1253,1139539913106366621),(1254,10671570967),(1256,131947905556534),(1258,98416962257043),(1259,891425031278863905493223014470),(1261,11437373169657520209951),(1265,11806425144171730042905),(1266,9335151511563212128460),(1270,86865042857999),(1278,62126433886240),(1282,8043483057952845250653),(1284,277331515939561726010775109666),(1286,87421443252359),(1288,13577366650333239771233),(1289,76473413581748347780825288),(1291,9335115476168116633800),(1294,10552235715936553009183),(1298,1026919682631098536),(1301,76473450448206100000374941),(1303,112443752373284640605765714),(1304,12322888965331752198158),(1306,127557845844085),(1307,183624683593798),(1308,1012735900393173226457181380626),(1309,15906463915),(1310,990912328638914717),(1311,8412701696994047139994),(1312,15089945614031377539106),(1313,1085496717980950733),(1314,1630361895557636173),(1315,10551929453568162258958),(1316,13318999609771288756258),(1317,76473192009122789901680778),(1319,35365286459720864111280180),(1321,102815746965650),(1322,131948912238663),(1324,86441553801713007995387935),(1325,68723436552224),(1331,1053963273782329548),(1332,716158662683549838),(1334,1504264404458881038),(1341,14315231909132372639788),(1342,2150183023526277184971203076702218),(1345,1135039063197065312),(1348,5866744739803985289270),(1349,123615100291544634567647238),(1350,14020966716625668972576),(1351,14315123789751940145186),(1352,122407096840658888262115334),(1354,14905419600110645796898),(1355,986403780672577695),(1357,102816485294234),(1358,98967590600758),(1359,1139531114798727325),(1363,1058449279075868826),(1365,120960977551507),(1367,1085463728604979342),(1368,66196437098682903925309578),(1369,1630361895557619754),(1371,163425616307353245215308726278),(1375,8634058074443668545626),(1377,16443138194),(1378,9298240006262598221958),(1379,1950085030084952078),(1383,98416425255046),(1385,102816082509963),(1386,788210208669253766),(1388,11031603344631304355874),(1392,11437499272096421175334),(1395,1139531115805270173),(1397,6442836007),(1399,132506990543049),(1401,86871082655759),(1405,85770296361021),(1407,8855274911783164182555),(1409,68723436568618),(1410,53330273763357),(1411,128657558593683),(1412,9298140877039728304144),(1414,96217938968711),(1415,96217938993287),(1416,120407194804371),(1420,86867257647134),(1422,102816753819818),(1425,1053962723422060682),(1426,1135026963334570077),(1427,716157561896435770),(1431,12323478933583933390862),(1432,788217355763310608),(1439,8670987648018593210506),(1441,120406858768467),(1443,788223404620783751),(1445,13208386729564038815782),(1448,8892141388778314014750),(1453,59487841451501625295229686656497401895),(1454,15772459226),(1455,16175112368),(1456,138546787311687),(1457,6494042136250133119110),(1458,96217939026059),(1459,9298239962829606887517),(1461,96217938968721),(1466,12618554794363924963350),(1467,1139543211641249949),(1469,1062978719843836079),(1473,1932106369059225632),(1474,990912328102273181),(1475,981870487519322139),(1476,203417369329699),(1481,120410617364555),(1482,8080516174183870578843),(1483,1612345298024849446),(1484,11437499272096421175318),(1485,1139513522210095258),(1490,119853948862539),(1492,70729023428980979902242951),(1494,11437373169657520111647),(1495,3367548648892260790728930442054176270729756678),(1496,86867861430287),(1501,119852807479319),(1502,8633913992243559088167),(1504,1139543212648267964),(1510,122408351372412926619615298),(1513,9335110967618539217053),(1517,747805852612901954708832616486),(1519,10604478497),(1521,846779546430816403),(1522,10847144907794660253719),(1525,87421711753363),(1526,96217939001489),(1528,87421711687819),(1529,15369371760),(1532,563012083009732650),(1535,1085496717511073962),(1543,7969822201690302128278),(1545,76473450479738993235148974),(1546,16616688715104353277841031299877453839),(1550,1139540462795194525),(1551,111829881506892948957519927),(1552,594245071879327059109264850984),(1555,122407096840672632358789126),(1556,986403780672307293),(1557,1026919682966642856),(1561,708177872841491411418101317646),(1562,1080947480969617441),(1563,1134990677303369817),(1565,8855139800492855271457),(1567,9298140900131283918875),(1571,1080950778497736734),(1575,1080947480969617497),(1577,120407194738827),(1578,12322934004627232448526),(1580,6457076578413041164321),(1582,139100771573917),(1584,1139531116342124698),(1585,86868264493089),(1586,9335137990317962666160),(1588,13355960682153648021546),(1591,8855279415932480438384),(1593,129207784169611),(1594,9335137998015014060236),(1595,104581381609640741120475162),(1597,128653464518689),(1598,128652524994593),(1599,70728027219216661935603818),(1600,128653061865505),(1601,1080983763846643793),(1602,1139543212648112304),(1605,79167991635984),(1606,842269349062525062),(1608,131948911910951),(1610,132506990543017),(1612,1504280897536057424),(1622,10551803340134145040398),(1631,1058448728514699406),(1634,1288055334031802390),(1644,76473450484243694387601553),(1645,183632468197446),(1646,12765664862997775466522),(1652,103366643884202),(1659,8855274888140710928435),(1662,93469629595694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae5d68ae10f11 0xaca038c32d00a5 0x17dc37c86d1074a 0x27617c82fb0c4e) (w 0x5d4270832700cd 0x15a440687a9013a 0x18c2ac82410b72 0x33e1f189330d86)) (q (w 0x79407bc28511a9 0x734114838c81ff 0x7943e080fe8207 0x15740ba81030a8a) (w 0xf8c36182410ad2 0x27417287c081ff 0x16540dc82ad01fe 0x33c1a385d50b36))) (q (q (w 0x156412085b90ad2 0xf8c49986c300c6 0x3fe1c78c74819f 0x19c32e80430e6d) (w 0xd1c2ea85a50ab2 0x156406784e911ce 0x10e01d895301fe 0x210418e89171061)) (q (w 0x21ac1a385d9092e 0x156407f80431022 0x1dda021c9530076 0x272033cb8700e2) (w 0x84c41e895b157e 0x25b4189811b036e 0x16e42b4832d0992 0xad44a980630482)))) (q (q (q (w 0x1b0c01685ff0cd2 0x10c03383e31266 0x1de2038c03b00ca 0x3fc31140cf89d2) (w 0x3fe2ac85d50b36 0x13844ad80cf0139 0x1dcc07f832704a6 0x24cc03380710ec2)) (q (w 0x10c15a83e30d86 0x9042dc856912a6 0x4401d806500c6 0xbc45f282ee8077) (w 0x18e2e8895c8087 0x102c2088a3d0b45 0x1c0c3f987fb117e 0xd407d8497032a))) (q (q (w 0xf8c34887f508be 0x1963fc87d50026 0x22fc3d084150d55 0xff43f787f70ff6) (w 0x1fd40ca815108be 0x1fe400987d50796 0x105421d836080cf 0x3ec032806680e3)) (q (w 0x1fd422f8035084a 0x23aa032c3e30d22 0x10c42c984e70b76 0x1fbc3fb86ab0876) (w 0x1940ca83c302a2 0x1fd407d880308ea 0xf8c499803508be 0xd422f842507fa))))) (q (q (q (q (w 0x1c3c59740678fea 0xd42008075046e 0x23143ff40cf8fa6 0x1ad411b894b07ee) (w 0xc9c14387830cce 0x272c37585d9153a 0x33c25d80350aa6 0x372067c8030fa6)) (q (w 0x17641a58a9d054a 0xffc3ff8b770aae 0x65425d87f5006a 0x117c067872500ca) (w 0x200c0ca80670fe6 0x117c21287f500ca 0x1792033c7f5006a 0x33e3fa845f006a))) (q (q (w 0x1942738a4311d5 0x19c3fa87030fe6 0x33c3ff803508be 0x1ff405b87fa81bb) (w 0x1b4c1f189330d86 0x2f3436780dd098a 0x33c1fe836d0d12 0x128c3fb84250e06)) (q (w 0x1fd401a845f01f6 0x1fbc03283c300ce 0xeec2a783e4816f 0x10043928069016e) (w 0x125c1fb80cf0ffe 0x1c0c07d84250fe6 0x1fd40ca803508be 0x1e9a033c06700ca)))) (q (q (q (w 0x404298813b027e 0x10043ff87250542 0xfdc07d84970bca 0x65422f8035084a) (w 0xdd41b7847300ce 0x3372033c7f500ca 0x7407189050af6 0x139424c81250722)) (q (w 0x19c3f9853f0346 0x131421286911222 0x117c00980fb07c6 0xd43f787a50fee) (w 0x1e1c03283c30fea 0x12f2032c0db0fda 0x31643db40678252 0x16b2047c08f0122))) (q (q (w 0x37c5cc4091806a 0x264a05bc7f51016 0x24cc1f140cf88c6 0x3760a38ad281b7) (w 0x14c24d85bf0881 0x1cca07fc2b50836 0x62c5f6806d0996 0x21341d887e10f2a)) (q (w 0xc0c34184c51222 0x58c41f8b5d10be 0xd3c25b8497101e 0x140c2ea81d503ae) (w 0x2fca080c8f30a02 0x1b445982810512 0x92c09287950316 0xb432081010a8a)))))) (q (q (q (q (q (w 0x12dc41f8b5d10be 0x75c407834f02c6 0x140c2ea832703aa 0x1732080c8f30a02) (w 0x138407d810585ee 0x23cc24b832709fe 0x17541a487750352 0x40442685010a06)) (q (w 0x109425184068203 0x2d7c22f8863049e 0xbdc17c82810b6e 0x82c27084850d62) (w 0x1ee427f84f30a06 0x4043e8884d103e 0x1fe40ea81d103ae 0x1094082855c820f))) (q (q (w 0x16045af83f70502 0x213428084ff0a06 0x46e29c8574820b 0x2dec2a282891141) (w 0x414431811b10be 0xcbc407893f0426 0xb40838641064e 0x443e8850109fa)) (q (w 0x7440ea885b0202 0x1ef2080c7f903ae 0x3c5068bf117d6 0x19bc0d481b10eea) (w 0x7540e8837303ae 0x404426837906ee 0x3c2398308801f 0x89a007c37906e6)))) (q (q (q (w 0xf7440a4101848e 0x41e1ed8276820b 0x2b1a094c00f0475 0x4fe1d7802d041e) (w 0x5661ba83bb0e09 0x320adc00f06f5 0x3c003400d801e 0x5760078a16800f)) (q (w 0x162a0afc00f1425 0x3c3ea4163801e 0x5d60078a2482db 0x33620cac00f147d) (w 0x3c1714199801e 0x2e007800a8373 0xea20e4c00f1855 0x3c51541cd801e))) (q (q (w 0x756007860283a3 0x6a0ebc00f1109 0x1044591400f801e 0x80e04f819a8037) (w 0x10aa107c2e90ab9 0x88619786db041a 0x36c1b4836b12c1 0x1434359872881b7)) (q (w 0xfbc282807307ee 0x1a4c34186c507ea 0xd9c1b280eb12d6 0x1ce410881b06d6) (w 0x206c1b48365020d 0x8de47a83f48453 0xd941b3818d00da 0x1cc3c5822901b2))))) (q (q (q (q (w 0x79401c850a80e7 0xdac1b280730fae 0xd944a840739042 0xf8c361882106d6) (w 0x91453e42298fae 0x201406d80108477 0x15ac44f85b081b7 0xfd41f781db00da)) (q (w 0x1a0c36b85050a16 0xd941f183030d86 0x2084114836b06ce 0x1ce06d8073104a) (w 0x1fba06dc4af02bd 0x48c0bf407380e6 0xd045f1415f80f2 0x92e0dc85848453))) (q (q (w 0x1abc0de889f0c01 0xb6416141bd80da 0x259c54d800a84a7 0x176212bc233197e) (w 0xa14403425b8912 0x1252130c24d0512 0x9c40da820f0fee 0x23a401683f30106)) (q (w 0x17aa107c0730606 0xa8e039808100f6 0x1a62019c9030065 0x11b41fa8483018a) (w 0x1efa062c0731326 0xb5e0da81bb172e 0x2a216cc9131061 0xf216dc15f0632)))) (q (q (q (w 0x1cc26a80a90726 0xce01981d685c7 0x1bfc036810f04ad 0x23d420241d7948e) (w 0xc2606684e085e3 0x90c0fe8c151959 0xc240b585fd055e 0x9dc2bf837f0826)) (q (w 0x20543cd88610f8e 0x1cc0c980cd0ef6 0x64c37f8834819b 0x1e6c08782770bfa) (w 0x4ee3ff813b028a 0x1092034c06902d1 0x123a0a2c63b07d6 0x2ec09d8997039a))) (q (q (w 0x31c0028009159e 0x16ca0b4c2c105aa 0x20d400888150196 0x7a42f9416982d2) (w 0x3ac4ed82f50ac2 0x67c429416b80e6 0x7343ac41938f36 0xc9c270838505ee)) (q (w 0x64a0e6c20b0cca 0x3ac15841fd8312 0x7340c4879a855f 0x7363ff813b127e) (w 0xabe3cd8891055d 0xafc4ae80bb0399 0x31c0b481fd132e 0x4ec0028009159e))))))) (q (q (q (q (q (q (w 0x15140c482ae8177 0x2b3c0fe80bb0466 0x2459187ff000a 0x20d40b4813b018e) (w 0xd7c175845c8177 0x33657f80cc82d3 0x73609d80bb0641 0xfcc41a80eb0ffd)) (q (w 0x242406b41fd8f36 0x32416f844902ca 0x15f43ac40c9929a 0x7f406480f10ffe) (w 0x32609d81cd064e 0x64a06bcc3510a5 0x32606480d71212 0x240648ab10a89))) (q (q (w 0x295422e40c98276 0x10443cd87ff01d6 0x9dc34a80c9106a 0x4ec06480c10312) (w 0x13a443940bb8176 0xe0c51b83628193 0x18c405c81eb07f2 0x1fc0a285f30bea)) (q (w 0xfcc2bf82b10242 0x35e03982770d0a 0x233417a81f9033e 0x1f1c05583e3058e) (w 0x205415a885310c2 0x20d407580110176 0x109c0ad41658f36 0x5660b1848f02b2)))) (q (q (q (w 0x21a40b1c1650ffd 0x3642d941658276 0x20540b2813b0312 0x4ee0b180110176) (w 0x4c409d88a510a5 0x28c41a416390d2 0x146378815108a 0x21a4098877b0276)) (q (w 0x30ec12740a382c6 0x58e4298629114a 0x18a406581a30021 0x28c09d8845106a) (w 0x32e03982da8147 0x209dc0731289 0x1cc2f9400180e6 0x68e03985f482cb))) (q (q (w 0x1aaa0e6c07309a1 0x1cc33a41eb80e6 0xabe039890483fb 0x17aa15fc0730ced) (w 0x1cc51c42c180e6 0xb6e0398a4e85ab 0x150a16fc0730771 0x1cc548430980e6)) (q (w 0xd2e0398a8a868f 0x77a1a6c073156d 0x1cc08841df80e6 0xd3e03988a28223) (w 0x3ba1b2c073175d 0x1cc18c40ef80e6 0xb9e03982e68633 0x4ba1b3c0730a91))))) (q (q (q (q (w 0x1cc4c7412f80e6 0xdae0398c2686d3 0x1302095c0730255 0x1cc24a436d80e6) (w 0xdde039846686e7 0x12ca1bcc0730ed9 0x1cc2de437b80e6 0xbb603982ec870b)) (q (w 0x2e21c7c07308d5 0x1cc27640b980e6 0xe96039851e8723 0x15ba04dc0730135) (w 0x1cc05043a780e6 0x29e03980a68143 0x2a2017c073005d 0x32441c5407380e6))) (q (q (w 0x5fa054c7ff0a8a 0x5442c4438b87d2 0x28627b80a08753 0x20aa1dbcba90dd9) (w 0xc4413740d381a6 0x19040bf83118f06 0x9dc01685fd0cd2 0x1d7c0f7879e8773)) (q (w 0xadc17a43bb8f22 0x118c23081ea8787 0x1a0c1b1888f146e 0x7ae10586b10606) (w 0xf2e3cf819f10ad 0x2acc29182470699 0x1d413743d38762 0xe45a54075850e)))) (q (q (q (w 0xf6608780368073 0x821edc3730059 0x1d7406f8839186e 0x52441740219072) (w 0x62c07888df009a 0x130c2a28b0f031a 0x23d42b383ef00da 0x8441c83830802)) (q (w 0x1e7c075861c8043 0x8640188390042 0x114c16a8a370171 0x51415842d581ca) (w 0xf9626d8cc4828b 0xda2045c08b155d 0xda60fd83830d0e 0xc521f5c3270909))) (q (q (w 0x27218ac3130092 0x13a419586c51266 0x121418183e30aba 0x1f1c430887314b6) (w 0x11645a1824e880b 0x1994333868d0d6a 0x101e16085f0849f 0xc4a209c19f0f11)) (q (w 0x23342ff8b9906ae 0x105615a83e3005a 0x126a017c02f0ae9 0x11844c9442b89ae) (w 0x25c16984630863 0x17f41c183310836 0x25e13b86a70d2a 0x29e19e80a70909)))))) (q (q (q (q (q (w 0x8da19ec1db06bd 0x33dc3ff42378706 0xe6e1cd85128877 0x1e0c10886ef059a) (w 0xd8a21ec6650d62 0x1a141fc83f1078e 0x1fc21043c784ee 0xb24148442182fe)) (q (w 0x15fc06584208593 0xe4c16080728197 0x11ec1f783f10032 0x32a039c15f023e) (w 0x9dc35385fd07fa 0x108657585768197 0x110e39e81b110ad 0x111639a81b1109d))) (q (q (w 0x202a224cc63109d 0x224c02944138826 0x14c1ab84a088b3 0x11ae2fb82be88cf) (w 0xb6a236c2a10a89 0x5c454683fd086e 0x127401387030bb6 0x13144808409065e)) (q (w 0xf6a0b8c20b0cca 0x3c463f42db8512 0x4c437b43db8312 0x4c650683db0266) (w 0x3d410a82e50625 0xd5c1bd82a30be2 0x19041ad82fb05f2 0x6a409887788267)))) (q (q (q (w 0x4c663d8c8118fa 0xb96220850d1469 0xd2a1edc10f099d 0x2ef417a440980fe) (w 0xb4158865500da 0x5c00c835e886f 0x12402580588033 0x11c615a82f48883)) (q (w 0xbd2239c38305b1 0x44e0f2833f0226 0x1e0a1cfc39f0fe5 0x12dc3b844798656) (w 0x75e0eb854488f7 0x213a12bc2570a89 0x1e3a241c40b028a 0x124e3c687970662))) (q (q (w 0x120e2418b190c75 0xf8c06f869116e9 0x12c11b439f873e 0x2254336807902fe) (w 0x1a443418a3707fa 0x3ec21280e90c42 0x102c01683e30606 0x223441d44958706)) (q (w 0x8361aa820c8943 0xc1460744a39732 0x4e609c8228860b 0xb7a114c0eb08e1) (w 0x26cc1ff8383146e 0x1fec324873485bf 0x1c9434d8a3088e3 0x78439880d6894b))))) (q (q (q (q (w 0x129407582290c3a 0x195436182d708e2 0xf8c08e85fd0d0a 0x11c61168277005a) (w 0xffc23084630cf1 0x16a444183831366 0x129640a8811101a 0x1fd407584a305d9)) (q (w 0x235c3da884b1016 0x128e0168655098a 0x1fdc07587a50929 0xa6c08144a981d6) (w 0xa6e2f2886c8207 0xaba257c4a90905 0x1fc28282c109ee 0x1a1c1da856709d2))) (q (q (w 0x220c1ff82df146e 0xabe16b89b30706 0x13144a3843b0abd 0x12d616086c88967) (w 0x12a624184a90535 0x12ee15a83590625 0x235c10586650441 0x296440c4221898a)) (q (w 0x882260c8491006 0x6d413944cb82aa 0x1bfc02844d1836e 0x135e336810689ab) (w 0x1212125c2a10495 0x311c1dd44db8502 0x10e317804289cf 0x9c2276c0eb07e5)))) (q (q (q (w 0x2eb2279c2730d96 0xfa424044fd86b6 0xc642f843e986c6 0xffc21e82968903) (w 0x13dc27c8274852f 0x7b610e81ec84eb 0x9fe1fc84a704fd 0xbfc2fb83770721)) (q (w 0x59431b42ff84fe 0xa5a112c22506ef 0x9fc05c42978dce 0x1fc358834b087b) (w 0xac40a2820b0afe 0x1e403f8384828b 0xbb4158828f0526 0x199423c8296894f))) (q (q (w 0x13dc27c89ba852f 0x13fe10c831288f3 0x15fa0c0c0e70301 0x9b43e343db87b6) (w 0x10242bf4501836a 0x3840d144098562 0x2a3a281c40901ce 0x5fc18884d105ce)) (q (w 0x20ec5d28cdc8623 0x1e40bf450b90a2 0x41c0bc82368a27 0x31842488411075a) (w 0x43c08a8771096e 0x1efc0f641158706 0x1cf20f6c86b10b2 0x132c3f9451f8042)))))))) (q (q (q (q (q (q (q (w 0x152a265c83d108a 0xb9c1dc86dd0506 0x14921dcc0370106 0x162298c2190a82) (w 0xacc18685251116 0xcac2fb86e30dfa 0x14fe1f189330652 0x86610c824d0a49)) (q (w 0x14fc0ff81f70071 0x93627484e10aba 0x16400a804702c9 0xc3c186857f02fe) (w 0x71437e82b30572 0x17f4194832b0bee 0x11e1f1893304ee 0x151215cc393057d))) (q (q (w 0x1cc4d9427d84fa 0x127c1f4407387fe 0xe12187c2770d4e 0xbb403c8293051e) (w 0x92e1258544870b 0x9ee27d84f904f5 0xdca08ac1150b5d 0x12b21c9c64109a2)) (q (w 0x10d40bc86ad078e 0x10941b184a70a06 0x48409287b1107a 0x83a183c3a9060e) (w 0xa4c10843a98512 0x202401388188423 0x84617d82108527 0x1020c0c07f0301)))) (q (q (q (w 0x20243f68181012e 0x17f440687a91022 0xbe4188409784ee 0x8840c086db0106) (w 0x199441e87f31092 0x190413b85fd0416 0x130402043e9805a 0x25c1f4812502e2)) (q (w 0x17f44a9851d0066 0x1bfc020417184ee 0x20543f685a900e6 0x1ac440687a91012) (w 0x9dc34285fd0416 0xe14183817e87d3 0x320c3f988450302 0x17f426587b1107a))) (q (q (w 0x2e24067430784ee 0x3374254846101c6 0x54020882d0836 0xc1c22b84e5024a) (w 0x1a9c499817107d2 0x14740b9827707c6 0x135402040cf8022 0x9dc35385fd024a)) (q (w 0x107c0b540e3812e 0x86430f85990082 0xbb415a84e902ae 0x1ec441e87f31086) (w 0x233404b80e31082 0x131436983e31266 0x10204bc011019e 0x20ec3fa845701d6))))) (q (q (q (q (w 0x3a04bc0971016 0x304c4ad823904a2 0x246c02d81d0801f 0x2e424a40cf864e) (w 0x1a1404c82b081c7 0x2184071417184ee 0x5fc0b880e90696 0x9dc2fe83c70562)) (q (w 0x5441fc81ea82e3 0x5cc43080cd01c6 0x9dc34a83830d0e 0x11e41d281ea819b) (w 0x1b9c35880cd07fe 0x38a066c3830416 0x334197827f04f6 0x5c403f80790346))) (q (q (w 0x1c1c35883830d0e 0x33613b86950416 0x38e2a681990321 0x13a412682190139) (w 0x19b41fc83a482e3 0x41c03c83690346 0x1bfc0c084630d0e 0x12bc1c180eb148e)) (q (w 0x20343d488110fda 0x17f410586b102e6 0xaca0c8c2770d2a 0xbe437e80d709ea) (w 0x276c204811d03f2 0xad407586ff0452 0x24cc46682770bfa 0x2d6c1af40d787c6)))) (q (q (q (w 0x1fec3fe88eb0706 0x11c415080e301ae 0x16e41f186c305ae 0x113407483b88333) (w 0x1ff447583f3078e 0x35c2a2800f13da 0x1040c882d70332 0xf8c36185690b72)) (q (w 0x25c4a984c50da6 0x88443b419982e6 0x2c0c43841d190ba 0xcbc13d814483d7) (w 0x82c38380eb01ae 0xd2c28981a281af 0x51405c868701d2 0x200c257838304fe))) (q (q (w 0xb5c06b87fb0fee 0x17f410586b102e6 0xf8c36182770d2a 0x3a60cc80410322) (w 0x51611481b501ad 0x174a0b8c1710809 0x166c20889e50fd6 0x3320ccc5950b32)) (q (w 0x6440a287fb0f4a 0x11d41f188cd0082 0x1f3a066c0e9012e 0x6dc0dd87c317f2) (w 0x64625b8bde828b 0x30a2098c13110a1 0x10cc21141f98822 0x123a128c5990b2a)))))) (q (q (q (q (q (w 0x13a42cc8411116e 0x24cc10586b1056a 0xeb41d1427b87c6 0x11412282248543) (w 0x14c25e80e1036e 0x3ac1f24225802a 0xc1e112817e85db 0xbb601a82ed0b5d)) (q (w 0x4ea1a5c11b005d 0xadc156834b0712 0x168417a858d0a22 0x20443d4880d03ca) (w 0x1b0c46688130fda 0x59447d434b87c6 0x11dc1ea80490486 0x5e607080e702f2))) (q (q (w 0x1e40bf804b14d9 0x20440fd880880f3 0xe2620d89a0870b 0x26cc1c184791195) (w 0xe96231846107fe 0x10c21dcc8c30525 0x1c0c4d080ed01ca 0xa4c40c838507fa)) (q (w 0x106c5c482770d2a 0x9a149c3e31266 0xef444d43e58802 0x19b20a4c0090292) (w 0x10462a84630032 0x24840ab8a450b32 0x1e6c15a85e51366 0x1e4c3c087890f2e)))) (q (q (q (w 0x24cc13b86b50d0a 0xef626286d307c6 0x28dc1da801909ad 0x31544d9846305aa) (w 0x16a446183831106 0x1a144068811102a 0x1b0c16b82770d6a 0xa0409f43e987c6)) (q (w 0x21ec18b877a87f3 0xd8c4d988c31906 0x9dc35a86a7164a 0x82c383802d0bfe) (w 0x1026255842c862f 0x162211c4eb0b31 0x24cc2cc84111726 0x10040f7442d87c6))) (q (q (w 0x7be40c87270ed2 0x2b1222bc2b50331 0x2c442a28161161e 0x123e29b853288e3) (w 0x1512119c2330a89 0xa7c2a2427984f2 0x8f6131823c853f 0x1512153c263054d)) (q (w 0x2342a242318462 0x125656a8544811b 0x292a253cad30a89 0x2c3c2a244ab84c6) (w 0x12be5a38544895b 0x1512260cb3f0a89 0x2dac2a244cb9662 0xede1db854489af))))) (q (q (q (q (w 0x1512272cbd30a89 0x98c11c4503972a 0x70613181c08473 0x1512007c263001d) (w 0x98c4cf4235846a 0x14ce5f685448a27 0x15122a1cb630a89 0x2a9c2a2400b8016)) (q (w 0xf3e1e785448a93 0x1512011c2630045 0x2dec2a243e187c2 0x8ae11585448a97) (w 0x151207ec0fd0a89 0x13c2a2438d871a 0x153e13185c2809f 0x15122a9c69f0a89))) (q (q (w 0x27c2a245558aaa 0x137e13184de813f 0x15120eac1d50a89 0x7c42a244398872) (w 0x155e5b2854483e3 0x15121ccc3990a89 0xa42a243df87be 0x156664685448053)) (q (w 0x1512081c1030a89 0x3742a2404d809a 0x23e047854481bb 0x15122afc6ed0a89) (w 0x98c05442038406 0x98e21b85448153 0x1512045c08b0a89 0x5842a24437961a)))) (q (q (q (w 0x2c4450686b682c3 0x155c3d5454598a6 0x10fa2b3c4ad17d6 0x127c4a0456b826e) (w 0x15be1b581c4893f 0x15740ed828104f9 0x15de016865515c2 0x954195850f06cd)) (q (w 0xd9e106848503b2 0x2fac2bdc08f0929 0x29421c84ad0bde 0x3b40b24581835e) (w 0x162e44481328b13 0x1edc2c9cbeb0349 0x202a2cbc4ad0872 0x128a2cdc789019a))) (q (q (w 0xb540fd44a3819a 0x17944d983a50b4b 0x1e443cb879b188e 0x4c25187810f26) (w 0x82c37386b10a3a 0x128e13b86950d0a 0x45425045ad8022 0x16bc0cf80eb08ce)) (q (w 0x14dc25d8254822b 0xeb429a852d0426 0x4543c88c471106 0x235c20985af12a6) (w 0x1a1410586e7098a 0x16b4224819304ee 0x36426b41158022 0x9f439381db05e6))))))) (q (q (q (q (q (q (w 0x19542ae8281052a 0x16944d94255805a 0x20542d484a51186 0x1ac43d4880d1022) (w 0x9dc34a86850416 0x2b844bb809884fb 0xb432a855d1732 0xefa04cc2770d0a)) (q (w 0x156476818900aa 0x132c03684030d6d 0x12b402a80f1092a 0x1144172850880ab) (w 0x19fc212845f08a6 0x1b0c06c82e909ae 0xe92172c2f707c6 0x1b9c35882e503f6))) (q (q (w 0x9dc34a86850416 0x83414b42e58bca 0x147423c82e505ae 0xb42ff820b0dce) (w 0x26415a83e30d86 0x1d6204cc0110026 0x2954366869d095a 0x147413e80990146)) (q (w 0x1a540098011009a 0x1543a8409984ee 0x9f602680b70412 0x1d4424280551229) (w 0x214c13e82fd041a 0x17fc04c880b1096 0x82c01686650caa 0x444a9804d0a3a)))) (q (q (q (w 0x69204cc1150026 0x28c078805509ae 0x2e6202ac4ad0af6 0x2940c1881d05fa) (w 0x134016865500aa 0x454009801112a6 0x3b41b240558132 0x228417a8889036e)) (q (w 0x456186809983ca 0xf5445080450475 0x18920c1c7a91022 0xad419580990f7e) (w 0x8441ee82cd0306 0x82c332828913fa 0x24cc01686550c82 0xb54009409987c6))) (q (q (w 0x13ec27a85948477 0x13dc307885884fb 0x1b0c2dc80130132 0x3b416042d587c6) (w 0x4c174c88905cb 0x2b8417a80f50ac6 0x21b440a8c910876 0x190416a87c710c2)) (q (w 0x1474008802d0caa 0x79403542d580aa 0xdda035c5af0892 0x6dc1228227015e) (w 0xbbc1798045002a 0x7941ea88a115c2 0xca40ee862485ef 0x1efc15a832b15c2))))) (q (q (q (q (w 0xa240e382f71022 0xc4c10a8624861b 0xa2417b81c686cb 0x26c42478882838f) (w 0xb942f842f79016 0x222410a827d05ea 0xbec17c82f7056a 0x1140db8213038e)) (q (w 0x14740f283d51142 0xd92172c28912a6 0xc341ab82fb05f2 0x20443df8859056a) (w 0x16bc2dc851d05ca 0xbde2c58ae085cb 0x1f1c43088151922 0x82c373866505ca))) (q (q (w 0xb42ff86550c82 0xf8c49982770d0a 0x4416a85af00aa 0xa54046872680ab) (w 0x4a12ac55d04aa 0xbe40c140998132 0x41414489fd0422 0x82c332880d102a)) (q (w 0xb020c1c02d0c82 0xf5444482f5002a 0x85431285f103ca 0xbe418a8313036e) (w 0xa24186835705f6 0xb5615a827d0b5e 0xbf43a584710771 0x202c40a859b04aa)))) (q (q (q (w 0xb9c183425580aa 0x92419480e70be2 0x188431a855d003e 0xf8c499827d005a) (w 0xe94009401f856a 0xa54046873c85cb 0x10d41b3855d0aee 0x21ec1ff85e51366)) (q (w 0x9f4110885710e2 0x1ac437385ff1266 0x1474105802d07c6 0x128c12a82b500aa) (w 0x1e6c0aa879e84ab 0x60c02a8351019a 0x262173c51d04aa 0xf8c499827d02aa))) (q (q (w 0x12740964155856a 0x282405684690812 0xa0c14282f90c1a 0xbd413f856300a6) (w 0xcbc52d86db01ea 0x21ec3e3886d1922 0x9f4173817302aa 0x1c1c32086551266)) (q (w 0xf8c15a86650d62 0xd440c1820b005a 0x5ce02a851d04aa 0x26842348213091d) (w 0x4943c886591606 0x16bc38d841b01fe 0x21fa07fc2b50796 0x14dc12f8469092e)))))) (q (q (q (q (q (w 0x84c087852f04ba 0xf2c1978b0300a6 0x254c02a8413056a 0x2384299412582e6) (w 0x21c0d884ad0e4e 0x29a20c1c80b103a 0x110c3bf88df011a 0x3c40474255895a)) (q (w 0x43c0f8818904bb 0xcbc58180530426 0x6bc05284ad04aa 0x6aa12ac2b50352) (w 0x14cc0c4818b04ba 0xcbc029810f04bb 0x1340c1825510ae 0x9560b98055024a))) (q (q (w 0x26c43d1850f0611 0xbec17c88c30c1e 0x204440c8815038e 0x15428e87a91016) (w 0x1ac433281730b5e 0x1954320820b0dce 0x9541f186c3005a 0x199416a887a84bf)) (q (w 0x17fc32a86410416 0xb9e1f18933005a 0xb0435f841f0845 0x7940f185f70be2) (w 0xb1c17a82fb05f2 0x6dc10a810f139a 0xcbc5818053062a 0x97c15a827d05ce)))) (q (q (q (w 0x19542ff8933024a 0x16bc12a802d07c6 0x15602a851d02e6 0x30cc61f82250afd) (w 0x24cc13e82210f3e 0xad401683e30c42 0x3b418a82c0824b 0x5ce07a82f51112)) (q (w 0x19a02ac0550021 0x222407682c10436 0x2b8417a80f50026 0x1f3c438884903ca) (w 0x9f401686550c82 0x19e1f18933056a 0x228416682fb0229 0x195432084850aba))) (q (q (w 0x3fc2094115805a 0x2022112c95301ff 0x95640588190712 0x3a640580e90f11) (w 0x72419385a7097d 0x84c6428313053e 0x290c2a6895b02ba 0x1f3c06b88568393)) (q (w 0x72400982210f3e 0xf8c2ff893304fa 0xad44a9851d005a 0xa6206bc05501d2) (w 0x11a411b83ef02ee 0x14bc29a8537075a 0xcbc58180530426 0x38c13b83cb0d0a))))) (q (q (q (q (w 0x66c1c182b508da 0x35c2d784490826 0x3a206bc95300aa 0x35c019851d024a) (w 0xcc07f805512a6 0x35e4a9805501ae 0x5741d68cdb15dd 0x38e521854d1176)) (q (w 0x3fe47684d703dd 0x3fc07980f10f55 0x1a5434e874b01c6 0x20441c182770d0a) (w 0x4c02689531016 0x1d72071c05501ae 0x2d8439e869d0872 0x88442b88710042))) (q (q (w 0x1a5449981c904fa 0xb413b83e30bfe 0xad400989530a3a 0x8606b805501c6) (w 0x38e40482930025 0x84019880d1016 0x17da07fc05512a6 0xd74570832b03c2)) (q (w 0x19941d382fd0afa 0x9f401686550416 0x49615a83e31266 0x4943ae84390a3d) (w 0x1f3c42b88711092 0xf8c499827d0442 0x2fac35b4177856a 0x5dc07f41c9895a)))) (q (q (q (w 0x254c28e80210066 0x2da010c0d700aa 0x16042cb80a505fa 0x842d7802d0caa) (w 0x4402a80d7009a 0x4b400086108043 0xdfc18a80e501da 0x13601685ff058e)) (q (w 0x158c07a82e905e9 0x1e5c3cf81e50db6 0x190410586650f02 0x4c276802d0caa) (w 0xad413e8055001e 0x254c1f1893301d2 0x28205bc02100aa 0xa0444a855d08c2))) (q (q (w 0xfdc1fe85870cda 0xfbc040807b0a1a 0xe0c11b860f04fe 0x1ea440688111032) (w 0x1a1410586b10ad2 0xf8c36182770d2a 0x222415180f48143 0x21c40f2823715c2)) (q (w 0x162417a40d78f9e 0x86c1328a951112 0x2c0c52d82f9036e 0xad413e80d70db6) (w 0x1954320820b0cca 0x3fe1f18933005a 0xeb407f80a11015 0x3c0098149022e))))))))) (q (q (q (q (q (q (q (q (w 0x2dc010805512a6 0x2de40680e28143 0x594071c0ed0025 0x14c54a82f5015a) (w 0xbe40db821b04ca 0x1b6c581832f14b6 0x2dc15a806704fa 0xb432a820b0cca)) (q (w 0xdaa05bc3e31266 0xbe40298a9501c6 0x1b6c1978a5b05ea 0x215c41d8aeb056a) (w 0x2dc40587b51096 0x195410586650142 0x1544a9800f005a 0x1b453440a18042))) (q (q (w 0x1f7c1d687ab07ea 0x5241c18137022e 0x104c40880870e4e 0x2222043c5af12a6) (w 0x11243c0813303ca 0xb42ff865500d6 0x24cc15a827d0b5e 0x9ac1f8406b87c6)) (q (w 0x273423482f509b2 0x14c297810f0a6e 0x35c581832f0426 0x1ac0a48117075a) (w 0x190404382b504fa 0x9dc342802d0caa 0x6c42d783e31266 0x3c0d780a5033e)))) (q (q (q (w 0x28402a802112a6 0x394095849a80d7 0xe1424e83b301da 0x1ea4404881904aa) (w 0x78c2b7893a810f 0x2e6417a82fb05f2 0x854029810f139a 0x19c581832f036e)) (q (w 0x8944168087056a 0x19540d4819f00d6 0x24cc13b8695005a 0x3c05085af07c6) (w 0x15602a802112a6 0x1ed44258aeb05ed 0x2842d780551016 0x8401685ff0caa))) (q (q (w 0x15619f88108043 0x10a010c0210021 0xcac19481f7036a 0x1954270855d15c2) (w 0xf8c499827d005a 0x43c2994043856a 0x12b45f588de80cf 0x9ac1bd406b8aae)) (q (w 0x43c1bf84bd06b2 0x2b8413e81b50312 0x195449980d901ca 0x16bc01683e3058e) (w 0x2cc2774087856a 0xcbc33486550bfe 0x2ce209859a8143 0x98a05bc1830825))))) (q (q (q (q (w 0xdc406d40d781d6 0x35e01080d681b7 0x843c883bd0f31 0x226c02e8cfc81c7) (w 0x1b408781db0012 0xac437f822901ae 0x2cc15a80e301d6 0xb432a86210026)) (q (w 0x2cc04b80e28167 0x5ac0908466812f 0x19540758229036a 0x2ce15a85af005a) (w 0xcbc04d835b0099 0x167c059879b0f02 0x307c26286d30a62 0x166420f827d0b2a))) (q (q (w 0xad41f1893309d2 0x6440cc409b8b5e 0x307c38d809b0796 0x2f7c27482b502a2) (w 0x16bc63d8449016e 0x841f18933012e 0x204c1f48012812f 0x115a04dc80b0042)) (q (w 0x1bba06bc3e31266 0x2144439886b05ca 0x1a1410586e70d62 0x2e62071c47504ee) (w 0x4c159845105a2 0xf141cb81fd0df6 0x10cc24b836301f6 0x19542cc859501ae)))) (q (q (q (w 0x9f426286d3005a 0x16e41f18933056a 0x1d542a2873481ff 0x10c14b82fd052a) (w 0x3fc0dd84e910da 0xbe42c840ff8416 0x12dc23d8209040a 0x1ed4429860701ae)) (q (w 0x82c33280e301fe 0xf8c49982b504fa 0x25c04d85b90042 0xa3c194840681af) (w 0x13840da81e90162 0x19545708b990aba 0x24cc15a827d005a 0x82c332821107c6))) (q (q (w 0x12b45f586f681c7 0xdb43ab87790aae 0x21cc4358843024a 0xad413e88510f86) (w 0x1bea07fc3e31266 0x4c159846303fa 0x55c52280e305f2 0x165421986ef1366)) (q (w 0x82c35884e90b32 0xad413e84c50da6 0xae2071c3e31266 0x2904245803d0932) (w 0x210417c83ff1366 0x1efc021829b052e 0x9f410586b101c6 0x3fc1f18933056a)))))) (q (q (q (q (q (w 0x1f1c0b8886c81c7 0x9f426286d30d86 0x45e1f18933056a 0x213c41d86a10025) (w 0x35c07f811701c6 0x841f189330b72 0x35e04d82b5012e 0x38e087813708b1)) (q (w 0x3fe2cc83ad03f1 0xbe4508828f0735 0x10c14d8871052e 0x82c373814504f6) (w 0xe5c037411783a2 0x308432282c10722 0x17c42fb8433016a 0x55c02982f905f6))) (q (q (w 0x86413f85990b2a 0x1014274832f0db6 0x45c3e3886d10f6 0x1a1410586b10cca) (w 0x9f426286d304ee 0x38c0e883e31266 0x8406b82b5012e 0x3fc234406f8136)) (q (w 0x2a0c42b8607121a 0xf8c49980e300de 0x25c01084c50da6 0x1be06b809b056a) (w 0xc5c092806b0eb9 0x840e888711092 0x2c24033805280d7 0x1ac16e832f02de)))) (q (q (q (w 0x25c10586e7028a 0x8406b806f03a2 0x8403784b30136 0x35c03781d10af2) (w 0x8426286d30136 0x43c06c846680cf 0x23c21f818d00d7 0x62a037c161160e)) (q (w 0x103a035c18d00d6 0x1ac036808d0cfe 0x2dc03782770d0a 0x19e010809700ce) (w 0x16aa037c0c910d9 0x6409d8627056e 0xbe4279826d048a 0x4140f285110dca))) (q (q (w 0x239c2d08813102a 0x19943d4880d1022 0x1b0c01686410416 0x19c01083e31266) (w 0x9f404c88728033 0x19c00c8933056a 0x2b8204bc02107c6 0xe840f288ef06aa)) (q (w 0x307449d4099856a 0x7140f1853706d6 0xf74108826d0b1e 0x264436891b0512) (w 0x140419383290656 0x25c10e85c50742 0x199400c82b504fa 0x1954320820b0dce))))) (q (q (q (q (w 0x19c1f18933005a 0xb2c1b040198b72 0x9b422a813b0b32 0x254428880ed01ca) (w 0x204c40a834b03ca 0x203440888e70b42 0x24cc361802d0c82 0x25e033802107c6)) (q (w 0x82c33282d510e5 0xb42ff86550c82 0x19c01083e31266 0x642d780970b72) (w 0x43c4e688b08137 0x8742e28099082a 0x642d780970136 0x19c01686550c82))) (q (q (w 0x269c1f684f28033 0x205440c81e512a2 0x190440888e71026 0x1b4c1f186c3005a) (w 0x640338021098a 0x840aa8872812f 0x7aa04dc09700ce 0x2d615a821d0132)) (q (w 0xcbc0f281730b5d 0x21dc435809b0142 0xad413e80b50f86 0x24cc0338019012e) (w 0xf8c32086550bfe 0x6aa00cc021005a 0x1ac046808f0b26 0x1402035c18300cf)))) (q (q (q (w 0xcec2c7408d836e 0x10a463040978a72 0x64008405b80b6 0x76c140855e8033) (w 0x15647380548137 0x21e01085af010e 0xaf2064c59b0021 0xbbc0fa80d7855a)) (q (w 0x157c1db81db03e6 0x13842ae82810492 0x1ea401d85b90042 0xb432a8019101a) (w 0x159c3a582fd0022 0x1452064c1510192 0x2d2c0fa83951492 0xedc0ed81f30b1a))) (q (q (w 0xce419a82810abe 0xec2b484e10aba 0x2044409880d0f52 0x8400883e30d86) (w 0xa3439340e38032 0x1d2c19c8439090a 0x166c07182fd013a 0x1b0c499801111ce)) (q (w 0x15a4010881107c6 0x6440687a90b72 0x35a064c0c90ed2 0x15741778249050a) (w 0x35e016865509c2 0x38e10b82831141 0x157406b833501ed 0x15a4473809d09c2))))))) (q (q (q (q (q (q (w 0x20343d485b90032 0xf8c49986c303ca 0x2044016864101c6 0x32400880211026) (w 0x93400f88508193 0x2b8402181b503c2 0x1314369802d0caa 0xf8c49982b504fa)) (q (w 0x3540668850803f 0x3fe01080190076 0x11c082c4ff0139 0x1b0c01685ff09d2) (w 0xf8c49982b504fa 0x334427404785f6 0x45e00c803b01aa 0x6d437c86730555))) (q (q (w 0x45c27480470566 0x7c17c82fb01fe 0x16e42b4802101aa 0xf8c49986c30076) (w 0x7e06482b50032 0x84570809b0ab9 0x6401686550076 0x4c64c81f0808f)) (q (w 0x155c256823f0802 0x2c1421c87790e6e 0x2144435820d0eae 0xb42ff803b0042) (w 0xad413e82770d0a 0xbf400c83e31266 0x13a429f81048137 0x1b4c361802d0bfe)))) (q (q (q (w 0x24cc15a827d098a 0x72207fc2fb07c6 0x3b417a41058aae 0x17c40ed82c11062) (w 0xa0414681190abe 0x246c102896d062a 0x10e439a81050eee 0x15a401080ff0eaa)) (q (w 0x17fc32a803b0b72 0x24cc15a827d005a 0xbf417c801907c6 0xbd2082c04705f6) (w 0x2e243df835f01f2 0x11c04d8105036a 0xb432a82b5003e 0x4406483e31266))) (q (q (w 0x2b9c1b783c0803f 0x35442089b5019e 0x2a5425e831106d6 0x1ddc194826504d2) (w 0x7940f180d90e6a 0x1324270855d036a 0xec5708b99085e 0x1884320820b0cca)) (q (w 0xad413e802d0caa 0x6400f83e31266 0x4a023c0210192 0xb432a81e50452) (w 0x1efc4a1853e8137 0x484170832b03c6 0x87427183a1023a 0x1954320809b10d6))))) (q (q (q (q (w 0x9f426286d3005a 0x26e1f18933056a 0x45416083550629 0x3d400980ed1112) (w 0x79404c82f50f86 0xb42ff86550c82 0xf8c49982b504fa 0x3c402d88408133)) (q (w 0x1b400b818706d6 0x246c0e288b3075e 0x43c193832b06aa 0x1d5410e84e30742) (w 0x35404c886b0f7e 0xbe417e82fb0136 0x8415a827d008e 0x190401d85b90ad2))) (q (q (w 0x3241f18933005a 0x7e008801f0032 0x204404380e30139 0x203405b841311ce) (w 0x16e400c85690f52 0xb432080210262 0x7c1f189330d86 0x3540438066808f)) (q (w 0x195400c803b13b6 0x16bc1f186c3005a 0x16e02382b5003e 0x19c0db80ff0891) (w 0x16c1ab83a10626 0xb42ff8047056a 0x4c42dc80190ad2 0x7e008801f0042)))) (q (q (q (w 0x1612023c0e90031 0x15d429b85c10666 0xa0447c838d0426 0x1ac433282910aba) (w 0x159c0f7405b8416 0x16c17e874b0872 0x202c4088819008e 0x64010801f1026)) (q (w 0x1f3c07f8870808f 0x84c47c838c80cf 0x19c52d8b030502 0x10c3e7824c80cf) (w 0x1b4c10586650db6 0x24cc15a827d098a 0xad40e8806707c6 0x7c00c8569008e))) (q (q (w 0xcdc07b40438042 0x82c33282910aba 0x2352023c3e30d86 0x11c17c806785f6) (w 0x204440c81e501c6 0x1ea4406881311ce 0xb432080190ad2 0x8400f83e30d86)) (q (w 0x21ac04c80a08033 0x10c00c80b510ee 0x7c01686410caa 0x15405b40198042) (w 0xf8c36180190b5e 0x184c09640438042 0x1341af80530ac2 0x55c1c1832f0166)))))) (q (q (q (q (q (w 0x16542cc841f05ae 0x13a435081510a62 0x1ac1e5844917be 0x1b0c00c81310b5e) (w 0x131436983e31266 0x10c15a8021003e 0x190432a8043016a 0x64098801f005a)) (q (w 0x36a00cc0110042 0xb3404b401f86ea 0x1e1c06687f48043 0xf82021c0110032) (w 0x14e021804d8032 0x80419583d108d5 0x82c2308463059a 0x2441ee89fd03b2))) (q (q (w 0x1ffc4e882890082 0x643f687a50fee 0x14e00c87f500a6 0x14a02ac1fb0f65) (w 0xd2029c019006a 0xa0c17f406b8032 0x10a043ca5b0db6 0x1d52021c019006a)) (q (w 0x9da048c74f03f6 0x13402140978ca2 0x1c942378188809b 0xb3c3fa80410986) (w 0xc0c34187fb0086 0x121204cc04d0032 0x14fc29483c904c2 0x23ac3fe896f089a)))) (q (q (q (w 0xd740438803001e 0x1b5c04c87490602 0x82c18186650d62 0x1fb4035856912a6) (w 0x14c3fa87f70f4a 0x10a04cc04d0032 0x2f040f6409b941a 0xcac40184970986)) (q (w 0x190434182cd064e 0x10bc2428a5b06c6 0x1004020802d0606 0x1ac04d8725050e) (w 0x6402987f50fda 0x15aa04dc099009a 0x1844a9839f0472 0x1ac404387251006))) (q (q (w 0x82c18081ad0cca 0x26c3a4804108ca 0x1fd404c8003000a 0x643f687a50fee) (w 0x134021805300d6 0x118c230834e8083 0x200c395827f0812 0x14c2b4851d001e)) (q (w 0xa0c10587070d62 0xd43f6832d090a 0x24d4282400f8032 0x23ac3fe896f0a4a) (w 0x14c3f88383001e 0x1b5c36287fb12a6 0xcb424282810606 0x1d9c00c80350fda))))) (q (q (q (q (w 0x1fd400c804d0082 0x21c2007c0110032 0xc2c00740198a3e 0x294c24482528083) (w 0x31c0314043801e 0x10e00780430186 0x1b40de84af0015 0x8cc1f783f50cfe)) (q (w 0x22c40be400b801e 0x19f400583831632 0xa043c186650c2e 0xd0c2a9810f029a) (w 0x10c18f8325064e 0x2a7c1d68bdf0026 0xe6411a85350456 0x3c11989530a96))) (q (q (w 0x213c54185748017 0x46c02f87768087 0x28bc18c86f4809b 0x123408784110afe) (w 0x10d402c83ad0922 0x26cc03c84e9092e 0x200c3e788710bca 0xb4310820b0d62)) (q (w 0xf8c49983030d06 0x2c8a026c04d00a7 0x2a6c19284a7027a 0xbe45d64061801e) (w 0x2e408885f7002e 0x14f437f8a4707b6 0x21643bb88b10a76 0xe8c293844b0ff6)))) (q (q (q (w 0x1b5c01686550c42 0x226a00bc0130606 0x3c05d886d0542 0x1e5c08d879e80c7) (w 0x10c428406b8f36 0x1e61a1800e8087 0x3a043c341001d 0x8cc0074099845e)) (q (w 0x2860a7800e8137 0x3a059c14d001d 0x52c00740b58282 0x2ee0a3800e816f) (w 0x3a061c135001d 0xc7c00740c98286 0x33e191800e819b 0x3a06dc321001d))) (q (q (w 0xc9400740e98692 0x3de020822681eb 0x3a07cc0410445 0xc6c00740ff8462) (w 0x456484800e820b 0x3a08bc90b001d 0x247c00741199352 0x4863d7800e823b)) (q (w 0x3a092c95d001d 0x12ac007412b894e 0x4ce020834c825b 0x3a09ac041164d) (w 0x10415d41378982 0x5061ce800e827b 0x3a0a1ca9f001d 0x10433d4145963a)))))))) (q (q (q (q (q (q (w 0x5260208bda828f 0x3a0a5c4e5001d 0x140c007414d9736 0x4be020812e829f) (w 0x3a0aac5e3001d 0x1b5400741578382 0x596491800e82c3 0x3a0b5c513001d)) (q (w 0x33a4007416f970a 0x5ce49f800e82e3 0x3a0bbc549001d 0x2534007417d879e) (w 0x8e011800e8307 0x3a07ec0fd001d 0x153c007404f809e 0x2fe05f800e830f))) (q (q (w 0x3a0c6c565001d 0x1b040074191952e 0x6a6529800e8333 0x3a0d5c6d9001d) (w 0x27c00741ad8d4a 0x6d61ef800e813f 0x3a015c02b001d 0x317400741b79536)) (q (w 0x6f6327800e8377 0x4020e0c559001d 0x40c00741018082 0x37606e800e8207) (w 0x3a0e2c203001d 0x24bc00741398272 0x74612b800e8393 0xf4a0ebc1d7001d)))) (q (q (q (w 0x22f400741d98082 0x76e0208368801f 0x35a0bcc04102f1 0xb7c41940418082) (w 0x21cc3e1879910d6 0x82c358847510a2 0x9dc34a83030d06 0x12dc02b40d78016)) (q (w 0x1c1202bc0e90392 0x13a402c83ad116e 0x786109820b0d62 0x26cc24b89af002d) (w 0x19940f087fb0422 0x35c109820b0d62 0x5e02b800b003e 0xeb42ec81050921))) (q (q (w 0x15d424b80590a6e 0x5c3cb89b309d2 0x35c109820b0d62 0x4c50e8062802f) (w 0xb431087ff0f36 0x6c22e401f8426 0x1bfc0758383021e 0x1fd43c8884f0026)) (q (w 0xb4310801f002e 0x3fc00582770d2a 0x125c0b7401781ae 0x14e429389b3075a) (w 0x82c358804d00a6 0xe2a00dc3030dae 0x125c15b8363025e 0x54405a816f085a))))) (q (q (q (q (w 0xb4310818108ea 0x7e02c83b5075a 0x2a340ce82fb0c89 0x1dec5b38653134a) (w 0x1bc2ba8541003e 0x1f1c430886d10f6 0x1c1c332801b0ffe 0x5c021806b0416)) (q (w 0x5e109800b01ae 0x46c1d681c90795 0x4c45ef84490746 0x2c10980170326) (w 0x118c23082ae802f 0x82c35884a91162 0x1a5418186c50d06 0x121200fc57f04ee))) (q (q (w 0x1662021c243048a 0x38405780b111d6 0x1140218132809b 0x11d400f801280a7) (w 0x50c5ef8061021e 0x18840a987f4803f 0x54c3ff4057805a 0xb43108057003e)) (q (w 0x50c5ef8061021e 0xc9c257810c803f 0x125c08e8173000e 0x1e6c3c886af1366) (w 0x18405080b3003e 0x1ac40a181ad17be 0x17c3bc40078416 0x14c00d401f90ee)))) (q (q (q (w 0x2d40038057003e 0xb4310817f002a 0x184087857f009a 0x1dea00ac3e31266) (w 0x2184429887b014e 0x139c3c8401b8f8e 0x43c05a801b002a 0x2c00b800700c2)) (q (w 0x2d4274802a802b 0x4c45ef84490796 0x5c00380150326 0x82c18187070dae) (w 0xd4a003c0110016 0x12c40da400b82ce 0x9e4103800b0372 0x31c0ea800d024a))) (q (q (w 0x5dc0d481b70126 0x19a43c1400b83a2 0x2e005817c802b 0x26c5ef80b50296) (w 0x2a00bc0070206 0x221c0eb400b8136 0x168c22d8b190f06 0x16dc22f806502da)) (q (w 0x5408c81450d2e 0x26c009832706a6 0x6600c8856802b 0x117c0b685a30905) (w 0x5c40668ac30b6e 0x2cc0a78281002a 0x3f4014800b016a 0x26c5ff85cb002e)))))) (q (q (q (q (w 0x444a980130206 0x29c3af400b800e 0x2bec42b40158f3e 0x2aac1eb8a66802f) (w 0xa7c28c8c650b06 0x3606d814d001a 0x145c12586f102b5 0x1447c804f0a86)) (q (w 0x2c8c0638427001a 0x36081812b087e 0x31c06d832709b6 0x1c0958b23087e) (w 0xcf4045401f8016 0x22c43fe87a70706 0x1884116857f0dfe 0x35400a4029805a))) (q (q (w 0xa43c087930f22 0x43c05a80a10166 0x440098103003e 0x3200ac00b000e) (w 0x2f7c0cd80b508da 0x1e003800b002a 0x4da005c3ab0ff5 0x4ac09b400d92aa)) (q (w 0x2102006c953001a 0x1ffa00ac845055e 0x2e24039886d0972 0x118c23080150836) (w 0x4c41684a909aa 0x1a5435386c51266 0xf8c31086b10d0a 0xb410582770606)))) (q (w 0x3e200ac011001a 0x18cc0bd80450086 0xb8c34286d718d2 0xd8c13b83030022) (w 0x311c3cc878f084a 0x3400a87930f2e 0x15800e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,14698135598),(5,13356424557313581826090),(6,15772368942),(7,139100167577754),(8,114),(9,86),(10,1080950778497450016),(11,138548934869053),(12,138548129792032),(13,9298239962829606354970),(16,7464236253309738527827062205841442),(17,1053945678844493871),(19,563003285842821152),(22,432),(23,20605366676720917908702815054700265506),(24,183632065593358),(25,1139543212648317146),(26,442401),(27,25840670990362),(28,517972787999858726),(29,139104395567159),(30,58829979648070),(31,12765664863547799822362),(32,20605366659375550820011961340053946396),(35,170159794741746027358635914324319280578592),(38,13651644520081872052243),(40,104580717454739866206519322),(42,6937123870436884031633703570169878),(44,58830449360938),(45,343044673596072358786630436827749192941600),(48,1053962720737706030),(51,487302960712060675306537977972070140919842),(52,7564011833272860573841),(55,1080992561147805795),(56,517967839459205205),(58,166029410254865),(60,16980091061),(67,12685058205),(70,166042362306595),(71,716152614697680929),(72,103371201042077302919462934),(74,648596970684858415),(75,981847946591658006),(76,15772000427),(77,15771983918),(78,4126125166682962754164105734556009662746296354),(79,711648458804830238),(81,131952066846832),(82,10200817688),(83,37782621648639761320222746),(84,1080925486978555926),(90,14698127515),(91,14698143899),(92,15052993577442018517068),(93,10671579275),(94,1080943081849282607),(95,12617703571),(97,10671595675),(98,258938448018291339841239269359849060228734932324859910),(100,10671579283),(101,19109680920556404512414883975111368730),(103,12617859226),(105,12618554814705426956343),(106,1139543208419901470),(109,12617924762),(110,10671448110),(113,11142315362309238022189),(116,16980091037),(119,14942074387581001416719),(122,11946770586),(123,1342130966025822218),(125,53332488683552),(128,1342132619454013450),(129,16174653486),(130,12684976283),(131,47834259308566),(132,13356496671533005455402),(133,481941791085092944),(136,15089589791726120427526),(137,886458763679773548573985464342),(138,10671562899),(139,87421577379930),(140,16443154602),(142,16980345013),(144,120407194779790),(147,3691241495),(148,1085496717980836020),(150,9335106441476708581423),(152,15704342561),(154,87421577379936),(156,12147990675),(157,264949393471234821048244518918),(158,168229104672791),(159,79168058810410),(160,16980476085),(163,30225064158939170161885194),(164,91284894117780385517895718),(170,14698012811),(171,76473191860486407596326959),(172,8670956112923583529107),(174,1139540462795325640),(175,1288079523354763275),(176,87421577379868),(177,12987588811659330912368),(178,1135006074090520730),(180,6936868843000473018281953585455155),(181,1053940179675463727),(182,14564294809),(184,12617982122),(185,12617941162),(186,98967590625448),(188,262474420197709230964178378775),(190,129204562903086),(191,1288047087694594062),(192,1288059732145463303),(193,120960977617055),(194,716157013214765191),(195,128657558495279),(198,129203287834763),(200,120410617757855),(201,131951999451169),(202,986399382491603098),(203,10604445729),(204,846764151456030862),(205,10604380193),(208,10470228001),(209,1841990940500246534),(210,10470162465),(211,87420772081710),(212,11409768594),(213,132506923581613),(217,80273610948643),(219,12148097178),(221,16979845277),(222,120408470012063),(223,94018043199622),(224,94018043166766),(225,124804368777350),(226,86864505872414),(227,53175408126124311449108911534423597103),(229,72845750386416459283898513),(230,1012721393541430119660534218762),(236,896300930824261701660527640582),(237,56826829551951516992619684570324975631),(239,255045873156951779398740230154),(253,12618090917005437362198),(254,1824012830304206920),(261,413),(263,26391433445407),(264,1441214006856851488),(283,56630687907854),(285,6774572424947397618570180209950743),(286,1053936882281431087),(295,794823699591872109683300106262),(296,916177787546131378791088799762),(297,139102986330258),(300,1711436585126035516),(301,9335115471219240435867),(302,87421509550113),(310,1360149213027319846),(314,202317723639856),(315,428),(319,1585335794821341216),(325,2028466291749516060052333485350927),(328,175925887434784),(332,711619873851318302),(334,981868287690743863),(337,1751926095852224527),(339,797231703320035375),(341,108816532138533191453835302),(344,17594266599438),(351,1837523629186318408),(352,1751918947952836614),(353,12081062034),(356,1441182670641324064),(361,3357699279667662995487),(363,24025686051),(364,10201383001),(365,34155843964615892427595790),(374,25840738099226),(376,43985163116575),(385,424),(386,972877035851686038),(391,3579078195459876143119),(396,14351814606019314769930),(398,58830046847058),(408,517970588104065111),(418,1139542662825083061),(419,14942272545964605792262),(431,517972787932479526),(433,53332488618016),(441,1072086298937728802744458010638),(444,32156760415885819592554069687225327770176944455686),(446,68727262249052),(455,30226429398166602210934808),(456,123323420671525002857349152),(457,130869909538296972857040910),(463,981847946591658009),(468,62125561348127),(471,26391433527334),(477,9297870667658014490654),(481,11437499269896189689875),(483,53331481591822),(486,1612345298024603689),(490,463901001410535438),(492,85215305531423),(494,62126165450784),(497,420),(498,563003285842427921),(501,12683968544),(505,25840670990358),(508,97316443119658),(517,56630755123222),(524,436896997509955606),(526,4243233078744013266991),(528,432375804153159702),(530,53332220182560),(533,34760196392147388622708762),(534,66194370739048437453832234),(536,16617317566374991582825625049872089094),(539,87421241843758),(542,1010265462141132823407471812640),(543,1053962719663898762),(544,58830448975883),(546,9664512033),(547,2213825487468602114080),(548,10604036129),(558,1540278906820018198),(569,83568857112647),(571,463901001343385614),(574,1558296054712647754),(575,8634058098082430205982),(576,2028377149487147582856308617043978),(579,810742502202261534),(581,1585320401255899168),(585,981871587903602718),(589,517964540790104090),(591,12765628837499559452698),(602,1625818158386462726),(610,416),(611,9298212941230567546955),(614,1441214006924009504),(615,66194370657973198062354454),(616,166029410197518),(617,871585958027008451779867836448),(618,7018421895296152950036723379986458),(622,8043483056850581782560),(623,1080943079433035808),(624,4026990624),(629,194620672491619),(632,9298140884736309698590),(638,93694961001327506592374815),(645,104580717454739866810769434),(653,8892393607402762928297),(656,9298140884735168348190),(675,13429734148749316948012),(680,72846451538343741617324062),(682,716157013416009774),(685,7870515857365382719099762496520224),(686,3758489632),(694,3948067150367910387726),(696,1657386792527724591),(697,409868250168680467),(698,517973337956999210),(702,32989040082969),(721,10604445719),(727,704545),(752,1058470171876868139),(754,62128917250080),(760,14315123789751604543522),(766,3514655),(771,128650578780256),(775,13208337187767973240879),(781,13577366650333239574575),(784,3547423),(789,3187043),(793,3186987),(799,2951812344557387202574),(800,3547439),(810,3547447),(817,80273610948709),(820,3547457),(821,86868264083471),(831,16107307089),(834,3514703),(837,3318099),(842,3514711),(848,111829881547431942942285874),(851,3514715),(858,3514721),(859,80273610948710),(865,3449191),(866,3481959),(870,1080944184179867760),(873,3416427),(875,3481963),(882,1441214007192444960),(884,138553096110173),(891,1053922586415644778),(895,10551929453568162258970),(909,119857371365409),(910,8043483056850581823504),(961,175925887369248),(1046,24832065637),(1047,1135035763588563019),(1096,1080950779504091151),(1101,120410080493714),(1102,1053925882802675799),(1104,11142297321521979711530),(1106,8855419025868775497821),(1111,563013732344275036),(1117,1139543212648317130),(1126,3449143),(1128,123323641973908741550309414),(1129,1540317939885596754),(1130,59485224696296469153607600217912557602),(1135,1134987379708313724),(1140,3481903),(1141,128650578780214),(1142,120407194837142),(1144,1837530227665338408),(1148,1135039612953428137),(1152,3416445),(1161,83569729544279),(1164,199027308847139),(1168,8633787858466026315806),(1171,981870487116439579),(1177,3449203),(1180,1049437680767467574),(1181,119852807610407),(1184,1558304301117038618),(1187,3416435),(1192,13208332681418425950255),(1193,227),(1195,1085497266260017296),(1197,1139543212648317098),(1215,131951059410991),(1219,1914056233065988110),(1220,87421510361227),(1226,1139539913039519898),(1235,13356005721448725102666),(1241,1585329197751697440),(1258,98416962257043),(1259,891425031278863905493223014470),(1265,11806425144171730042905),(1270,86865042857999),(1278,62126433886240),(1282,8043483057952845250653),(1286,87421443252359),(1309,15906463915),(1313,1085496717980950733),(1315,10551929453568162258958),(1341,14315231909132372639788),(1348,5866744739803985289270),(1350,14020966716625668972576),(1351,14315123789751940145186),(1354,14905419600110645796898),(1358,98967590600758),(1383,98416425255046),(1388,11031603344631304355874),(1397,6442836007),(1401,86871082655759),(1411,128657558593683),(1420,86867257647134),(1425,1053962723422060682),(1448,8892141388778314014750),(1473,1932106369059225632),(1476,203417369329699),(1490,119853948862539),(1494,11437373169657520111647),(1496,86867861430287),(1501,119852807479319),(1519,10604478497),(1575,1080947480969617497),(1593,129207784169611),(1595,104581381609640741120475162),(1597,128653464518689),(1602,1139543212648112304),(1605,79167991635984),(1608,131948911910951),(1610,132506990543017),(1646,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x71200fc57303b1 0x3200ac015033e 0xaa40074029800e 0x1bfc350810f124e) (w 0x20ec3fa80110026 0x7643038010801f 0x2e940af81810ae6 0xb418186210dae)) (q (w 0x1e443fa802910a2 0xae00380151076 0xb4c1cb83fb0515 0xe0c085840b046e) (w 0x3ac0148851174a 0x1ed441d802b0b5e 0x214c3c8884f1096 0x5600380150fea))) (q (q (w 0x22ba015c541028d 0xe3a021c4fb09f2 0x5ca027c41b082e 0x1b42029c5b70232) (w 0x10640ed89d70222 0x291c0c0838309d2 0x1ec442088431776 0xc0c36286950fe6)) (q (w 0x13541f18933105a 0x1a9c01686210026 0x1fc0e6405784ee 0x234c5c480b90346) (w 0x106c08f81230916 0x1a5410586b100ae 0x13541f18933105a 0x1a9c01686210026)))) (q (q (q (w 0x3c428405f84ee 0x15a406a805f109e 0x24cc01686210206 0x15a007c01107c6) (w 0x7a02bc0110ad2 0x21c443b882f09d2 0x18840af83030dae 0xc742a3405f805a)) (q (w 0x167420b833b06fa 0xb0437082bf0ab6 0x32c08f83470346 0x1274013804307fa) (w 0x57c245818100be 0x188433485691232 0x82c38386b1005a 0x15c00883030dae))) (q (q (w 0x148c546802a804f 0xec40af849d079a 0x23ac401800b00b6 0x9c3fb87fb0ffa) (w 0xb4310866900ae 0x1b5c362820b0e0e 0x13a005c0110606 0x3ec13f83fd05fa)) (q (w 0x1e7c290805b08fe 0x1e5c3cc878f09e2 0x1ac400587870f26 0x2e00780110416) (w 0x57c0c08ba5003d 0x1e4441d88510c0e 0x188436b800b0fea 0x1c008802d0606))))) (q (q (q (q (w 0x42005c029002a 0x9dc075869503f6 0x112438d819b013e 0x1c00585af006a) (w 0x2e583808e800f 0x6a2007c0f10381 0x2dc04d817d13aa 0x2c1c0e04015800e)) (q (w 0x5400380b700c2 0x41c23984ce803f 0x104406c80278026 0x69c2aa8b230242) (w 0x2dc00a801f0006 0x15f43a8401f800e 0x2c8c20881688053 0x181c06e8213085a))) (q (q (w 0x21443fa80b700c2 0x1a5442780130706 0x1c00a801104ee 0x624003401f803e) (w 0x10e232839e8057 0x2b3c048800f01e9 0x1a5406e802b01b2 0x4c00f804304ee)) (q (w 0x15435b400f800e 0x3e00780108057 0x44027c0430121 0x69c2aa818f01b2) (w 0x4c13b800f0d2a 0xfa007c01f000e 0x30c0878117140a 0x13a01fc0c90176)))) (q (q (q (w 0x5ca02ac0d901e6 0x229408e829507d6 0x19fc1b184970e3a 0x16e02a843680af) (w 0x9dc353803f0d2a 0x1c009801f001e 0x1c4062400f8022 0x3b406f80e5072e)) (q (w 0xf418e86850d4e 0x214413b8607020e 0x1fd4006841b0662 0xe0c41d87b51096) (w 0x3c008800d909e 0x2a007c013003e 0x1c05b818b002a 0x16c01f400b801e))) (q (q (w 0x9dc34a86a704ba 0x2c0088013001a 0x33a003c007001e 0x131c66e400b8426) (w 0x2284335400d8936 0x5fa007c28904de 0xf5200ac2b102f2 0xea4003401f8106)) (q (w 0x91456c8148807b 0x17e00588a080b7 0xc9c01e87970f0e 0xc0c47489fd0512) (w 0x2b64080403d800e 0x224400a4061848e 0x1f1c13b85fd00c7 0x1c43687ff0f36)))))) (q (q (q (q (q (w 0x4ea032c51d007a 0xa1402680e7066a 0x1042ae80a909c2 0x1b1401780e3013a) (w 0xc0c1af894711d2 0x1940378873098a 0x1e6c3ff886d1922 0x16e401e87c710c2)) (q (w 0x23a4007402f800e 0x27f4193800b0606 0x1fdc4f682da801f 0x3e007803d8f4a) (w 0x17c4022863301ed 0x9b4138833b066e 0x79414489fd0422 0x1e4c3cb87870f3e))) (q (q (w 0x1994474800f0f02 0x3e28e820b0606 0x17c435802110e1 0x27f41ee808d064e) (w 0x23a410586e70512 0x269a010c03d0606 0x24841af861b07ce 0x1e1c3cc879f03ca)) (q (w 0x1b4c37380210f2e 0x3e00784c50416 0x8615682f905dd 0x1e6c3e3851d00c5) (w 0x38c0338046807b 0x8401e806f10e6 0x17f447486c5119a 0x324413b830307c6)))) (q (q (q (w 0x21843ff886d10f6 0x1c017800f0f8e 0x64c005826c801f 0x2f7c074830311d2) (w 0x2e01a844903ca 0x1a017c21301e9 0xaa4017403d95d6 0x67c01e82f504da)) (q (w 0x23a401a85af01d6 0x1c1f188cd0606 0x15c414c8258805f 0xd5c17d804500c2) (w 0xa24010826d04e2 0x1e5c3cf81e5038e 0x147401787810f26 0x13144808193006a))) (q (q (w 0x23a410586e70cca 0x1c1f188cd0606 0x1f409d8c7a805f 0xbd413882fb056e) (w 0xf45d6802104da 0x3ac144819f04ea 0x1b9c01a85af000e 0x233418188e90416)) (q (w 0x2c641af403d87c6 0x1e5c020c79903ca 0x1c005802f007a 0x3c0c980350b5e) (w 0x83c1408c848017 0x153401980d502ba 0xbe00381ab0252 0x29ea01ec12707e5))))) (q (q (q (q (w 0x1640f383c90582 0xc0c47482730aea 0xaac1c384b4808b 0xa0c022826506be) (w 0x83c0568441050a 0x1ff401b83f30106 0xf43d287fb11d6 0xc0c36285b90ad2)) (q (w 0x1e1c01d80d4808b 0x254c003802f008a 0x134400a402f8016 0xc0c47482770bfa) (w 0x3da022c083002b 0x2342023c2730092 0x39c0ff821f0346 0xac41ea8477009a))) (q (q (w 0x79428383e31266 0x112024c3030d8a 0xf400340458a3a 0x14d41fb8030807b) (w 0x11dc14082130aa2 0x1092018c79707aa 0xfdc5d883630476 0x1e045798b510aa2)) (q (w 0x9dc34280310f26 0x1c4a9800b007a 0x3d4295819480b3 0xfdc20683bb0a42) (w 0x2bcc5a885510b06 0xc402c82f50552 0x9dc1f18685119a 0x1e5c24381e50a32)))) (q (q (q (w 0x254c00381ab007a 0x122018c00b005e 0x23a4268801509d2 0x562b480830606) (w 0x291c418403d800e 0x20c01e82770bfa 0x2c64009403d800e 0x1e5c49089510093)) (q (w 0xc418186c5007a 0xde2018c00b000e 0xbc43fa8381003a 0xe4c140858707ee) (w 0xb4158817f015a 0x9dc35a86850bfa 0x24e44f687a50fee 0xf63c385690356))) (q (q (w 0x167c2ca813d0591 0x19943fb824103be 0x191c1f189330416 0x63d281e70002) (w 0x2a7447c828106e5 0x23c202cc7f70f4a 0x741ca81ff0346 0x761af803904e2)) (q (w 0x110400e800100b1 0x15a4158817f009a 0x17f401688030f4a 0x24cc18188e904ee) (w 0x1ff447587fb07c6 0x1e1c401803d13da 0x1c01780310ff6 0xf52000c00b12a6))))))) (q (q (q (q (q (q (w 0x794179808306b6 0x23342d7803501d6 0x4224800707c6 0x65c0b681ca805f) (w 0x121c094819b17be 0x1e5c02089530356 0x42d78035005e 0x18fa000c00b000e)) (q (w 0xeb464283f70502 0x5741098175192a 0x1c4ad854d1176 0x16c136400b8356) (w 0xa244fe84cd05f6 0xc610981b6805f 0xc0a01cc1e5075d 0x83c003403d930e))) (q (q (w 0xd1c12840418f2e 0x291c0bf80e105d6 0x1a2c0f182690562 0xf8c49982770bfa) (w 0x3bc18c83c280b3 0x233402c827300ee 0x13ac18183e311d2 0x10454a8a8f0c56)) (q (w 0x147400082c5000e 0xc43cb88590f7e 0x3841e140418002 0x1c022804080b3) (w 0xc60188038808b 0x3940094039800e 0x11dc15182b705ea 0xe454781b70426)))) (q (q (q (w 0x23340f28001058a 0x1e04003804107c6 0xe4a01cc0450f26 0xb43c387f713da) (w 0x8dc0094041800e 0x1c0ef804b008b 0x2b402387fb0fee 0x17f428e82b102fe)) (q (w 0x1c18188e904ee 0x2a3c141863313da 0x1e9400082c50082 0x1c01c87870fee) (w 0x87c0ee84808073 0xf413882b1042e 0x1c041830311d2 0x10642c87bf058a))) (q (q (w 0x9dc2fe8a470025 0x9a402c80ee808f 0xb140208a95008e 0x1c1f188cd0002) (w 0x21ac3cb88590f7e 0x1241af40418072 0xf5404180478f32 0xe4003804103ca)) (q (w 0xa1414188d48093 0x543c087931242 0x15a400082c50092 0xe418186c5001e) (w 0x56003804103ca 0x87c10b804d03bd 0x23a401e82710562 0x1061f189330606))))) (q (q (q (q (w 0xb1400e828303bd 0x11043fb87a50ad2 0xac40bf8041009a 0x9dc2fe82c513da) (w 0xf8c499830311d2 0x23ac3c387fb0fee 0x3c01c80150ffa 0x1122007c001000e)) (q (w 0x1e5a00ac007003e 0xd400380150062 0x13f200ac001001e 0x11240f283e3119a) (w 0x3c01a85af000e 0x1a40b68304803b 0x168c5ef808701a2 0x1c7c46682f301b2))) (q (q (w 0x794143835b07c6 0x4003801d0f2e 0x600a800f006a 0x2007c0370f0d) (w 0x11200ac00707b2 0x11dc1098535075a 0x54003879712a6 0x7e089845c803b)) (q (w 0x68c3c8843d0721 0x7c3c9878101ca 0x20400987971632 0x1b14466801d00f6) (w 0xc0c1f186950d6a 0x1c00a879f04ee 0x40878007001e 0x22ec082825a803b)))) (q (q (q (w 0xc6019895b0a9a 0xbc3cd81ab01a9 0x199447488cd0042 0x1474105830307c6) (w 0x1e5c0f287930f02 0x744a98007002a 0x864a98030803b 0x400383d90f0d)) (q (w 0x794023401d803a 0x1c00e80150f2e 0x1c000810f001e 0x5603c8344801f) (w 0x408782ed000d 0x10ac249401d801e 0x16bc08780b50f1e 0x3c5ef87910002))) (q (q (w 0x6fc0d44001803a 0x6240128094801f 0x2140ab401d8316 0x1d42017c0070316) (w 0xb433485e513c6 0x14161812c806f 0x84c0b940398006 0xa244fe803d064e)) (q (w 0x4b4567818f00da 0x1c01780090146 0xbe00380390002 0x227439f849f0ea1) (w 0xf7401b89e3053a 0x14401f8a0d02c6 0x6ec017810f016e 0x1ad43538001000e)))))) (q (q (q (q (q (w 0xbe016866904ee 0xb0c06d832709bd 0x254567818e806f 0x4b40028039800e) (w 0x400380370012 0x106036803c806f 0x1163338b8315d5 0x84c3c18447092e)) (q (w 0x3040de83270306 0x1c1448acf017e 0x63400780a30312 0x11422340478002) (w 0xa42022c2890dca 0x1ffc62782fd049e 0x125c02288530eb2 0x36c21483270306))) (q (q (w 0x5040ae82c306e2 0x226c06c82131476 0x140c28a0d0352 0x40038995008e) (w 0x2bac13640458026 0x614506805502c6 0x1c0d4800f0426 0x9dc35a86950002)) (q (w 0x102023c02d0c82 0xc9c06781990426 0x28c14486e50083 0x1140168669008e) (w 0x6ec0098007031a 0x5401740458002 0xc3c39f402f8026 0xf4575893b0086)))) (q (q (q (w 0xa24016864104da 0xfc50681630bc2 0x2dc13b86a70d6a 0xbc022810f0176) (w 0x4c00080070376 0x74000402f92a6 0x84c09f4045800e 0x63402240478352)) (q (w 0x5401b40458002 0x15a00ac02f008a 0x2dc061813f0426 0xbc4bf80bd002a) (w 0x560098001000e 0x6a416181d30479 0x1044fe402f82d6 0x62a01bc0a30512))) (q (q (w 0x262400740418112 0xde0038001006e 0xda022c41d10a1 0xe201bc0010082) (w 0x84c0d480f50012 0xdc4bf8001027e 0x25fc0234039800e 0x1c01b8039000a)) (q (w 0x27f44d98016806f 0x1ba413b801b0d6a 0xdc08780b70186 0x5600a8001000e) (w 0xf400bc2130351 0x6e0c5806d0512 0x1b340d880850e71 0x62c012801b10a6))))) (q (q (q (q (w 0x6bc427401b8312 0x29417e82f303ca 0xb432a801b022a 0x1c0c480d9006a) (w 0xfa00dc0150002 0x68413b8a0d0d4e 0x16bc05b80c3034a 0x54000801b006f)) (q (w 0x3c02e889a802b 0x107439b401b8352 0x42409f82870e6a 0x6344c480170073) (w 0x4c26286d3001e 0x3e00080070036 0x113c16c801f1511 0x4c06c8027099e))) (q (q (w 0xb432a82770d2a 0x1fd200bc3e30d86 0x2fc00b83270052 0x400781150312) (w 0x10c423e4017800e 0xff4198841b093a 0x1d543a7875d01da 0x13c26987430e92)) (q (w 0x1ad435386950086 0x37c0fd401b84ee 0x1fd441d8751109e 0x1a544a980330036) (w 0x10743ab402984ee 0x108201ec7490eaa 0xf402187f501be 0x114427403f8026)))) (q (q (q (w 0xaa4096801b0fea 0x24cc4168029007e 0x454009801707c6 0x1c00780090156) (w 0x1d22004c0150002 0x133c16c84650226 0xb432a8013004e 0x255a007c3e30d86)) (q (w 0x3c06c818507f2 0x254c5218213000e 0x6a400a889b0a56 0x3e0008009000a) (w 0x73c00582c302c9 0x255c0c782a700da 0x3c50680f311da 0x1c44d8a430a56))) (q (q (w 0x2400281a90132 0x2e000801512a6 0x9cc49d83e51915 0x63c0c2806d0032) (w 0xb434a864100aa 0x4c005803304ee 0x84c00a800712a6 0x400480050352)) (q (w 0x140018007005e 0x36400f40038012 0x1a5432a86c3031e 0x9dc01683e300da) (w 0x1c4278383046e 0x4c44d83ad0002 0x2400280030fea 0x34c0fd82d88017)))))))) (q (q (q (q (w 0x1cbc0c28a0d01b2 0x4c34a864100ea 0x2c41d8277005a 0x400381a90426) (w 0xc3fa8009000a 0xc44a086f68007 0x29c13b88df0d4e 0x70c50286630366)) (q (w 0x43c08b8161026a 0x2dc06480c30176 0x26053876e800b 0x126c41d87b11092) (w 0x24cc41680210dd2 0x43c00a801307c6 0x400180b70186 0x1fcc24f87fc8017))) (q (q (w 0x7f2007c7f50ece 0xbe454a8267078e 0xb433484e10f06 0x183c24d8840802f) (w 0x14c129850d092e 0x5c193802302e2 0x137422f846308c2 0xb5c01e8a0d0072)) (q (w 0x1b4c1f186c30086 0x20b4007803b098a 0xe410983e31266 0x142c021803d141a) (w 0x1a9c26286d30026 0x34004400f84ee 0xb5c00786e918ee 0x24cc009882d0a16)))) (q (q (q (w 0x9dc1f186a70d86 0x5400380050016 0x2dc06480c3021e 0x146a001c0010006) (w 0x6440ac852b081a 0x11dc4894005854a 0x4e40ba8005073e 0x45406081a1014a)) (q (w 0x3d410981bf006a 0x6ac639801d159e 0x16bc00a800712a6 0x6240c5802500da) (w 0x10fa002c0010006 0x1112004c18702aa 0xb62005c5af0ada 0x26240158115083a))) (q (q (w 0x3642d780350016 0x6240c5802500da 0x9dc34a8009012e 0x62c06c80050262) (w 0x16bc00080070312 0xc00080370006 0x22 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h39 h55 h59 h60 h61 h80 h95 h96 h97 h112 h123 h124 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2521806 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4047 u91 91) u121 121),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z985 18),(R u39 Z2020 39),Z3341⟩,⟨(R u39 Z319 39),Z1182,(R Z2300 u61 61),Z3683⟩,⟨Z606,(R u32 Z1411 32),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R Z749 u31 31),(R u39 Z1752 39),(R (R Z2906 u119 119) u128 128),Z3961⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4091 u115 115),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1043,Z2083,Z3467⟩,⟨(R Z400 u80 80),Z1218,Z2339,Z3735⟩,⟨Z632,(R (R Z1496 u95 95) u125 125),Z2719,Z3899⟩,⟨(R u32 Z789 32),(R u98 Z1828 98),(R Z2989 u60 60),Z3981⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4127 u115 115),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1076,(R u98 Z2151 98),Z3543⟩,⟨(R u65 Z447 65),(R (R Z1283 u91 91) u121 121),(R u63 Z2385 63),Z3786⟩,⟨Z654,Z1532,Z2762,Z3919⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1901 u97 97) u103 103),Z3197,(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z275,Z4145,Z275,Z275⟩,Z1126,Z2224,Z3602⟩,⟨Z524,(R u82 Z1332 82),Z2458,Z3816⟩,⟨Z706,(R u32 (R Z1630 u31 31) 32),Z2801,Z3941⟩,⟨Z926,(R u98 Z1949 98),(R u63 Z3267 63),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),Z2031,Z3417⟩,⟨Z331,(R u32 Z1191 32),Z2311,Z3703⟩,⟨(R Z614 u80 80),(R (R Z1441 u91 91) u96 96),(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1766,(R Z2911 u128 128),Z3965⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4114 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3493⟩,⟨(R Z405 u80 80),Z1235,Z2344,Z3741⟩,⟨Z638,(R u32 Z1501 32),(R (R Z2726 u55 55) u61 61),Z3904⟩,⟨(R u32 Z793 32),(R u98 Z1840 98),Z3010,Z3985⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4132,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),(R u98 Z2161 98),Z3560⟩,⟨Z455,(R u18 Z1293 18),(R u63 Z2394 63),Z3793⟩,⟨Z659,Z1536,Z2778,(R Z3923 u91 91)⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),(R Z3201 u61 61),Z4010⟩⟩,⟨⟨⟨Z288,Z4152,Z288,Z288⟩,Z1135,Z2241,Z3619⟩,⟨Z530,Z1349,Z2499,Z3829⟩,⟨(R Z718 u80 80),(R u34 (R u1 Z1668 1) 34),Z2859,Z3945⟩,⟨Z937,(R u39 Z1962 39),(R u63 (R u32 Z3274 32) 63),(R Z4031 u121 121)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4059 u115 115),Z88,Z88⟩,Z1021,Z2064,Z3446⟩,⟨Z343,(R u32 Z1199 32),(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨Z619,Z1455,Z2654,Z3882⟩,⟨Z778,(R u34 Z1800 34),Z2932,(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z4118 u107 107) u115 115),Z139,Z139⟩,Z1063,(R u34 Z2122 34),Z3505⟩,⟨(R u1 Z421 1),Z1245,Z2362,Z3758⟩,⟨Z645,Z1507,(R (R Z2750 u119 119) u125 125),Z3910⟩,⟨(R u32 Z797 32),(R u39 Z1866 39),(R u124 (R u123 Z3106 123) 124),Z3997⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4136 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),Z2174,Z3577⟩,⟨Z497,(R u18 Z1303 18),(R u63 Z2401 63),Z3800⟩,⟨Z671,(R Z1548 u96 96),Z2783,(R Z3931 u112 112)⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),Z3223,Z4016⟩⟩,⟨⟨⟨Z308,(R Z4157 u115 115),Z308,Z308⟩,(R (R Z1154 u31 31) u55 55),(R u124 Z2269 124),Z3635⟩,⟨Z539,(R (R Z1364 u31 31) u59 59),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3839⟩,⟨(R Z723 u80 80),(R u98 Z1736 98),Z2878,(R Z3952 u112 112)⟩,⟨(R (R Z965 u91 91) u115 115),(R (R u39 Z1982 39) u55 55),Z3323,(R (R Z4039 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1032,Z2074,Z3462⟩,⟨Z378,Z1211,Z2330,Z3725⟩,⟨Z624,(R (R Z1473 u31 31) u61 61),(R u124 Z2691 124),Z3886⟩,⟨Z784,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z3976⟩⟩,⟨⟨⟨Z184,(R Z4123 u107 107),Z184,Z184⟩,Z1070,(R u34 Z2132 34),Z3536⟩,⟨(R u65 Z434 65),Z1254,Z2374,Z3764⟩,⟨Z650,(R u32 Z1514 32),Z2755,Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,Z3177,Z4002⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4141 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),(R Z2193 u59 59),Z3589⟩,⟨Z512,(R u82 Z1323 82),Z2450,Z3808⟩,⟨Z702,(R u32 Z1620 32),Z2794,Z3936⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1938 98),(R (R Z3227 u125 125) u128 128),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u39 Z315 39),(R Z4162 u121 121),(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R Z1177 u95 95) u119 119),Z2283,Z3661⟩,⟨Z565,(R u32 Z1395 32),(R u34 (R u18 Z2560 18) 34),Z3847⟩,⟨Z735,(R u98 Z1742 98),(R Z2884 u55 55),Z3956⟩,⟨(R u18 Z972 18),(R u39 Z2013 39),Z3333,(R Z4043 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4049 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z997 82),(R u39 Z2021 39),Z3359⟩,⟨(R u39 Z320 39),(R u32 Z1184 32),(R Z2302 u61 61),Z3684⟩,⟨Z607,(R Z1418 u60 60),(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R Z750 u31 31),(R u39 Z1763 39),(R (R Z2907 u119 119) u128 128),Z3962⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1044,Z2086,Z3488⟩,⟨(R Z401 u80 80),Z1224,Z2341,Z3737⟩,⟨Z633,(R (R Z1497 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3900⟩,⟨Z790,(R u98 Z1836 98),(R Z2991 u60 60),Z3982⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4128,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R u98 Z2154 98),Z3545⟩,⟨(R u65 Z449 65),(R (R Z1285 u91 91) u121 121),(R u63 Z2388 63),Z3787⟩,⟨Z656,Z1533,Z2767,Z3920⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R Z3198 u61 61),Z4007⟩⟩,⟨⟨⟨Z276,Z4146,Z276,Z276⟩,Z1129,Z2228,Z3613⟩,⟨Z525,Z1337,Z2459,Z3817⟩,⟨Z707,(R u32 (R Z1631 u31 31) 32),Z2802,Z3942⟩,⟨Z934,(R u98 Z1950 98),(R u63 (R u32 Z3268 32) 63),(R Z4028 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4056 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1007 82),Z2053,Z3422⟩,⟨Z332,Z1192,Z2320,Z3704⟩,⟨(R Z616 u80 80),Z1447,(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R (R Z1793 u97 97) u103 103) u107 107) u115 115),Z2920,Z3967⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4115 u107 107) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1053,(R (R Z2115 u97 97) u121 121),Z3495⟩,⟨Z406,Z1236,Z2345,Z3745⟩,⟨Z639,(R u32 Z1502 32),Z2736,(R Z3907 u107 107)⟩,⟨(R u32 Z794 32),Z1850,(R u124 (R u123 Z3099 123) 124),Z3986⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4133 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1088 18),(R u98 Z2163 98),Z3572⟩,⟨Z478,(R u18 Z1297 18),(R u63 (R u39 Z2396 39) 63),Z3794⟩,⟨Z660,Z1545,Z2779,Z3924⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),Z3220,(R Z4011 u121 121)⟩⟩,⟨⟨⟨Z293,(R Z4153 u115 115),Z293,Z293⟩,Z1141,(R Z2247 u60 60),Z3620⟩,⟨Z531,Z1355,Z2511,Z3830⟩,⟨(R Z719 u80 80),(R u34 (R u1 Z1669 1) 34),Z2871,Z3947⟩,⟨Z940,(R u39 Z1965 39),Z3317,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4060,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,Z2065,Z3447⟩,⟨(R Z348 u103 103),(R u32 Z1200 32),(R Z2327 u125 125),Z3721⟩,⟨Z620,(R (R Z1469 u31 31) u61 61),(R Z2671 u60 60),Z3883⟩,⟨(R u32 Z780 32),(R u34 Z1801 34),(R (R Z2933 u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4119 u107 107),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1064,(R u34 Z2125 34),Z3517⟩,⟨(R u1 Z423 1),Z1247,Z2363,Z3759⟩,⟨Z646,Z1510,(R Z2751 u125 125),Z3911⟩,⟨Z830,(R u39 Z1867 39),(R u124 Z3111 124),Z3998⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4137 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z2179,Z3578⟩,⟨Z498,(R u18 Z1306 18),(R u63 (R u39 Z2402 39) 63),Z3803⟩,⟨Z694,(R Z1552 u96 96),Z2787,Z3932⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4158,(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2271 u107 107) u112 112),Z3637⟩,⟨Z543,(R (R Z1366 u31 31) u59 59),Z2541,Z3841⟩,⟨Z724,(R u98 Z1737 98),(R Z2880 u55 55),Z3953⟩,⟨(R (R Z967 u91 91) u115 115),(R (R u39 Z1983 39) u55 55),Z3325,(R Z4040 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4081 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1037,Z2076,Z3463⟩,⟨Z380,Z1212,Z2331,Z3726⟩,⟨Z628,Z1481,Z2692,Z3895⟩,⟨(R u32 Z785 32),(R u34 Z1813 34),Z2965,Z3977⟩⟩,⟨⟨⟨Z185,(R Z4124 u112 112),Z185,Z185⟩,Z1071,(R u34 Z2134 34),Z3538⟩,⟨(R u65 Z440 65),Z1256,Z2375,Z3765⟩,⟨Z651,(R u32 Z1515 32),Z2756,(R Z3915 u121 121)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1886,Z3194,Z4003⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4142 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),(R Z2195 u59 59),Z3591⟩,⟨Z518,(R u82 Z1325 82),Z2452,Z3809⟩,⟨Z703,(R u32 Z1623 32),Z2795,(R Z3937 u121 121)⟩,⟨Z917,(R u98 Z1942 98),(R u63 Z3235 63),Z4024⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4164,(R u39 Z316 39),(R u39 Z316 39)⟩,(R (R Z1179 u95 95) u119 119),Z2285,Z3670⟩,⟨Z593,(R u32 Z1399 32),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨Z737,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2897,Z3957⟩,⟨(R u18 Z974 18),(R u39 Z2014 39),Z3335,(R (R Z4044 u91 91) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),Z2025,Z3372⟩,⟨Z328,(R u32 Z1187 32),Z2307,Z3686⟩,⟨(R Z612 u80 80),(R u124 Z1436 124),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨(R (R Z771 u80 80) u95 95),(R u39 Z1764 39),(R (R Z2909 u119 119) u128 128),Z3963⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1046,Z2088,Z3489⟩,⟨(R Z403 u80 80),Z1227,Z2342,Z3738⟩,⟨Z634,(R (R Z1499 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),(R Z3901 u91 91)⟩,⟨(R u32 Z791 32),(R u98 Z1837 98),(R u124 Z3003 124),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4129,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R u98 Z2157 98),Z3546⟩,⟨(R u65 Z450 65),Z1288,(R u63 (R u39 Z2390 39) 63),Z3789⟩,⟨Z657,Z1534,Z2768,Z3921⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),(R Z3199 u61 61),Z4008⟩⟩,⟨⟨⟨Z283,(R Z4147 u121 121),Z283,Z283⟩,Z1130,Z2230,Z3614⟩,⟨Z528,Z1343,Z2460,Z3823⟩,⟨Z716,(R u34 (R u1 Z1663 1) 34),Z2804,Z3943⟩,⟨Z935,Z1955,(R u63 Z3272 63),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1008 82),Z2056,Z3441⟩,⟨Z334,(R u32 Z1196 32),(R (R Z2323 u111 111) u125 125),Z3716⟩,⟨(R Z617 u80 80),Z1452,Z2647,Z3880⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R (R Z1798 u97 97) u103 103) u107 107) u115 115),Z2921,(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4116 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1057,Z2117,Z3496⟩,⟨(R u1 Z417 1),Z1239,Z2354,Z3749⟩,⟨Z640,(R u32 Z1503 32),(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨Z795,Z1852,(R u124 (R u123 Z3100 123) 124),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4134 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),Z2166,Z3574⟩,⟨(R Z483 u2 2),(R u18 Z1299 18),(R u63 Z2398 63),Z3797⟩,⟨Z663,Z1546,Z2781,(R Z3929 u107 107)⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z3221,(R Z4012 u121 121)⟩⟩,⟨⟨⟨Z300,(R Z4154 u115 115),Z300,Z300⟩,(R (R Z1151 u31 31) u55 55),(R Z2249 u60 60),Z3632⟩,⟨Z532,(R Z1362 u31 31),Z2512,Z3835⟩,⟨(R Z720 u80 80),(R u34 (R Z1729 u2 2) 34),Z2872,(R Z3950 u107 107)⟩,⟨Z941,(R u39 Z1971 39),Z3318,(R Z4034 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4061,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1025,Z2067,Z3456⟩,⟨(R Z349 u103 103),(R u32 Z1202 32),(R (R Z2328 u111 111) u125 125),Z3722⟩,⟨Z621,(R (R Z1470 u31 31) u61 61),(R Z2673 u60 60),Z3884⟩,⟨Z781,(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨Z172,(R Z4120 u107 107),Z172,Z172⟩,Z1065,(R u34 Z2128 34),Z3521⟩,⟨(R u1 Z424 1),Z1248,Z2364,Z3762⟩,⟨Z647,(R u32 Z1512 32),(R (R Z2752 u119 119) u125 125),(R Z3912 u115 115)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1868 39),(R u124 Z3113 124),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4138 u112 112) u121 121),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2185,Z3579⟩,⟨(R Z510 u66 66),(R u82 Z1316 82),Z2446,Z3805⟩,⟨Z695,(R u32 Z1617 32),Z2788,(R Z3934 u115 115)⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),Z4018⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z4159 u121 121),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1158,Z2276,Z3639⟩,⟨(R (R Z562 u91 91) u107 107),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3842⟩,⟨Z725,(R u98 Z1739 98),(R Z2881 u55 55),Z3954⟩,⟨Z970,(R (R u39 Z1984 39) u55 55),Z3327,(R (R Z4041 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4085 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,Z2077,Z3464⟩,⟨Z383,Z1214,Z2332,Z3730⟩,⟨Z630,(R Z1494 u95 95),Z2700,Z3896⟩,⟨Z786,(R u34 Z1814 34),Z2971,(R Z3978 u121 121)⟩⟩,⟨⟨⟨Z186,Z4125,Z186,Z186⟩,Z1072,(R u98 Z2145 98),Z3540⟩,⟨(R u65 Z443 65),Z1260,(R Z2376 u112 112),Z3773⟩,⟨Z652,(R u32 Z1516 32),Z2757,Z3917⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,Z3195,Z4004⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4143,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),(R Z2196 u59 59),Z3595⟩,⟨Z519,(R u82 Z1329 82),Z2453,Z3810⟩,⟨Z704,(R u32 (R Z1628 u31 31) 32),Z2799,Z3939⟩,⟨Z922,(R u98 Z1943 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z317,(R Z4166 u121 121),Z317,Z317⟩,(R (R Z1180 u95 95) u119 119),(R Z2297 u61 61),Z3680⟩,⟨Z594,(R u32 Z1400 32),(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨(R Z747 u31 31),Z1746,Z2898,(R Z3958 u121 121)⟩,⟨(R u18 Z981 18),(R u39 Z2016 39),Z3337,(R Z4045 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4054 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z999 82),Z2028,Z3392⟩,⟨Z329,(R u32 Z1190 32),Z2309,Z3697⟩,⟨(R Z613 u80 80),(R u124 Z1440 124),(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨(R (R Z772 u80 80) u111 111),(R u39 Z1765 39),(R (R Z2910 u119 119) u128 128),(R Z3964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4097 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1048,Z2097,Z3491⟩,⟨(R Z404 u80 80),(R Z1229 u96 96),Z2343,Z3739⟩,⟨Z637,Z1500,(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨Z792,(R u98 Z1839 98),(R u124 Z3004 124),(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4130 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R u98 Z2160 98),Z3559⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u63 Z2392 63),Z3791⟩,⟨Z658,Z1535,Z2776,Z3922⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),(R Z3200 u61 61),Z4009⟩⟩,⟨⟨⟨Z287,(R Z4148 u121 121),Z287,Z287⟩,Z1132,Z2236,Z3618⟩,⟨Z529,Z1344,Z2488,Z3826⟩,⟨Z717,(R u34 (R u1 Z1666 1) 34),Z2805,(R Z3944 u91 91)⟩,⟨Z936,(R u39 Z1959 39),(R u63 (R u32 Z3273 32) 63),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4058,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1009 82),(R (R Z2059 u103 103) u112 112),Z3445⟩,⟨Z340,(R u32 Z1197 32),(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨Z618,Z1453,Z2653,Z3881⟩,⟨(R (R Z776 u95 95) u111 111),Z1799,Z2922,Z3971⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4117 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1058,(R u34 Z2119 34),Z3498⟩,⟨(R u1 Z420 1),Z1242,Z2361,Z3756⟩,⟨Z643,(R u32 Z1504 32),(R (R Z2748 u119 119) u125 125),(R Z3909 u112 112)⟩,⟨(R u32 Z796 32),(R u39 Z1854 39),(R u124 (R u123 Z3105 123) 124),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4135 u112 112) u115 115),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1094 18),Z2172,Z3575⟩,⟨Z486,(R u18 Z1302 18),(R u63 (R u39 Z2399 39) 63),Z3799⟩,⟨Z664,(R Z1547 u96 96),Z2782,Z3930⟩,⟨(R u82 Z907 82),(R u34 Z1918 34),Z3222,Z4015⟩⟩,⟨⟨⟨(R u39 Z307 39),(R (R Z4155 u115 115) u121 121),(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1153 u31 31) u55 55),(R u124 Z2265 124),Z3633⟩,⟨Z534,(R (R Z1363 u31 31) u59 59),Z2513,Z3837⟩,⟨(R Z721 u80 80),(R u98 Z1735 98),Z2875,Z3951⟩,⟨Z949,(R (R u39 Z1979 39) u55 55),Z3321,(R Z4036 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4062 u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1027,Z2070,Z3460⟩,⟨Z353,Z1205,Z2329,Z3724⟩,⟨Z622,(R (R Z1471 u31 31) u61 61),(R u124 Z2690 124),Z3885⟩,⟨(R u32 Z783 32),(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),(R Z3975 u115 115)⟩⟩,⟨⟨⟨Z175,(R (R Z4121 u107 107) u121 121),Z175,Z175⟩,Z1069,(R u34 Z2131 34),Z3524⟩,⟨(R u1 Z426 1),Z1251,Z2365,Z3763⟩,⟨Z648,(R u32 Z1513 32),Z2753,Z3913⟩,⟨(R u18 (R u1 Z836 1) 18),Z1872,(R (R u124 Z3123 124) u128 128),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4140 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),(R Z2191 u59 59),Z3585⟩,⟨(R Z511 u66 66),(R u82 Z1319 82),Z2448,Z3806⟩,⟨Z697,(R u32 Z1618 32),Z2793,Z3935⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),Z4020⟩⟩,⟨⟨⟨Z314,Z4161,Z314,Z314⟩,(R Z1176 u95 95),Z2281,Z3641⟩,⟨(R (R Z564 u91 91) u107 107),Z1394,(R u34 (R u18 Z2557 18) 34),Z3843⟩,⟨Z726,(R u98 Z1740 98),(R Z2883 u55 55),(R Z3955 u115 115)⟩,⟨(R u18 Z971 18),Z2011,Z3328,(R Z4042 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1039,Z2080,Z3465⟩,⟨Z391,Z1215,Z2333,Z3733⟩,⟨Z631,(R (R Z1495 u95 95) u125 125),Z2710,Z3897⟩,⟨(R u32 Z787 32),(R u98 Z1826 98),Z2972,Z3980⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4126,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1074,(R u98 Z2148 98),Z3542⟩,⟨(R u65 Z446 65),Z1267,(R Z2377 u112 112),Z3774⟩,⟨Z653,Z1525,Z2761,Z3918⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1900 u97 97) u103 103),Z3196,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4144,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1121 82),Z2223,Z3596⟩,⟨Z522,(R u82 Z1331 82),Z2456,Z3813⟩,⟨Z705,(R u32 (R Z1629 u31 31) 32),Z2800,Z3940⟩,⟨Z924,(R u98 Z1948 98),(R u63 Z3266 63),Z4026⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1181 u95 95) u119 119),(R Z2299 u61 61),Z3682⟩,⟨Z601,(R u32 Z1406 32),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R Z748 u31 31),(R u39 Z1751 39),Z2901,Z3960⟩,⟨(R u18 Z983 18),(R u39 Z2019 39),Z3339,(R Z4046 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
