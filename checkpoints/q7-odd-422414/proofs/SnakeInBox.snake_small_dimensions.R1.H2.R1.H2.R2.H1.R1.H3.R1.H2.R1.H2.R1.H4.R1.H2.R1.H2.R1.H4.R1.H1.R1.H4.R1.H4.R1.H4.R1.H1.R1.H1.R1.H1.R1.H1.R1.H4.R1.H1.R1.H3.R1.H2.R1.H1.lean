import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2577052 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119861129461846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913990596238000266) (lf 102158438020455122562727954) (lf 3490077)) (node (lf 96216999387275) (lf 102816485367955) (lf 1810525) (lf 3293523)) (node (lf 118208171532435) (lf 8389107771) (lf 1925227) (lf 9664503824)) (node (lf 1335331) (lf 8560262142083443769480) (lf 68727329415221) (lf 14631067738))) (node (node (node (lf 2617368583) (lf 1876064) (lf 2617368583) (lf 2617368583)) (lf 1433647) (lf 7852499029) (lf 3244331)) (node (lf 7674638247921714299016) (lf 12148170901) (lf 139103053766813) (lf 3359079)) (node (lf 50029859659795) (lf 1135011022027194524) (lf 68726792478765) (lf 10201374744)) (node (lf 1876141) (lf 6241787981) (lf 25233883240) (lf 13087653934))) (node (node (node (lf 110510650499207) (lf 138554572243056) (lf 110510650499207) (lf 110510650499207)) (lf 96218677297294) (lf 14430134423) (lf 3408183)) (node (lf 14161436819) (lf 100617327796375) (lf 12986944728738600517712) (lf 3342709)) (node (lf 120407194820755) (lf 11953940565911115726914) (lf 62129722695729) (lf 15369207836)) (node (lf 3288670247) (lf 1504246260973486094) (lf 139104597278908) (lf 12214640694))) (node (node (lf 13624369291) (lf 132503030833297) (lf 119311441666201) (lf 3506497)) (node (lf 47832446984211) (lf 1414163272302936090) (lf 1941733) (lf 3441023)) (node (lf 17044242358287) (lf 109964519030918) (lf 1666395641519816786) (lf 128653464518686)) (node (lf 58827026554891) (lf 62128917192721) (lf 3482023) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 128657222615126) (lf 1597575) (lf 1597575)) (lf 3020251149) (lf 133605361377491) (lf 3473695)) (node (lf 96217938911371) (lf 133603213598867) (lf 53332555816989) (lf 3359067)) (node (lf 1253401) (lf 8389107765) (lf 1630362445917470762) (lf 138548129792016)) (node (lf 811043) (lf 7181393995) (lf 139104664576213) (lf 1335397))) (node (node (node (lf 4765048839) (lf 16912449632) (lf 4765048839) (lf 4765048839)) (lf 1360113478899417126) (lf 14832836821) (lf 3408175)) (node (lf 3422740499) (lf 12685058197) (lf 1135028616360984732) (lf 3457387)) (node (lf 50031738707987) (lf 21475328048) (lf 110016824881924623227781164) (lf 138548666662936)) (node (lf 3154452519) (lf 14832738507) (lf 68727329366077) (lf 11677769774))) (node (node (lf 1138699) (lf 3288719377) (lf 5973401685) (lf 3522871)) (node (lf 10182981059645284720658) (lf 828762948696850582) (lf 1859683) (lf 3424633)) (node (lf 120409073868947) (lf 1679561) (lf 1657386792527724592) (lf 138548935098396)) (node (lf 12416524455) (lf 1712209) (lf 3129438) (lf 138550679928886))) (node (node (lf 918828892453707914) (lf 32439284441139) (lf 12765570287955625000986) (lf 3195205)) (node (lf 47832446984199) (lf 103916399583387) (lf 6644359207) (lf 83572547584016)) (node (lf 1288081172555022350) (lf 7047028807) (lf 16443662563) (lf 11677319203)) (node (lf 90068884532266470469812234) (lf 131955422757008) (lf 3293449) (lf 1597536)))) (node (node (node (node (lf 1335443) (lf 14630518874) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 8929188018558074372242) (lf 3195173)) (node (lf 783713206178758790) (lf 1482805) (lf 53332555767837) (lf 3318163)) (node (lf 1269787) (lf 95509714816837451367415836) (lf 129758144512202) (lf 10939990040)) (node (lf 1859747) (lf 129207314784459) (lf 1103514964915290292) (lf 16107462768))) (node (node (node (lf 10134610055) (lf 16241279077) (lf 10134610055) (lf 10134610055)) (lf 97318524510375) (lf 48934106587159) (lf 3522863)) (node (lf 5570453523) (lf 1499191) (lf 6510338079) (lf 3342701)) (node (lf 102815008792731) (lf 614467) (lf 139104127639757) (lf 95667980976156)) (node (lf 3691307015) (lf 15906611405) (lf 1711436585662906428) (lf 133052584837166))) (node (node (lf 2885902347) (lf 3288670225) (lf 5973401673) (lf 3506491)) (node (lf 17044108140563) (lf 101717040758936) (lf 1089996469384528034) (lf 3375485)) (node (lf 1286173) (lf 1876181) (lf 132506990739632) (lf 100066161770526)) (node (lf 15637815465) (lf 7583965257) (lf 3227907) (lf 119859250413626))) (node (node (lf 25840603750411) (lf 63225475784723) (lf 121510733439131) (lf 3342661)) (node (lf 100615582834835) (lf 103366643826842) (lf 196819158614054) (lf 10939924496)) (node (lf 87421510402190) (lf 14027399367) (lf 16309313747) (lf 12482723875)) (node (lf 102815948431499) (lf 63228026200147) (lf 3457297) (lf 15704342595)))) (node (node (node (node (lf 1006706695) (lf 131956025983066) (lf 1006706695) (lf 1006706695)) (lf 15906218155) (lf 6241820755) (lf 3326245)) (node (lf 10035389090457605750796) (lf 7852171285) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 50029859676187) (lf 139100906021037) (lf 1941613) (lf 13087473688)) (node (lf 1417385) (lf 8634058123378647646346) (lf 1761463) (lf 16912769148))) (node (node (node (lf 13356032135) (lf 131957099724906) (lf 13356032135) (lf 13356032135)) (lf 96768768688294) (lf 12617996333166656798742) (lf 3309875)) (node (lf 12013723795) (lf 170427993702422) (lf 778327) (lf 3482023)) (node (lf 102814874558603) (lf 1663171) (lf 8855504637150434525356) (lf 117658213859356)) (node (lf 100617059360903) (lf 5436399631) (lf 139104664395965) (lf 13087719478))) (node (node (lf 10403045515) (lf 132503030849709) (lf 6510288969) (lf 3375425)) (node (lf 47830836387863) (lf 33539064422427) (lf 893029) (lf 3539325)) (node (lf 14832345237) (lf 5839069255) (lf 1990771) (lf 119857371365406)) (node (lf 1400875) (lf 62128917192781) (lf 3326211) (lf 131953878499386))) (node (node (lf 2080497671) (lf 63225878437907) (lf 120960977617050) (lf 3490127)) (node (lf 100615582834823) (lf 1548349) (lf 860201) (lf 13087408144)) (node (lf 10537345169) (lf 14564335817) (lf 2007157) (lf 1597603)) (node (lf 129204361715851) (lf 63227757748243) (lf 3424537) (lf 16241279043))))) (node (node (node (node (node (lf 1138823) (lf 14362083414) (lf 1138823) (lf 1138823)) (lf 8633913991695749628042) (lf 120410953392339) (lf 3359007)) (node (lf 87420906365063) (lf 133603213615283) (lf 53332555817045) (lf 3342675)) (node (lf 100615985488007) (lf 68723570860085) (lf 59930565173323) (lf 128652524994576)) (node (lf 319523) (lf 1663051) (lf 8389566517) (lf 786467))) (node (node (node (lf 4764852231) (lf 15704342624) (lf 4764852231) (lf 4764852231)) (lf 26941189349415) (lf 14832804051) (lf 3260715)) (node (lf 1204243) (lf 16443154611) (lf 139103053717661) (lf 3424615)) (node (lf 32437673615371) (lf 21475328048) (lf 59930564993069) (lf 128653061865496)) (node (lf 1876149) (lf 7315529805) (lf 25233883224) (lf 117659421818926))) (node (node (node (lf 110511187370119) (lf 138554706460786) (lf 110511187370119) (lf 110511187370119)) (lf 1450033) (lf 972895731106496662) (lf 3424567)) (node (lf 7748434236364146507923) (lf 12282388647) (lf 1585320401457348696) (lf 3252619)) (node (lf 102815008776331) (lf 1646787) (lf 62129722499121) (lf 128653330300956)) (node (lf 3288670217) (lf 1504253957957566478) (lf 139104060407996) (lf 128655075131446))) (node (node (lf 13624500363) (lf 132503030800529) (lf 1794139) (lf 3522881)) (node (lf 30238650327047) (lf 1414162721943142426) (lf 2007269) (lf 3473791)) (node (lf 10551960965571011592206) (lf 1646665) (lf 1666395641519816754) (lf 131951999451166)) (node (lf 58827831861259) (lf 132505178579089) (lf 3514795) (lf 14630469699)))) (node (node (node (node (lf 1204363) (lf 131955757547606) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 120410953375891) (lf 3490079)) (node (lf 96217938911367) (lf 8929061901273753084066) (lf 68725718605909) (lf 3391835)) (node (lf 1261056275853262868) (lf 4094009373) (lf 1630362445917274154) (lf 85772107743256)) (node (lf 1368227) (lf 6107521035) (lf 139104664576181) (lf 15704342563))) (node (node (node (lf 9597689991) (lf 15704342629) (lf 9597689991) (lf 9597689991)) (lf 1360113478899417102) (lf 16443482325) (lf 3440943)) (node (lf 5570224147) (lf 16443220149) (lf 6510338139) (lf 3178861)) (node (lf 85232590957988797898440714) (lf 2621488) (lf 139104396091627) (lf 86871887822876)) (node (lf 3691323431) (lf 15906480331) (lf 68726792364093) (lf 15369355310))) (node (node (lf 1812062219) (lf 7583703087) (lf 53332287348809) (lf 3359035)) (node (lf 86321931657363) (lf 101717107974297) (lf 7718396003) (lf 3449251)) (node (lf 120409073868939) (lf 1745097) (lf 1657386792259289136) (lf 10603487262)) (node (lf 11342766217) (lf 6510223437) (lf 3162371) (lf 12482797626))) (node (node (lf 1171471) (lf 63225610018867) (lf 12765570287955624935450) (lf 3227973)) (node (lf 84023517438318590189256710) (lf 102816351084699) (lf 196819561496646) (lf 85771570872336)) (node (lf 10671579287) (lf 5973352521) (lf 16443662547) (lf 11678277678)) (node (lf 102816082665643) (lf 1728595) (lf 3326217) (lf 1876035)))) (node (node (node (node (lf 1597587) (lf 14630559834) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 8929206032956583854226) (lf 3227941)) (node (lf 1187857) (lf 4094074931) (lf 68725987057741) (lf 3375457)) (node (lf 17044376608787) (lf 103916399665309) (lf 129758144512170) (lf 95667712540696)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 1135041811574325428) (lf 16241279011))) (node (node (node (lf 11208351879) (lf 16242221170) (lf 11208351879) (lf 11208351879)) (lf 97318524510351) (lf 47834326425623) (lf 3211569)) (node (lf 10403094675) (lf 30239992635415) (lf 6376087639) (lf 3285391)) (node (lf 120407194837147) (lf 680003) (lf 139104127639725) (lf 100066027552796)) (node (lf 88858040197222780681601030) (lf 15906480269) (lf 1711436585126035516) (lf 138550143057966))) (node (node (lf 5033385995) (lf 7583703081) (lf 5973401625) (lf 3522875)) (node (lf 30238247673875) (lf 1531963) (lf 1876069) (lf 3391869)) (node (lf 51131384569877) (lf 1026937276964864194) (lf 132506990543024) (lf 102265185058846)) (node (lf 15637881001) (lf 7584096337) (lf 3260675) (lf 12483035194))) (node (node (lf 2080497675) (lf 32439284424723) (lf 121510733373595) (lf 3244363)) (node (lf 118207768879251) (lf 103366643761306) (lf 1908841) (lf 95667175669776)) (node (lf 10671595673) (lf 14564270279) (lf 16309313715) (lf 12483584058)) (node (lf 129205167038635) (lf 63227623530515) (lf 3277077) (lf 15705071722)))) (node (node (node (node (lf 2617319431) (lf 133055537627226) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 7852433491) (lf 3162407)) (node (lf 10035389090457605750792) (lf 11363716799950764785684) (lf 139103053766869) (lf 3539297)) (node (lf 50029725442067) (lf 139100906021021) (lf 68727060930667) (lf 117657945423896)) (node (lf 1482921) (lf 5436448843) (lf 16242098358) (lf 100067235512366))) (node (node (node (lf 7305658333200028598407) (lf 133056611369066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792729753094504590) (lf 12617996332616565440534) (lf 3326259)) (node (lf 14161207443) (lf 170427993604118) (lf 6376054815) (lf 3359091)) (node (lf 120407060603019) (lf 1728707) (lf 9298226494919463764140) (lf 119857237147676)) (node (lf 783718705347707014) (lf 6375956551) (lf 139104127525053) (lf 117659958689846))) (node (node (lf 11476787339) (lf 97318524493969) (lf 53332287234073) (lf 3408193)) (node (lf 47832447000599) (lf 32439015923739) (lf 958565) (lf 3359103)) (node (lf 14832607389) (lf 712775) (lf 64329148555315) (lf 10603986974)) (node (lf 58827026571307) (lf 53331750395921) (lf 3350935) (lf 133053390143546))) (node (node (lf 3154239495) (lf 92484965266054652776169490) (lf 120960977551514) (lf 3539279)) (node (lf 118207768879239) (lf 4094124085) (lf 132506789159081) (lf 117657408552976)) (node (lf 10604478616) (lf 15638077641) (lf 8389566579) (lf 14362001443)) (node (lf 129205167022219) (lf 63228026183699) (lf 3490073) (lf 16241942642))))) (node (node (node (node (node (lf 1204359) (lf 14362124374) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 118211795902611) (lf 3408159)) (node (lf 96216999387271) (lf 102816619585683) (lf 53332555817037) (lf 3424599)) (node (lf 118208171532423) (lf 68723570860061) (lf 58830516477995) (lf 131951059927056)) (node (lf 352291) (lf 6107537483) (lf 7852433461) (lf 1335392))) (node (node (node (lf 2617434119) (lf 16107044960) (lf 2617434119) (lf 2617434119)) (lf 26941189349391) (lf 16443416787) (lf 3309867)) (node (lf 1812111379) (lf 12685090997) (lf 139103053652125) (lf 3457383)) (node (lf 50029859659787) (lf 21475328048) (lf 110016382146554406048989228) (lf 131951596797976)) (node (lf 1026919682631073954) (lf 7315628109) (lf 25233784920) (lf 119858445107246))) (node (node (lf 110512261243017) (lf 3288719405) (lf 1777753) (lf 3473719)) (node (lf 46732801122323) (lf 12282388631) (lf 1585320401457348688) (lf 3375481)) (node (lf 120407194820747) (lf 1679555) (lf 62129454063665) (lf 131951865233436)) (node (lf 7046832169) (lf 1504253957957533710) (lf 1139544861982818492) (lf 131953610063926))) (node (node (lf 9887797121270329483274) (lf 797232803100295312) (lf 51133398212635) (lf 3547567)) (node (lf 47830836371463) (lf 103916399648939) (lf 7047241799) (lf 3506559)) (node (lf 1288081172555055126) (lf 5436416071) (lf 1666395641519685682) (lf 133051511095326)) (node (lf 90067113590792198824411146) (lf 132505178546321) (lf 3547567) (lf 14631329882)))) (node (node (node (node (lf 1335435) (lf 133055269191766) (lf 1335435) (lf 1335435)) (lf 4094042157) (lf 133605361344659) (lf 3522847)) (node (lf 711647915559436422) (lf 8929043885775664726162) (lf 68725718605853) (lf 3490139)) (node (lf 1261056275853262856) (lf 8389107757) (lf 1630361895557480490) (lf 86871619387416)) (node (lf 1400995) (lf 7181262859) (lf 139104664330421) (lf 15704809578))) (node (node (node (lf 11208302727) (lf 16107044965) (lf 11208302727) (lf 11208302727)) (lf 1360113478899384334) (lf 16443416725) (lf 3457327)) (node (lf 3422773267) (lf 16443154581) (lf 6510338135) (lf 3244397)) (node (lf 87421711769747) (lf 1597507) (lf 132507057873101) (lf 10469269532)) (node (lf 3691372583) (lf 14832771277) (lf 1711436585663037532) (lf 128654538260526))) (node (node (lf 2885804043) (lf 3288702993) (lf 6510288983) (lf 3391803)) (node (lf 954862087519248530) (lf 101717107875993) (lf 106994141370980030466244642) (lf 3187075)) (node (lf 6862900449933387776138) (lf 1876169) (lf 132507057856689) (lf 10940039198)) (node (lf 15637749927) (lf 7583965261) (lf 3187075) (lf 13087752250))) (node (node (lf 2080514063) (lf 32439150206995) (lf 12765570287405265141786) (lf 3260741)) (node (lf 84023517546404981246148614) (lf 846779546229620890) (lf 196819561496614) (lf 86871082516496)) (node (lf 10671579279) (lf 7047094345) (lf 16443662515) (lf 12214255651)) (node (lf 96218878664843) (lf 50033618231379) (lf 3178765) (lf 1597541)))) (node (node (node (node (lf 873787397950750854) (lf 15369715802) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879686315) (lf 1744981) (lf 3260709)) (node (lf 44533509398543) (lf 4094074901) (lf 53332555702301) (lf 3408225)) (node (lf 17044376608779) (lf 139100906021045) (lf 129758144315562) (lf 100065759117336)) (node (lf 1384611) (lf 981896882577490058) (lf 1990871) (lf 16241680498))) (node (node (node (lf 13355835527) (lf 16912449637) (lf 13355835527) (lf 13355835527)) (lf 96218744414351) (lf 12617996333166656897094) (lf 3162419)) (node (lf 12013707411) (lf 1396146124410372118) (lf 778331) (lf 3375473)) (node (lf 102814874558611) (lf 811075) (lf 139104396091597) (lf 102265050841116)) (node (lf 100617059377319) (lf 5436432455) (lf 139104664527069) (lf 102266795671606))) (node (node (lf 5033517067) (lf 7583703057) (lf 6510288981) (lf 3277117)) (node (lf 17044108140551) (lf 33539064487979) (lf 827491) (lf 3416479)) (node (lf 10478164998020038606860) (lf 1630279) (lf 132506722107568) (lf 13087522846)) (node (lf 15637749897) (lf 6510223377) (lf 3285391) (lf 12483076154))) (node (node (lf 3154239499) (lf 63225878470707) (lf 120410684874907) (lf 3359055)) (node (lf 87421443301511) (lf 846779546229620890) (lf 925801) (lf 100065222246416)) (node (lf 10671595665) (lf 15638012103) (lf 16309182643) (lf 1597475)) (node (lf 102816082649227) (lf 63228026216531) (lf 3162391) (lf 16107044931)))) (node (node (node (node (lf 4764803079) (lf 138553095848026) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 6241853525) (lf 3211559)) (node (lf 11879456911) (lf 12416622771) (lf 139103053766861) (lf 3162467)) (node (lf 50031738724379) (lf 139100905971869) (lf 62129722712109) (lf 119856968712216)) (node (lf 1876137) (lf 6241755211) (lf 7852597337) (lf 102266258800686))) (node (node (node (lf 9740205152083657170950) (lf 138554169589866) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96768768688270) (lf 14564384979) (lf 3391797)) (node (lf 12013756563) (lf 1396146124410372118) (lf 778271) (lf 3391859)) (node (lf 120409073885339) (lf 1859779) (lf 9298240007367613317292) (lf 10469769244)) (node (lf 819747502366670982) (lf 5033746447) (lf 139104597410012) (lf 119858981978166))) (node (node (lf 13624270987) (lf 132503030849705) (lf 6510288921) (lf 3440961)) (node (lf 30238650327059) (lf 1414163272303001642) (lf 1876195) (lf 3383707)) (node (lf 8117414155484147122316) (lf 581639) (lf 64329148424243) (lf 10604027934)) (node (lf 58827831877675) (lf 62128917192777) (lf 3416479) (lf 138550948364346))) (node (node (lf 3154370575) (lf 92487031319405306755432466) (lf 990912328639266970) (lf 3162451)) (node (lf 118209782161559) (lf 4094124077) (lf 131957033566376) (lf 119856431841296)) (node (lf 10604478608) (lf 15638143177) (lf 7852679253) (lf 14362632278)) (node (lf 6862972516324592599178) (lf 102157552558725185994768402) (lf 3244315) (lf 16912449603))))) (node (node (node (node (node (lf 1335431) (lf 15369683030) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 133605361361107) (lf 3440927)) (node (lf 96217938927759) (lf 133603213631667) (lf 68725987057755) (lf 3490135)) (node (lf 118209782210711) (lf 4094074909) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 417827) (lf 7181279307) (lf 112434676543674628493180980) (lf 1876003))) (node (node (node (lf 4764917767) (lf 16241279072) (lf 4764917767) (lf 4764917767)) (lf 26941189316623) (lf 14295916693) (lf 3359023)) (node (lf 1812127763) (lf 16443187381) (lf 995415378645057692) (lf 3391851)) (node (lf 50031738740763) (lf 2621500) (lf 110016824868412175078228012) (lf 133051108442136)) (node (lf 1368103) (lf 14027432139) (lf 2072701) (lf 11677728814))) (node (node (lf 900812294115631238) (lf 3288719401) (lf 53332287348821) (lf 3506487)) (node (lf 46732801187861) (lf 12282290327) (lf 1585320401457315920) (lf 3408249)) (node (lf 120409073901723) (lf 1745091) (lf 1657386792527921232) (lf 133051376877596)) (node (lf 11879653543) (lf 1504253957554880526) (lf 1139544861982818492) (lf 133053121708086))) (node (node (lf 918828891648401546) (lf 1466419) (lf 12765570287955625001034) (lf 3178821)) (node (lf 47832447049751) (lf 103916399648923) (lf 7047241767) (lf 3539327)) (node (lf 1288081172555055118) (lf 5973286983) (lf 1666395090623021106) (lf 138549069316126)) (node (lf 90068884478223274941366282) (lf 114912656949392) (lf 3383707) (lf 786499)))) (node (node (node (node (lf 1597579) (lf 138552827412566) (lf 1597579) (lf 1597579)) (lf 3288702989) (lf 8043744303020015894674) (lf 3178789)) (node (lf 783705509597364358) (lf 8929061901273685835922) (lf 68725987057749) (lf 3244381)) (node (lf 7969822186296669536392) (lf 8389107741) (lf 130307900137643) (lf 10200834072)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 1135041812513980596) (lf 16107044899))) (node (node (node (lf 13355786375) (lf 16108003440) (lf 13355786375) (lf 13355786375)) (lf 1360112928808026126) (lf 1761367) (lf 3506479)) (node (lf 5570256915) (lf 9002857885867424759956) (lf 794719) (lf 3309933)) (node (lf 87421711769739) (lf 581699) (lf 132507057873069) (lf 10940022812)) (node (lf 3154436103) (lf 15906513101) (lf 1711436585663037500) (lf 131953073193006))) (node (node (lf 5033287691) (lf 7583703085) (lf 53332287348761) (lf 3440955)) (node (lf 1237015) (lf 101717040857240) (lf 1053967672365564066) (lf 3219847)) (node (lf 8043618171440365453450) (lf 1745101) (lf 132506990739664) (lf 95668115193886)) (node (lf 12416589993) (lf 6510223433) (lf 3195139) (lf 117660227125306))) (node (node (lf 3154255887) (lf 63225878454323) (lf 121510733439179) (lf 3293509)) (node (lf 87421443301523) (lf 103366643826858) (lf 196819561267238) (lf 9663963152)) (node (lf 10671546511) (lf 5973286921) (lf 134706483585203) (lf 12215148598)) (node (lf 129204361732267) (lf 63227757764691) (lf 3375377) (lf 1876163)))) (node (node (node (node (lf 1105927) (lf 128657491050586) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 5973385299) (lf 3309861)) (node (lf 44533509398541) (lf 7852236853) (lf 68725987057693) (lf 3490145)) (node (lf 32437673631771) (lf 103916399599773) (lf 129207784521898) (lf 102264782405656)) (node (lf 1482915) (lf 1053954476615417994) (lf 1990839) (lf 16912449571))) (node (node (node (lf 11208417415) (lf 16913309820) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 12617996333166656897046) (lf 3277107)) (node (lf 10403111059) (lf 170427993702438) (lf 6376087583) (lf 3457393)) (node (lf 120407060603027) (lf 1630403) (lf 139104396091565) (lf 13087506460)) (node (lf 96218610196615) (lf 5436432399) (lf 139104664527037) (lf 12214362166))) (node (node (lf 11476770955) (lf 91882494582086001678942224) (lf 53332287332377) (lf 3350935)) (node (lf 30238650343447) (lf 33539064487963) (lf 860261) (lf 3441021)) (node (lf 10478164998020038557708) (lf 598087) (lf 1085497268139327664) (lf 117658348077086)) (node (lf 8560118009301034123400) (lf 7583965201) (lf 3293443) (lf 128655343566906))) (node (node (lf 25840603750407) (lf 63225610002451) (lf 120960977617098) (lf 3457359)) (node (lf 100615985504407) (lf 102816283967642) (lf 860233) (lf 102264245534736)) (node (lf 10671562897) (lf 13490512009) (lf 1099011914909499570) (lf 1335363)) (node (lf 129205167055019) (lf 50033618214931) (lf 3211543) (lf 16107724912)))) (node (node (node (node (lf 1543626759) (lf 827488) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 7852466261) (lf 3162411)) (node (lf 14026940559) (lf 12685058227) (lf 121510733389981) (lf 3309923)) (node (lf 32437673615379) (lf 139100905906333) (lf 68726792478797) (lf 10201333784)) (node (lf 1482925) (lf 7315497035) (lf 206715971502168) (lf 11677491246))) (node (node (node (lf 92918464454791) (lf 133057014022256) (lf 92918464454791) (lf 92918464454791)) (lf 96768768655502) (lf 14430134471) (lf 3359031)) (node (lf 14161240211) (lf 12416639155) (lf 53332555800657) (lf 3424627)) (node (lf 102815008776339) (lf 696397) (lf 1974385) (lf 10469810204)) (node (lf 1384489) (lf 1504253957957566534) (lf 139104597409980) (lf 12214599734))) (node (node (lf 11476885643) (lf 132503030849681) (lf 119311441764505) (lf 3473729)) (node (lf 47830836371475) (lf 1414163272303001626) (lf 1908965) (lf 3408255)) (node (lf 1302559) (lf 118210990497927) (lf 63228563054643) (lf 15369224222)) (node (lf 58827831894059) (lf 53331750363153) (lf 3449251) (lf 14362001475))) (node (node (lf 87420906365067) (lf 102816619602099) (lf 120410617757850) (lf 3277139)) (node (lf 100615985488019) (lf 4094124061) (lf 128108407095464) (lf 9664462864)) (node (lf 10470228112) (lf 14564270217) (lf 7852679221) (lf 14630469667)) (node (lf 8633859947400709554314) (lf 102158438002440724053245970) (lf 3375389) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211612a824b0de5 0x211e1e984af077d 0x2126197833509d5 0x212e0c1818909d9) (w 0x1a82426c37906a5 0x1b7430146a18dba 0x18aa427c6590c07 0x1b7432c48518d96)) (q (w 0x209422e872490a7 0x215e093816490ab 0xcac331c5e50cc5 0xcac2f1866090b3) (w 0x1b2c364485b8c16 0x168442ec65d0d93 0x49c3e9485f8656 0x218e230835290c3))) (q (q (w 0x167a432c6dd0c4d 0x180c349486789ea 0x179c36d85c890d3 0x21b636e86da90d7) (w 0x21c62e4886f8d26 0x1b743254873898e 0x21de365865c90eb 0x13c443cc5e10d49)) (q (w 0x21b643686c490f7 0x189a43ec6c50b41 0x2206195887f90a6 0x1ad2441c24b045e) (w 0x221e36d88858dba 0x1ab2306c5e50c19 0xd04293866b0d86 0x22260fb82408a4f)))) (q (q (q (w 0x1d12445c24b0655 0x1722446c8190912 0x182c2f1888f8dca 0x17242f286e69123) (w 0x225617f87449127 0x225e19c833d0a21 0x226625584ad1001 0x226440184b31021)) (q (w 0x226e09381669133 0x5244ec6590655 0x18d244fc18f0512 0x41c0b846358d9a) (w 0x228e18083249143 0x1452452c37106c1 0x16fa453c23d00ba 0x1962454c2170432))) (q (q (w 0xc9c16e88ab90ea 0x22be295854e915b 0x5a2458c52b0a21 0x1a52459c329109e) (w 0x5245ac6d30daa 0x1a5a45bc7e10efa 0x22e633086978d32 0x1ae433b48bb898a)) (q (w 0x19e634c8678917b 0x177c32148bf8c5e 0x230e43484c49183 0x231636986d50cb5) (w 0x231e09b813b0029 0x1a4c344c6dd0d11 0x232e2f186509193 0x1a32466c6d50c99))))) (q (q (q (q (w 0x231c3e848cb9196 0x52463c7cd0ee6 0x4e4467c7e50f02 0x231e463813d026a) (w 0x5245dc8bb0651 0x52468c7990ffe 0x52469c7850fd2 0x19c246ac7cd0ee6)) (q (w 0x235e30c83410bb6 0x1922370c6e10b91 0x117c43148939126 0x218e45c832888bf) (w 0x8b446cc5e10c59 0x12e440148db8cbe 0x4c0a648dd895e 0x12e43ab48df801e))) (q (q (w 0x51400a48e1897a 0xcec23b48e38282 0x12ac40a48e58672 0x1b7431f48e79042) (w 0x23ae42e85a291d3 0x191a476c8e90cb1 0x23be30582bb0bc6 0x23c627084e30b79)) (q (w 0x181c342c6cb0d09 0x23d6460860691e7 0x1dbe3dc876f0029 0x172431686b90dc5) (w 0x18c247bc22d0c5b 0x12741a946318bca 0x1efc22687ba91f3 0x23f636a86d291f7)))) (q (q (q (w 0x18da2f1c5e30c15 0x175630a827d0baa 0x182e403877d0349 0x16fa3bec6670681) (w 0x69247fc4e109c6 0x18623ccc8370f32 0x5c22edc1930bb6 0x4fc4674619828e)) (q (w 0x8e2480c1470286 0x2240b8490383ee 0x4fc00a49058286 0x236c19449078286) (w 0x1b7636e86749213 0x1b54345490b8d26 0x182645e8608921b 0x8b4428c8510c85))) (q (q (w 0xc0417f8748921f 0xca442986da9223 0x214e18786db8b92 0x5a2489c4f509dd) (w 0x1e8400a485b90b6 0x132c3b0476b8ed6 0x208a48bc765122b 0x46440849198996)) (q (w 0x7d411e491b8e7a 0x22964528554923b 0x13fa0ddc18b0375 0x247e2a9855106f6) (w 0x5a2372c6990dc9 0xdf42aa49219122 0x178435b437d86f2 0x249622687a29247)))))) (q (q (q (q (q (w 0x1cf4414848d1021 0x24a627a8546924f 0xb3e168819b059d 0xcaa168c2490655) (w 0x110a46dc24911b6 0x1d6a495c35507d6 0x1b2c35f492d897a 0xebc10c853a925f)) (q (w 0x1e9c2aa85510472 0x13d40d381ad104a 0x19042d082b709e6 0x1af42f385dd0d8a) (w 0x132c41085630d76 0x24c6414857b1046 0x51c499c4b51021 0x15441d7853a926b))) (q (q (w 0x24de0ce81d30aaa 0x11fc49cc3a9072d 0x2314193493b88f2 0x236e0d688da918b) (w 0x24f635e86d50c81 0x239423f81330951 0xce419d8345068e 0x250636285a4927f)) (q (w 0x250e08281010029 0xbc229dc4e10a75 0xb7a4a2c29d054a 0x252619389479156) (w 0x77c1178851056d 0x85c0ff485184ea 0x252e17882f700b6 0x172a49ac785126a)))) (q (q (q (w 0x4307894d8d9a 0x76c0f0894f8326 0x1f4c49a892c92a3 0x884035882710a2) (w 0x15f42d1493584ce 0x24d6257893492a7 0x24d44aac4af1045 0x255e22e85a2926b)) (q (w 0x24d44acc59511b9 0x25664ac8826926b 0x18ac11682431262 0x24d415b86430bbe) (w 0x1af2498c4af00d6 0x12bc49649358daa 0x504205893a92b7 0x224045881111a6))) (q (q (w 0x1fa43d384b511ba 0x25764ad893b895e 0x24f415c49319262 0x6b44ae495f8ac6) (w 0x15ec40749319262 0x25860ef822e92bb 0x1efc4b1c59911b9 0x1d9a498c931095e)) (q (w 0x165c40649658af6 0x16543e349678f76 0xca24b3c9670b32 0x24b4c22b10fe) (w 0x15922e5c5cd0b96 0x85410045cd8af6 0x9024b5c241047e 0x25ac4b6c18b031a))))) (q (q (q (q (w 0xc9c45582e092d7 0x25be25788269157 0x20a24b8c4af0f7d 0x51c23c4973895e) (w 0xfac24087d312eb 0x158c2b085b104ea 0x179c2ee86bb0da6 0xc3c19386590cb6)) (q (w 0x12bc411873d0996 0x25bc2bd859912e2 0x9d44af49778b2a 0x12bc41187d30996) (w 0x127c1cb806305e6 0x110423c847f02b6 0x25dc0998171019e 0x25bc2bd859912e2))) (q (q (w 0x24c449f89730b2a 0x12bc499449f91ba 0x168a24fc49f1263 0x127c4964933888a) (w 0x9d4171449f895e 0x25ce0d6822e927f 0x5c22f2c5e50ca5 0x16643de4653819e)) (q (w 0x165440d49779132 0x6b427848999132 0x64426e84d092f3 0x25f62f0864492f7) (w 0x99c13a82f70fa5 0x17c030851692ff 0x168427382b69303 0x1b1432086bf0ac6)))) (q (q (q (w 0x193c2f385dd0bbe 0x9d416f864b0c9a 0x209a327c4af12b2 0x237435fc5950af6) (w 0xc144b187bf0c9e 0x51c09987d30e7a 0x44449884af1052 0x1e9a182c4af125a)) (q (w 0x20c04586ff11b6 0x1ac23f840b11a6 0x12f43ad85990f7e 0x193e2578931060a) (w 0x1554496c2430655 0x20941aa83c10792 0x24cc27984f50886 0x19d432d86c70b42))) (q (q (w 0x1b4436985e70bba 0x1ac240846f0b5a 0x1e144a188290d7e 0x12bc3f484bd0eb6) (w 0x196e498864f0706 0x209c2cc897f0f7d 0x24f42b246c78b2a 0x1e9c0d686c7056e)) (q (w 0xfac20588d30116 0x1464287865b08f2 0x165441388290d7e 0x12f43ad85990f7e) (w 0x12bc24f8931060a 0x8cc2a8465b8c9e 0x13cc27a87a7104a 0x1b1431585a1045e))))))) (q (q (q (q (q (q (w 0x18fc32185e70bbe 0xc9a315c1d900d6 0x189c2f389338cb2 0xbc43d382f9045e) (w 0x99c13a87d303ee 0x1afc035862b056e 0x16643df88271052 0x196c28981d9060a)) (q (w 0x1fa42ca897b093e 0xdec1f34627895e 0x158a315c5510aa6 0x19d435d83c109d2) (w 0x13d42d086c50bce 0x9d4315882507ae 0x7dc11986ff0fa6 0x189c0d687a7010e))) (q (q (w 0xe0c1c8865b0a26 0x20a435f806b0c9e 0x25ec41385990f7e 0x24c425e875b0b2a) (w 0x189e257849f0fd2 0x193e02d805d0a2d 0x127c2ca897b0c4e 0x189e46e84af0fd2)) (q (w 0x189c0b8844111b9 0x256c498830508fe 0xe4c4a188dc8cb7 0x189c4ad81710cb6) (w 0x1fa43c28931060a 0x144a182c49f095e 0xf5c494449f8a56 0x146429588250c4f)))) (q (q (q (w 0x179c33a83c08cb7 0x196c41286b507ae 0x221433a45e78a56 0x9541e0854b0ceb) (w 0x153c41283d709ea 0xd541ba83710bce 0xd4c0bf84610886 0x102c23c849b0942)) (q (w 0x236c3d3808b11a6 0xe441c183050dfe 0x250c0b8806b1042 0x25c419c83930f0a) (w 0xf0625788dd0b32 0x2092230c5e10cbd 0x144c2a981d91106 0xadc125890e8bc3))) (q (q (w 0x143c29586c7104a 0x27c3d381ad0bc2 0x1ac1e08087013a 0x12bc3c2894302e2) (w 0x1664182839312e2 0x237419c859512f6 0x76412043c19262 0x192c15b82e3034e)) (q (w 0xbfc4a445e18c7e 0x179e3e9873d04ea 0x1efc08881470266 0x192e2ca88270b32) (w 0xf064ad88dd0782 0x178415b81ad0f4d 0x1ada2f0c63f04ea 0xf04498446188c2))))) (q (q (q (q (w 0x18fe29585bc8783 0x159a1e0c4af0781 0x165c26846b784ea 0x1afe24d88f88d77) (w 0x238c23f488388ee 0x178246dc43f06be 0x1bfc3e9865b110a 0xec11880a1095e)) (q (w 0x54221837906fe 0x5040b5806903fa 0x11fc0888145028e 0x12844b7859912e2) (w 0x13841a988db0a66 0xc1424e849b0a22 0x16544bd8517031a 0x5c20b5c3c11262))) (q (q (w 0x1fa21bcc4710882 0xde40b5437f895e 0x179a0b5c37f1262 0x25bc2cc8971095e) (w 0x4cc0a381110b2a 0x24c41e0816b08f6 0x13f40cd828c82d7 0xfa40fe838105e2)) (q (w 0xd4c041808b0056 0x102c20185bb002a 0x14ac298843f087a 0x63402d84e10a66) (w 0x145c288847f08f6 0x16540b5897b02da 0xc141bf88dd0b32 0x11fa015c9310782)))) (q (q (q (w 0xac4ad416b8816 0x67c2c888a88057 0xc9c47682b882db 0x117c079844286f3) (w 0x6b442843818026 0xfa60b681fe8783 0xbcc21fc3150519 0x15e42e044fd9296)) (q (w 0x52423c45338902 0x179e35c86a88bc3 0x196e2e182ab0b79 0x1aa610b821b0479) (w 0x6f2428c1c70479 0x8f412081c7006e 0x1e142558780910b 0x25ac02f82408f03))) (q (q (w 0xadc4be86a48f0b 0x1e143d346a589e2 0x16423c2c1a7035a 0xeac2e185bd0556) (w 0x239c1cc834f0752 0xe662ca802b060a 0xb7a325c64b12b5 0x12bc32548db84ea)) (q (w 0x25da1ccc0610732 0x16644b8464b8956 0x1f4c21f82f691c7 0x143428c81df0b7e) (w 0x15e42ee86a70a0e 0x132c15c895f0c82 0x208c41386c70f4e 0x540318885095e)))))) (q (q (q (q (q (w 0x16542cc802b060a 0x41408080cf0706 0xe64471895b02e2 0x239e36a86a6887f) (w 0x77c15d850d0c82 0x132c3b58773035a 0x1e343ca896d05ee 0x10fc006818d031e)) (q (w 0x33c080810511c6 0xac1c1839902e2 0x11fa1ccc59512b6 0x16fa21fc1710882) (w 0x158c17c85190af2 0x1a9c35e82df0a0e 0x19041dd85dd0c9a 0x9d43c282b70d4a))) (q (q (w 0x12bc41187d30996 0x25bc21f8111028e 0xc141cc893112e2 0x16542cc895b0056) (w 0x132c286437f86fe 0xeee28c85c28733 0xada1bfc37f11b9 0xc9a2efc5df0c86)) (q (w 0xbe415b864310ee 0x1f4c48382f30d8e 0x4400281ad095e 0x25c446e895b0026) (w 0x13f2321c8dd0b32 0x1f4a27ec5950b32 0x51c17b46a5895e 0x63c3c087730d4f)))) (q (q (q (w 0x51c27e46bd92b6 0xac18289310d4a 0x13f635e837f12b6 0x13f2352c93908f1) (w 0x190e46e82210c86 0xac4aa81d903be 0xac00986a48d7b 0x1a96205847f0016)) (q (w 0x2372363c5190a9d 0xf0441346a58d4a 0x12ac1e088988ee7 0x16541bf806b0ee6) (w 0x192e32587be8ee7 0x1dcc41184ab102d 0x166401586a50c96 0x12ac44c46a591ba))) (q (q (w 0x1774326893f104e 0x50432589730c52 0x1ac4ad86a50222 0x23742ca859906fe) (w 0x170a2eec6430d7a 0x8640b686298856 0x7fc0d082171152 0xc1400580110bba)) (q (w 0x88446e85950056 0x252c0cf828c82db 0x16c10181ff028e 0xc162ca8599031a) (w 0x177619c833b08fd 0x1ac4aa83c112dd 0x13f42cc89710b2a 0x256c1bf8931060a))))) (q (q (q (q (w 0x23740b682210056 0xc16366867c82db 0x5b449d43c18cce 0xae1bf895b0056) (w 0x5b63d782490e09 0x5b21bfc2210496 0x146c2d9416d908a 0x190e28d854889fb)) (q (w 0x5c2325c6cb0d45 0x74427f467d8282 0x142a351c54f0aa6 0x1c4400a46a58bce) (w 0x253433346bd8e32 0x253a333c3410002 0x164a388c26904e6 0x522c9c5b90556))) (q (q (w 0xa1c17b4195832a 0x1dce46b81928b73 0x130a267c4dd099d 0xe4423d478190c6) (w 0x17540c94785893a 0x59443484c28bab 0x11fc1d4847890c7 0x21de36a860490d3)) (q (w 0x21b62e4886d0b45 0x21c426148998af6 0x235e48686de9153 0x121c46ec5c908ce) (w 0x165426848e38956 0xe141c5866689a3 0x23b61878932870b 0x11e423b8061072d)))) (q (q (q (w 0x241e187832691f3 0x243e151856f0b21 0x159a475c8eb064d 0x141a16dc50d05b6) (w 0x21dc34549318a36 0x1a2e093846b10ae 0xfb61fb83ed0ccd 0x90c43bc4f30aa9)) (q (w 0x24e619585a51267 0x24ee1c4811908d5 0x24f615182ab05dd 0x90249fc11702c9) (w 0x2324261485190a2 0x14c428848c988d2 0x250e1e984c48a63 0xefa449c8930571))) (q (q (w 0x17224a5c4c71216 0x19dc35c86e38dc6 0x22440b24677878e 0x59447a82b8929b) (w 0x2556036892091eb 0x131a4acc3d30a8d 0xf4c3d7495b879e 0x1204454495f898e)) (q (w 0x25be0e381ba92c7 0x1b962e486e50d0d 0x22a24b8c6df0b91 0xc6c3984973892e) (w 0x25de24384890f66 0x1b7a4bec4871151 0x172436fc6d30daa 0x121c4c1c5ad12ff)))))))) (q (q (q (q (q (q (q (w 0x19c63388340930b 0x1b4c36a86950985 0x1a1e34c86868d2b 0x172417185e50dcd) (w 0x192633286488da7 0x19962e486df0b5d 0x10d236fc6d512e1 0x39c0b2498786b6)) (q (w 0x221e44385c89313 0xd024c5c4f509d5 0x1b7c326466b8cd6 0xb8a36fc2e10c9b) (w 0x49c235498d824e 0x19be3378340931f 0x149a4c8c4b70b91 0xf041a049938422))) (q (q (w 0x1a3634c868c8783 0xae24cac14b08fd 0x126c2de499781ce 0x266632682de8937) (w 0x121c4c8886f0989 0x264643884c490df 0x235e2e488d708d1 0x211a4cdc35b077d)) (q (w 0x1b40b3484786b6 0x25ee19e897a933b 0x103a267c191099d 0x138c2c8440f8676) (w 0xa360c7828c8b23 0x7f2209c33b0825 0x63410041fd831a 0x7fe0c681fe8403)))) (q (q (q (w 0x10421cac3390729 0x62c0de44118676 0xa3e0c7828e837b 0x163a1b0c33706c1) (w 0x63c145458f89c6 0x80e0c682028517 0xe5a29cc4e10a71 0x138429e43978672)) (q (w 0x13fe26f84fe8a7b 0x243a35dc1910d75 0x10ac2c9490f89c6 0x13460c884d08b27) (w 0x161a0f3c18503cd 0xcc41c7458789b6 0x7a60c281e8871f 0x9ea13ec18704f9))) (q (q (w 0x60c0d9427b830e 0x14a626c85288367 0x1002292c4d90a49 0xccc1fe44018666) (w 0xffe19983fe87fb 0x13320f2c18503c9 0x12dc42b44cd8312 0x22164b6888490af)) (q (w 0x25424b6c4b11135 0xcc41c24951830a 0x252e257894a870b 0xfb24bec4ab12f9) (w 0x12ac46443ed8666 0xcde19b88a49193 0x21ba1f4c18d07d1 0x175c000486f8962))))) (q (q (q (q (w 0x17662ec80008baf 0x22e7c5cf0001 0x174c00045d18ba2 0x174e30781928003) (w 0x64a307c6110325 0x18540c946118c26 0x64e30b81928c27 0xd0214dc63d0535)) (q (w 0x19b41a046158cd2 0x172637385c88683 0x17e214dc6d50535 0x1ae42f845f98d96) (w 0x17ee34c85fa8be3 0x1a72300c6990c01 0x1b342fa46178d9a 0x186e366861a8beb))) (q (q (w 0x173a30fc6cd0c3d 0x1b3c30745cf8d9e 0x185636786148c1f 0x18422e8c6c30ba1) (w 0x1b0c33546118d86 0x188e35986228c7b 0x184a000c6b30001 0x1acc1a046138d66)) (q (w 0x17a634885e88683 0x175a334c6910d01 0x1a4433745d78d22 0x17ae32b85ea8cd7) (w 0x176231dc6570c75 0x62c00a45d98cae 0x65e0cb80148317 0x520c8c1910029)))) (q (q (q (w 0x63400a41818302 0x63e0c78014831b 0x5232bc7770029 0x1d3400a466d8f12) (w 0x1a063ca80148cdf 0x52348c7910029 0x1e3400a46998e5e 0x5637880148d3b)) (q (w 0x692003c0070349 0x440d2400d801a 0x6963bc81a48023 0x133626a83350999) (w 0x1aea359c33d099d 0x109448746b9867a 0x164e27185928d77 0x642268c33d09a1))) (q (q (w 0x1dd40c04191867a 0xcb619686568303 0x69232bc7ed0cd9 0x1d5433741a58fde) (w 0x19be3fd86808cdb 0x1a62340c7f70d21 0x1fcc34e46918e6e 0x5637c80148d33)) (q (w 0x1a2a34ec4bb1311 0x5841e3468b896e 0x1a1445e846d0876 0x25c437086e3121a) (w 0x1b2e1c4899a8d87 0x21f2366c8cd05bd 0x1c0c746cf90d6 0xe2423646d5801a)))))) (q (q (q (q (q (w 0x1bc617f83268dcf 0x2372397c90d12e1 0x13e43b9474d8712 0x17c0ff477789ee) (w 0xbc410b81fe8ef3 0x2c05f878985ee 0x1e4643586588f1b 0x18e23cac6630651)) (q (w 0x1b3430247ef8bae 0xf1c30481668d9b 0x21f609882f08c13 0x151a452c30d0bb5) (w 0x2ec2074887910e 0x243e3c8832a91bb 0x2626195885d0b49 0x154c2a7824309e6))) (q (q (w 0x267e2ec86829337 0x3400880070ed5 0x53e002814e9343 0x11ac4d1c3fb0709) (w 0xc9a4d2c4b508d2 0x1e4419349a78cc6 0x158428185ac9353 0x1442281c8fd08ce)) (q (w 0x9d447a49ab8a32 0x26b6019818a91eb 0x1aba4d7c2f91351 0x84c4d8c5250cd6) (w 0xe0407d876a9367 0x26d618083268703 0x1daa4dbc86b0cb2 0x11e24dcc1450282)))) (q (q (q (w 0x44423d49bb8222 0x26fe17481fc937b 0x118619584610a95 0x16424e0c2ab0b85) (w 0x99c17849c38556 0x270c2e149c58222 0x1ac1e149c38b7a 0xea61d48510938f)) (q (w 0x2726283820b0a51 0xffa4d0c7ab1341 0x25dc2e149cb8782 0x132c28349778902) (w 0x146429587ad0712 0x128c2528352939b 0x1ec42ca8924894b 0x27462ca87b0939f))) (q (q (w 0x26824e9c5db0d61 0x16b24d0c26304c2 0x211444e49d58a36 0x1174398871302f2) (w 0x1a5c26284c70912 0x21161e9888f10d6 0x16b42d882130a49 0x59c00f89a48427)) (q (w 0x1cc43a78119129a 0xf54379817902ee 0x26963b487a9098a 0x1c4a292c6ad0a49) (w 0x116422a845d134a 0x223c34b868d0bc6 0x1b1e27986c6934b 0x1eca4d2c9a51151))))) (q (q (q (q (w 0x25b24e6c487139a 0x1e74379874f00da 0x1ecc4bb817902e6 0x1c4c2448731090e) (w 0x178c47389cd08ba 0x1ebc4d2888f12e2 0xf2449c4731908a 0x1a5c33186c9098e)) (q (w 0x25b644785c90dc2 0x1cc4422c8450f5e 0xdc42a74731939e 0xdec2a8497786ea) (w 0x19a434f437b8aa6 0x1cc639888448d3f 0xefa422c4f70b49 0xf9a4d2c3a1073a))) (q (q (w 0xd3c2a785511342 0x167c27989c30696 0x170c2de85790556 0x172433189388557) (w 0x26861e486e10d92 0x10d421c80ab0801 0x131c49289a0939b 0x26864478697124a)) (q (w 0x21ca4e7c3ab072d 0x26843d789d787a6 0x1a3c24c49a1924a 0x2c41fe44998c7a) (w 0x1442347c5630ac2 0xe3a4ecc52d0722 0x276e1e283bf009e 0x26842ca88990f61)))) (q (q (q (w 0xd7c020803a93bb 0x1d3c4dc81050106 0x1bcc2788167034e 0x131c1ea83b5076e) (w 0x141c1c1847b0222 0x23e420183530996 0x146429585350f5a 0x12043d587a10556)) (q (w 0x192c2e4860d1342 0x25c447386e10d92 0x27743d9888f0d2e 0x257c2ac87310f4a) (w 0x26844e8888f0d2e 0x276c27285a08077 0x18f433984bf0996 0x116422a879f0f52))) (q (q (w 0x19e4347857b0926 0x1b84447892f0d92 0x124c2bd877d060a 0x1164217879f0f52) (w 0xe944c9404188aa 0xaae27a85470a96 0x85c1c989bf08f1 0x170c2888513084a)) (q (w 0x1ebc295863f1386 0x1e7c3d485010556 0x13964bd87b30902 0x1704379c2f9064d) (w 0xc14347874f8af2 0x132c3cf87a90efa 0xe941ce850692bf 0x198c217895e9327))))))) (q (q (q (q (q (q (w 0x1eb4370892f0b92 0x13943d684cb1326 0x25c437188e71246 0x12042ac80410f66) (w 0x116439887a51342 0x1ec401d84bf08aa 0x22a401dc9a10b2a 0xc9c45c84c28083)) (q (w 0x19ac357821289cb 0x84c1e584c48427 0x11643cf87a90a02 0x84e2bd853f08aa) (w 0x132c28f83c10d1d 0x1a5c2d682130f5a 0x25c4447892f11fa 0x1ea43d8857b0dc2))) (q (q (w 0x115422684590f3e 0x1cc4492803b0b2a 0x85c0fe42138082 0xf0623c85c305d2) (w 0x1afc4bb83810885 0xe063d587a10782 0xe04201846f1385 0x144428983910726)) (q (w 0x141a1c0c52b12f6 0xf062e983870a46 0x1434291804d03c9 0xf2c1c383c30a0e) (w 0x9d433f86230682 0x1e7c3d485630d1e 0xf061e0877c88df 0x1dac13b80490b95)))) (q (q (q (w 0x33c07980fb1126 0x270a28fc7690f3e 0x141c17b851908e2 0x1e74024838d07d2) (w 0x99c13b82750b96 0x110c1f584030ace 0xd740d583c10a3e 0x15fc27584ed06aa)) (q (w 0x16643cd846f0b3a 0x24bc47386790996 0x1b844b8888f0c96 0x1eac3d883810f5a) (w 0x11143b4879f0f52 0x249422a844d08b2 0x1e94020845d0e26 0x165410987b30e62))) (q (q (w 0x2752020c041124a 0xec4c842138af6 0xee02087af07a6 0x7fa020c2a30b21) (w 0xbc21c0c2f70632 0xbc21e0c5c10ade 0xa7c14643e9827a 0x147e17b846f85e6)) (q (w 0xbca291c8c302c9 0x1b6a2b7c1fb0272 0x3043c646238602 0x10e2389c4110cff) (w 0xec3d3473186b6 0x14440f9853c8077 0x14d44e147698a2e 0x1e361cb847a8ed7))))) (q (q (q (q (w 0x23e4208800b017e 0xf5c12a854a8f3b 0x198c3a7886c8f43 0x18840f347a78b92) (w 0x37c21d46218c22 0xeb442647a987f2 0xe4429847ab8852 0xbcc05e828c8723)) (q (w 0x187c0f2453185de 0x24bc2b047ad8ba6 0xfc44d147af8dc2 0x1b941fa89868f67) (w 0x230e46285b0909b 0x26f2462c0d702c9 0xa1c17849258902 0x25de29b85be92bf))) (q (q (w 0x1dca4d0c21903f9 0x183c31949a38382 0x1aec2e2425784ae 0x26e62bd85b08c67) (w 0x26f612782530bb5 0x26fe27c81ab09d9 0x9ea4e8c0e702d1 0x113426349d58c6e)) (q (w 0x1dae1a7876a93b7 0x10da4eec34f0a71 0xfd421a49df87ea 0x278e46582e093c3) (w 0x279613d863b0ce1 0x11a24f3c21d0b7d 0x7d417949e9823a 0x27b6110808e93d7)))) (q (q (q (w 0x8f24f7c1f705ed 0xe2423549f183b2 0x27d60fd82f693e7 0x1bd424481750e65) (w 0x27e622e88a893ef 0x1762272c45d09c9 0xc9a4fdc11f0246 0x91c2e949fd8612)) (q (w 0xe8c29449ff848a 0x280e17d83269403 0x281612282470325 0xbda503c14708fd) (w 0x1582504c2f3053e 0xf5437a4a0b8af6 0x283e09e82f2941b 0x8fa508c31b05e5))) (q (q (w 0x97c11e4a13810a 0x285e0fb82f2942b 0x170250cc2590479 0x2fc23b4a1b853e) (w 0x80411c4a1d88f6 0x288612f823e943f 0x166a511c3890a19 0x1dba512c4cf0aee)) (q (w 0xe52513c143027e 0x28a628b85130756 0x2622515c28905e1 0x6f24c4c24b09ea) (w 0x2f41774a2d839a 0x21c5064a2f85e6 0x12dc0b3479b8f36 0x1afc23c4a0d8232)))))) (q (q (q (q (q (w 0x28ce28c85089463 0x247a51ac2a30519 0x8aa51bc19904b2 0x24c44144a398c62) (w 0x19f6080867c9263 0x147a05cc0b9031d 0x6e44b54a3b83ea 0x6340c5824092d7)) (q (w 0x28fe17f8328947b 0x268628b89a10a21 0x290617f84a10e71 0x6a60d781a9129d) (w 0x1592521c4cb0ac1 0x9d415b4a45926a 0x292615185be948f 0x253a43fc87f0451))) (q (q (w 0x11ea525c33509aa 0xbc2526c1330942 0x108c23d43818702 0x1042527c9950822) (w 0x92437d4a518846 0xd4c2038a3094a7 0x29560d38228880f 0x158a43bc3c910ed)) (q (w 0xeac28b4a578996 0x1f437643ab8a26 0xd6c1e24a5980de 0x18b6316822e94b7) (w 0x23da52ec07d1241 0x6b43df48f7835a 0xf5e1eb86fe94bf 0x1d12530c30f0e79)))) (q (q (q (w 0x298e3ec8763022e 0x144a532c1170e79 0xf4c1e1452f8a5e 0x7942eb862494cf) (w 0x34003866e83cb 0x63411c4a699066 0x62c0d2800d000e 0x29ae0d2800d000e)) (q (w 0x8f411c80591359 0x29aa536ca2f135b 0x29b41794a6b8022 0x104a537c1eb14db) (w 0x19b2538c4710846 0x443af8007001a 0x10ac2c8475f8ebe 0xbba539c5c30b7e))) (q (q (w 0xebc29d42bf857e 0x5c21d7c5510aaa 0x11fa077c0ef027e 0xa941774a758182) (w 0x73c0e4823894ef 0x29ee18c853094f3 0xe5a207c423081d 0x304434c47f10d2)) (q (w 0x18a6314859094fb 0x28da53fc08f02e1 0x22c0b84a818a6e 0x7ac35482f29507) (w 0x29de14e8a76950b 0x1d222c7c6290b1d 0x1c2a314c4870912 0x117438e4a8788ba))))) (q (q (q (q (w 0x2a2e29585509513 0xf0a546c389077d 0x4145414a8f8712 0x63420588689523) (w 0x7d40a385dd1522 0xf542634a9383ee 0x232624388c8952b 0xbc254bc14705e5)) (q (w 0x207254cc945051a 0x18a6314873b092e 0x15ec2bf87970eed 0xec429c4a9b89ae) (w 0x2a7618a82ee8a73 0x249a514c1f71451 0x7dc26749278c52 0x28ac05f8a2f0aee))) (q (q (w 0x14e42e044cf8026 0x2a7e15385398b7e 0x284a207c471081d 0xdc11f4471836e) (w 0x1afc2534a138062 0xeb621584a5075a 0xf20f7c1ef0a5d 0x64a00dc36f0036)) (q (w 0x26c104801b0bd2 0x16c100401b8132 0x7240cc8a79047e 0x98c3af4099839e) (w 0xc6c50741c984c2 0xdbc00e803c839f 0xf5404d84c7078a 0x14ac4e0863e803b)))) (q (q (q (w 0x16fc1d685c2807b 0x82601588a88137 0x16fa130c3c910e5 0x24344f9436f8a56) (w 0xe243ac43ad92e2 0x129e4b185c0878b 0x221a1f2c3e506a5 0x77c28445e98a36)) (q (w 0x27062438758910f 0x1b8a507c4810b85 0x1c6a43dc4cb10f6 0x1c7a550c7150b32) (w 0x1c6a551c44d08a6 0x1c32552c80308ba 0xd6c2774aa788ba 0x5040a2818a9553))) (q (q (w 0x2a965518aa49557 0x8e2556c599116d 0x1ac11b4aaf80b6 0x11343ab423783b2) (w 0x229a559c5991563 0x2abc11f48a783f2 0x19e1d98066955f 0xece0e881cd047d)) (q (w 0xa140b8823505ed 0x22448e4ab581fe 0x12041dd8548923b 0x2ade1e987c48777) (w 0x59a55cc07d02d1 0x1c42ec4abb80fa 0x16341a94abd8ce2 0x22ee17f88ba957f))))))))) (q (q (q (q (q (q (q (q (w 0x134235cc4dd0d71 0x2fc53844d189ba 0x126e2c4849a817f 0x1b524c7c4b7131d) (w 0x12cc4ef46d58022 0x29c60d08a8093bf 0x1b2a49dc4b51275 0x12f44ce46cb896a)) (q (w 0x12de25b889a933b 0x27423d4c4bb0f51 0x12c444744bb8976 0x27460c48a4a9137) (w 0x272a47cc8e511f1 0x12d442649cb8666 0x7960c281e4909b 0x1dda0d4c1830351))) (q (q (w 0x15f454d477789ae 0x1e76472879c9497 0x72361c4bd0d85 0x18c1ca401d895e) (w 0x1b52540c5110a26 0x12cc4f046d5834a 0x299e2578a6693c3 0x133a4a1c4af1285)) (q (w 0x68451b44cf8512 0x28ee0058a3a946f 0x1b6a3a6c4b50e99 0x15b40204a9b85fe) (w 0xc002814c8083 0x2b062408478829b 0x53a561c4cb09d9 0xa40d9414f8006)))) (q (q (q (w 0x2b1e1ea8708958b 0x802564c3d50dd5 0x1a842774acb8432 0x8e45578aca959b) (w 0xd261a4853a9597 0x2b3229dc2c702e1 0x13842a84acd89e6 0x66c0dd4acf89be)) (q (w 0x28de10f8a3695a3 0x13fa569c1b5123d 0x17c4d643498692 0x2b5e24486fc95ab) (w 0x7f256cc5991005 0x144c56dc51100c6 0x2b7e1ac83ec95bb 0x2b8607f81031479))) (q (q (w 0x14f2571c5990ead 0x28f229ec5130756 0x277c4014a3d8022 0x2032572c8271022) (w 0x14dc2e1495d92ba 0x2ba61fa856095cf 0x163e29b858f12ed 0x20de419857b106d)) (q (w 0x44468857b14d1 0x20de41b8007001a 0x642534c1f70a25 0x1374003800d0022) (w 0x2bae13f86d489bb 0x20fa576c0110315 0x1952577c8410af6 0x109415746138c26))))) (q (q (q (q (w 0x13d42d042af884e 0x52453a82f0884f 0x29d60fb8a6c8cab 0xcf419c83450ed1) (w 0x45408985d8868b 0x1da634b89428227 0x2652578c13d08f5 0xc5c5754af38726)) (q (w 0xbb257ac2f705e6 0x55a176c31304fe 0xa1c177406580ca 0x2a7e0cf8a9e95ef) (w 0x1aee35d80bf0b81 0x164257cc45313bd 0x277629c8a7313ba 0x158a176c13905d9))) (q (q (w 0x8745394afb926a 0x8742894afd93ba 0xd241d74aff8a7a 0x2c061c1847e8693) (w 0x26e2560c3eb1581 0x22d44dc497f92fe 0x5244d648b58986 0x2c161ad84f09607)) (q (w 0xbc2583c2750571 0x7ac5174b09862a 0x44003818c9617 0x2c3e08b873a961b) (w 0x2042588c167096e 0x49c5874b138712 0x39c06b871a961f 0x1ed40ef87c2962b)))) (q (q (q (w 0x1f4c4fc8716962f 0x27e43934b198056 0x233a4fcc02b104e 0x2c6e34888d30912) (w 0xc01982010479 0x474093872a963b 0x2a3625a8a8c963f 0x1cd2373c4b50dcd)) (q (w 0x3643dd4b218232 0x1f0a58acb150e2a 0x22fc1e14a8f951e 0x12f430448bf8456) (w 0xd6c03e83c68c13 0x2c9607382ba9647 0xc92462c1171189 0xd6c304432590fe))) (q (q (w 0x21fe03e875a8c13 0x632593c2730579 0x291a07dc0f301f6 0x19242d08b2989ce) (w 0x2cae43585c90d8a 0x11aa596c0871429 0x2c5447a49e393c6 0x6dc11f48f58f76)) (q (w 0x2cc61e9880a965f 0x2292599c48f0cd5 0xaac26248a58612 0x115422c867107b2) (w 0x2cde10f8a6c966b 0xa5c2c389bd0d81 0xc9c2d285a108aa 0x124c24786709673)))))) (q (q (q (q (q (w 0x2cf61c985169677 0x2cca4adc45912b5 0x4d445b4b338926 0x2d0605789ca967f) (w 0x13d44c58ac509d9 0x149e1d28526958b 0x14225a1c1f90479 0x48c2e54b458bce)) (q (w 0x14963088524968f 0x184628d8b450dc5 0x2d2612e82590c15 0x26a25a5c4b11351) (w 0xac4354b4d91c2 0xc9c5a8c659169f 0x1f3c5aac30116a7 0x2d661ea899096af))) (q (q (w 0x27c25adc3d50df5 0xb860b382e100d6 0xb824f8c06b047d 0x22a2170c8910c9a) (w 0x1552326c02b154a 0x38c2e5437186e2 0x8ee0ec823a9123 0x12925acc02b16b1)) (q (w 0x2d7629b85c306f6 0x283a5afc243121d 0x1a5c2a484c50a32 0xcac32f86611246) (w 0xb5c4ce492387c2 0x192456581a7056e 0x170c2e4852b0c1a 0x2d5c40787bb0f9e)))) (q (q (q (w 0x2d860cd81bc941f 0x2642bb88dd021d 0x2d8430586b3008a 0x16d42958acb163a) (w 0x12940ac837d06f6 0x26a450784a10946 0x203c3f0880716ba 0x1d5c5af89af16ae)) (q (w 0x11601581790df6 0x11440582551245 0xac40186fb135e 0x1165ab880f02f2) (w 0x26612188e1121d 0x1ce408b82ff05c1 0x2643ab88e10f9e 0xdec35f4045808a))) (q (q (w 0x5660198a2c8133 0x1932170caa510d9 0xb5c44944a38902 0x1eec5a688e1129a) (w 0x1f3c0228757162a 0x237624489e8808b 0x243a30dc61b0ba5 0x2cac2b149238056)) (q (w 0x203413a8971126a 0xbe42e085790f76 0x2d343e78b57101e 0x19a4d4c04511c2) (w 0xa8c0ae85c702f2 0x2c05e80b5033e 0x1702033c28f0516 0x1ce4033828f8ada))))) (q (q (q (q (w 0x26a45a682f905fe 0x19e5ab880f0f9e 0x99c13a80451019 0xde24d4c7bb0f9e) (w 0xde63dd8757162a 0xbe4407828f0089 0x2d5c4d4806706f2 0x23844dd88f4808b)) (q (w 0x17042bc856507d6 0x178c49a88571002 0x203458386470c82 0x2c541bc82f9008a) (w 0x203c3dd87cf00ce 0x1164d4875716ae 0x19e20b839b0ccd 0x131406e80e3009e))) (q (q (w 0x12dc4c784690986 0x178c346869710ae 0x200c09382df0ca2 0x1284252880106c6) (w 0x201c40287df11c2 0x12043ab87e10ef6 0xc9c08b8946851f 0x1d5c3dd828f0e72)) (q (w 0x38c0268066851f 0x11a426184c501ba 0x5940b382e3131e 0x180c43a86890d2e) (w 0x19e09386590cc2 0x13c17188cb131d 0x37407185cb009a 0xb7e093816502ce)))) (q (q (q (w 0x174c12881790df5 0x1dec40287df05be 0x18941c481e685bf 0x15420b839b0cd6) (w 0x263c23484c3098a 0x2334486869305c6 0xcac16f86050c06 0xd8c401812700ce)) (q (w 0x1ce425084a51002 0xa3c17e82ff05f6 0x1dec40388050fbe 0x1d5c11087bb0fc2) (w 0x268a02ac02b0902 0xad426182fd082e 0x280c195839b08d2 0x24344608693064e))) (q (q (w 0x181c30180670a46 0x49c42b868b0c0a 0x129440083631006 0x201c40287df0942) (w 0x19e24087e10ef6 0xbfc08b86cd1189 0x1c6c58a80670e72 0x26a4022802b00aa)) (q (w 0x2d5c40787bb0f9e 0x1560b980458eae 0x17042bc802b05c1 0xbe402a8b57101e) (w 0x2d4451f405596a6 0x79e01585c880cf 0x2d4a147cb510645 0x15439c82b585fe))))))) (q (q (q (q (q (q (w 0x269c34d40558f9e 0xf240158803098a 0x198216fc4810aa6 0x200a170c3270ed2) (w 0x11402a81730946 0x22ec12f8b5a808b 0x200c02a84810056 0x90c3e780450e72)) (q (w 0xac40188bb1662 0x11439c80550902 0x28b2171c2430f9e 0x14dc5658555163a) (w 0x131416f83c90a56 0xc9c40586610d2e 0x203c015880305c2 0xbfc02a848116ae))) (q (q (w 0xb8c3e780450e72 0x196443a88da808b 0xb7e244899080ab 0x8bc27881df0999) (w 0x17d4075801f004e 0x9a413989ff0c2e 0x6b415b82bb148e 0xac4db880e84d3)) (q (w 0xec41a942738f9e 0x2d1a170c55306fa 0x374448411f823e 0xc8e22c84c085c7) (w 0x161a1b1c4870b61 0x11744ab88a90842 0x176c03886c104d2 0x8a400f82470e22)))) (q (q (q (w 0xaec52382d5045e 0x1924364864b056e 0x6b42e486e10c62 0x20143ef82fb05fa) (w 0x1143d187bb0ef6 0x200c01582730b4e 0x175a022c7cf16a6 0x11b2134c07700e2)) (q (w 0x14ac2a94379809e 0x130644082288947 0x1d5a291c1df1159 0x10a41704605962a) (w 0x185e2cb804485c3 0xf92320c25f0aa5 0x77c16e43e587c6 0x182c51b858e85bb))) (q (q (w 0xb22328c2cb059a 0x278c06782f91492 0x182c01e84810d16 0x14ac022825d0462) (w 0x8c63e7812703b2 0x196455282611271 0xac401886b0d8a 0x1a26265856684c3)) (q (w 0x5a40b38027023d 0x8f427c806b0ba6 0x7640ee887b09da 0x14645658509034e) (w 0x18340cd8291123e 0x192c4b888e70b92 0x2002345c4cb0dc2 0x8c436d803d1482))))) (q (q (q (q (w 0x8c63e782431692 0x247c1e489c70765 0xe0c11884a31516 0x201c295849f0a22) (w 0x8c6447867914e2 0x6d4366caaf143d 0x24b4345860b0e23 0x196432882311012)) (q (w 0x259c538886b04c2 0x1f7c3ab85970d72 0x1f3c3bd8807100a 0x202c022802b0562) (w 0x154c1bd809a8463 0x5cc37887388ca3 0x8c443582610cb2 0x202c139802b0f9e))) (q (q (w 0x1b1459c832a8463 0x176c59a42618cb2 0x1694129824f05f6 0x1da607888b68d17) (w 0x93c17d861b1589 0xcac19384cb04a6 0x1b8432c82610c96 0x1dec40284f510d6)) (q (w 0x9863e780450562 0x1a4c27a868b1695 0x1f7c43586c50d6a 0x186e280877b100a) (w 0x1bec0bb8aa50b49 0x21ac12a87570d8a 0x1f3c27a890f0c36 0x186e2d388030056)))) (q (q (q (w 0x169c401802b04c1 0x8c4139861b1012 0x2b6c24f42318f46 0x8840cf861712f6) (w 0x98611882730a56 0x163a30dc06f0785 0x144403181fd042e 0x98430b897b093e)) (q (w 0x9cc29582310442 0x986125892283fb 0x7f611881fd1016 0x16842d2841f0b0d) (w 0x1a2e4e985288b0f 0x13ac20a83570c79 0x13cc1f183530d5a 0x154c1bd86fb0a52))) (q (q (w 0x90c12482450aa2 0x143428c839f121e 0x185c40684cb110e 0x201c40287df0a7e) (w 0x239c0ef85a70fc2 0xac370864b12e2 0x92c44e43e38f9e 0xac43583e31016)) (q (w 0x8c413981fd1012 0xe7c358852883fb 0x8c6443850d0bb6 0x167a139c4811285) (w 0x12da1f1c4eb06ce 0x1bc115441580fa 0x1ac63f7827c8c2f 0xc8243ac1eb075d)))))) (q (q (q (q (q (w 0x220617882f7042e 0x4ae2e885fd0255 0xea2fec3c90141 0x1ac0d38227047e) (w 0x2b435848918486 0x94419546b1830e 0xc463098310915b 0xd6c4bc46138526)) (q (w 0x1cc03c812a9177 0x232e13f8320918b 0x276a466c44d0985 0x2b1c4ed48db9592) (w 0x233646688db092e 0x1c1246dc44d1151 0x218a470c3d507a6 0x196416848638232))) (q (q (w 0x1f43a848f590d6 0x2c5406d870c925b 0xf5437e4947885e 0x36606c8ab89347) (w 0x269e12d81b5047d 0x26a60d2800d1619 0x105c1cd80771579 0x11a42358a0d07f6)) (q (w 0x22a4486836b0c1a 0x12244b889910b92 0x1fc43c589bb8232 0x271e41d87431056) (w 0x2b9a431c48910c5 0x143c4e749d38632 0xe4c28a49cf80c6 0x2cc21680cc8a2b)))) (q (q (q (w 0x1c2424386fc8167 0x27064e08766819b 0x276e3a2830f1081 0x125624a84910ce1) (w 0x25fa4f1c0fb021d 0x49c4a64a0f861e 0xc7e18f8ae6943f 0x28de3a284a30e85)) (q (w 0x28fe26d84d70b3d 0x26ca520c5e31419 0x16b62d685b10746 0x2644486839b08d5) (w 0x2cfa4d9c48512e2 0x26ec4064a498272 0x20143bd88010e72 0x2bac5844abd8fbe))) (q (q (w 0x229459d4ac5801a 0x2b6e09387b49597 0x3b2573c0ad04d1 0xbfc3754b0d8bee) (w 0x243e125890e9657 0xc8a598c35b1315 0x1ecc2344323879e 0x6b455447b388d6)) (q (w 0x2cd622685a49553 0x288a59cc17702d9 0xf3c4394b3f83be 0x443404b478896) (w 0x1dca5a6c00d000e 0x2d5e409877f0fc6 0x1e3c41687f50ee5 0x20f4243881696bb))))) (q (q (q (q (w 0x2d86240847c96bf 0x6bc5b1c3ef0ccd 0x10d41c68387079e 0x2c8c52d87a910f6) (w 0x1b8c45e835b089a 0x10e23d4c6e10d0a 0x19c256fc43715be 0x22a42ec8483108a)) (q (w 0x1dc0388adf01be 0x1a1443586c5089a 0x121445440778dc2 0x263203bc44d00ee) (w 0x122449d484583be 0x263610a89a89277 0x24ec39a4adf83a2 0x6b45614b658fae))) (q (q (w 0x2b1c4b98ac896cf 0x77c41c4b6990e6 0x17ac00e4b6b8fb2 0xe4c0ca401d892a) (w 0x1c46745eb8672 0x2d32008c011001a 0x105440c4b4d905e 0x20540084b6d8fb2)) (q (w 0xf5422e86e88023 0x2b225b7c4c3098a 0x1ca256bc3d515ae 0x249c4544b7188ba) (w 0x1c5e22e871696e7 0x36639480d90ecd 0x131c2618487158d 0x2dde1e9882e96eb)))) (q (q (q (w 0x2de65b7848716e1 0x2dee394844f101d 0x203a5bccb7916e9 0xf4c42a40d981b2) (w 0xbca5bec4c3098a 0x25742d84b7f8262 0x14ac56e4b81901e 0x3345448a9495bb)) (q (w 0x20fa066cb6f16f2 0x226441f4a8987a6 0x77c41e4a959082 0x115c3384b798fba) (w 0x145a5c1c3d907ba 0x1c5764b8583f6 0x2502576c00d034a 0x279c29c494190d6))) (q (q (w 0x2e1e27a894093cf 0x1f425c4c3d30ec5 0x295a5c5c7350232 0x2e3641f883915de) (w 0x1cea321c3e10c85 0x20625c7c93f10ae 0x20b441f87451376 0x84a4ddc7f50f1e)) (q (w 0x125c5644213892e 0x113c4054b91958e 0x113c39c4b938e4a 0xab4059470b8e16) (w 0x251e15889468167 0x2a7a5cac4b914b5 0x12ac46e4a9f854a 0x12c6258893e91bb)))))))) (q (q (q (q (q (q (q (w 0x256a25cc4b91645 0x2b3c48f495b895e 0x163e0cf858e923f 0x2ad23d6c1850f59) (w 0x13644d84ab5827e 0x149626c85249363 0x1a2a293c4d90a4d 0x12cc52d468b89b2)) (q (w 0x12ae25588628967 0x19da25ec4bd14b9 0x12b44664677896a 0x6e0c2801a895b) (w 0x27ca191c4af0645 0x2b3c17044af896a 0x12d625a87b285c3 0x293a3d9c3d50785))) (q (q (w 0x3fc0c6486380ba 0xd3c3c648cd8206 0xd3e43484110846 0xcbc3fc89e10fbd) (w 0x17043b58abe8823 0x14e23c6c1a30d7e 0x8540ff49f38af2 0x297628d882294b7)) (q (w 0x140a431c00b10c5 0x2e52281c90d126a 0xb2233ac54b0cea 0x25fa14fc29f15a2) (w 0x2b464138829124e 0x14f246fc8df0bb9 0xa140c7421f843e 0x1f3c22687d29647)))) (q (q (q (w 0x7dc1a28a6c8f9f 0x275600089d4868b 0x1cd21a4c349123d 0x2e5e3ee87d312e6) (w 0x2e66414844d101d 0x20f25cdc2930eed 0x2a1c39e4b9d8996 0x2cc62658b30950f)) (q (w 0x2e7e405844d1049 0x2d0a20ac4150eb5 0x72c0dd4b438102 0x72e12582288377) (w 0x131c34d86631115 0x3fc55a82c88453 0x24143404ab5850a 0x275c54a4ab5956a))) (q (q (w 0x2e8e2cc8b9e9743 0x16644ae84f50d9d 0x165c5d08ba3089a 0x2e962cc81fc9743) (w 0x1a541b14ba7889a 0xc645624363890e 0x16ec288469585e6 0x7c45624a1d943a)) (q (w 0xf4c11446958d2a 0x28440bf42298076 0x1fe0b8807f00b6 0x8a4226845d1541) (w 0x9fc4ee42298562 0xbcc17881fb03e2 0x284636d82f903e3 0x2e842cb803b0496))))) (q (q (q (q (w 0x26264c4803a9543 0xbcc17882850319 0x3f607e8768958b 0x1964164886514a9) (w 0x7644d48329059a 0x2c2440382f90632 0xa142cc8ac505ee 0x2a8407e8aad0026)) (q (w 0x8a401d824b1742 0x1d5a07ec989089a 0x1da62cc8229957a 0x50c09c814b0b2e) (w 0x4fc11448658076 0x2ab42cc8149026a 0x113407e88650b2e 0x1a4207ec03b1312))) (q (q (w 0x2be2432c13f0262 0x26bc17946e58dca 0x206452780631313 0x202c2cb883f0dca) (w 0x11941cc46e58016 0x22a44a6883f11ce 0x20e40ec828712e2 0xc6c2b782f305e2)) (q (w 0xa1e40c84ab0e8a 0x130c14c81530621 0x1a4c2d1810b064e 0x91436485f90cb2) (w 0x5a442d86070c06 0x1b94083876300fa 0xb4c01d85a7019e 0x1a540df882d0f1e)))) (q (q (q (w 0x13dc3384107905e 0x25042ec84850906 0xa1c06880d51152 0x20b43fa878f1032) (w 0x258c23d40d58092 0xbe45a5415380c6 0x3540a982f3050f 0x1c94083807f0ec6)) (q (w 0x35607e8ba110aa 0x165c5d08b391421 0x26ec18d81f0820f 0x7c603e87a882a7) (w 0x202c52783931072 0x2c41687f50f1e 0x1d8c0a98599107e 0xec06a8597020e))) (q (q (w 0x16f206ac0fd1742 0x22342bc847b0a1e 0x41e27288eb0902 0x5dc035837f1211) (w 0x17f44a5415382e2 0x28741c1809106b6 0x1e14034832506fe 0x6ec0a987631376)) (q (w 0x165c35c81a712de 0x1c9416680f10592 0xc640ec89a9020e 0x202c5cf82f90636) (w 0x2b141c082f71612 0x1a0400982850b32 0x20bc5d0803b01aa 0x165c4dd409181fa)))))) (q (q (q (q (q (w 0x4e40a580d58ec6 0x352078c03b0286 0x1a040a48135027e 0x3f401d809101e2) (w 0x356487803a8123 0x3c60ba82d10e09 0x21ac32c88a9111a 0x5cc54d874481fb)) (q (w 0x7f2083c8551672 0x5c445080cf086e 0x11ec23c805d07d6 0x41c45480fd0902) (w 0x223c34387d90076 0x178c5b6803a81fb 0x13a41e34107911e 0x2dac286807d045e))) (q (q (w 0x54e1c183931072 0xbfc54d82250dbd 0x298c0ddc74502ce 0x41c0a9847b0942) (w 0x18c447380fd0ec6 0x17244b885e30cf2 0x2e843ec803b111e 0x1d1207ec0d50122)) (q (w 0x196409781078de2 0x2db43b1415390d6 0x1f6401d81530533 0x1d8a0a9c88f0bc6) (w 0x54c0a2813b0376 0x1f6401d888f0bc6 0x24406a80fd0222 0x54e5d388a881fb)))) (q (q (q (w 0x21ac32c80f1111a 0x6ee44785e30532 0x21ac32c80f1020d 0x102c25c81fc81e3) (w 0x120423d84790706 0x2e9c44786791152 0x1f640dd80f10ec6 0x4b444640f18d02)) (q (w 0x2aec3b141bb8282 0x223c45485e30376 0x1a040788ba70222 0x354048803b01fa) (w 0x1ce424489428123 0x7d44c440d59002 0x3f65d389d681e3 0x7e459e40f181e2))) (q (q (w 0x3c607880908533 0x2e1c226859901a9 0x4e40a5886b0d26 0x2b1206ac0f101fa) (w 0xc963f080f18de6 0x19645c3844d0b32 0xe6606a80fd10d6 0x12ae0fb828505ed)) (q (w 0x12e65c3844d1559 0x1df400f85f501d9 0x1d5c4d98a0d129a 0x178c40088050e72) (w 0x11642cc850f911e 0x2e1c226845d08aa 0x13d4370864b1092 0x52409a813f0562))))) (q (q (q (q (w 0x35425c80a30222 0x11e206ac0fd0732 0xc6c56240fd8942 0x202c5cf87308733) (w 0x5c44508687019e 0x21ca25cc089111e 0x5c404388e11746 0x24425c868101fe)) (q (w 0x2e7c45444b981aa 0x17fc04b81548b93 0xbfc4358a9b05be 0x139439281770e0a) (w 0x1d1440c888d05fe 0x50c09781450fb2 0x6ec0a940978222 0x12e404b8681027e))) (q (q (w 0x90c557409781aa 0x1a5417c81b50db6 0x19c2097c1f505e6 0x7c06f85d9168e) (w 0x250417e877682a7 0x21ac32c83271406 0x25604a832a82ab 0x22a40aac48302a9)) (q (w 0x26cc5d387f50f1e 0x1f6440c81270377 0x172a25cc82f025e 0x26643be801f0152) (w 0xbfc258849102ce 0x1fd43c7874514c6 0x223c2f18763105a 0x108443644918fb2)))) (q (q (q (w 0x256c24881510932 0x1fd445488730742 0x21ac3498049105a 0x4bc25c8ba308c6) (w 0x12463b1882f0b4e 0x4c3b182871589 0x2062258c0d50d02 0xe843fa878f02aa)) (q (w 0x202a0aac8a910e6 0x11e41f5840b130e 0x1a1c454848102aa 0x1f643408ba7111e) (w 0x2445d084910962 0x1722048c0d5012e 0x4e40a5888d0b32 0x1f620aac09101aa))) (q (q (w 0x6ee08888190376 0x12463a282ff1695 0x5543ec81bb0276 0x24406a80970ec6) (w 0x52444688a882ab 0x1cc0a941bb826a 0x20b43fa878f1016 0x59c40c89b3129a)) (q (w 0x120c2cc888f0bc6 0x25c3b188191152 0x3540488ba30222 0x54c09b849082a7) (w 0x1a045d181bb0fb2 0x35404b876302aa 0x2ac4e540918122 0x35604488a0812f))))))) (q (q (q (q (q (q (w 0x1134552817716b5 0x21320a9c9911152 0x1ce43a38155889a 0x5dc03f41bb8912) (w 0x1cc41ea80cf0dfa 0x113444788730d0e 0x54c31481bb1002 0x10b40ae407f8b2e)) (q (w 0xbc4151859100ae 0x120418d85c105e6 0x21ac34988a916ea 0x5cc552817500af) (w 0x420a9c59700fe 0x247442882ed04b2 0x1e92008c1f50112 0x54c37e801111ea))) (q (q (w 0x46048807f02ea 0x1d643ab81550ec9 0x462cc85970022 0x28fc39681f10e8d) (w 0x1a1c36484890822 0x1b844e3844d1152 0x1fe0af8229111e 0xbdc179852f1195)) (q (w 0xea0a9c1fb093e 0x1d04097407f80fe 0x2e620aac4890c52 0x201c39c88ed025e) (w 0x21ac0aa88a9089a 0x165c4bd815300fe 0x61c0c4856680ff 0xd6433885d902ab)))) (q (q (q (w 0x277c4f080e501be 0x1464285415d87ea 0xbcc2e1846503b2 0x20ec03b831b02ce) (w 0x178c0ae88430f26 0x25c4473892f0d0e 0x1b843648a3f12fa 0x130c24284830902)) (q (w 0x28ca03bc88f0d2e 0xbcc2e181bb83b2 0x202440784cb0636 0x10442408077101a) (w 0x1a5c34384c312fa 0x1de4b888e7111e 0x158c1fd83a313c9 0x257418485031306))) (q (q (w 0x24bc4b88b811732 0x1f7c43586d10dc2 0x29ca1acc80d100a 0xc6c179819b0376) (w 0xd6443741bb8d2a 0x132c0dd8b99090e 0x1164403880d1012 0x239c03b844d08aa)) (q (w 0xb4c158803b12e2 0x20cc09740778092 0x4bc40741bb9086 0x12140dd815d100e) (w 0x25f42088a3f0906 0x223c34380491152 0x126370892f0d92 0x2e644ae85191309))))) (q (q (q (q (w 0x2d240978aaf15a6 0xbb4024844d100e 0x165c048807703ea 0x15c0bc80d88093) (w 0x15e44785e312fa 0x11345cc84871701 0xec43586d100ae 0x97411e405782be)) (q (w 0x138417c800d00ae 0x127c327852f05da 0x1240fd85130ade 0x25ec008809100fe) (w 0x7c401d40498b2e 0x205c4b9881d025e 0x25ec04881530e76 0x20543bf88130fc6))) (q (q (w 0x113400885971036 0x7c202bc0491002 0x205c3bf88130fc6 0x2c44f240779002) (w 0x167c2b1856109ee 0x20744fe848f0af6 0x264c03b87a5025e 0x1964362892f11ce)) (q (w 0x132c37089711152 0xb4c158881710d6 0x113440a88130fc6 0x15ec33240779002) (w 0x127c28c82f9103a 0x1dc0fd85130ade 0x25ec024881b00ae 0x4600880910b2e)))) (q (q (q (w 0x42024c0811429 0x249c50740118b32 0xa7a02bc81d0e76 0x132c1ac4077928a) (w 0x113422a84591012 0x1fe49388a91322 0x36658d88db116d 0x1fc454844d1019)) (q (w 0x3641428381124e 0x279206cc2d30562 0x1ebc2b383650afe 0x132c1fa84350146) (w 0x2d7c407884311a2 0x104451f8483090a 0x1a1c454887312fa 0x1b8449786c9111e))) (q (q (w 0x132c1ac8990825f 0x2e644068809090e 0x4bc226845508b2 0x1a220a9c2b1025f) (w 0x1fec13381bb87ea 0xe641c087e10fe6 0x166416980d902a6 0x36600886e1125e)) (q (w 0x19644be87ff01e1 0x16b44c840f190d6 0x20144ae8153890e 0x115422c8b990fbe) (w 0x21ac36880f1089a 0x1b6c1218a3681e3 0x22a443984890792 0x1b6c0bb8a5283e3)))))) (q (q (q (q (q (w 0x7c42268aa50452 0xce41cc8ac505f2 0x1404078852b0a22 0x25ec048853f01b2) (w 0x36600885990076 0xbdc28b8339031d 0x1d1a078c4ab03ee 0x22a42448739109a)) (q (w 0xbc402084a683e3 0x7c41cc831b068e 0x444bd80f1025e 0x10606c82b105a6) (w 0x10422687910649 0x83419340118022 0x210c3fe8a4b0656 0x25044368659090a))) (q (q (w 0x10643588a912fa 0x462cb85990021 0x25b422685991001 0x25b2008c0110122) (w 0x24400881fd089a 0x1b4c3b840118b32 0x163a06cc185030e 0x7c656e849f042e)) (q (w 0x8a62bd830106c5 0x7f4226896d0121 0x19bc11488d0853f 0x1b440a9422991aa) (w 0x8443bb415390d6 0x188c4fe859f0b5e 0x1964247857b0602 0xe8443586d10d8a)))) (q (q (q (w 0x8e2176c8731152 0x2b72192c25d036a 0x293a1a3c49f042e 0x2b141acc0630016) (w 0x2b121b1c5dd152e 0x5bc570439993d6 0x2b141ac82f282df 0x166400889af0bba)) (q (w 0x12460c7838086b3 0x129e45484810f4d 0x2b3c04cc5bb0131 0x22644db87da8957) (w 0x12e616a83268963 0xfac1c185670a1a 0x239c240847908f6 0x22a42658659125e))) (q (q (w 0x20f443586e112e2 0x139625888430fba 0x2344205898703f9 0x11e423d83eb0726) (w 0x223c45486870902 0x441ac84e50962 0x286a008c359174e 0x129c00842a38546)) (q (w 0x43a008c359174e 0x421acc37306ee 0x11343b440118b2e 0x4e4314803b1152) (w 0x25f446843738286 0x4d45b944b1919e 0x2032258c4b109cb 0x1134524880100fe))))) (q (q (q (q (w 0x4415885990962 0x1fe008837305a6 0x10440d88991039 0x2da2020c07f174e) (w 0x17c09c80498092 0x1fe04880410022 0x4bc40d88c700ad 0x1fc02bc59905a6)) (q (w 0x1ce203fc0110562 0x16642268b9910a6 0x17c09c89ad0486 0x104008800f0016) (w 0x44158805700fe 0x233a020c599053e 0x125c4bf40578452 0x1a4433788d1061e))) (q (q (w 0x1fe09e81490296 0x77c5bc89730e85 0x4be5cb89110dbe 0x4ec09780490075) (w 0xbb2024c11100be 0x19bc468832d0302 0x2444193412f91aa 0x4dc4358b970cb2)) (q (w 0x1fc024812f825e 0x244020807f174e 0xfd446440418022 0x233c33788d1116e) (w 0x25ec4c0811109ca 0x1f7c40281528093 0x115422c880112ba 0x16640248b99089a)))) (q (q (q (w 0x10404885010a7e 0x113445a40498022 0x234445b830f092e 0x52434885990cde) (w 0x444c08049027a 0x42024c04112f6 0x1fe020897b1302 0x210c0ae83f506f1)) (q (w 0x4ee4be84830822 0x206c40e82ed118d 0x27040b3813b0fc6 0x249c1d08a3f025a) (w 0x178c343868d125e 0x1b8445488730d8a 0x44406c886b111e 0x12403f805703fa))) (q (q (w 0x1245d385990022 0x25ec4c0812e80af 0x1040248057174e 0x12625380418022) (w 0x253434680ab08d1 0x1d5c447850f0912 0x166440087df0e72 0x2ab40a1813900af)) (w 0x113400881110562 0x12422c845508ba 0xff 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,824243403197522014),(10,657604719695413264),(13,3033037474736217297269997036726999103628779534),(14,263428182966041406194467411115144646759735649181507598),(21,95),(29,11677712430),(30,1139543212648267957),(32,9298248984873744998494),(34,117660227911766),(36,8929048364081021173848),(42,11843327642267988451354),(43,2431030339587841262221687183710676419040460824),(50,47193029763942231168648880212066566154),(51,3959816221),(59,467997858884264306003884032134),(63,599228872371199572913720926302),(72,1080964524876243038),(74,175927296401423),(75,282280555275775397087943393303),(76,626470506071744914045481230512),(77,76473265980763713637466300),(89,134700644655253),(92,873796744135131270),(95,133055739748507),(102,106394770266968808303108190),(106,7932924206644854997131),(119,842260551761551502),(120,581900129672843494267743715462),(125,7932973744041330139274),(126,1139531116342124698),(131,1441283832623792187),(137,123615100178952994481725446),(143,117570471193471488694116358),(149,1825580289944514897476308764278790),(166,837756402579759239),(167,981886983818403975),(170,203417369329699),(172,128105319817359),(181,986406529451376787),(182,131953073455153),(183,7158160955549053804682),(192,80273610948643),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,14905419600110310195234),(202,873791246241448070),(203,873797843311214726),(210,107214464712872),(212,247607957051772773401360482314),(217,10846928735012546469894),(221,13651108587332195508274),(222,100066833784966),(228,8892141388778314014750),(229,1360149213027319846),(231,1139531114798727325),(242,163425616307353245215308726278),(243,432),(244,10994736881380184383498),(247,1085496717980590253),(248,76473487400253688703828142),(254,14362820694),(255,1053937981860438154),(256,1053944578930204810),(257,1053944579064422538),(260,6510313560),(265,114852565067384285721010205),(271,76171182140359338062487722),(280,33067857343278268256500813882572209388418291269666),(283,792729752825061391),(285,792729752825872427),(299,2271877479334687806636249575604240),(304,925743),(308,122406174417886809864421391),(313,193528878473313),(317,11289668611578937106450),(318,11289920815357093109778),(323,12684369951),(325,1089973376620331187),(326,1089971177462849682),(327,491568),(332,1058470171944280203),(333,15385107008019447037972),(335,7896044233692686327902),(337,139102986346675),(341,61147003104703472063191119724500549698),(343,7859263338288086687922),(346,483357),(351,846779546699489450),(359,12416630936),(360,21475221521),(365,7505387856700126030729720984199195),(366,11585037196439035723823),(367,436900847009005597),(368,8892326058356624605360),(369,117570471175457090184601610),(386,3187027),(392,2515266397298923014271456770277404),(399,1139543211641249949),(401,193520556802121),(402,1085468127255675049),(406,80273610948675),(411,1085495066901217414),(416,14794739153262386675778),(418,76171182131326297667141807),(419,76473450479738993235148974),(420,9298244509314483323048),(423,73148646149317537614151818),(428,7416487435122425118868),(432,13423403142),(433,4908885406505379406583762569609350),(439,1139544862318485692),(440,1085495067035623600),(445,132506990485680),(446,132505715417264),(447,131951059410991),(448,76473192009122789901680778),(450,247615514018863101733507317766),(455,12175328519691929477130),(456,1139539913509396685),(458,119860459298954),(459,128656552321162),(460,58639839069354977142194310),(468,1062978719844114637),(469,129207784546474),(470,481936843349909530),(471,9298244509318241452204),(473,128104850071694),(477,111230510303786039700488240),(480,76473524199153047258488986),(482,981871587366625310),(491,79172421288017),(497,13873563895874835988553),(498,8892357580805304238225),(500,986391685037965469),(502,2028466291749516060052333485178886),(510,12470404365078758055954),(511,12470512451469814947858),(512,12470512453668838203410),(515,626471110534645705914879328410),(519,995413179554291858),(521,1089990970819895442),(522,10552249231685653585967),(531,25233883249),(543,8080642289266014240910),(559,8412692696941886718105),(560,62129386946608),(567,73146911988722182323912850),(568,792729753027223687),(584,5132029044302060292531397067882630),(586,123314123386407213708361757),(588,2515266406971510306941989988876316),(589,1139544312226996437),(591,1139543212648317098),(593,1139543212648169648),(594,9335079443521531822237),(595,139094731243608),(597,76473450416684750496833712),(598,12987642820769193140311),(599,1558304301117038618),(601,1504252309159936014),(602,7017998479299053705291418459914246),(603,1288079525166702606),(604,175925820284971),(605,1288077325875011598),(606,3154370582),(608,26391433527334),(614,194621209395299),(615,9003105586046356021395),(616,1859799),(622,124806650757288),(638,14020088508102268911676),(639,15638003880),(650,1062978719373934731),(655,8929066404872709161106),(657,481918149437308975),(658,277331515939561726010775109666),(659,307042076882487431396084695084),(660,13429788193594314162220),(663,1085496717980573866),(664,8929070911221921120426),(665,139100838338653),(668,9335151511563211866284),(669,824250551701291150),(670,9298240006267967209642),(695,1058449279075721355),(707,13873626950668336824372),(713,16443482301),(726,517249969260297448407461202620828797698114),(732,1094477526070542490),(741,14351864145614343323654),(742,1666400589322010674),(743,14499438098204019736582),(744,14647012050793696149510),(745,14315123789751604543522),(746,2312442300355490579888528234397714),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,14698438810),(751,231450889044006),(752,990912328639144083),(753,3514655),(754,3547451),(755,3481963),(756,4612194984016132948048),(757,8670956114573656211590),(760,3481873),(762,3186967),(765,3514649),(768,3514653),(769,3383583),(770,7896026205551489368087),(772,391853851592048654),(773,963869287847886934),(774,3547423),(775,14499591230488700059682),(776,4612194984015730294826),(777,2515266397298923009767857142906908),(778,14499591248083033849922),(779,1360113478899417105),(780,986391133402873998),(781,12322848423588384858129),(783,3186987),(784,2150183021712667094620374800023562),(785,68725785452592),(787,202317723697169),(788,1135026963334570077),(789,1085497266260017296),(790,423364206314962958),(792,3547439),(793,9335115471769533120691),(794,3186995),(797,3350835),(798,14647165200672710262850),(799,1139544862318485724),(800,1085497266528444561),(801,111225787599529899735777297),(804,3547447),(805,3449191),(806,117657945514076),(807,129207784038539),(808,76473450484243692709707952),(809,87421510336535),(810,986399381686542483),(811,80273610948709),(813,139104060407989),(817,3547457),(819,2028448957264014187361744988487686),(820,3318099),(821,14942313105852063088706),(822,711649014735487006),(823,1089951383434608754),(824,15052993570294320398402),(826,4169432582853730107406),(827,50032745693198),(828,3514703),(830,986406526565638286),(831,1053958323832209555),(832,1080944184179867760),(834,3449175),(835,3514711),(837,307042983687456028022492430370),(838,3514715),(839,916177787583101432530488442964),(840,702641815480746012),(843,3514721),(844,1053922586415644778),(846,1288077325875011610),(847,2908499),(848,3383655),(849,1085497267870892232),(850,1914089222441615402),(851,986391134678106271),(852,103915594293390),(856,282270278373146871828672757766),(857,1917155),(859,13651108582383788974135),(860,1859767),(861,9335142488417951441051),(862,684627416971264024),(863,9335079443522806939842),(865,3357699279667662995487),(867,132505110683753),(868,3449209),(869,1504261105521451088),(870,8633913992795529773222),(871,7785480286),(873,423370803921633306),(874,1026919683100868776),(878,3383631),(880,3440734),(881,3473502),(883,1558304301049856026),(888,21475319837),(889,2621629),(901,7895909108658951888924),(904,70729023460506727251017897),(905,73148646126798443791212718),(907,837753100084912186),(919,2842718),(934,58830046847058),(935,175938840789109),(943,810742502202261534),(949,1139543762806735053),(951,819735405792378934),(953,2028448957264014187371642338213922),(955,31737402160198258094604322),(956,1053937981860438171),(958,14315123807345938333762),(960,3579091739248066789424),(962,1139539913039519898),(964,8633918497494601515146),(966,626470808782806145974608036021),(970,29058629680),(972,1135006073687965820),(973,55011991501149145550733358),(974,73148646153823890047664332),(976,202317723664401),(979,139102985633880),(981,1026942225639678146),(982,247605539200129040543652315146),(983,522480785271013458),(985,12322861942083848118286),(999,117660227149882),(1015,11326598117525976858630),(1051,9298248983227028275317),(1058,94904624852840169098043423),(1059,1504264404458987594),(1061,24025825315),(1062,63228026224727),(1063,2629919),(1064,96218677321870),(1065,68725785362461),(1066,131951596798041),(1067,1288079525166702614),(1068,3547184),(1069,423364755332448270),(1070,3088705),(1071,7785480240),(1072,837722313356206107),(1073,73148092724462484783751307),(1074,6899798441129537486876),(1075,206715971575896),(1076,1053962723422060682),(1078,7785398360),(1080,2891870),(1081,53332622901328),(1082,623994626214584604382704558251),(1083,132502963167313),(1084,3481959),(1085,517972787328499750),(1086,846779546229530781),(1087,86867861430287),(1088,9298001285247925452954),(1089,76472970792326687528386754),(1090,819751350858604686),(1091,13355929156955920621615),(1092,1058448728514674830),(1093,21475762223),(1094,8855419025868775497821),(1095,3506270),(1096,51680335159311),(1097,51680737902614),(1098,1080949679992578107),(1099,15839617219),(1100,68727195025496),(1101,28723388447),(1102,3375152),(1103,8965991420966902775942),(1104,968374535870169230),(1105,175930249535536),(1106,15089999657227509891106),(1107,1062978716488294539),(1109,32989308600346),(1110,21475172369),(1111,1139543212648366288),(1112,1139543212648317130),(1113,3468258128225397555214),(1115,963850593868234838),(1116,2892097),(1117,1612342548507320367),(1118,3481935),(1119,28412708573288342992797710),(1120,3449143),(1121,68727262117948),(1122,1825580289944514910987658006249487),(1123,707150362641645626),(1126,7158160953350030549130),(1127,981864992377716826),(1128,1134987379708313724),(1129,80273610948704),(1130,837749804301860922),(1131,423388948615282714),(1132,3481903),(1134,12765583798204147130397),(1135,986395533261389980),(1136,131951059804241),(1137,563003285842837578),(1138,14765744323),(1139,3416427),(1140,3383607),(1141,7785349180),(1143,157783609884694),(1144,16980418780),(1145,2810143),(1146,6308618257),(1147,423368604764200974),(1148,1053963273782313164),(1149,117659958714422),(1150,3416445),(1151,16980418748),(1152,842260551895662682),(1153,1058448728581857446),(1154,842269348257251467),(1155,21475860509),(1157,2892111),(1158,3416411),(1160,138548934582331),(1161,196820165247014),(1162,1053929181941620766),(1163,1089999763288121374),(1164,128650578780256),(1165,981870487116439579),(1167,132506990280872),(1168,51679127060494),(1169,48),(1170,120410079993883),(1171,138553096110173),(1172,202317723697232),(1173,972895727079022663),(1174,819741997224288271),(1175,3449203),(1176,109417084343102678267330634),(1177,132505110650929),(1178,3416435),(1179,76171219020309195453202601),(1180,1693529397926690904),(1181,12765628837499559469085),(1182,134702725243050),(1183,10551960980964509982742),(1184,6980091992),(1185,193521630584924),(1187,711652309847171095),(1188,32989308665882),(1190,51679127093270),(1191,2028404384168011861222355525255174),(1192,2170465435547780508135207559380998),(1193,206715904262229),(1194,51679127060497),(1195,206715971444761),(1196,1657386792527921249),(1197,23623114825),(1199,1094478076094898330),(1200,11142315338119445266446),(1202,1134993975368638494),(1203,7651115062),(1204,270242369075757070),(1205,70729023460506175280332935),(1208,3407966),(1209,563003286044213277),(1210,990912328639144095),(1211,1139544862318100653),(1212,1612342547366469679),(1213,1982691),(1214,68725987041368),(1216,129207784136843),(1217,563013732344250460),(1221,196820165476422),(1222,1026919682966642856),(1223,12765561280205473407007),(1224,53332622934096),(1225,1630361895557636173),(1226,986403780672577675),(1227,1396163716932059167),(1229,132506990542936),(1230,157232243359761),(1231,12507189738243388162054),(1232,8670987639222433071242),(1233,981863890114265169),(1234,1504253958830006342),(1235,824254950418817166),(1236,1026919682631098536),(1237,129207784521837),(1238,7158129430352400441490),(1240,277331515939597768003812868140),(1241,436900847008981018),(1242,21475860539),(1244,1711436585595797564),(1246,15089945614031377539106),(1247,196819158491177),(1248,9298140884736309698590),(1249,1139543762471190740),(1250,103366642786331),(1252,7383693401798483610300883088785451),(1253,282280555275775397087943393298),(1254,6937420966373282454330931436748870),(1255,15906463915),(1256,29922832695026112912244742),(1257,1139543211641364653),(1258,1338782651207984607975840436797446),(1259,62128917299288),(1260,1085496717980950733),(1261,1135039057962598461),(1262,76473487395749536770457772),(1263,12618090910408166268950),(1264,12618090910408166268998),(1265,4381532847245344948419111842562184),(1267,9335151511563211866289),(1268,104575551798932480008347677),(1270,648596970684858415),(1271,1058448728716075162),(1272,96768768655375),(1273,9335133493863080362101),(1274,1058448728715903115),(1275,55011991293981364339523600),(1276,133051108442204),(1277,123615100291544634567647238),(1278,21475860533),(1279,14315123789751940145186),(1280,13429788193594314203180),(1281,21475319861),(1282,14905419600110645796898),(1283,986403780672577695),(1284,102816485294234),(1285,1666400589322141778),(1289,96768768532615),(1290,1085463728873414798),(1291,1058449279075868826),(1292,1085463729074946190),(1295,423388396711567382),(1296,1085463728604979342),(1297,1630361895557619754),(1298,73753109036604657726046386),(1299,6899902026121131114550),(1300,8670987648018593210506),(1301,1094478076094660755),(1302,128105319817350),(1303,103366643761299),(1304,76472970792326687394119834),(1306,1103514961828012178),(1308,1950085030084952078),(1309,8929066404873044705419),(1310,4624869764775942602002249773301894),(1311,25233760344),(1312,1932094270001618958),(1313,1666395641519890514),(1314,1878064824006098994),(1315,1396179110363324454),(1318,1139531115805270173),(1320,1089992620221554834),(1323,1666395641519890482),(1324,86871082655759),(1325,1053939631262097546),(1326,1053911039865626720),(1327,100062000963623),(1328,85770296361021),(1329,8855274911783164182555),(1330,702614322387607579),(1331,1504264404458881038),(1332,1062978719843836079),(1333,8412526042313250930856),(1334,7158183480145401471146),(1335,7158183480145401471149),(1336,139104395583661),(1337,1139543762470928564),(1338,8670843516337842946223),(1339,102816753819818),(1340,101716571013289),(1341,76473487157030168680571050),(1342,8634062613231090950282),(1343,52594139911488624389079174),(1344,1062978719844090060),(1345,788217356300238983),(1346,842269349196808334),(1347,85772108242972),(1348,1090003058870198353),(1349,1139543212648366256),(1350,1504261105521393734),(1351,827014675118119710667733123086),(1352,968370137823658119),(1353,8080642281020750913695),(1354,9298249016208349970520),(1355,986391685037899935),(1356,73146948904731627220058258),(1358,1139513522210095274),(1359,1139542662825058485),(1361,10201276503),(1362,14362542169),(1363,711652310518538270),(1364,1612345847042203695),(1365,8080547694432385982598),(1366,824239005419749462),(1368,963857188186169374),(1369,824245599737683998),(1370,4868241350068433632791428345151600),(1371,1080963972637270070),(1372,1288081173628837910),(1375,76473598022154291630325941),(1376,120406858768467),(1377,1612351895698735142),(1378,58639839069354975732777094),(1379,1134986279256858705),(1380,702640713217220636),(1381,2535548817784198423396314847182882),(1382,227064788074534),(1383,16175112368),(1384,76171255841723800546426940),(1385,72846488521905530851418279),(1386,7158129430351393734795),(1387,8043483056850581823569),(1388,12281708630),(1389,6863008500583537827867),(1390,76473450479738993033724076),(1391,1049464069583937707),(1393,100615917846558),(1394,103372086783084842814472214),(1395,1002751380978961247444312219663),(1396,13651113095330339184727),(1397,8412557571359201657000),(1398,1026919682631073959),(1399,1135040163111411824),(1400,990912328102273181),(1401,1058466323049701515),(1402,68915671624569631903293594),(1403,1094478076094898346),(1405,1878064824006230066),(1406,76473487395749536770457777),(1407,9298240006267967250602),(1408,120410617364555),(1409,66195846802871445708161179),(1410,196819158753318),(1411,1396179110363324438),(1412,1139513522210095258),(1413,846779546028318867),(1414,118477903405421912725274630),(1415,981870484633411611),(1416,86446239585475346231975950),(1417,119853948862539),(1418,963870386016215063),(1419,8633913996085943459883),(1420,102264782684218),(1421,8043483057952845250653),(1422,70729023428980979902242951),(1423,711654509138894875),(1424,6862891406993494630427),(1425,7158178974346951868550),(1426,1396163716931960863),(1427,11437247068317056942099),(1428,11437499297388074328119),(1429,702640710801121296),(1430,1085463728873529489),(1431,792729753027199111),(1432,1612351896101412951),(1433,122408351372412926619615298),(1434,206715166138455),(1435,71636012991137276994363562),(1437,123315045737123898500644930),(1439,13355924648408021164079),(1440,282280555275775397087943393307),(1441,1058442681200550027),(1442,1914089222441812010),(1444,8892294512816187367510),(1445,6510051359),(1446,1080962878159519856),(1447,413),(1448,321),(1449,60),(1450,1024059),(1451,539769061058762446553242501160),(1452,6510313489),(1454,594245071879327059109264850984),(1455,9298212975316300472413),(1456,986403780672307293),(1457,156546505898354161178027518096747805097990),(1458,856725236208822016331158601759),(1459,13208386729564038422575),(1463,12987192454206232182876),(1464,1134990677303369817),(1467,131956764057681),(1468,9298212957725321977899),(1469,9298122867041077305433),(1470,12987588775371487297628),(1471,846779545692659869),(1473,1010193227901060130431339872281),(1474,1058470170803527819),(1475,7584071768),(1476,1080950778497736734),(1477,8043618171433854951451),(1478,111834936563369415197720626),(1479,86446239585475346231975958),(1480,9297861653862831333457),(1481,8855401009271242760281),(1482,183624280965134),(1484,138552827412569),(1485,259992798496344135259270774818),(1486,1135035757280256099),(1487,131955757547609),(1490,12483747926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577052,get4 s2577052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc09f813500ad 0x113400881110562 0x12422c845508ba 0x2ab422684a68093) (w 0x4402481490296 0x165c2cc829f0082 0x10625787608023 0x2282024c4cb1445)) (q (w 0x15e1b18a9700b6 0x1e8203fc3f916c5 0x7d417b40d989ea 0x4ee1428380825f) (w 0x153a0a9c3eb1485 0xd820aec4df09c2 0x102c2f0422986ea 0x15602a8326853f))) (q (q (w 0x1812176c74f0b41 0x9ac15b4363928e 0xdd62bd88c286e7 0x202c407830f09f9) (w 0x1a021bcc7391012 0x2a021fcc13f0286 0x12bc40e44118a56 0x1d343b044a7907a)) (q (w 0xac31144b18eb2 0x1396015872e89bf 0xac563861b0e11 0xac0d6862c89fb) (w 0xac1d688228a07 0x143e0d582ba875b 0x20922c7c02b1321 0x1bc00a459194ba)))) (q (q (q (w 0x17261e988188b77 0xdea20ac4151021 0xac26145f98a56 0x17f603e85028987) (w 0x1b522ffc1ad0de9 0xbcc178828303d6 0x186e22a8b408c0b 0x2cba311c4551395)) (q (w 0x1644414462d84ba 0x19960988a908b23 0x29b2344c1f50319 0x1a56193824305f2) (w 0x1b8236dc1ad0f89 0x23bc55c46df8056 0x1a5419546e18056 0xac4388b7c8d2b))) (q (q (w 0x1cbe5a786928dcb 0x1d82398c02b11ad 0x17c57b43c5878a 0xac0b2474192be) (w 0x5a6015816882cb 0x131a21ac02b0869 0xac0b344c78056 0x58e015816282cf)) (q (w 0x11a2235c02b08d5 0xac23344698056 0x131601584c488cf 0x10ea21cc02b0871) (w 0xac21b443b8056 0x11b6015846c886f 0xefa1e1c02b0785 0xac1e343bf8056))))) (q (q (q (q (w 0x1da601588b2878f 0x216a3c8c02b1241 0xac42947a18056 0x1e0601587808f4b) (w 0x24fa3d4c02b1131 0xac44947e38056 0x2056015886c8ffb 0x25c2367c02b0d9d)) (q (w 0xac44748498056 0x1b8e01586e290a7 0x2732369c02b0da5 0xac4a6485b8056) (w 0x21b601589a490d7 0x21ca01dc02b0075 0xac4f4486f8056 0x17a601585e890e3))) (q (q (w 0x1eba439c02b10f5 0xac54747af8056 0x223e01588be90f7 0x2c42449c02b1305) (w 0xac30848998056 0xb7e01582de8c23 0x2242450c02b11ed 0xac4d948918056)) (q (w 0x22ce01589549153 0x2e1a45ac02b16dd 0xac54a48bf8056 0x23260158ad09187) (w 0x2e3a3d9c02b0f65 0xac06648cb8056 0x235e0158940819b 0x4246dc02b12e5)))) (q (q (q (w 0xac47a40118056 0x246015809091db 0x287a477c02b13ad 0xac55c48f58056) (w 0xae01587a691ef 0xb040c780310481 0x290442947a7850a 0x243e11e803a9213)) (q (w 0x10e248ec06b00de 0xd8c3a849218d0e 0x8fc01d4363962a 0x23ce479843a927f) (w 0x250611e80330379 0x56611c81590479 0x12ce1c484b31011 0x2c824a2cb951001))) (q (q (w 0x19c24a3c16510ae 0x131a4a5c45708b6 0x1214262494d9172 0x45c0b349558796) (w 0x257e06885d892bb 0x199a4b1c13d15e9 0xc9a4b6c419015e 0x25c659d896f914a)) (q (w 0xb42485c90b0989 0x2940b2494d929a 0x79a052c0d10216 0x22450c40d18c1a) (w 0x25fe0a189f492e7 0x260e2d98b4f0da1 0x21424c2c00b15a9 0x90c147498783ee)))))) (q (q (q (q (q (w 0x26460ef86d29313 0x2c924ccc3610885 0x2292303c6071182 0x269619583270382) (w 0x28a448282c512fd 0x2ec43449af8d72 0xfd439840bb8292 0x26ce34389e08e63)) (q (w 0x17024dbc3f508d9 0x18340b349bb854a 0x1c51e467b8cf6 0x29dc298400d801a) (w 0x25064a08238938f 0xea4e6c2750fb1 0x1aac29449d78482 0x15dc35c8a2493cb))) (q (q (w 0x27ae444803a93d3 0x27d629a852b11f1 0xf0a506c24d0bb5 0x4c00a467b8cf6) (w 0xfd42344015801e 0x283e1fa843a88d3 0x1cf2508c8b90989 0x28763e98a1b8de2)) (q (w 0x232e46589470fa1 0x251e29588970135 0xe9e28883a71501 0x131250fc25914dd) (w 0x7dc34a4a258902 0x28de17c828e9467 0xf0a51ec6870875 0x291442444b38966)))) (q (q (q (w 0x58c1de843a9483 0x22f4371416388da 0x2916519803a8877 0x130a352c6a50dc5) (w 0x1cc1714a49890e 0x293e12189229497 0x1b8a529c07d02cd 0xbe45a94a558bce)) (q (w 0x27ce17c89f294bb 0x1bea537cb830989 0x9843d14a8191da 0x2a56060828c951f) (w 0x175254bc3e10989 0xaec1498a9b8152 0x198c3248327056e 0x248c0f38253049e))) (q (q (w 0x175614985d49543 0xb4c3bd88051541 0x177a550c0450f76 0x94c18886df0526) (w 0x1964193832b041a 0x1dec4028151169e 0x59a2efc5a705a6 0x1dec0a387571496)) (q (w 0x11b2525c1110fbe 0x157e1c48a230abe 0x4440ec8a4b1002 0xaec13382f105de) (w 0x179c48685e3056e 0x1b8c42488531182 0x94c40485d30dbe 0x28cc17c820d060e))))) (q (q (q (q (w 0x201432c83270656 0x177c39c87e10ef6 0x1143dd8a8f1542 0x5d41b145df969e) (w 0x1bec15d8179121b 0x241c12a86490e72 0x2d3c32c892303ce 0x177e3dd85df101e)) (q (w 0x1ce4407849706f1 0x292e32c86f286f3 0x19ac24a83d90b1d 0x116418381930bb6) (w 0xc9c129824f08aa 0x1dec402892311de 0x29bc10443d98fbe 0xf7422d84c694df))) (q (q (w 0xf6632c83d89543 0xc44149890d0ff9 0x248c1938253049e 0x20141ec873902f2) (w 0x11416987bb0ef6 0x2a5a1ecc5a70cb2 0x1bec12a83e10776 0x292c35a869307b2)) (q (w 0xf6612a86428777 0x94c5378aa112e1 0x5e438d8923134a 0x203c1bc83d90df6) (w 0x1f7c3bd88050776 0x196428085df0a7e 0x200c36886b50d26 0xeee2bc842686f3)))) (q (q (q (w 0x8e21bccb4f06f1 0x177c0d381f7149e 0x11454783791012 0xc5449e85be86f3) (w 0xf860fb849e87b3 0x177e2a88b37075d 0x7ac1d784f30d9d 0xde4405804503ee)) (q (w 0xf9413285f88c87 0x13cc42f42658136 0x1b3e2a9854f0486 0x15e440387e104ca) (w 0x14ac2df85c30856 0x182c18a83791016 0x293c2aa4265808a 0x181420789e88857))) (q (q (w 0x103e267819b0506 0x5f2352c3890d49 0x22c35288010942 0x7d445b8b2f010a) (w 0x182c5a48a6d03b2 0x14642958809081e 0x1f842e085bf099e 0xf0423e440f900e)) (q (w 0x4f40a3817c8783 0xe5c35288010782 0xd4c27d855507ca 0x201c28c85350b6a) (w 0x20240fa81d90b12 0x162c5a48a6d03ee 0x182c5a486510fc2 0x201c3f0840f0b16))))))) (q (q (q (q (q (q (w 0xde440580450b36 0x5a407181128783 0x29741e0440f82ce 0x13144ab801c8783) (w 0x200c037895b0492 0x1b242f886970df6 0x19841e483e50dba 0x1b3c32c865d0cbe)) (q (w 0xc6c2db83270e72 0x1f7c3f0880505f2 0xb4200ec579100e 0xf9437d88031422) (w 0x170c36784810792 0x155223ec8070fc2 0xcac37d824307ca 0xd4c27d8b5105a2))) (q (q (w 0x7423e853509f7 0x201c3f085790b12 0x1142cd83791016 0x760df83c10f46) (w 0xec440387e109f5 0xec63d185bf0b82 0x79c32481ad056d 0x108c4f4826709f7)) (q (w 0x14ac2e087e10762 0x166c52e87a30b7e 0x743dd83791016 0xbba00ec3c10c16) (w 0x99458483b18ef2 0x740cd8283062a 0x761e080450b36 0x1e8a132c3b105e1)))) (q (q (q (w 0x287c2bc858908fa 0x7418c853712ee 0x166c1bc880b0fc2 0x2d44483401d808a) (w 0xd221e0c80f0763 0x741e0447d83ee 0x1ce40bc8a808783 0x2b9c3fe43c18782)) (q (w 0xcac502886b0f22 0x160c358458993fa 0xaec2d0804b0042 0x1b240b281690572) (w 0x196432e860311d2 0x1dec4028b150b12 0x156416987bb0fbe 0x11400e880f0b36))) (q (q (w 0x5d439c458989e6 0x2d3c37d8659120e 0x203c2c4875711da 0x29b22c4c3c1003a) (w 0x162401d8a1f08fa 0xde4405801d0fc2 0xb8a23eca5d008a 0x1bec3ab88b3071a)) (q (w 0x174c28580850116 0xc342d485e7116e 0x160c5a986e3099e 0x76432188090af2) (w 0x29b40fa81f70766 0x1f7c3f0877b100a 0x74407859b0f76 0x11f40df8a5d008a))))) (q (q (q (q (w 0x1bec486873888fb 0x23b41e089070576 0x2d3c32c87bb035a 0x7440781e70c92) (w 0x293c23e87a30783 0x133e243858e88fb 0x15522c1c8750bbd 0x160c0fb823d013e)) (q (w 0x293c3f0801d08fa 0xf043d183791016 0x4fc0464589808a 0x23611e8985135a) (w 0x27bc44f85730c9d 0x8f40198589011a 0x11f42c181f70472 0x202c3f0859b003a))) (q (q (w 0xf043d18a4f06f2 0xfd4373401d808a 0x199a022c7bd0f86 0x263c0558417009e) (w 0x7c34688a910e2 0x21ac42985e302ce 0x163c104836b022e 0xde621d86ca811b)) (q (w 0xf0632c86c51271 0xf361e883cd0ce1 0x22244f780370171 0x40451d876e87a3) (w 0x221223ec595020a 0x125c2c7457383ea 0x90442881bc8b07 0xd6c4908852837b)))) (q (q (q (w 0x166e2ac859a8b13 0x132c2dbca230f79 0x17c620688688bbf 0x131c26183d513ed) (w 0xf5416f46438e5e 0x5cc0bb87330dea 0x1efc321845d0e2a 0x21bc22687be85bf)) (q (w 0x1cca321c7bf07aa 0x2ec1a74651856a 0x51c30c8a3b07a2 0xf4432887b487a3) (w 0x190c37a808702ea 0x15643dc82df0f7a 0x139425742df885e 0x1ef451484890f86))) (q (q (w 0x1efc15a87b5028e 0x5c4088800309a2 0x22c16f801d020a 0x190e1ea886e87a3) (w 0x5d438a86f508ba 0xf44399865d82e6 0x19743df43d18f7e 0x1ef420589748cbb)) (q (w 0x21ea32fc4810912 0xe0c0b587bd1452 0x131434986dd0f66 0x1e6c04386f50cbe) (w 0x11f43b7817100d6 0xad43da8a271476 0x13441e8865d0e66 0x8842ac82df003a)))))) (q (q (q (q (q (w 0x69c566416b8f7e 0x97c11f85550782 0xf541e986f50f8a 0x1efc11083c90f36) (w 0x1f1c1ad859511f6 0x23ec437816b12ce 0x1efc0b587c70b2a 0x83414a894e82d7)) (q (w 0x29408581c30032 0x660b4810d0656 0x224a052c3011305 0xfb421a410b8af6) (w 0x15e44f38a6c821b 0x1b7c265892f0ac6 0x25ec03085171072 0x2bdc3408267107e))) (q (q (w 0x1fdc1cc8a2f05de 0x132c3d740618372 0x202c41f881907ea 0x16642cb85790292) (w 0x7d441c85390d02 0xe6403081f703d6 0x2d32030c1b90fee 0x6d403083150632)) (q (w 0x30c1f587ae80c3 0x7d441c86810996 0x1eba0e1c2f713de 0x132c439886b0866) (w 0x444174853d1072 0x2bbc55a87630386 0x165c35c880b107e 0x2d3415282a90b32)))) (q (q (q (w 0x6d40d3882f15d6 0x20620e1c0610372 0x1aa4581806b1212 0x1d1410b821b0fee) (w 0x6e41fc8763062e 0xb0c17b42958386 0x70c10b82950553 0x6e43fb83988387)) (q (w 0x4e434042958386 0xb0c1774135826a 0xbba09cc1c303d6 0x1cc441f405f80be) (w 0x12342cc85971016 0x17c34081491032 0x6d4417813915d6 0x4440e180611082))) (q (q (w 0x6e414a81350e8a 0x90c51b839880bf 0x1fdc120823900b2 0x1660fa800300be) (w 0x8e453c821b1699 0xafc1644061854a 0x4e64978b8c826b 0x8e417286df13ba)) (q (w 0x1b7a0e1c2671206 0x1d8a09ccafd0272 0x22c08883830c12 0x7dc50b851700d6) (w 0x28dc4bd81391112 0x99c0cc81c30486 0x87428981388387 0x2d340f582390436))))) (q (q (q (q (w 0x25ec2cc880b0386 0x9fc133805f0b2e 0x16602c82850d02 0x4d209cc39f0d15) (w 0x17c02c82c900c2 0xb2c1668b4c80c3 0x70e54f89dc826b 0x4d439284531186)) (q (w 0x1840fb81eb14ba 0x16416485991016 0xc9a02cc05f0b2e 0x17ec2f186590032) (w 0x214c5a7886b0096 0x1e3c3fa87630f22 0xfe40974019905a 0x16407f81030d02))) (q (q (w 0x444435876280bf 0x164067805f05ee 0x2243b4876280bf 0x8e43d3806b0486) (w 0xbe402f82c10482 0x17e02c80cf0fee 0x16402f82c505dd 0xb1c4c4823e80bf)) (q (w 0x1e42030c05905f2 0x1d8c067806100d6 0x1643fb81f5119a 0x114c00c406180be) (w 0x2dc34080f90e4a 0x166416282f11016 0x1fdc0fa88cd019e 0x6602f806100b2)))) (q (q (q (w 0x16641e848d0e85 0x1f6202fca550a19 0x11ba030c819024e 0x1d6a05bc97f03f6) (w 0x164c23c412f8d3a 0x4d62b6856b05e2 0x158a0fdc2590075 0x14dc48f421b8af6)) (q (w 0x9d4369421d8332 0x70425c82b68483 0x52433f8868852b 0x10c08742a58016) (w 0x128c0e888ae8087 0xafe18d8b7e83a3 0xf1a160c31b10f9 0xe0c49242c380fa))) (q (q (w 0x39c47984ba858b 0xb363d582e0858f 0x8e416fc2590da9 0x79a13fc27f064a) (w 0x113c37442e19472 0x8245608436862f 0x283a1ccc6df0d0a 0x295c40b43c186b6)) (q (w 0x20921fcc81b07a3 0xfd41fc44339726 0x27043ad43f98aca 0x23841eb8824886f) (w 0x245c57d884887af 0x34425b446f8eca 0x11f606d843881a3 0x1c44535448d889e)))))))) (q (q (q (q (q (q (q (w 0x14de1f584348973 0x29ea29ec2e91605 0x1134261419f833e 0x164e22684c68ad7) (w 0x100e1a584031461 0x5c229bc35b0a6d 0x17ee0a3808b0206 0x21921f4c31b07d1)) (q (w 0x7cc29746098286 0x14be24e876a83e7 0x25ca32ec00f1309 0x2c05d41ed83da) (w 0x4ee005813a8177 0xb322f8c00b0be1 0xd4420142cd959e 0x197e0ae86a28807))) (q (q (w 0x3204dc8ff0135 0x614310400d834a 0x15e0a18056834b 0x1fa310c33312d9) (w 0x2c05b407f8666 0x19860a58862816f 0xb1e1ad806d058d 0x137207ac0f51505)) (q (w 0x1ac218cc319062a 0x265c183804b0042 0xc9c25d869d164a 0x1376331860d0c92) (w 0x9f233fc24313e1 0x12cc4a246a381ba 0x2dec2c1870a8967 0x2e4410446a990de)))) (q (q (q (w 0x24d41fc46cb90de 0x1b3e15186d487f3 0xe9c2a98adf0a9d 0x1ca21d3c3ab0a5a) (w 0x1b9a296c82912ae 0x2e2c0b346e9824e 0x1644352470b9132 0x272a388c8111046)) (q (w 0x209238dc0af082e 0x12240464729884e 0xe9e1d38410811b 0x1da642985e314a5) (w 0x1de63b182550dd9 0x30a3bdc07d0ec5 0xc3c3ee40c381e6 0xb7a079c9110e6a))) (q (q (w 0xd6c21a42df84ba 0x11ec528847e8f37 0x1e9e2ac897a8f47 0xa3a3d5c3d30fb1) (w 0xf3c59d416d82da 0x55a3ddc4c3098e 0x17cc2ed80c9041e 0x1ff2064c3410ce2)) (q (w 0x13d433a4157819e 0xd060368b2a841f 0x1cd22f9c3890785 0x2c3c3e88119163e) (w 0x201e12480668ceb 0x1ef2417c1df1155 0x2cc4400485f95b6 0xa9c4dd4863902e))))) (q (q (q (q (w 0x219617f88aa854f 0x2b5c4374871823a 0xce428b48758412 0x28cc43dc1f7067a) (w 0x22160708b2690fb 0x22661cd83a30a0d 0x1f0a457c4cb0fad 0x113443748b38996)) (q (w 0x189631281e891e7 0x104247fc89f13dd 0x199a1d4c52b0752 0xfc4511805106ba) (w 0xf1c44c836507f6 0x17cc3a684cb095e 0x1b8c2f388bd0712 0x163a1fdc8530d1a))) (q (q (w 0x2b4c11f4411879e 0x208c48c89309207 0x23c4367490d904a 0x20c457488048d9f) (w 0x23c626d84d51026 0xb221fcc3f91091 0xb2e4c68aeb0596 0x23aa488c8ed0dfd)) (q (w 0x96411c48eb954a 0x142a48bc1b903d6 0x1b14213491f876a 0x144a490c57b169e) (w 0x954381421f843e 0x1b1e1e486c68a27 0x6140c48a230f15 0x6140c48508924b)))) (q (q (q (w 0x87c57f83449263 0x1174393421f83ee 0x10841e58776868b 0x235c4378297041a) (w 0x2d4c4fc8923102a 0x1c9c22e87f90f26 0x24f62508af09273 0x21bc24183cf0ce1)) (q (w 0x1a5c4aa894b0412 0x91c491494590a6 0x253622e894c929f 0x11b249cc939104d) (w 0x1ec24abc86b0156 0x4844ab496d84c2 0x24e24abc8530d1a 0xc1c032497182f2))) (q (q (w 0x125450285ed018e 0x44c2eb85cb0ce2 0xf0c1b280270796 0x29c122807d0586) (w 0x107c0644065822a 0x31e4fe830f0b62 0x326117850509e1 0x6b43e385990e25)) (q (w 0x1afc2fc883b0192 0xf2c1da80c71086 0x108c104858f0822 0xe0c23d847f0902) (w 0x257440d87db00ca 0x29c4b887470232 0x59c12182470222 0x196403e84bd10b2)))))) (q (q (q (q (q (w 0x19e432588d911fa 0x2d3c0f386010bc6 0x214c36f86e31092 0x20cc41887f90f26) (w 0x209c08487b10ff6 0x25b441f80931272 0xd6c226843880cb 0x120448583c28127)) (q (w 0x31e23f84790706 0xe0c3498a2508ed 0x4440b3867b0c06 0x23b43d840c9818e) (w 0x24e2032c0650e0e 0x196032876502ee 0x1ec403288ed0e0d 0x42622688ee80cb))) (q (q (w 0x2222089c5ab051d 0x1fba018c0370062 0xadc149827d00e6 0x59c07180dd1122) (w 0x18343fc879310d6 0x190201bc1e70c92 0xf4c2c141158a32 0x1046229847c8233)) (q (w 0x196a04cc0990c7d 0x17e44a3441f88e6 0xdec04d85528847 0xfdc06f81628137) (w 0xdee4af894a82c7 0x151c28c83bb0b79 0x1ad436f86c909ea 0xeee2c78481169e)))) (q (q (q (w 0xeec42184f50bd1 0xc0c3ed43bb9076 0xbe41068a750326 0x1e4c0e285410b5e) (w 0xfde03287fb1062 0x2d3c35a81130a91 0x16741fb41139086 0x21bc5a786d10226)) (q (w 0x163c3fc8b330776 0x2d4a089c8431062 0x1ad408985470b56 0x1164421858f169e) (w 0x1fe4155411390de 0x14045a786b51062 0x163c20e84590b4e 0x44e1dd811310de))) (q (q (w 0x1fec51989b50fb5 0x2d3c32c83bb80ca 0x10b44f1849e87ef 0x229c4e184d103a6) (w 0x18fc1a284ff03aa 0x210c545852b0bf2 0x1fec479880d07ee 0x1204437844500ca)) (q (w 0x74e089883f0b1e 0xada0eac4f305d9 0x142c273839d1736 0xb5415b42ed8a12) (w 0x8e453681a70fb6 0x15e42d082ed03b2 0xc9c17c820d0b82 0x1fec3fc87931246))))) (q (q (q (q (w 0x1b7c46086c900ca 0x1b8c2f38b4f0cb2 0x7542a885190902 0x2d3c32c86df0d92) (w 0x20ec2c7841d0902 0x21bc089883f03a6 0x44e437844d12ce 0xada0e9c8a516a5)) (q (w 0x143c0d589b50d46 0x20c43c989fd03a6 0x2d3c32c86df1182 0x18e43b285990f8e) (w 0x1c9c5998b3b02e6 0x113422e8459101a 0x44c42185830e8e 0x163c43788310ff2))) (q (q (w 0x444a04113949e 0x247a019c2350066 0x13bc019823d03b2 0x1b8c2f38065039a) (w 0x155427985530a32 0x1b7c32583d3107e 0x13ba019c1130792 0x8e40ec850b076a)) (q (w 0x1b8c2f380650066 0x128c41d85530a32 0xf4c41f855509e6 0x44c1e486df0c96) (w 0x1dca019c9230486 0x8341b58455052e 0x1b2419388d70b42 0x7365a786590dbe)))) (q (q (q (w 0x8e40ec850b0736 0x13cc01981a70382 0x128c2aa85191076 0x1e4c1e9883f0aa6) (w 0x179c03288310ff2 0x90c08983c90dc6 0xe2409540339246 0x38c41d8907136a)) (q (w 0x14c3fc87930776 0x75400887c683ab 0xf1c05181670f22 0x214043866f0eca) (w 0x2d3c32c80650102 0x214c2f186e3117a 0x20603580331086 0x2ccc33584550411))) (q (q (w 0x9341ef83db0326 0x2d3c32c89fd115a 0x7560dc80108147 0x5d43b289c5006d) (w 0xc9c3a387db05f2 0x1f1c15b8907136a 0x20411f81a703aa 0x19412186df1182)) (q (w 0x28c3838b4f0cb2 0x44c49180331086 0xde3c987f91062 0x142c0b3804d03c9) (w 0x38c06e85a9138a 0x1d942d082b70576 0x95c0ba81c50382 0x1d1c3ed82f9041a))))))) (q (q (q (q (q (q (w 0x20ec48389b5064e 0x20c43fc87930776 0x230436480650442 0x178c37185e70dbe) (w 0x2d3c32c89fd10a6 0x21400840818e0e 0x2043e381d5047e 0x28c3838037076a)) (q (w 0x20c43fc87930a7e 0x248c121811300ca 0x44c54480331086 0xde21184a28067) (w 0x21ac5a982d70ff9 0xce019882680cb 0xaa040c54d02b1 0xe0c16d40a388a6))) (q (q (w 0x3f425083eb08f6 0x9c41f985668227 0x1aac35685cb0c7a 0x7142a085290d16) (w 0xda402780230422 0x18c4561822f0982 0x24d4371887903ce 0x132c02f839f1092)) (q (w 0x8f622288d682b3 0x2a32126c5950065 0x12143be42718876 0x36c3e242db8906) (w 0x36c57242ed8e4a 0x15b451a43458e3e 0x9ac4a840bd817a 0xbc023436984ee)))) (q (q (q (w 0xbe221810f06b2 0x16da023c5950039 0xca1dac7c31166 0x4e42844047808e) (w 0x15a401941398a1a 0x78c1c6850c8777 0xe36043817083c7 0x20e21efc7791245)) (q (w 0x165c00e43f389ea 0x58e090816287ef 0x822211c07d0ea9 0x10b622e88150a66) (w 0xca204c4090065 0xa0c01944538b2e 0x11de2c580328507 0xca23ec5770065))) (q (q (w 0x15c401944ef913e 0xa362ac828c89ff 0xca209c5590825 0x15d4019440d881a) (w 0xa2e2ac828a8a0b 0x270a144c2890065 0x126c01945338ab2 0x15262ac879c8937)) (q (w 0xca2a6c5590ed5 0x156451d4407880e 0x2fe2ac80be8aa3 0x2a622b4ca2b0065) (w 0x1564577456d8ab2 0x15d62ac88368ae3 0x27722bbc55914e5 0x156435d458b8ab2))))) (q (q (q (q (w 0x165e2ac88c28b2b 0x1e322d4c5591191 0x15645c645ab8ab2 0x16f62ac86608b6f) (w 0x14ba0f8c55903e1 0x156402b452f8ab2 0x17a63a0803280af 0xca2f6c6050065)) (q (w 0x15641a745b98b72 0x18062ac89c6869f 0x28d2298c5590a61 0x4d401946058ab2) (w 0x17c62f88032826b 0x147a05bc559016d 0x1564237451f8ab2 0x67e2ac819e88df))) (q (q (w 0xfe231cc5590f45 0x156447843f98ab2 0x196e47f80328c83 0x70a330c5591529) (w 0x15641a241c38ab2 0xce1fb8032868b 0x11b21fbc8950fb1 0x20444118b1309ca)) (q (w 0x162272c1470222 0xf4c4ed40598712 0x249c3888b530b1e 0x22c527823e8ab3) (w 0x9541288138847f 0x1cec37e830f0996 0x1a342af8139841a 0x61c37185e710a6)))) (q (q (q (w 0xd441578aec8cdf 0xdb45ab42af8826 0x130c437855f0742 0x214c3468b4f0d26) (w 0x71427286e30bce 0x168c46b89530aba 0xb3c1578443088a 0x2d4c106866f02ee)) (q (w 0x7640f582e91246 0x6dc08880090d2a 0x99c5a786c50cb2 0x199401c82b704d6) (w 0x1b7c4608005020a 0x8fc0d38a91028e 0xe6126859902d6 0x1224157c95b0969))) (q (q (w 0x20ac41188170e86 0x5c15b81870072 0x8fc0d381110cca 0x214c3468b4f0d26) (w 0x16640b586df1182 0x28a45488147049a 0x2a440a3800309a2 0x8fe0cc89368073)) (q (w 0xbca1a8cb711051 0x24321b6c5690d12 0x297417744139626 0xe42cc81bc896b) (w 0x170424083fa89a3 0x1344035824d017a 0xb9c5a9830f11a2 0x6044808609096a)))))) (q (q (q (q (q (w 0x28a434c8657065a 0x50c2cc8191028e 0x17a05ec039027e 0xcb60ec824d0996) (w 0x1a644808389017a 0x50c0c881471452 0x147a05ec039027e 0xac405e8389065a)) (q (w 0x233c549851e896b 0xac405e8039096a 0x147c32d44b5849a 0x12d434c81f710f6) (w 0x12d615880bd0072 0x134625a8a5d145d 0xb343d4802b1079 0x8a41b842cd888a))) (q (q (w 0x20e4166844306c2 0x2d3c32c832b0a26 0x8cc04380130072 0x12d405e810102e2) (w 0xbc2166c4d103ee 0xb341b8c0c114ba 0xb3612680bd096a 0x4e2268c57b0b41)) (q (w 0x15fc18881510092 0x1b1451f88150f52 0x83437185e7169e 0x156209cc1c10306) (w 0x162c0eb82cf02e6 0xd341bb83370daa 0x4e4222844306c2 0x8d41338281056e)))) (q (q (q (w 0x90c1788b0b03b2 0x2d4c49182f90d2a 0x4c15882d310d2 0x5c41268039010e) (w 0x1b7c4608b4f0cb2 0x140405e84b50202 0x2f425a8371059a 0x75e05e83708273)) (q (w 0xe4114823d0885 0x40409c81d709e6 0x16640b54039896a 0x2242b940398072) (w 0x2f401c80d5120a 0x2240fc81bc8073 0x9d43fe40898006 0x170429a8abe817b))) (q (q (w 0x2d1206ac1a30b86 0x204209cc6e30996 0xa5c52041bd889a 0x79c2f2826f05ba) (w 0x8a627a8ac283af 0x1f4a11ac4810411 0xb363ec823d91de 0xb3e3e288ef0f7d)) (q (w 0x264216ec0bd0f89 0x2fc126433784ea 0x1a5c15740bf8886 0x1b7a157c8530d1a) (w 0xdc64ef834d8d0a 0x4940b3804f136d 0x8241b282db0b96 0xdc406f80e510de))))) (q (q (q (q (w 0xdde429868d0bc6 0xd8a25ac693098d 0x11341044363849a 0x144e43c86e289cb) (w 0x120435f84c50fd1 0x1566527821c8a6b 0x25022aec0e710d5 0x248a0ccc19903d6)) (q (w 0xda415b455f940a 0x135c0d684cb137e 0x13c4197835d16ce 0x192426581ad1446) (w 0x179c36f864b03ce 0x10843d743698dc6 0x14dc23c43ef87de 0x15a649786de8a6f))) (q (q (w 0x28a18bc3170dfd 0xea051c7bf046a 0x1bcc2df42358072 0x79c33184e109c6) (w 0x138e28d813889c3 0xf240ae8b771041 0x934479860a82bb 0x6840d1819d1042)) (q (w 0x74c27c85a08ae7 0x1b2422c86710b7f 0x1b7c437848f0926 0x134c2b985750b1e) (w 0x1e6441087eb0f0e 0x6840d1819d09c2 0x12042e3415d82ba 0x68651e8852833b)))) (q (q (q (w 0x140a0d1c2610ec5 0x6b443944d383be 0x2e62270c76f0d32 0x15ce2d085a50af6) (w 0x117a1a9c15d06a5 0x574003445f82ba 0x12960ae84a4800f 0x101a2bac15d0da9)) (q (w 0x574441440782ba 0x182e0ae8a308b8f 0x2b4a332c15d15d5 0x5744d4466f82ba) (w 0x17b60ae85ec8cf7 0x321f2c15d07c9 0x5744b1400d82ba 0x12e60ae84b88d47))) (q (q (w 0x9fa35dc15d15d9 0x57416f427f82ba 0xe9e0ae83a685bf 0xb2a35fc15d1205) (w 0x57404c42cb82ba 0xde0ae80368133 0xaea0aec15d0a69 0x8fc1a440db81b6)) (q (w 0x2bc4cf8400847f 0xd6c2c481a1082e 0x1e44435804b00f2 0x14d62c18766882f) (w 0xda36ac2251245 0x1c1e193824305f2 0xcd435b47118656 0x1f9a2b4c5690666))))))))) (q (q (q (q (q (q (q (q (w 0xccc1a68435089a 0x10ec1df46b7865e 0x93435b87de8e27 0x10aa2b4c5690d6f) (w 0x1f2c0fb8a690102 0x1adc3d382b10ad2 0xcc419787128103 0x13c2040c0810792)) (q (w 0x2043cf81ad0a26 0x141a040c335065e 0x179c27583bf0d8e 0x1b7c371864b117a) (w 0x1fc419a8331065e 0xcbc4c540818102 0x2043fa8513066a 0xcbc1a684348103))) (q (q (w 0x16643db432f8666 0xcbc3ef40818102 0x2043ef844d0102 0x15bc56240818fce) (w 0xcac33f8168865f 0xf1a198c6630c1a 0x5240c543338876 0x6e414c887b01e2)) (q (w 0x1cc092816681e3 0xcd61f285528317 0xf96275892b0acd 0x5c2215c3cb0989) (w 0x15a6082843b8106 0x12d61e186dd0969 0x322b7c2a30519 0x7dc4c38a851412)))) (q (q (q (w 0x11ce23985c28cff 0x1ade3aa84bb0f71 0x84412582470d15 0x140ba8a7e8d8f) (w 0x4b607f812d0016 0x1b7642089b50fb1 0x20403d80750b95 0xb5417787d88e27)) (q (w 0x27fc389822f03b2 0x248c13380a90526 0x1f1436d82bb056e 0x2304130882d0f1e) (w 0xbe437188d90dbe 0x253c2ed42d596a6 0xf8a393c081128a 0xea401e43e389ee))) (q (q (w 0x13de0b984ac8753 0xe241388095078d 0x79c33186e3117a 0x12c4368666812b) (w 0xe1433b846708da 0x2041fa84510892 0x60c0c48b048893 0x1b2c1ea831688a3)) (q (w 0xb8c16d43178d52 0x8242f183cf0316 0x119e040885310de 0x12fc16d836704e1) (w 0xea41d342718102 0x1ac088867e874f 0x2a721d4c4bb0d3a 0x2d4a333c0070cca))))) (q (q (q (q (w 0x4dc0a486a987ee 0x11e424084e48e83 0x2094405840d0e82 0x298c4a4440d849a) (w 0x2e52272c7d907ee 0x1b4429867907ae 0x99c27281790e0a 0x31a272c7631016)) (q (w 0x5dc035882507ae 0x2e43a084e502e2 0x304002800b0026 0x209421984c2818f) (w 0x2d3c34984790902 0x31e06380c10e82 0x139622284c31049 0x1c9433e80d70ec5))) (q (q (w 0xd841e3835900d6 0xae4272844306aa 0x11fc23c83830902 0xd663e28741000a) (w 0xd621b0c3d70989 0x1b7c34986791182 0xa2c14e8b4f10a6 0x2d413380c70b32)) (q (w 0x1400580130172 0xea05ac40d0182 0xb5432c80b990fa 0x1d040058869169e) (w 0x2d605a80c1050a 0xbc2063ca5d0a61 0xa2e52e8741016a 0x1f6214ec4cb1071)))) (q (q (q (w 0x39c206828b017a 0x1f1205ec7631016 0x1441280bd0122 0xb721acc599017b) (w 0x1f143b1872501ae 0x30c06586a881af 0x1f643a0835901ae 0x102c05a840d0516)) (q (w 0x5cc35440b5817a 0x209205ec0b50516 0x215432140c38122 0x1d140ba8705104a) (w 0x2d3c32c80bd0de2 0x2d605a828b0fb2 0x5cc412888d06c1 0x2f639780b502ee))) (q (q (w 0x32e5a78659020d 0x22b45018a0d1289 0x5d438288251246 0x20b43c78b4f0cb2) (w 0x2d440c80bd0e4a 0x2d72065c0cb0102 0x116c1e583070616 0x163c4a78b5308ae)) (q (w 0x5d43a2888d0412 0x1c940058005011e 0x4fc0b880b5017a 0x1f6401c803b0202) (w 0x223201cc8250196 0x25f410488410582 0x2d440c8285011f 0x10cc41280cb0fb2)))))) (q (q (q (q (q (w 0x23a06bc0bd0072 0x35c176837109de 0x209401c880b0866 0x20640058013000a) (w 0x32c3ec80bd016a 0x23e0d680da8073 0x2d61c489c91445 0x174205ec08112a1)) (q (w 0x20400040cb8102 0x35e04085d68003 0xaaa083c0810bb1 0x20424c42ab8102) (w 0xb76040863c8583 0x1df2176c0810cd5 0x20433843598102 0xdc6040861486c3))) (q (q (w 0x173a205c0810b95 0x2044fd440d8102 0x79604081e48867 0x1dda0d4c0810351) (w 0x2044d844578102 0x12660408b3288b7 0xb8a134c08104d1 0x20408f42e38102)) (q (w 0x13960408526823f 0x4aa24ac0810929 0x2042d6412b8102 0x16b604086b08a4f) (w 0x252a2e5c0811189 0x20420745cf8102 0xf3604083cc881f 0x1372046c0810119)))) (q (q (q (w 0x2043dd44dd8102 0xfee04083fa8ba3 0x27522ebc0811289 0x2040e645d98102) (w 0x5660408158839b 0xb6a30ac0811595 0x2041bd42db8102 0xdde040837686f7)) (q (w 0x115a040c081082d 0x57c33a4417861a 0x15e02b85e88c7b 0x200a2f4cb1d0d99) (w 0xb641154345868a 0x18c40b382d98652 0x214c0f385e30cc6 0x19c608b88aa8cd7))) (q (q (w 0x1caa33ac63103cd 0x210229ac75b0a6a 0x102c1ac467d91de 0x141c10581e48d63) (w 0x185a382c3891446 0x144c56146178492 0x1cbe08887688a27 0x1d061ea88f3101d)) (q (w 0xf1a3a3c0851441 0x9b414d476586b6 0x183c17d8585018a 0x6cc30e840d06e2) (w 0x14242738586818b 0x176c36386c10272 0x1b8c2f3830105f6 0x221c2d885288367))))) (q (q (q (q (w 0x168440a84e7083a 0x6a435583590b0a 0x148c41780ad0816 0x1b8c2f38b4f0da2) (w 0x34c0b9872484db 0x174c171840b0ec6 0x20b43ec83f705f6 0x102c2e9429b8f1e)) (q (w 0x80e4d0820286e3 0x4e2064c3d30191 0xef402f415982b2 0x1a6427084cb0a06) (w 0xfde01d876f03b2 0x16cc2c0820d0e4d 0x195c0c084871126 0x5dc35e8b4f0da2))) (q (q (w 0x16ec50388cf11a6 0x234428184c10846 0xec0d6833b1162 0xce40c885110a32) (w 0xec12584c0883b 0x1074340803b035a 0x80c0ec876f07ee 0xfde0c8818d0672)) (q (w 0xfdc20ec01111a5 0x1dbc0ec850287ef 0x138601d83f708a6 0x13cc1e485570fed) (w 0xe245548379108e 0x160612688b68aaf 0x281c46788d30aae 0x19e443c83390676)))) (q (q (q (w 0x138421188530dc6 0x1a640ff8a5b0432 0x80c229876f0076 0xfdc0c8818d0672) (w 0x178c35b85808433 0x6b4211822f0c5e 0x1a02270c03b0ede 0xce40c888b10396)) (q (w 0xbac32982bc8aaf 0x15e4460847d04ce 0x234424388930dbe 0x140c03586750aae) (w 0x234c2708a07119e 0x76410c85110a32 0x114c3b781ad0676 0x6440c683390406))) (q (q (w 0xe12101c03b07ee 0x58c361844b088e 0x178c1ad884d07ea 0x866429868d0d0e) (w 0x1fa410c85d701d9 0x9e420681070bee 0x49c47a82410da6 0x1243f981f711aa)) (q (w 0x6040ec86e30bce 0x233c101818d0cae 0x866073858081db 0xe8c1b583ed0341) (w 0x1a941bc835b0b12 0x21ec1268699116e 0x7640b081270f9a 0x80c0c686570302))))))) (q (q (q (q (q (q (w 0x1ee20d0c07300f2 0x684435821908a6 0x1cc07688cf031a 0x5dc37c40ed80f2) (w 0x123438c88f307aa 0x214c343835b031a 0x68400887b88343 0x1d540c6824d116e)) (q (w 0x6343f4818d01da 0x213422688d28343 0x1af210cc599116e 0x6c40b981070bae) (w 0x1a444698653057a 0x4440258129023a 0x8643b7824104ea 0x1243f981f711aa))) (q (q (w 0x1b8c36f85e71182 0x76407687550342 0x233c03586570302 0x4e2025c18d0406) (w 0x45428540ed8a32 0x250c1e483b70fee 0x1ffc472848102ba 0x1b8c34b85e70762)) (q (w 0x1a441a181d910a6 0x1be443d88d30d32 0x12c336820300da 0x231c2ee4115831a) (w 0x12c1698463022a 0xc044684115831a 0x237c08884a11156 0x63402585dd11ca)))) (q (q (q (w 0x45608a88d503b2 0x44409988650d21 0x281c46a81d90bba 0xce419d8115023b) (w 0x472025c18d0096 0x4560c683390676 0x47647284a111bd 0x1774094c11102cd)) (q (w 0x19b402588530bc6 0xcca08ac18d022a 0xcb445b415d86b6 0x1a64025838902ba) (w 0x233c101818d10f6 0x3a408641a1822a 0x24c1cd838b079e 0xd6c0ae8b95089a))) (q (q (w 0x114c126876f116e 0x1a1c33c86570302 0x454467804b10a6 0x3a625b866c8127) (w 0x146431381750df1 0x64445888970d02 0x26ac052410d8672 0x1a4408688d1090e)) (q (w 0x1243f980e910e2 0x178c35a85e70126 0x23544298b4f0dc6 0xce40c881d90342) (w 0x63408a88cf0096 0x1452025c18d0fd2 0x27343e2409383f2 0x436273856281d3))))) (q (q (q (q (w 0x13c1f884590d61 0x237426184c50736 0x1a3434b8167131e 0x3520c0c4890bc6) (w 0xaa06ac31d094a 0xe742c7402b8902 0x214c33c83cb0786 0x9ec14983268343)) (q (w 0x80e20582da83f3 0xefc1e1802306ce 0x8660c5812108ca 0xd6213cc40d1619) (w 0x62c171846708aa 0x95a15ec8530bc6 0xadc17d82fd0382 0x1d1218ec3271246))) (q (q (w 0x152196c7491242 0x154c1bf405581e6 0x2cb401d43338486 0x40420289988687) (w 0xe1612f803a86cf 0x32e0658673071d 0x11541e982ab1285 0x255415e438b88b2)) (q (w 0x2d3c34988f5071f 0xe8e0888398873b 0x235a1dfc0790865 0x20f21e1c86f10ee) (w 0x12042bc857b0b82 0xc44594868e87ef 0x19a41768495090a 0xada202c1930bb6)))) (q (q (q (w 0x1854202826b021a 0x1e2c1fb85a1038a 0x24d45a786c51056 0x11640f386491092) (w 0x83417c844d08aa 0x15142aa8838838b 0xf2412185a109e6 0xadc2ad84ec87ef)) (q (w 0x1b7c32581e70c92 0xf2c0e644058b3a 0xfdc2ce84050382 0xcac5a981c50b1e) (w 0x1b1432c882b0f16 0x8c43941c5969e 0x14c02f40218042 0x7ac01d43f780a2))) (q (q (w 0x101648b803a83d7 0x822206ca850075 0xf244cd402b8056 0x111e34a803a8867) (w 0x26ca225c67f0075 0x1d621bbc89b06ee 0xd62242c757109a 0x123c1e7885b060a)) (q (w 0x21bc34288bd10da 0xc1636f86e30412 0x572246ca190075 0x1fc039816700a6) (w 0x22f443683cf0f36 0x21bc072860d0d0a 0x79c36f86e30412 0x204203fc35b0b12)))))) (q (q (q (q (q (w 0x213c43e44a590c2 0x1dc403f43a98752 0x1fa25bc7cf0faa 0x1144084844d105a) (w 0x145a270c6df0c96 0x145600983390096 0x1d4a2a2c8ef0ec5 0x268a25bc1fd096e)) (q (w 0x9640cc4557909a 0x192c228807e8333 0x11340fe42598dbe 0x1e3c1bb88188ab7) (w 0x16061ee886e86ef 0x8ba2c2c9ff1245 0xb3a2eec1850306 0x2e2429a45f791f6))) (q (q (w 0x183e3e083048a6b 0x1d9a25dc6070975 0x2343de460796aa 0x1f043b687b50e66) (w 0x163c1db846a811b 0x23604687be8c3b 0x1e4422a80790d61 0x256c12182bd0786)) (q (w 0x25543ea87711246 0x1294093812110be 0x214c2f1818b0d2e 0x1ed44ad82bc8c4f) (w 0x214c34b89550faa 0x135405a882a8c5f 0x9d418e46538d56 0x19ce4da88288caf)))) (q (q (q (w 0x18bc3e946758fa6 0xe244ab840a8c5f 0x62c3e087c306b2 0x194a33fc8530bc6) (w 0x256c33f839d05c6 0x1a5c4aa861d0906 0x1e4435818b124a 0x194e42985e302ce)) (q (w 0x1f7233fc6f10e65 0x21742cf468f8f52 0x153c12184f31146 0x167a2a7c57b0aa6) (w 0x198c36488a31266 0x14642d786d90dae 0x153e2bd83010a9e 0xe761ce845908cd))) (q (q (w 0x23d2233c2551139 0x124c262439d873a 0x173c2e844938796 0x264212860a8aa7) (w 0x14bc01b85f906a6 0x3cc24b83748133 0x14ca1a9c7dd0e6a 0x39c03245cf8a56)) (q (w 0x1f641e9858e8c17 0x20d432b46918fa6 0x256232bc7c90f2e 0x116a34ac4d709b2) (w 0x174222dc48f0422 0x124c4ad836108aa 0x1f8c03982e2891f 0x1746160835912ba))))) (q (q (q (q (w 0x21aa0b4c0e302d1 0x72c3c743a38746 0xefc43541cb8306 0x47c4ff43bf8f22) (w 0xb660b382d90bba 0x1f4a35bc0f3064d 0x204235ec7d116ca 0x6043a143ad875a)) (q (w 0x60640b88230f16 0x1b0e4088b13136d 0x1b1e008800312d5 0x6043b4803b0d86) (w 0x24bc0fe864101be 0x7c035863d0dbe 0x1af42f1870b1196 0x2342cc88530d1a))) (q (q (w 0x5c20586aa811b 0x62c00880b512ae 0x1ed445789550712 0x1f443b887d30fae) (w 0x214c2f18b4f0d26 0x162442b81bc8303 0x80a0dec8530bc6 0xfd4038836502aa)) (q (w 0x214c34380d113c2 0x21bc10486df125e 0x1c43bf807e80e3 0xa9c16440718076) (w 0x6e419280070d9e 0x44001820100e2 0x156c1048481063e 0x33c36f892f0c82)))) (q (q (q (w 0x7f40de80df01ca 0x208a003c7a7074e 0x7f400384a50d86 0xe9c429868d0b32) (w 0x217c32940078f4e 0x60400387bd0f7e 0x212434688e7011a 0x169c3d383a710a6)) (q (w 0xf5425a40078a7e 0x166437b87cf00da 0x1ed400881d50e8e 0xd0414740718fa6) (w 0x1ac35f824304be 0xe0c42986790eca 0x16640fe852b0a22 0x452046c7a703e2))) (q (q (w 0x9741f3813708e2 0x109433d865f01fa 0x173c31f803d0696 0x127c297808d0942) (w 0x7c4295809303de 0xbfc338403d8f4e 0x3f408888aa811b 0x18fc2e1842505f2)) (q (w 0x23439984a10b9e 0x7641c18071007a 0x14ac0f8849f0a22 0x12da01ec0070f4e) (w 0x57c3e987b50b32 0x6cc0d7826c80e3 0x91c0ef896112b6 0x19ac3a1873f048a)))))))) (q (q (q (q (q (q (q (w 0x45c09181a10bba 0x1b14349876900fa 0x29940f38631169e 0x113403f408d8ed2) (w 0x1b1a09bc1170e7e 0x114409b816700d6 0x1b7c32588530bc6 0x13c209bc59903fa)) (q (w 0xd6c033895d1122 0x7f409b89190e7a 0x14fc046803b0b32 0x1b7c32588530bc6) (w 0x42033c03d00e2 0x44423d83970006 0xbe44c4408d8ed2 0x109406a85c10972))) (q (q (w 0xc7c2cc85490696 0xb6206ac4a111f2 0x21fc0eb8961035e 0xec0468823103e) (w 0x128447c83eb01aa 0x19640af811d00ce 0x18c442985e3169e 0x14bc01e807103ce)) (q (w 0xa1c2e04067800e 0x23e41f585610af2 0x1efc45986510942 0x1b7c497807100ce) (w 0x1e003852f007a 0xe7201ecb510e21 0xad40c2873b0e7e 0x18f435e8a1d0482)))) (q (q (q (w 0x214c3468b4f0cb2 0x1ff4102861280cf 0x248c1938049137e 0x1dc43eb88af0c5e) (w 0x196415887d10faa 0x239c36f864b169e 0x19e03381511092 0x214c34681270ca5)) (q (w 0x2d640d085d080e3 0xc744ad857d00da 0x1c43bf881307a2 0x2d3c34986590562) (w 0x24bc46088530bc6 0x134a046c2750dbe 0x1c4046881700fa 0x267418e40718562))) (q (q (w 0x12943c1881f082a 0x1964033827500e2 0x230442985e3169e 0x57c42488e70dbe) (w 0xbb424a842a80e3 0x23618381930bb6 0xc442bf82930ac5 0x26fc1068455011a)) (q (w 0x248c193895b0056 0x1f543b887d3115e 0x2d3c34986590b4e 0x47636f892f0c96) (w 0x6c40f180dd06e1 0x19417d82fd0356 0x1cfc19382b70996 0x2d3c32c87430e5a))))) (q (q (q (q (w 0xad413a86df1182 0xfac3a78564826f 0x24bc5a7865911f2 0x128409b41818dbe) (w 0x14bc08e82750302 0xf442488e700e2 0x1e29f85a7000e 0x904035823b0075)) (q (w 0x9d409380d1108a 0x1cf208ec1e70bca 0x44e08881170226 0x120c491821109c9) (w 0x1f4c348895912b6 0x2d3c35a86930fb2 0x169c3ec87d109ea 0xdda09bc501000e))) (q (q (w 0x7f4320844d11de 0x1f120c0c6df125e 0x16643e082cf0716 0x1a4c00385a70302) (w 0x174a0c9cb4f0d6a 0x6ce030811f0d2a 0x6cc0b382370481 0x69c0c180250382)) (q (w 0x90c03282fb05fa 0xec4918327056e 0x64c158827505aa 0x2d3c35a8659000e) (w 0x1b7c46088530bc6 0x1e6c1ad84488327 0x6920d9c0df07ea 0x248c2bf8205052a)))) (q (q (q (w 0x16643df87290482 0x62c03c81b303fa 0x207c20a80d111ea 0x64c40884a50f06) (w 0x1b1432c800702be 0x1a1c33c85e3169e 0x1b7c46088530d1a 0x47c40985d281a3)) (q (w 0x14040684193824e 0x11641554137826e 0x23bc0d2c6b508aa 0xf4c3ea8b4f0d22) (w 0x1c28085a70fb2 0x6f627081fc8367 0x6ac4ce81230535 0x291c18e82fd01c6))) (q (q (w 0x1f14074832700ca 0x20b40de859905aa 0x178c5a786590f1e 0x3a636f88c110a6) (w 0x250c4ad84550555 0x48e34a83d311de 0x1c28085a701d2 0x6cc5a786b50d26)) (q (w 0x14641e6854681d3 0x15f417c85c5137a 0xc9c25085790afe 0x1e0c50e87291246) (w 0x209409b84f5103e 0x1b1435a8659000e 0x602074c0e9169e 0x1ed209bc0070b32)))))) (q (q (q (q (q (w 0x19e07485a700ce 0x1c2d380710f89 0xb8c1df407181d2 0xd741ac8361018a) (w 0x94c0f184eb1326 0x13d42658183049e 0x250c114892308aa 0x344038869511de)) (q (w 0x4dc16a895b00ce 0x192c5a786b50d26 0x1c42488e70dbe 0x102c1f8835880cf) (w 0x1ba41ab899312ae 0x1a341d68b1303c6 0x1e0c411881110a6 0x262c1148029103e))) (q (q (w 0x129441187d3104a 0x1b7c32580671232 0x1c074884911ce 0x2e7c12c81fc80cf) (w 0xb02038c82d0b32 0x28fc43381510afa 0x11340a683a107ba 0x7f41a7856b11e6)) (q (w 0xc00280710b32 0x1a4c2d3815f0122 0x1c0748b4f0d8a 0xb02038c06708c6) (w 0x26fc22a824f011a 0x256c4c98923064e 0x22bc34887b5059a 0x1f543b887d70fb2)))) (q (q (q (w 0x192c5a786930cb2 0xbf414d40d18dbe 0x2d4c4df81e301c6 0x20e43e284cb00ca) (w 0x212447386df0c96 0x94c01480c4826f 0x262c0f18993049e 0x256c1e9894308c2)) (q (w 0x1f0c3e088b30452 0x212c4738b4f0d26 0xa636f864b09ea 0x11140e284cb07c9) (w 0xae447781fd019e 0x13d401482750212 0x1c416a80d1026e 0x24bc32588c10b4e))) (q (q (w 0x3a442488e70dbe 0xa60338463000e 0x152c28682430475 0x9841dc83bd0076) (w 0x69c0358b4f0d6a 0x262c11484f502ce 0x208c3e988250226 0x239c03380291232)) (q (w 0x21242f1864b125e 0x1c07488530dbe 0x15ec2df848e800f 0x1a4c3ea87710fba) (w 0xa60038b4f0d8a 0x1d1c033c7410e11 0x1c600881d50b32 0xec03e8a0305b1))))) (q (q (q (q (w 0x214c2f1883500e2 0x79c00880170c62 0x16ba062cb4f0cb2 0xc0426f85b108b6) (w 0x256c062857b0926 0x1b44349853f0a02 0x47c4ce40c5969e 0x7040d682570ba6)) (q (w 0xadc17d82fd0362 0x20d43cb8275064e 0x31449189b50f92 0x2d3c32c853f0052) (w 0x1b7c46088530bc6 0x2d3c32c8675000e 0x11642934029800e 0x121c267897d08aa))) (q (q (w 0x1f72062cb4f0da2 0x48a068c7d91242 0x21045a786930d6a 0xc045a540e98a02) (w 0x1c06880e90227 0x248441440d18052 0x1c01480d1104a 0x34631d848e8053)) (q (w 0x115422b88990b1d 0x1a3c2d0830d0c2a 0x34413d8327137e 0x27f41f185630162) (w 0x1b14325892f11ce 0x1b7c42486630d2e 0x15ec42987af169e 0x1f5c3ee88af03ce)))) (q (q (q (w 0x14a2068c7d50ee2 0x47c33586ab048a 0x17c1cf876900fa 0x1c401d8b79110e) (w 0x1e5c29f8011002e 0x2124473883d0996 0x47434183fc80e3 0x69c06e841b0bb6)) (q (w 0x159c2b182fb05fa 0x26fc12187fd132e 0x248c13a8327148e 0x192c49780710f92) (w 0x132c36f86630c92 0x20d43cb883d03ce 0x1c6003802901a2 0x3a60ee85210a11))) (q (q (w 0xa4068811300e1 0x16645cc4071800e 0x1114221411391de 0x23bc2b980cf07d6) (w 0x1f2413a87fd0ace 0x13d44c583550226 0x1b1441e88410996 0x1b7c497864b169e)) (q (w 0x2d3c32c89b50227 0xa400380d100e2 0x1f4c5aa88288053 0x1e003802900e3) (w 0xa60ee82110a11 0x1cfc26581df0461 0x1aba068c7430e5a 0xdac500845505da))))))) (q (q (q (q (w 0x4762c782091132 0x189a08fc48305b9 0x4de3e8800708a6 0x22fc1e982191285) (w 0x1dc43ea813700c2 0x178c5a786930fa2 0x1863e988530cf2 0x64c09bc1ab056d)) (q (w 0x83417d82d701c6 0x1dfc491832700ca 0x23045a78659024e 0x114c42f40658dbe) (w 0x186003806100ca 0x1c015824d0f9d 0x14da032c7dd0fa6 0x1134093c56b0902))) (q (q (w 0x1a4c088824d03fa 0x5364298687169e 0x1efa0afc0fd0e79 0x10240fe84530c16) (w 0x444003814d02be 0x2e640934117822e 0x1a4c088824d03fa 0x20a44298687169e)) (q (w 0x1c0308065022e 0x5740b0808080c3 0x1e142fc840680cb 0x1a34244861c822f) (w 0x1b042c3412790a6 0x1b9c3e1414d8bb6 0x1c229415f8f7a 0xffc08386828303)))) (q (q (w 0x256c20c86b08327 0xe842b5879b00e6 0x1efc47d88f30ad6 0x1a7406f87c10eda) (w 0x1a1c349824d03fa 0x214c2f18167003e 0x604030886b169e 0x1c1264061800e)) (q (w 0x216042803a8367 0x255c236848b0325 0x1a340398389095e 0x214c2f18167003e) (w 0x19390d6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,12483190815),(6,810744151738220686),(8,12282019937),(10,107212048482320),(12,1080966727188471920),(13,3033037474736217297269997036726999103628779534),(14,14362787926),(16,63229099368455),(20,13355924648405873598509),(21,16979337304),(23,4381532852081048213366829793575056),(24,1058448728514551943),(25,14362230870),(27,1139543212648005808),(28,131952066846832),(29,1425454),(30,16980517099),(32,104580717184511244448808986),(33,65289410679054060817121415),(34,856725237389530740534217719834),(35,12214747222),(36,1630366294208110634),(37,94018043199622),(42,76169189527141825707958298),(43,66195625441946408410243206),(44,9298212941230567546955),(47,58830449360938),(48,12483264543),(50,34457706664804050991833115),(51,1135024763506229345),(56,16912957536),(59,467997858884264306003884032134),(63,34760307099632878888435743),(64,4206263020603278876694),(66,79724190687278),(68,1058445979735548043),(70,58488060295682421294991476303948169245),(71,1396163716932034585),(72,131953677353057),(73,1062978719373975691),(74,58829979566097),(75,282280555275775397087943393303),(76,626470506329990310133056618611),(77,9335137998562622144688),(81,9334872204813565083673),(82,68726725247035),(89,134700644655253),(90,901329760961728956335557140556),(91,71031291804385585078034547),(92,175937632559150),(93,1053962721878532243),(94,264949393471234821048244518918),(95,8154433776309922652310),(97,131953677353072),(98,37783212012043701418991707),(99,842273197957398643),(100,8080619722335448195086),(101,262470491963684835303855570950),(102,12987642854854590857313),(104,4036753411151942008376540190275403265771634716),(106,344405803063988872269679180489537958944883),(107,1823976541990764550),(108,24696987665),(109,1396163716931960857),(116,13356005718149585920045),(118,130299846287402),(119,842260551761551502),(120,71032730817071915745009831),(121,138550948626493),(122,788217356300263559),(125,7932973744041330139274),(126,1139531116342124698),(131,1841990940500246534),(132,7584096343),(133,68727195140188),(134,13651113095330808610855),(137,76171182126787508835196987),(138,986382336437338246),(139,626470506329990310133056618610),(140,68727060832285),(142,60150082105389812032593164778420797484),(143,119989577382466984753070152),(145,13578388973496369496161),(147,436899193580371983),(148,157240564899854),(149,222846737750257574251306500102),(150,824254399992012947),(151,10552249231685385117722),(154,1103502317779632242),(155,170427993702441),(156,63229167231018),(157,76473192009125538680750227),(166,7626493054560994085885157524701218),(167,981886983818403975),(169,1666447868389384299),(170,203417369329699),(171,10133889074),(172,2515303549404298113320173177192482),(174,5839077390),(175,104580717454776699510505498),(177,104584702257691367991140371),(178,157232243359766),(179,157232243359758),(180,1288059732078215175),(181,100067303481398),(182,131953073455164),(183,7158160955549053804682),(192,12483747871),(197,157236269932555),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,309519468155217192277476892698),(202,873791246241448070),(203,873797843311214726),(204,1085470326748733613),(206,1139544861982556253),(207,9334894774494520754291),(208,6510190606),(209,131951998918686),(210,8356659799990296553244638415888464),(212,30225064163442769520640010),(217,14429929503),(221,13651108587332195508274),(225,76473413581726355199197299),(226,8633594198733844324407),(228,8892141388778314014750),(229,1360219032015683619),(230,257521754895882646562586034210),(231,1139531114798727325),(232,1139543212648169641),(233,1842040973782482978),(234,100617059360865),(241,1630361895557357579),(242,17531121683048928624328710),(243,432),(244,10994736881380184383498),(245,102815948431406),(246,1085463729074856075),(248,76473450479738993033724019),(249,1085496717980688557),(252,11807294340549549907986),(253,132503030833198),(254,14362820694),(255,1053937981860438154),(256,1053944578930204810),(260,6510313560),(263,508954592017776654),(265,114852565067384285721010205),(268,454664764135704246773196207125195944878107),(269,1666400589322141746),(270,139104395591853),(271,9298240006267967332527),(276,1612351896101412902),(282,118210050646062),(286,102262165405754),(287,9298244509315087335596),(294,1761394),(299,2271877479334687806636249575604240),(304,925743),(306,8633923006042299809964),(308,14942074387581001416719),(312,117269752556264099083411545),(313,193528878473313),(316,212942008510136900825406062598),(317,11289668611578937106450),(318,11289920815357093109778),(319,72844680538322124993282214),(321,102816485367922),(324,102816350888050),(325,1080984319642722416),(326,819754100241612915),(327,491568),(332,1058470171944280203),(334,1080992561147805795),(335,990912328974688403),(337,139102986346675),(338,1053962721878720659),(339,139102986379445),(340,842273747042099354),(343,284756435760210560451598303238),(346,483357),(350,2028481148238655031789485157507095),(351,1139513521471742109),(352,307039356319764441765379637276),(353,1504242962169978911),(354,120402764980251),(355,391858251249213457),(357,3793263735438554786575352534868118),(359,131953609867318),(360,21475221521),(362,16107618351),(365,14315123814493904920648),(367,1085466478256726191),(368,26391433527310),(369,14351814606019314769930),(374,1824012830304206920),(386,309519467896989799045954986054),(392,2515266397298923014271456770277404),(395,76170222544830300112560215),(396,1139535512979595432),(401,193520556802121),(402,1085468127255675049),(406,1135039057962623004),(407,581890458303198084178522620038),(408,1950154857059180566),(409,1062963870932803631),(410,8892393609601316421777),(411,4243233054552609906714),(417,1085460979356147758),(418,846816881224260179240432631863),(419,76473450479738993235148974),(420,9298244509314483323048),(422,343),(423,70730241085215083955568755),(424,138548666663001),(425,9297996768449930207290),(428,1747451636638908488),(432,1837523629186318408),(433,819742003801505815),(435,65289927318518353005535366),(436,517972787127050287),(438,58639839069350577686233202),(439,1139544862318485692),(440,247603725516224686323537100806),(441,1396179110094872614),(442,68727195009084),(444,58829979705424),(445,16617317561419300461217300369379508230),(446,132505715417264),(447,131951059410991),(448,76473192009122789901680778),(450,132503030603822),(454,788217356300238993),(455,7139655797813053822649996924936215),(456,1139539913509396685),(458,119860459298954),(459,128656552321162),(460,8080367511959618904086),(465,8080110801832988893206),(467,1139543212648317146),(468,8670811983986913894431),(469,129207784546474),(470,1053962166015328282),(471,9298244509318241452204),(472,1024029),(473,128104850071694),(474,109416420733235218423922730),(477,16443531378),(480,1540294300586926102),(481,132502963101784),(482,1053962170175938590),(483,183623408467982),(488,111834272372428192889913394),(491,16107307089),(492,1139540460647653546),(495,131951999713310),(496,9335137998015013806255),(497,1693550280258109513),(498,7505377983709173423882154294394930),(500,1139531114798792861),(502,2028466291749516060052333485178886),(503,517967839459205205),(505,131957099675753),(507,58830448975883),(508,8634058074994229567538),(509,34760565367562908995960846),(510,12470404365078758055954),(512,12470512453668838203410),(513,9335038907827223019674),(514,8892172917275247042606),(517,1751918947952836614),(518,842268248410013742),(519,123623216840922668260892686),(520,1540278906014588953),(521,896344759624742158212847722592),(523,37782806057556794950451234),(526,100615112966278),(527,9335115471219240378523),(529,107212987293711),(531,25233883249),(534,139100838174745),(537,132506989559889),(538,1540279456911474758),(539,1135026963468754974),(540,1540279456911376406),(541,716157013214765191),(543,8080642289266014240910),(547,1441258545937203246),(548,471006293420127573605149673968834426585094),(549,1058448727105191982),(552,24025686051),(553,1499250),(555,3874194599632636837922),(559,977399330331181209),(563,27649777681),(564,12765664863547799822362),(565,1558296054712582170),(567,8633787859016587034654),(568,792729753027223687),(569,9335115471219240435867),(571,139104664068210),(574,1099002567986659442),(578,8043744273326758625310),(582,1085462629361762350),(583,1837662170403078241),(584,5132029044302060292531397067882630),(585,193522435891277),(586,15052993577442286829597),(588,14942425704640249831496),(589,1139540462795399282),(591,1139543212648317098),(593,1139543212648169648),(595,104581381609640741120475162),(597,76473450416684750496833712),(598,12987642820769193140311),(599,1558304301117038618),(600,8634058098082430205982),(601,12323479003411914555406),(605,391843406701387790),(606,3154370582),(608,26391433527334),(609,193520556802136),(610,193520556802128),(611,193520556769360),(614,194621209395299),(615,68725987041360),(616,206716575572072),(622,130870426222777471049392157),(623,8389091376),(625,563013182924087338),(631,7158178972145177116786),(635,106394770001256980044062807),(637,3691397167),(638,100954603745421208274419759),(639,15235440754),(641,30239724224526),(642,14161436786),(647,170427993628694),(649,63229100097574),(650,1058470170333364358),(655,6899902032168378056819),(657,481918149437308975),(658,277331515939561726010775109666),(662,1693492008557969524),(663,1139543211574403187),(664,6936818044912748806259),(665,1139540462862499955),(666,9298239963932071305246),(668,9335151511563211866284),(669,824250551701291150),(670,66195846811884692344004763),(674,1080950778497794078),(678,1139543211641512051),(679,8892267460977691918395),(680,6899902034917157068915),(681,123323420671525002857250841),(683,65891770349257807740198993),(684,16980517037),(686,47832447049754),(687,1819509228529115170),(692,968361341395017863),(693,193520556802135),(694,56826413437437135541125235),(695,9335043393282626437235),(696,1135039055345377392),(698,98968060395688),(699,1139540460714754163),(704,62128917250121),(705,68725986951197),(706,1747451634491187234),(709,76473413581726354863652979),(711,6510313552),(712,1135039063197065312),(713,193520556761168),(714,9335002864184515059827),(715,1135039055211135064),(717,14362787955),(724,9298140883638006054972),(725,626470505739608931382236455027),(726,34456525915544701768908806),(731,111834936554358909422141490),(732,842273747041992818),(733,5387097863744825712655),(734,8080637777418975797363),(739,9335038905077705801922),(740,1080983763846643793),(741,222846737750271085600548470799),(742,1666400589322010674),(745,14315123789751604543522),(746,2312442301262406305528384630046738),(747,1837523630058856473),(748,143617366974359995321851920390),(749,15089887040847405711394),(750,166029410197518),(751,109415830275258438956531754),(752,990912328639144083),(753,3514655),(755,3481963),(756,8633913992795529773191),(757,8670956114573656211590),(758,6936818041063652671602),(760,1053962719663906930),(761,1504261105521393678),(762,3186967),(763,131955758121014),(765,8080516178032161185927),(766,30239724224543),(767,819734300173066256),(768,6936818046562150465651),(769,3383583),(770,1103481976277581939),(771,138549068783646),(772,842260551895662620),(774,3547423),(775,3691708067332390294966706461261878),(776,563012083009732650),(779,166029410254865),(780,986391133402873998),(781,2312442312143882537840047045541915),(783,3186987),(784,2028471242300489109506482273075206),(785,2312442312143882537840047045541906),(786,14905446625006609326090),(788,1135026963334570077),(789,1085497266260017296),(790,1085463728806281351),(792,3547439),(793,9335115471769533120691),(794,3186995),(796,8080637785666051260531),(797,3350835),(799,1139544862318485724),(800,1666451723256750181),(801,6510280721),(804,3547447),(805,3449191),(806,117657945514076),(807,129207784038539),(808,100066027593782),(810,986399381686542483),(811,53175408002350557433918336049447550992),(813,581890458266250536891381235826),(814,96768768565387),(816,950359589014364275),(817,3547457),(818,842273747646120104),(819,76471457997162163891142791),(820,3318099),(822,711649014735487006),(823,8892393593657189851303),(825,175938772664379),(826,175938773401696),(827,50032745693198),(828,3514703),(829,98967590625448),(830,1135039055814991960),(831,1441251946786152502),(832,1080944184179867760),(834,3449175),(835,3514711),(836,7158178969948368552070),(837,307042983687456028022492430370),(838,3514715),(842,202317723639905),(843,3514721),(844,1053922586415644778),(846,1288077325875011610),(847,2908499),(848,3383655),(849,8080516178031825715357),(850,59380809293866),(851,986391134678106271),(852,131953878859888),(857,1917155),(859,175938773401756),(860,1859767),(861,98967590600871),(865,104580126695054348439445530),(869,1134992877668802648),(870,8633913992795529773222),(874,3154468879),(877,1080963973643624487),(878,1441290435331309680),(879,420),(880,247723820579020822),(881,424),(882,131951596675164),(888,21475319837),(889,2621629),(898,7342497225312351914061631659786246),(899,1441290985154633777),(904,175938840961259),(905,1751926095852224527),(907,837753100084912186),(909,282280555386464868729455443995),(916,206724293099616),(919,10402258975),(920,517964540790104090),(928,1135024762163830801),(931,1085463728604979335),(934,58830046847058),(943,810742502202261534),(948,3154370586),(957,1080950779504091151),(960,436899747295887408),(964,8633918497494601515146),(968,2080555022),(970,29058629680),(973,188022394642514),(976,26390359621646),(978,8389001245),(979,1859699),(980,8389550168),(981,1080966171660525626),(982,247605539200129040543652315146),(983,63779392733266),(985,1504255606821888014),(1022,3691397142),(1027,32438747373585),(1034,950360),(1047,481918149437284378),(1059,1504264404458987594),(1060,416),(1062,63228026224727),(1064,96218677321870),(1065,428),(1066,131951596798041),(1068,3547184),(1073,108207494913638181435744346),(1076,1053962723422060682),(1077,2080587798),(1079,6510280784),(1081,63229099819046),(1082,981870490338205784),(1084,3481959),(1085,129205704024239),(1088,9298001285247925452954),(1090,11437373171306787553299),(1093,21475762223),(1094,8855419025868775497821),(1095,2951812344557387202574),(1100,1630361895557537869),(1104,30239791374350),(1106,15089999657227509891106),(1108,53332421484570),(1109,32989308600346),(1110,21475172369),(1112,1139543212648317130),(1113,1053942376081154102),(1114,1585350641382596700),(1115,963850593868234838),(1116,2892097),(1117,1612342548507320367),(1118,3481935),(1119,925784),(1120,3449143),(1126,7158160953350030549130),(1128,1134987379708313724),(1131,852056),(1132,3481903),(1133,68725987016733),(1136,131951059804241),(1137,563003285842837578),(1138,14765744323),(1139,3416427),(1140,3383607),(1141,117657945669692),(1142,385041),(1143,7584096344),(1145,6510272592),(1147,157233317142550),(1148,1053963273782313164),(1149,117659958714422),(1152,842260551895662682),(1154,842269348257251467),(1155,21475860509),(1156,50029859676174),(1158,109417084915129651072598090),(1159,96768432914478),(1160,9664462895),(1161,196820165247014),(1162,1053929181941620766),(1164,128650578780256),(1165,981870487116439579),(1166,96768431890447),(1169,48),(1170,199027308847139),(1171,138553096110173),(1172,202317723697232),(1174,819741997224288271),(1175,3449203),(1176,199018853261347),(1181,12765628837499559469085),(1182,1139531115805499549),(1183,96768164479022),(1185,193521630584924),(1190,436893147474370577),(1191,385065),(1194,193520556793933),(1195,50032745373715),(1196,1657386792527921249),(1197,23623114825),(1200,11142315338119445266446),(1202,1134993975368638494),(1204,270242369075757070),(1207,15090877872901359730722),(1210,990912328639144095),(1212,1612342547366469679),(1214,68725987041368),(1216,129207784136843),(1220,1450044),(1221,196820165476422),(1224,481917599077490714),(1225,1630361895557636173),(1226,986403780672577675),(1230,157232243359761),(1235,824254950418817166),(1238,7158129430352400441490),(1239,8670951602178875580575),(1242,21475860539),(1243,12765664862997775466522),(1244,1711436585595797564),(1247,196819158491177),(1248,9298140884736309698590),(1255,15906463915),(1256,29922832695026112912244742),(1257,1139543211641364653),(1259,93469629595694),(1260,1085496717980950733),(1261,1135039057962598461),(1266,14315231909132372639788),(1269,1058448727910498350),(1270,648596970684858415),(1271,1058448728716075162),(1273,9335133493862006169661),(1274,9335137999114123043026),(1278,21475860533),(1279,14315123789751940145186),(1282,14905419600110645796898),(1283,986403780672577695),(1284,102816485294234),(1285,1666400589322141778),(1289,96768768532615),(1290,1085463728873414798),(1291,1058449279075868826),(1293,175932330213435),(1294,175934343970912),(1300,8670987648018593210506),(1302,128105319817350),(1303,103366643761299),(1307,1548336),(1312,63779392602162),(1313,1666395641519890514),(1314,1441281086395473966),(1315,1396179110363324454),(1316,1585335794821455960),(1318,1139531115805270173),(1319,177),(1324,86871082655759),(1326,189),(1327,100062000963623),(1328,85770296361021),(1331,1504264404458881038),(1334,7158183480145401471146),(1336,139104395583661),(1339,102816753819818),(1342,8634062613231090950282),(1347,85772108242972),(1357,2312442300355490579888528234397719),(1361,10201276503),(1362,14362542169),(1363,711652310518538270),(1365,8080547694432385982598),(1368,963857188186169374),(1369,824245599737683998),(1371,1080963972637270070),(1377,1612351895698735142),(1378,58639839069354975732777094),(1379,1134986279256858705),(1380,702640713217220636),(1388,12281708630),(1390,76473450479738993033724076),(1393,100615917846558),(1401,1058466323049701515),(1408,120410617364555),(1409,66195846802871445708161179),(1411,1396179110363324438),(1412,1139513522210095258),(1417,119853948862539),(1419,8633913996085943459883),(1420,102264782684218),(1421,8043483057952845250653),(1425,7158178974346951868550),(1431,792729753027199111),(1432,1612351896101412951),(1434,206715166138455),(1439,13355924648408021164079),(1441,1058442681200550027),(1445,6510051359),(1447,413),(1449,60),(1450,1024059),(1454,594245071879327059109264850984),(1455,9298212975316300472413),(1456,986403780672307293),(1464,1134990677303369817),(1474,1058470170803527819),(1476,1080950778497736734),(1482,183624280965134),(1484,138552827412569),(1486,1135035757280256099),(1487,131955757547609),(1490,12483747926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f628785d50571 0xb8c2d681370ba5 0x49409081bd01c6 0x394483812a8243) (w 0x1940408053014e 0x1965a7865908c6 0x19644fe82690abd 0x14c0654081969e)) (q (w 0x32e5ca83c70736 0x2b42e5412b81ca 0x175209bc7fd0f22 0x230418680ad0a1e) (w 0x39c36f8b530ffa 0x1c03081b303fa 0x6043da87710faa 0x6cc2ae81fc800f))) (q (q (w 0x2d540c087b5000e 0x6942c7400780c2 0x1122030cb4f11de 0xd6c0b183c101ca) (w 0x1a1c33c85e3109a 0x5720b1c8530d1a 0x94c19541818712 0x5a603c8168834b)) (q (w 0x32a0d9c35d0585 0x85401b40cb8cf2 0x7061a3849f15ba 0x18aa09bc13710d5) (w 0x20f20ebc52b0722 0x18443cb41dd96aa 0x6260c281890f16 0x7be2638a490b91)))) (q (q (q (w 0x2d82101c44d0745 0x8c489421187d6 0x192c07181b10f22 0x11642c040238dbe) (w 0x9bc1818522842b 0x8de1bd82788463 0x14410280d70c49 0x38c0b085031142)) (q (w 0x14c533416181ba 0x145211dc07302ce 0x90619e8009001e 0x31212cc4810b1d) (w 0x5dc1eb425f8af6 0x18e2134c6e50b1e 0x51600581450726 0x163a136cb8911e5))) (q (q (w 0x19f2143cb89086e 0xc120f7c44d03de 0x1ef214ac44d06b6 0x2c0402f429b899e) (w 0x1b7c497856707d6 0x1cd438b88da8557 0x1c5c32142b98fba 0x2a1c32142cd8dee)) (q (w 0x125c45a42d78dd6 0xb5e36582d716e2 0x15ec523810d0b41 0x33c1f2410d84ea) (w 0x192448a8275160e 0x1b7c497864b03ce 0x6d60da803a85b3 0xea0fbc1f70075))))) (q (q (q (q (w 0x6dc01d41b98372 0x22e045803a836f 0xea11cc2390075 0x8840ff425d84ba) (w 0x7d60fa803a83ff 0xea043c0870075 0x96c01d42338466 0xb762a8803a84b7)) (q (w 0xea181c2210701 0x29b401d430594e2 0xc764d6803a861b 0xea18fca290075) (w 0x285401d433d8cde 0xd1e509803a8683 0xea1aac3b30075 0x17a401d4357965e))) (q (q (w 0xdae581803a86cb 0xea1bbc8510075 0x8840f8437b934e 0xc96192803a83e3) (w 0x7021c0c2210921 0x88403b41c18442 0x5be0b7803a80ef 0xea14cc2990075)) (q (w 0x241401d438b9686 0xe4e2f6803a8723 0xea1cdc2210f11 0x3401d439d935e) (w 0xe8e50b803a801b 0xea1d9c65d0075 0x7b401d43b993de 0x4ee110813a83db)))) (q (q (q (w 0xea132c22104c9 0x6401d416b82d6 0xefe1f0803a8033 0xea152c2210549) (w 0x17ec01d43c18c5a 0xf3629e803a878f 0xea13fc27f0075 0x8840b640f581ea)) (q (w 0xb7e16f803a82db 0xea1eec4710075 0x87c01d43e18cb6 0xc6018803a843f) (w 0xea1f2c87b0075 0x75401d438d871a 0xf9e344803a83ab 0xea0ccc1990075))) (q (q (w 0x22401d436d86da 0xffe366803a8113 0xea198c3310075 0x88409640f181e2) (w 0x24e049803a825b 0xea110c7470075 0x35401d43a98752 0x35624484ae8077)) (q (w 0x14043b18b8900c1 0x169c003875b0eba 0x1c3a98607007a 0x238442a84c6880f) (w 0x1026349817302ea 0x248c0d38243127d 0x10560f38649148e 0x1f4c3ec87ab00c1)))))) (q (q (q (q (q (w 0x18437f44258faa 0xe4213825509b6 0x22c043818d07ae 0x90c12084150472) (w 0xac416a89230112 0x2d3c36285a70a02 0x79c32482b7034e 0x101c280842504ea)) (q (w 0x1bda01cc03d0b4e 0x186233871702ee 0x1f643e98b4f117e 0x93c17d814c84ab) (w 0x248c5a986c504a6 0x424023414d969e 0x532129c0390562 0x1e0c40f814d89ea))) (q (q (w 0xe412987d3082b 0x102435440398b4e 0xe4129c825169e 0x10cc2c94039880e) (w 0xf401c4409889a 0x210409188288073 0x2d3c18086930d6a 0x101c280825516a6)) (q (w 0x5d437b403d8072 0x123c0e98251084b 0x2d3c5a9869301e6 0x1dc43ea87dd1246) (w 0x21bc0b9835084a3 0x1964158865707aa 0x109e0f38649169e 0x1d0459a84f904ad)))) (q (q (q (w 0xbec213824d003a 0x2d4c10686c501e6 0x1e5c41a8923169e 0xe4128803d0a7e) (w 0x9445aa82b1080e 0x1c2201ec4070072 0x2d4c079830102ea 0x101c128803d11da)) (q (w 0xe601c80710072 0x38420d869f0801 0x10e421a85a3099a 0x21e434386c51176) (w 0xf6322864711d2 0x158a070c1730e3d 0x1d6a12bc4db09aa 0x15143ad440184da))) (q (q (w 0x1c4445c8408880f 0x111427a82d88813 0x10042038763003a 0xe415880070ea6) (w 0x20e212ac25505b3 0x1ad434988230246 0xbec1b84123969e 0x60c0d880ab049e)) (q (w 0x291c583892316a6 0x9d412b81e70c92 0x19640d286df125e 0x159c0c1c1e3169e) (w 0x239c13a86df125e 0x2d720d8c4cb1092 0x26fc2bf895b0052 0x9a44c981b11246))))) (q (q (q (q (w 0x239c3258b4f0d26 0x158c2b3841b1092 0x9d436f892f0996 0xa40c188248053) (w 0x24bc09184cb0ace 0x9d442488e70dbe 0x95416c80390b4e 0x44409980548053)) (q (w 0x159c1c1821080ab 0x1b1408681128307 0x24bc0f38649169e 0x95401480390dbe) (w 0x24340c180a4821b 0x4342c888291232 0x239c36f892f00aa 0x9d416c80391092))) (q (q (w 0x104a02ac02904aa 0xa402a81dd021a 0xe442488e704aa 0x15637887428053) (w 0x1d4a052c1850395 0x1f4c003823d00c2 0x932030c7d9169e 0xac4023410d8052)) (q (w 0x42420a41138052 0xa42d380610226 0xe8421084568227 0x164c59a88150307) (w 0x43400e8b9f0ad6 0x248c193820d05f6 0xac4089878f104a 0x1b14349865900c2)))) (q (q (q (w 0x20d40a6410d969e 0x1b740c48029136a 0x18401c8b4f0cb2 0xf6c2c74029821a) (w 0x22b42ed849506c2 0x5cc13586f70e6a 0x115422c82b702ee 0xffc1e181a70e2e)) (q (w 0x19643248243041a 0x2d3c0f3892316a6 0x1dc401c80290ab2 0x1f4c00387530faa) (w 0x17d422680ea80c3 0xbf412185d30786 0x940038b531246 0x1ff40f38649056e))) (q (q (w 0xffa012c02904ea 0xadc49181a70486 0x79c32485590072 0x186014806104ea) (w 0xac075c44d008d 0x1c3ad82b1021b 0x164c070411380c2 0x28b406d85550792)) (q (w 0x90c1ff8365034e 0x79c49186930c92 0x742ac8039169e 0xa40308113049a) (w 0x11341e140e18562 0x248c32c8243143a 0xac400e8029169e 0x186030824d01c2))))))) (q (q (q (q (q (q (w 0x1cac0158179154d 0x1d4c16886f10dda 0x1c0308b4f0cb2 0xdca070c0070eb6) (w 0x1dc43ea8311035a 0x291c0ba85fe8227 0x3842d382b10226 0x79c3248b5311da)) (q (w 0x1844918247048a 0x23439a411382a2 0x920a6c7710faa 0xcdc39f872d014e) (w 0x53417f82fb160e 0x71422e845508b2 0xe40898a1d0786 0x1964429869716a6))) (q (q (w 0xa40f38649169e 0x248c12382450486 0x1134015402580c2 0x258444287128053) (w 0x207c4118a5f13fe 0x93400e80290f06 0x18c449180390562 0x109417d81e70c92)) (q (w 0x38403088ed004a 0x43450e403996a6 0x2d3c32c80250072 0x1f4c12880258562) (w 0x2a6a01cc0070ea6 0xadc15d8309048e 0x2d3c32c83271246 0x181a030c1e70c92)))) (q (q (q (w 0x38601c8025000e 0x235c43781830411 0xbec0b98b710a5a 0x20a419382fd01e6) (w 0x2d3c36286590f2e 0x26d40708039004a 0x9601c8b4f0cb2 0x40c21d8175029d)) (q (w 0x1e9c0f886728073 0x1d6c1368ba481c3 0x44e01280070ea2 0x117437a81770e29) (w 0x1f145a782cf08ce 0x7f20a6c113004a 0x94c0a685990212 0xa6c3e4414d8226))) (q (q (w 0x546012816a829f 0x60e01285990f7d 0x1bfc0bb8aa30b49 0x1b1435a80d909ea) (w 0x60c0fe8b4f01b3 0x44e0a68113104a 0x28120a6c1d50441 0x27f418089b90932)) (q (w 0x2a9c1e1418389be 0x5e449182430eb6 0x1d6a0bcc0070226 0x87401b83650022) (w 0x26d412182f90ece 0x2d3c32c892316a6 0x1d4c01287510226 0x23b43764189800e))))) (q (q (q (q (w 0x5e60bc8189000e 0x1d4a0a6c14d0021 0x5e43958007056a 0x124c2a94007800e) (w 0x1c5422e83c282f3 0x62608980250f7e 0x249c07988ab1631 0x5c40888141074e)) (q (w 0xe2c466804b02ea 0x6e41a181d90f4e 0x21c49f81770312 0x5060898385000e) (w 0xc1410083b30a75 0xd220d8c113127e 0x2aac1c6816f03da 0x6c449f81b906f6))) (q (q (w 0x44c1a18087070a 0x442d4416f800e 0x6c40ba80f302de 0x24fc0c481b90282) (w 0xd0c0438177070a 0x5c2043c113000e 0x233412e800d083e 0x127c04981d70466)) (q (w 0xc1429583a71162 0x2872049c113000e 0x2d3c32c8693095a 0x5062cc817303fa) (w 0x22c008416f82a2 0x4cc1cc80cf02e2 0x6c62bd88ea8313 0x72e3e988290602)))) (q (q (q (w 0x2a940e58189062d 0x5bc0a8859903fa 0x1a4c06686748397 0x5bc0e58b4f0cb2) (w 0x21c0a887a70126 0xf544794093800e 0x28720e5c70302df 0x19642cc81fd0052)) (q (w 0x75e0a88173169e 0x286a0c4c18902fd 0x2a940c487d30076 0x44c2cc852f03fa) (w 0x75c5a7865902a2 0xee00380870126 0x6e4045820113ad 0x146419e41898006))) (q (q (w 0x76428382430472 0x208c02483891246 0x62400889191022 0x54408983050076) (w 0x24c37185e7000e 0xf242a78ac68077 0x5cc55282cd10de 0x2d3c3498113095a)) (q (w 0x6260a8859903fa 0x264c1f7845709d5 0x27f41ad89b901d2 0x20a448c88230602) (w 0x7f40c487d30f06 0x1b4432c81510b32 0x1b8c2f38879169e 0x1c04380930076)))))) (q (q (q (q (q (w 0x1ef4526867e8077 0x2c5c28680490706 0x1f240f888b30f86 0x1b442f3895b0306) (w 0x2d3c37186590d26 0x1ed43b687c10f7e 0x21e3d38113004a 0x2d3c32c81750d6d)) (q (w 0x24e3d381130382 0x1e9c08981c10282 0x3a6003803b010e 0x13f42cc8aa50f51) (w 0x4cc240847b0706 0x24c07482d7116a 0x214c33c869700e2 0x21c3d381130382))) (q (q (w 0x1f5a038c0070076 0x1c5c015405580aa 0xbfc4a780d08127 0x2644417826f05fa) (w 0x10ec08880550126 0x14fc008810302ea 0x179c5a786590226 0x24e0bb85a70dc6)) (q (w 0xae4088882f00a9 0x40c0ba843b01e6 0x24c5a786590022 0x293450e405582ee) (w 0x281420c82ec8127 0xc042d8856107c6 0x20a4118857b09be 0x14341c183870126)))) (q (q (q (w 0x1e0c48c882303be 0x1b1432c87d3103e 0x179c43c8b4f0da2 0x24e36f892f0dc6) (w 0x1d0a068c8ed0ded 0x1baa074c703100e 0x3a40ef86170de2 0x79c3188b4f0cb2)) (q (w 0xe5c52680d101d3 0x24c02a80110006 0x346089852f010e 0x3ce1a981730599) (w 0x4cc0a0c599069d 0xc00280f301d2 0x24c02a801101a2 0x1c01d808700e2))) (q (q (w 0x21c01c801080ab 0x246459f88228073 0x44c3e9881101c2 0x1b8c2f38b4f0cb2) (w 0x11342ab88f280e3 0x16640fe80710072 0x1c01d808700aa 0xee1768a048073)) (q (w 0x21ba02ac151000d 0xbec116894d0036 0x92445683d50c2e 0x1f0437a832700de) (w 0x18c45a785ef0cb2 0x1efc3da817503ce 0x194402a8007004a 0x114a003c0250f6a))))) (q (q (q (q (w 0x42003c0070072 0x1fa401287b90012 0x6e1698007800e 0x1c28f81290cd9) (w 0x2d3c32c8a44804b 0x181429c4039800e 0x1284151858a80ab 0x1be003831b07d2)) (q (w 0x17c1cf83070d15 0x4e419380718616 0x1d1441c829d137e 0x2d3c32c87c50f1e) (w 0x1252043c6e310f2 0x24e4a183bd081e 0x4e428c82730a65 0x3462018b4f0d26))) (q (q (w 0x1b9407d845f0085 0x14cc2e38481093a 0x158428c838307d6 0x24bc265813900be) (w 0x163405981d90dbe 0x14e42c581150af2 0x34417481490386 0x169c0ec806f010e)) (q (w 0x27cc19340b3800e 0x34636286590e52 0x34405981090039 0x7645a7806f010e) (w 0x18ca037c5a70246 0xfa425080fd139e 0x1c09e831b127a 0x7ac01c806e810f)))) (q (q (q (w 0x31a037c00703ea 0x2564003851907b2 0x2ce5a786b509ea 0xac18584550119) (w 0xa7419389bf12b6 0x1f143c7882d0e8a 0x1a4c32c80d10166 0x67c3718879169e)) (q (w 0xe40378007039e 0x20f41f984d080df 0x24a046cb4f0d8a 0x13643e487670f2e) (w 0x4e4271805f1316 0x18345a786930996 0x854371887903ce 0x17c1db840e8127))) (q (q (w 0x210414e848f0b06 0x1f143c7882d0ec6 0x18345a786930126 0xacc15540b383ce) (w 0x1d9c2658229026e 0x1b8c43c84630f92 0x1eba063c4e30036 0x554063829d0ae2)) (q (w 0xcb409e886907d6 0x23436f892f0166 0x164409c40c7800e 0x7d404680c701a3) (w 0x1eb2063c00703b2 0x20a404981a50476 0x95c185830f0ece 0x4f41338291065a)))))))) (q (q (q (q (q (q (q (w 0xbe417982ef0a62 0x18345a78659064e 0x24bc37188bd03ce 0x6c04680c70dbe) (w 0x4f44ed4093800e 0x24c14583270a3e 0x2d3c32c806f018e 0x21a2037c0070072)) (q (w 0x282417b82dd0cc2 0x3444114093800e 0x3461408006818f 0x1a070c283000d) (w 0xc4c00340e9862a 0x3ee0fb800681e7 0x1a07ec4ef000d 0x52400341138296))) (q (q (w 0x4f609e80068267 0x1a0a3c147000d 0xbac00341438286 0x52e17380068293) (w 0x1a098c131000d 0xbbc003413f827e 0x556179800682a3 0x1a0c1c2f5000d)) (q (w 0xc6c003418985e2 0x75e17b80068383 0x9f20eec01b03d1 0x6c13d41df8036) (w 0x7a60f5800683c7 0x1a0f5c1f5000d 0xa1400341ed8512 0x7d6172800683e3)))) (q (q (q (w 0x1a0fbc2e9000d 0x186400341fd9202 0x8462f080068403 0x1a114ca2f000d) (w 0xb740034231932a 0x8f618180068467 0x1a0f2c01b03c9 0x3bc0034251861a)) (q (w 0x94e2b6800681df 0x1a12ac31f000d 0x1034003426993d6 0x73e0e7800684db) (w 0x1a137ca77000d 0x2bcc00342738cca 0x9ee32a800684eb 0x1a13ecb09000d))) (q (q (w 0x6c188428186d6 0xa162de80068507 0x1a144c381000d 0xe44003407780ee) (w 0xa6e56280068517 0x1a151c609000d 0xe4c00342ab888e 0xad644080068567)) (q (w 0x1a15cc39b000d 0x2e1400342cd873a 0xb4e2dc800685a3 0x1a16cc601000d) (w 0xe8c00342dd8a62 0xb9e1dc800685cb 0x1a174c975000d 0x1a8c00340bb8176))))) (q (q (q (q (w 0x4ee09d800685d7 0x1a15fc2bf000d 0x64003426584ca 0x4d609a80068033) (w 0x1a176c3bf000d 0xaa400342a5854a 0x2de05b80068553 0x1a14fc29f000d)) (q (w 0xc6400342ef940e 0xbce1e3800685e3 0x137217ac3cd000d 0x9fc00342f78036) (w 0xbee28f800684ff 0x1a0f9c1f3000d 0x2e4003419f833e 0xbf61f080068173))) (q (q (w 0x1a17fc01b0bb1 0xb2c003421f843e 0xc064e980068597 0x1a181c405000d) (w 0x282400340318062 0xc361f280068617 0x1a188c6a7000d 0xf9c003405780ae)) (q (w 0x6660cc80068627 0x1a18ac36d000d 0x3c40034235846a 0xc5e591800681e3) (w 0x1a18cc44b000d 0x199c003431b865e 0xcbe00d8704863f 0x1a0fcc01b03f1)))) (q (q (q (w 0x6c03240078752 0x4de00d813680cb 0x5820dec01b0379 0x6c09041618036) (w 0xcde00d85d48243 0xa3a00dc01b00c1 0x159a030c205040e 0x37405480ab1166)) (q (w 0x18603081e4867b 0x46641e81190e85 0x1d6a1a9c04d03c9 0xbdc02343658a6a) (w 0x39c10187bf0e7a 0x740f385f70802 0x96e12d83dc85ef 0x1bc126808705ed))) (q (q (w 0x80e073820286d7 0x80c3ae82950ecd 0x19434e420388c6 0x80c3ad87831052) (w 0x740f385f70c1a 0x196037836b049a 0x73c037824d05ed 0x1bc126420380ca)) (q (w 0x1964379815480df 0x1a741b24295969e 0x183414a8111027a 0x1bc00e81e70bee) (w 0x502032c0650406 0x1be048800503d6 0x15120e1c1c30591 0x33c07c886b154a)))))) (q (q (q (q (q (w 0x5240fb85990386 0x6e40f4806f0222 0x84c5cc40f98122 0x166419688ef0232) (w 0x1b4407c806f027a 0x1be2298019169e 0x3e64118b3115b1 0x1bc22986e310f2)) (q (w 0x1be03280190072 0x59c1eb88f315c5 0x79c306806b010a 0x6e40a0811113ae) (w 0x3e40488003000a 0x114c00c86e310f2 0x19601c806500de 0x1be00e844d0f35))) (q (q (w 0xe5c12e84ab08f5 0x3ec074852f0cf6 0x282c3e4408583d6 0x29740c440f99166) (w 0xab4087817a8233 0x2fc01685c1054e 0xd7c1a3837d127e 0x4540fb85ab0b36)) (q (w 0x19409e81eb0266 0x43e1c2817c805b 0x59c2bc8a430ec1 0x110c03585c107d6) (w 0xd1c1be802d017e 0x18342d5835f021e 0x45436f892f03ce 0x7dc09e81eb0266)))) (q (q (q (w 0x1942cd80fb0222 0x59c09c8760805b 0x15dc1e0851900d6 0x1940cc802d0cf6) (w 0x4540f3860d03b2 0x4440fb81eb0266 0x54c3b0402d81f6 0x11140b3844312ca)) (q (w 0x1b2c0358035003a 0x96c1ab8347095a 0x18345a7869304ba 0xd636f892f03ce) (w 0xb401a8a4f0691 0x4cc08a80650332 0x3ec088813d03d6 0x241c4df8070805b))) (q (q (w 0x24645a9873d0272 0xb43df87831046 0x2d3c371865910f2 0x19429f8119027a) (w 0x27d2016c0fb03b2 0x19ec12e809b0b6a 0x96c1a4403588ee 0x11f401a84ad070a)) (q (w 0x93400e806f07d6 0x2d3c349813d03ee 0x4cc08a88530d0e 0x1acc01681eb0232) (w 0xd607d80650332 0x183401a812f0f7d 0x7408c811103ce 0xc4a016c02d049a))))) (q (q (q (q (w 0xb40a481eb14fa 0x10c0bd403581f6 0x21c2d5843d0882 0xa3415081f504a6) (w 0x7ac002834f10d2 0x2e72021c0fb0292 0x24bc2b380430af6 0x21a41f586df1482)) (q (w 0x7ac07d8065006a 0xd6016814904ce 0x1efc3ad82c70dfd 0xfac00e834d00de) (w 0xacc12d8869049a 0x5240fa803501fa 0xb607d81eb005a 0x75c17c898905e9))) (q (q (w 0x56c190403582a2 0xbec18580c10422 0xbc16b404385ca 0x1b2c5a784450d26) (w 0x1d6c4ce86fe80e3 0x166c0f380710c1a 0xe1412e80310542 0x11d40c7828d05b2)) (q (w 0x4f4099814b0502 0x145c01a80430222 0x6643d382ed0532 0x127a021c02d00ca) (w 0x1c3ad407185e2 0x1e5434d84ad0f7e 0x974038824d003a 0x4f417a8243070a)))) (q (q (q (w 0x1e0a881d705f2 0x17ac13a84ff05a1 0x8e418e81b705fa 0x3840f682df0aea) (w 0x1940cc8043000e 0x293c1404007805a 0x1e003802d0126 0x65402e85050461)) (q (w 0x15d411c890f036e 0xd407081ed05be 0x1940cc802d000e 0xb60338828800f) (w 0xb4c13f87a701e1 0xb2201ac0fb05ce 0x9bc0cb80310372 0x9cc0a880710642))) (q (q (w 0x44c099828103f6 0x3ec19282eb006a 0xe5c13d834e8063 0xd629781eb010a) (w 0x166401a82a90471 0xb2201ac031060a 0x2ec1a4823f036a 0x7ac2cc834f03e2)) (q (w 0x10e01a803103d2 0x99c48c821b1051 0x10c0eb823903aa 0xc436f892f006a) (w 0x9cc51b8188806b 0xd412181fb04ba 0x1c032803588a6 0x1d6c01487568087))))))) (q (q (q (q (q (q (w 0xb240358167047e 0x6e42cc8347127e 0xc740f481490626 0x4cc0f3860d0222) (w 0x19400380310086 0x3442c54007949e 0x29740c481e90626 0x1c11987a704aa)) (q (w 0xc400280548063 0x95452e818903d2 0xa5400382330f4e 0x115444c84168063) (w 0x2104267826b0b42 0x15c42db8597053a 0x1b143c788190f8a 0x24bc37185e7169e))) (q (q (w 0x198c04683270dbe 0x124160404383ce 0x4e422a83a50a36 0x95c4778943042a) (w 0x179c5a786930b6e 0x17636f892f0dc6 0x146c28e81a50505 0x10c02e8293030e)) (q (w 0x79c33180b3064e 0x10e046813909b2 0xc410f81d9018e 0xc614a80070f4e) (w 0x1bf4380838f0661 0x96c1ef86ef0dea 0x6dc5a7869303ce 0x297418a82b308ce)))) (q (q (q (w 0x1ba02ecb4f042a 0x5a44ad803307da 0x1f14126818b12aa 0x1e3c41687631032) (w 0x1834018800700ba 0x1a1c5a7869303ce 0xa5c4e8403190a6 0x8c0c58957034a)) (q (w 0x183433187bf16a6 0x1b14394805d83ce 0x1a9402f8b4f0a3a 0x1d6c41188111626) (w 0x76407d8031104a 0x53a018c295000e 0x7bc0234065956e 0x93434e8032808f))) (q (q (w 0x672019c7630f8a 0x150c2d0858f0af2 0x14645a786c50a82 0x1be024881880cf) (w 0x1bc033c0671245 0x10c2d381230272 0xc40ec80fb03ee 0x1be00386e30bce)) (q (w 0x542038c98104a9 0x67c52e822900aa 0xc43d3807100de 0x81c1944055800e) (w 0x13419e81e5040a 0x10c435816701c6 0x1c402a828700ca 0x1b7c331860d125e))))) (q (q (q (q (w 0x44400387a703ce 0xe1c1ac40438062 0x23bc027845505c6 0x179c03389310a16) (w 0xd4a026c2150dc6 0x248c06e804d049e 0x22a404b401f803e 0x1ef40af810908aa)) (q (w 0x21ac0b3801f059e 0x214c34681e70c1a 0x8545a786b50d2a 0x2e240338928803f) (w 0x169c0918a5d003e 0x18340198b4f0d6a 0x44401c804303ce 0x1a4c02380070062))) (q (q (w 0x7e0038043169e 0x1ca4127805d065d 0x1b142f3832b0316 0x8c4ab86630c1a) (w 0x2c4c0f38b4f0dc6 0x204441287bf1046 0x1ac0d382688047 0x183443c816709da)) (q (w 0x1c426481e70dc6 0x209427a81110046 0x1c018801f0eb6 0x250c4928218803f) (w 0x79c30683d311de 0x214c33c8b4f0d26 0x1ad434a86e30bce 0x198c05c4023969e)))) (q (q (q (w 0x3b404d403183ce 0x90c15582f903b2 0x79c49186631696 0x1e5c1414033902e) (w 0x136c2bd82971212 0xd540df85a100d6 0xe61d7834909e6 0x146409c81c50055)) (q (w 0xaac17c81d90136 0xae0f386631696 0x76439981c104a1 0xac3e185df1276) (w 0x214c346801f0066 0xc400386e30bce 0x47c08e402b949e 0x141c05a820b0d5a))) (q (q (w 0x1244ad838912aa 0x1d743b08759122a 0x1b8c34985e70056 0x7c29f8007169e) (w 0x72015c5a70062 0xac08640338052 0x123c4df88a48057 0x205c40e83270996)) (q (w 0x198c3de877f1026 0x21e45a7869303ce 0x83401c40438dc6 0x66449183270486) (w 0x2d3c36281e70cc6 0x26fc0e940398086 0x1d743b38915091e 0x7c01c87510e96)))))) (q (q (q (q (q (w 0x1b8c43c8b4f0d26 0xe601880070056 0x3740d581df056d 0x241c09b88a50c76) (w 0x2074193848f13fa 0x1924331877f1026 0x10e5a7869303ce 0x256c4ab82bd0379)) (q (w 0x20d441e838912aa 0x1a4c0f386490f2e 0x3ac4be4047969e 0x248c193820d008e) (w 0x10e02181e70cc6 0x255c471844d0c45 0xe244aa895b12fa 0x1f043e187bd0f92))) (q (q (w 0x10e5a786930086 0x15ac19189550c35 0x270425880410412 0xe4021875d0eb2) (w 0x2d3c42986930d1a 0xae01880070056 0x20a418481210325 0x6f428c80e70136)) (q (w 0x8340f280490d4a 0x248c0b4818b0486 0x255c30686490bce 0x2c4c0f386e305f2) (w 0x1e0c408882316a6 0xac3df875b103e 0x7e018801f000e 0x954038864f0631)))) (q (q (q (w 0x7c22980070f4e 0x21e42cc88628057 0x18201cc0190dc6 0xe24024823b12ae) (w 0x214c33c81e70c1a 0x5c00c86e30bce 0x2b8a01cc0390122 0x169c09180391662)) (q (w 0x10600c86e310f2 0xa1c01c8b5f1285 0x645a786930082 0x1060e588088073) (w 0x10e37e816f1001 0xd8416d83f10e99 0x256c4ab81070816 0xe2449289550316))) (q (q (w 0x183432080410086 0x179c5a7869303ce 0x11e36f892f0dc6 0x16640238ab10909) (w 0xe4008814d002e 0xe6015801f000e 0xcbc03c835d0ced 0x246458989570316)) (q (w 0xe43ad88111046 0x79c371860d0bce 0x7c22980070056 0x1c11a859a800f) (w 0xbf40458318803f 0x454188402b8112 0x80414585050116 0xe6424080cf08f2))))) (q (q (q (q (w 0x51c2f8844d0412 0x51c0158235003a 0x1c7a015c01f000e 0xbe4208831501ea) (w 0x7436f8b530d0a 0x1efc003801f046a 0x74015835b0073 0xae0038147046a)) (q (w 0x5c40ab82670231 0x1bcc18a40478116 0x2d3c32c801f008e 0x1c11a8032803f) (w 0x10440bb871e8067 0x214c04a86870dfe 0x1efc408882306b6 0x1c11a801d0066))) (q (q (w 0x1a018c0310056 0x5dc326401f803e 0x7c09884ad124e 0x2d3c349801d02d6) (w 0x1c11a802b0062 0x29840988038803f 0x7c5a9882906b6 0x1c11a801d0062)) (q (w 0x8d406c8802803f 0xd400c8091169e 0x7c00382f3028e 0x40c04581708057) (w 0x35439c40318022 0xb2a019c8091002 0x275c49f817f04ba 0xf4c00c83030442)))) (q (q (q (w 0x214c346803311e6 0x40c04581b904d2 0x4c40a1813f083a 0x6611a80310222) (w 0x2134275859d0f5d 0x114c265887907ea 0xd6c40888230dc6 0x6416680319006)) (q (w 0x7c00382350056 0x6604381ce800f 0x4440fe8b1b08d1 0x7e09f81430262) (w 0xf5438e81770df9 0x7e00f88b68057 0x243c4eb81c70019 0x1caa006c30b04da))) (q (q (w 0x55201ac767120e 0x1644db403983b2 0x259423740478e62 0x20a453085a8809b) (w 0x16616a800680ab 0x1763c8816102cd 0x15da030c2670305 0x19602c852b14ba)) (q (w 0x2f2033c1ad000d 0x38c123851309ae 0x1e44450805d067a 0xdcc49788530bc6) (w 0x1b540c286df1182 0x1c033806f8bfa 0x1464379857680cf 0x1c65a786590272))))))))) (q (q (q (q (q (q (q (q (w 0x158a042c22310b1 0x42bf863703f2 0xcf40138001817a 0x2d3c32c82250f22) (w 0x7843b686df125e 0x13b427c84f10f86 0x22cc0f387c1010a 0x1c449186e310f2)) (q (w 0x21600380670f86 0xadc17c81d900c1 0x1d845a981ad00e2 0x1b7c46080850ea2) (w 0x2792030c00700ca 0x17c0d7839f0816 0x1b8c46c822f0272 0x1c62fe800680cb))) (q (q (w 0x1c40c2807d00b9 0x214c2f18501000e 0x764389850280bb 0x1c613382770306) (w 0xc2446085d3056e 0x6fc36f824505f2 0x1d7c0d6892316a6 0x1743a5875d0ece)) (q (w 0x1640f98061000e 0x14c16140858f4e 0x14e3e081a909d2 0x14c117805103b9) (w 0x187c31a81e30ac6 0x2164053824513fe 0x1db4280879102ce 0x19e42f181e70f82)))) (q (q (q (w 0x24bc37188d910a6 0x27f4029c92d0dbe 0x1f242bd8b4f0cb2 0x18400380850ea2) (w 0x14840278370810b 0x140c09c805f0042 0x841ae80bc8043 0x25e42b1837304ee)) (q (w 0x1d9c48a81ad137e 0x1d2c3ae89650ec2 0x2304371887900ce 0x1c010c6df125e) (w 0x16bc1d28620809f 0x2c417f829306ea 0x6bc013887280bf 0x1e440b383f700be))) (q (q (w 0x158c36888530bc6 0x21e41f186df125e 0x17e5a786c50dc6 0x22cc2bd87c3125a) (w 0x1f043a880f90f92 0x1b7c497804f0eda 0x1860308007010a 0x27fa033c1ad0981)) (q (w 0x248c15b80f300e2 0x1743a5875d006a 0x19640d680610522 0x1c36f88c1169e) (w 0x764121806680bb 0x174074849f006e 0x16403087a7000e 0x1d44148805280bb))))) (q (q (q (q (w 0x1843e4857b000e 0x24b4115405380ba 0x127c01b81d90486 0x1b8c46c805301d2) (w 0x1843d3800700ba 0x13e027803780b2 0x7640c18267056d 0x6b436f88c100ce)) (q (w 0x9c05e405381d2 0xadc15d815904ee 0x1d2c3ae876110e6 0x169c029824700de) (w 0x18414881ad009e 0x1c01b86df1182 0x76c19e81a8809f 0xb84116879103c2))) (q (q (w 0x1b7c49786e311b2 0x3e42bd805e80a7 0x1b7c49787c9125a 0x22cc3a887c10eda) (w 0x24b4029405d8f86 0x1f0c3a887c10522 0x6a401384f080a7 0x59c19e83f701ae)) (q (w 0x21e442985e30f22 0x19e36f892f0dc6 0x89c112815909e1 0x14c1228a0500ce) (w 0x22cc3e1805d0b4e 0x13c3b687c10ea2 0x1c01b86e310f2 0x1d4201bc0610522)))) (q (q (q (w 0x1cbc01b404f8ed2 0x1da40034053800e 0x4f401a405d8222 0x7641d58517072a) (w 0x1e9c01b89810a06 0x14c0038b4f0cb2 0xadc13b80d6806b 0x1d403d8923140a)) (q (w 0x1b7c4608373006a 0x14c3a5875d035a 0x444003804f000e 0x7dc2394035806e) (w 0xe9c24f852b1162 0x222c388876280c3 0x1c0298b4f0cb2 0x1e9c0304035806a))) (q (q (w 0x1c01a802080a7 0x19e0ac88728043 0x35a037c1ad0daa 0xadc15d8277004e) (w 0xdcc037822d140a 0x7840f386490c62 0x9e0d6887300ce 0x1743a5875d0ec2)) (q (w 0x1c01b80210b4e 0xdc088804f006a 0x9840034021800e 0xde38387a0806b) (w 0x9e2027c4bd000d 0x29c09281070bae 0x1be2cc802080bb 0x1fa038c307064d)))))) (q (q (q (q (q (w 0x20b4412880b173e 0x79c31880a504c2 0x1eba037c06f000e 0x1bc0d1405f80be) (w 0x91c4b7406f800e 0x774117407f82f2 0x2bc05685cc810b 0x24bc43587910102)) (q (w 0x2ac52040818dbe 0x9cc0c440878152 0x25a41e482f903a2 0xe0c0ec8243111e) (w 0x22c424f80610132 0x2261d381f3000e 0xee2bf857d0075 0x58c07280df0195))) (q (q (w 0xd6c25e876910a6 0x20d43cb8599101e 0x1c3d3807d0112 0x9cc13e408b8a02) (w 0x1bc0458020811b 0x24600181408117 0x1da4088813b0022 0x2f41ae88728127)) (q (w 0x91412380650352 0x1cf442c83f700e2 0x24c40f88231232 0x1f42ee86630032) (w 0x1da405381e70c62 0x1741e84019897a 0x95c42c803b07f2 0xc00b823d04ce)))) (q (q (q (w 0xac400881a112b6 0x1b7c49788530d2e 0x18c403e85dd097a 0x1c63b4811103ce) (w 0x20440e080390091 0x6403888231236 0x1da4088884911ce 0x200cc0070a7e)) (q (w 0x194111887306ba 0x132c122824707ee 0x6441a883d10b2 0x12f43b485dd014e) (w 0x198c29f82b100fa 0x1b7c49781e70c62 0x89c0334001800e 0x22c0004019844a))) (q (q (w 0x4aa000c06f0042 0x42a024c0a706b6 0xff419f84190a4a 0x19a431a81e30b9a) (w 0x9141238a0513fe 0x27f431885dd10b2 0x166440240658cc6 0x19e4158804900ca)) (q (w 0x177436f892f10a6 0x29c0f3863100fa 0x212024c4bd0ed2 0x9144ff81a90c3e) (w 0x19e31885dd10b2 0x95c275835d05fd 0x62c03384d709aa 0x177405389fd0092))))) (q (q (q (q (w 0xac403e84bd0ed2 0x198c42985e30a7e 0x24bc32581e70c62 0x12628080070dbe) (w 0x158c21884e70b3d 0x19411781e30b9a 0x27fc09280510c6a 0x178c0b3885900ce)) (q (w 0x2d3c362863110a6 0x198c4fe86df125e 0x146040808703ce 0x177402884cb00bd) (w 0x1462bd81e70c62 0x2b0c1fb81af05fd 0x135c26a882b04ae 0x177405389fd00a2))) (q (q (w 0x198c03e84bd0ed2 0x24bc32581e70c62 0x1c00080490dbe 0x1bc29f80210562) (w 0x98c04681c88003 0xe9c044809914b2 0x1c000802100c2 0x12603787a703e6)) (q (w 0x91c2ed848f0eb5 0x248c3ae874b048a 0x198c024876713fa 0x1c42981e70d2e) (w 0x2acc10440498002 0xfac47c84810eb6 0xea028c9150f5e 0x1d2c3ad895b0342)))) (q (q (q (w 0x14442986970eba 0x4024806f0a5e 0xee49180070042 0xec1e2815d15c5) (w 0xee00080490042 0x1d9c01d80191245 0x1243b0875d0e96 0x161200cc001000e)) (q (w 0x1ebc05881e30c6a 0x169c2bd89fd009a 0x79c48a86630032 0x43a5875d0092) (w 0x601082b1000e 0x3ba00cc18d05f5 0x86005817713da 0xee02c80350185))) (q (q (w 0x5b417082f90071 0x5c421d837f00d6 0x4003803b0206 0x2234157403980b2) (w 0x20b43c788251032 0x4c40a38111006a 0x50c09f841d002e 0x5e00080590072)) (q (w 0x18c02d843f0c71 0xd600082fb0032 0x19241da81ad0575 0xe642488e703ce) (w 0xcca01dc30f1591 0xc3c3d285b30a32 0x249c2c783c91592 0x62024cb4f0da2))))))) (q (q (q (q (q (q (w 0x2a1a026c001016e 0x249c1048351120e 0x214c34b80cd02ea 0xe2028c1e70cc6) (w 0x76402d8171019e 0x400382fb0032 0xd9a00cc035009a 0x2764254834b0852)) (q (w 0xd62518051053e 0x2d4c0ff82f90451 0xd41528051043a 0x5d404f809d0f4e) (w 0xd6010800b13da 0xe64148a6116a5 0xa9441183691021 0xd43df80390946))) (q (q (w 0x27b40ba809f013a 0x2e005810102e2 0x12043cd83eb05d1 0x5c005859a806b) (w 0x2e00380010032 0x18c411782490bfd 0x5c403581e705c2 0x76400381050ad2)) (q (w 0x166c000800505f6 0x662cc800b8016 0x19ec15a809f03a1 0x1dc10b817102fe) (w 0x3fc09680210622 0x1c20e83170536 0x1ecc0ae86fa8043 0xe0c03588530cf2)))) (q (q (q (w 0x40c21d863902e2 0x640a28021000a 0x1600580170002 0x2a00cc4f70199) (w 0x1ae41d340398022 0x200412f880e809b 0x24bc320804d0032 0x166442986df0d2e)) (q (w 0x1401c81030876 0x5c00085010a7e 0x16640a240058016 0x6600b80010042) (w 0x64081843b1221 0x2c0008005000e 0x2a942b4831a8033 0x23b43d482f90dfe))) (q (q (w 0x20a402a817316a6 0x1c0028019009a 0x1600580170002 0xa941448a5d00ad) (w 0x2c0488001000e 0x660038005054a 0x3dc00881b11051 0xa1402b817105f2)) (q (w 0x2441528599069e 0x400382a50032 0xc200cc0050016 0x1bea008c5990022) (w 0x1041ea86fd0376 0x12cc01886df125e 0x1ac2cc88530cf2 0x10ec15c817104ce))))) (q (q (q (q (w 0x1c00880030206 0xdd456340038002 0x6400140118b1e 0x1a62001c00b000a) (w 0x23443468061095e 0x64458d83b110a6 0x50c08881fd0546 0x160a3813f0262)) (q (w 0x5dc008803b158d 0x249c02a84c500a2 0x4c4429869700a6 0x400b8003028e) (w 0x461d8873a8017 0x1a1c55280290689 0xeb200cc01d10a6 0x15bc24087310086))) (q (q (w 0x5dc19382f904ca 0x79c33185590032 0x214c346801d008a 0x1c8c38780268033) (w 0x3543e140218e42 0xc63df87330f7a 0x845a982f90859 0xa8401740218b4e)) (q (w 0xb7416c85950336 0x21d417c844504ca 0x4c40108177064e 0x4140a381e70cc6) (w 0x208a010c14303fe 0x843c1881f004e 0xc400285a70ab2 0x51c09888530d1a)))) (q (q (q (w 0x5dc02840058222 0x249c25383ad0092 0x4c4429868d000a 0x42002c111028e) (w 0x6449384a7008e 0x214c3468005003a 0x44400b80070016 0xc0a3813f0262)) (q (w 0x462cc80058002 0x51c09f8143003d 0x1cc4227802a8033 0xeb426284c30066) (w 0x7e42986970d1a 0x20c01f82630141 0x23cc1e484bf10ea 0x86429868d0066))) (q (q (w 0x9e41186c31005 0xc7c2a680690041 0x9c314830103fe 0x1a3400c801f0902) (w 0x14005801110a6 0x50c0888017000e 0x400181470262 0x932001c4530003)) (q (w 0x196401b40058002 0x2e47b807d0c06 0x1f22008c07d0f41 0x1f043df871500fe) (w 0x248c122801a802f 0x6e3b381ad0033 0x7e0008363009d 0x6b419b80d30575)))))) (q (q (q (q (q (w 0x2d4c324824509f6 0x40f3894f1246 0x1c343ae874b000e 0x4229801f0ea2) (w 0x297c00c8828803f 0x1c3c1881f0f7e 0x297c06d40218002 0x1e04474871f0f7e)) (q (w 0xcac17c84810cb2 0x4d4121836f0c7e 0x740008007022e 0x51c02c8005154a) (w 0xd6c01e4027803e 0x4003871f011e 0x196435088ba8057 0xeec1b782f9064e))) (q (q (w 0x400383a70992 0xac01a84c2805f 0x1a4c2808aa5003a 0x144298687169e) (w 0x248a00fc463003e 0x9c00f876d002e 0x1c5a786930cb2 0xa5c2288456802f)) (q (w 0x15ac12283a10842 0x84479881511ae 0x2d3c3498b531246 0x7e00386df0c96) (w 0x14552801d005e 0x7a00bc01700b2 0x7400b87150146 0x297a00bc005154a)))) (q (q (q (w 0x99413382b70052 0x79c5a9864905f2 0x8600f80070ab2 0x843df8029003d) (w 0x1400e8aa5002e 0x1d6a00bc00300b2 0x6200fc52b0812 0x4003875d0e96)) (q (w 0x1b6c25d40198ea2 0x8600387630ef6 0x1c073824b0021 0x740108401003a) (w 0x83c00e4011800a 0x1f14496824b156e 0x1c00887bf049a 0x6b437040118002))) (q (q (w 0x1400e80e7000e 0x1d7400f801a8043 0x1c00080210e96 0x6e0088005003a) (w 0x90c12483350de9 0x14ac24d8923000e 0x183c3e440278002 0x1efc47d835b004e)) (q (w 0x4002801d0036 0x4229801108c6 0x4600180108037 0x572005c0e70015) (w 0x23ec104876908ca 0x2c3df87bd125a 0x6c0038005003a 0x1400e400b8022))))) (q (q (q (q (w 0x2e008800b003e 0x6842ce82470399 0x133c062897d1246 0x1efc3de892d0f92) (w 0x1c010876d0f82 0x4429f801b0a02 0x6b400c40118016 0x443a880198ece)) (q (w 0x2e00180070016 0x4600e892d0301 0x8240ae82c50ed1 0x743df8007125a) (w 0x84000824d11f6 0xe240d9805c8037 0x1db449681670f22 0x10bc37188bd0f82))) (q (q (w 0x4400387bd0f86 0x1f0c3de88530bc6 0x2c00380210f7e 0x64003400b8036) (w 0x2c3ad810d0ea2 0x5a001c0030002 0x5dc00b400b82e6 0xa448840118006)) (q (w 0x1c0088005003a 0x2c256873c800f 0x740168327061e 0x2d3c3318693000a) (w 0x44001800703ce 0x24000c00108a6 0x1619d80008007 0x2003c00f0001)))) (q (q (q (w 0xce400040098026 0x3e3ba80008017 0x12a008c7ed0001 0x4e00380030012) (w 0x400280c90fd1 0x4443b48754802f 0x2c002800108fe 0x6e12080008033)) (q (w 0xc00382610d01 0x17cc3f2401d8012 0x43f483d3002e 0x1fa412c88e4802f) (w 0xb8c11b401f8002 0x8c0b2895704e2 0xde4477858f12aa 0x1e400f87e50712))) (q (q (w 0x19e434b801700e6 0x1fa41e988530bc6 0xc343f987550d02 0x4008800f003a) (w 0x5e0048003000e 0xe2433c88470fd1 0x8d43f987e110a6 0xbbc3f2801d061a)) (q (w 0x40018681002e 0x1400580070012 0x761a08014802f 0x178c2cc80250499) (w 0x4c00487e110a6 0x7e0008003000e 0x5c035806d0039 0x7600980030002)))))))) (q (q (q (q (w 0x14005812908fd 0x4211801e8043 0x960c087e48047 0x1fcc21180230032) (w 0x7a00cc0010036 0x43aa8019003a 0x178c0108024803f 0x6400e801f10a6)) (q (w 0x400d87f30eaa 0x11ac38d82088033 0x5d458d83fb0e9a 0x17cc1e583cf0d1a) (w 0x214c33c87b3002a 0x6417787e50712 0x443f4801b0fe6 0x240018007001e))) (q (q (w 0x7600580050002 0x25f458d82bf0ffd 0x6417787e50ad6 0x1fa422688530d2e) (w 0xc00380010026 0x7400580050012 0x49c08d8106803b 0x5d438c87370bae)) (q (w 0x6417787e502ee 0x4008800f0fd2 0x1d403d800b000a 0xc003801d0b76) (w 0x26dc07040078012 0xbe400681510222 0x275c12186bb051e 0x1ac48e848d06ee)))) (q (w 0x1f84429868d003a 0x1c1a18235002a 0x6417787e50712 0x4c00b801b0fe6) (w 0x1400580030002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h39 h51 h55 h59 h60 h61 h80 h95 h96 h112 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u115 := (R u51 Z2594 51)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577052 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4114,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1074,Z2089,Z3456⟩,⟨Z329,Z1267,Z2329,Z3704⟩,⟨Z551,(R u32 Z1504 32),Z2700,Z3910⟩,⟨Z830,Z1850,Z2972,Z3998⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4134 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1129,(R u34 Z2134 34),Z3521⟩,⟨Z402,(R u82 Z1322 82),Z2365,Z3784⟩,⟨Z631,(R Z1552 u96 96),Z2762,Z3932⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4021⟩⟩,⟨⟨⟨Z174,Z4164,Z174,Z174⟩,(R (R Z1181 u95 95) u119 119),(R u123 Z2212 123),Z3574⟩,⟨(R u65 Z452 65),Z1381,(R Z2456 u64 64),Z3849⟩,⟨Z657,(R u34 (R Z1729 u2 2) 34),Z2872,Z3954⟩,⟨(R u18 Z971 18),(R (R u39 Z1981 39) u55 55),(R (R Z3226 u125 125) u128 128),Z4042⟩⟩,⟨⟨(R u65 Z238 65),Z1224,Z2258,Z3618⟩,⟨Z528,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3883⟩,⟨Z735,(R (R Z1795 u103 103) u115 115),(R (R Z2933 u59 59) u61 61),Z3976⟩,⟨Z1039,Z2031,Z3335,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4119,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1082 18),Z2102,Z3464⟩,⟨Z340,Z1280,Z2333,Z3733⟩,⟨Z565,(R u32 Z1513 32),(R (R Z2722 u55 55) u61 61),Z3917⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1866 39),Z2997,Z4003⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4140 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3538⟩,⟨(R u1 Z420 1),(R u82 Z1331 82),(R Z2381 u112 112),Z3806⟩,⟨Z637,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2779,Z3939⟩,⟨(R u51 Z924 51),(R u98 Z1936 98),Z3195,Z4026⟩⟩,⟨⟨Z194,(R u32 Z1190 32),(R u60 Z2226 60),Z3579⟩,⟨(R Z483 u2 2),(R Z1388 u95 95),Z2488,Z3860⟩,⟨Z663,(R u98 Z1735 98),(R (R Z2883 u55 55) u64 64),Z3960⟩,⟨(R u82 Z998 82),Z2011,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4049⟩⟩,⟨⟨(R Z298 u66 66),Z1236,(R Z2299 u61 61),Z3633⟩,⟨Z532,Z1481,(R u51 Z2610 51),Z3895⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1802 34),(R u123 Z2940 123),Z3981⟩,⟨Z1048,(R (R Z2061 u103 103) u112 112),Z3357,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4124 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1089 18),Z2114,Z3489⟩,⟨(R Z352 u103 103),Z1288,Z2342,Z3756⟩,⟨Z618,Z1525,(R (R Z2747 u119 119) u125 125),Z3921⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,(R Z3015 u124 124),Z4010⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4147,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1156,Z2174,Z3543⟩,⟨(R u1 Z426 1),Z1341,(R u63 Z2392 63),Z3817⟩,⟨Z647,(R u34 (R u1 Z1666 1) 34),Z2787,Z3943⟩,⟨(R u51 Z937 51),(R u98 Z1948 98),(R (R Z3200 u61 61) u64 64),Z4031⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1199 32),(R u60 Z2231 60),Z3595⟩,⟨Z513,(R (R Z1445 u96 96) u124 124),(R Z2538 u115 115),Z3873⟩,⟨Z671,(R u98 Z1742 98),(R (R Z2907 u119 119) u128 128),Z3964⟩,⟨(R u82 Z1009 82),(R u39 Z2017 39),Z3321,Z4055⟩⟩,⟨⟨Z314,Z1245,Z2309,Z3641⟩,⟨Z541,(R (R Z1496 u95 95) u125 125),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3899⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1826 98),(R u123 Z2952 123),Z3985⟩,⟨Z1057,Z2070,Z3395,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4129,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3496⟩,⟨(R Z377 u16 16),(R u18 Z1308 18),Z2354,Z3763⟩,⟨Z622,Z1535,Z2753,Z3927⟩,⟨(R u82 Z906 82),Z1903,(R u127 (R u123 Z3063 123) 127),Z4016⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2195 u59 59),Z3560⟩,⟨(R u65 Z446 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 (R u39 Z2399 39) 63),Z3830⟩,⟨Z652,(R u98 (R u65 Z1692 65) 98),Z2802,Z3950⟩,⟨Z960,(R u39 Z1965 39),Z3222,Z4037⟩⟩,⟨⟨(R u65 Z231 65),Z1212,(R u60 Z2240 60),Z3614⟩,⟨Z519,Z1455,(R u34 (R u18 Z2560 18) 34),Z3879⟩,⟨(R u80 Z710 80),(R u51 Z1754 51),Z2912,Z3971⟩,⟨Z1023,Z2025,Z3327,Z4061⟩⟩,⟨⟨(R u39 Z318 39),Z1254,(R (R Z2325 u111 111) u125 125),Z3686⟩,⟨Z546,Z1500,(R u60 (R u51 Z2656 51) 60),Z3905⟩,⟨(R u80 Z814 80),(R u98 Z1836 98),Z2965,Z3992⟩,⟨Z1065,Z2080,Z3434,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4115 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1075,Z2091,Z3460⟩,⟨Z331,Z1268,Z2330,Z3706⟩,⟨Z555,Z1507,Z2706,Z3913⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R u60 Z2978 60),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4136 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1130,(R u98 Z2148 98),Z3522⟩,⟨Z406,(R u82 Z1323 82),Z2374,Z3787⟩,⟨Z632,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2763,Z3935⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4023⟩⟩,⟨⟨⟨Z176,Z4166,Z176,Z176⟩,Z1182,(R Z2218 u111 111),Z3575⟩,⟨Z455,(R u123 Z1382 123),(R (R Z2458 u16 16) u64 64),Z3854⟩,⟨Z658,(R u98 Z1730 98),Z2875,Z3956⟩,⟨(R u18 Z982 18),(R (R u39 Z1982 39) u55 55),(R (R Z3227 u125 125) u128 128),Z4045⟩⟩,⟨⟨(R u65 Z239 65),Z1227,Z2276,Z3619⟩,⟨Z529,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3884⟩,⟨(R Z746 u16 16),Z1799,(R (R Z2934 u59 59) u61 61),Z3977⟩,⟨Z1043,Z2053,Z3337,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),Z2103,Z3465⟩,⟨Z343,Z1283,Z2335,Z3735⟩,⟨(R (R Z588 u16 16) u28 28),(R u32 Z1514 32),(R (R Z2724 u55 55) u61 61),Z3918⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1867 39),Z2998,Z4007⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4143,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3539⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),(R u63 Z2385 63),Z3810⟩,⟨Z643,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2781,Z3940⟩,⟨(R u51 Z926 51),(R u98 Z1937 98),Z3197,Z4027⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1191 32),Z2228,Z3589⟩,⟨Z486,Z1423,(R u51 Z2499 51),Z3861⟩,⟨Z664,(R u98 Z1736 98),(R (R Z2884 u55 55) u64 64),Z3961⟩,⟨(R u82 Z999 82),(R u39 Z2013 39),Z3317,Z4051⟩⟩,⟨⟨Z300,Z1239,(R Z2300 u61 61),Z3635⟩,⟨Z534,Z1490,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3896⟩,⟨(R u80 Z751 80),(R u34 Z1810 34),(R u123 Z2941 123),Z3982⟩,⟨Z1051,Z2064,Z3359,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4125,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1094 18),Z2115,Z3491⟩,⟨Z353,(R u18 Z1293 18),Z2343,Z3758⟩,⟨Z619,Z1532,(R (R Z2748 u119 119) u125 125),Z3922⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,(R Z3017 u124 124),Z4011⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1158,Z2185,Z3546⟩,⟨(R u65 Z437 65),Z1355,(R u63 Z2394 63),Z3823⟩,⟨Z648,(R u34 (R u1 Z1668 1) 34),Z2788,Z3944⟩,⟨Z938,(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64),Z4033⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1200 32),(R u60 Z2233 60),Z3596⟩,⟨Z515,Z1447,Z2541,Z3874⟩,⟨Z690,(R u98 (R Z1745 u66 66) 98),(R (R Z2909 u119 119) u128 128),Z3965⟩,⟨(R u82 Z1011 82),(R u39 Z2019 39),Z3323,(R Z4056 u112 112)⟩⟩,⟨⟨(R u39 Z315 39),Z1247,Z2311,Z3665⟩,⟨Z542,(R (R Z1497 u95 95) u125 125),Z2647,Z3900⟩,⟨(R u80 Z804 80),(R u98 Z1827 98),(R u123 Z2953 123),Z3986⟩,⟨Z1058,Z2074,Z3417,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4130,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3498⟩,⟨(R Z378 u16 16),(R Z1311 u28 28),Z2361,Z3764⟩,⟨Z625,Z1536,Z2755,Z3929⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R (R u123 (R Z3068 u115 115) 123) u124 124),Z4017⟩⟩,⟨⟨⟨Z139,Z4159,Z139,Z139⟩,(R Z1178 u119 119),(R Z2196 u59 59),Z3561⟩,⟨(R u65 Z447 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2401 63),Z3833⟩,⟨Z653,(R u98 (R u65 Z1694 65) 98),Z2804,Z3951⟩,⟨(R Z966 u115 115),(R u39 Z1969 39),Z3223,Z4039⟩⟩,⟨⟨(R u65 Z232 65),Z1214,Z2241,Z3615⟩,⟨Z522,Z1464,(R u34 (R u18 Z2561 18) 34),Z3880⟩,⟨(R u80 Z713 80),(R u51 (R u39 Z1763 39) 51),Z2921,(R Z3972 u112 112)⟩,⟨Z1027,Z2026,Z3328,Z4062⟩⟩,⟨⟨(R u39 Z319 39),Z1256,(R (R Z2326 u111 111) u125 125),Z3688⟩,⟨Z547,(R u32 Z1501 32),Z2692,Z3907⟩,⟨(R (R (R u80 Z826 80) u96 96) u112 112),(R u98 Z1837 98),(R u60 Z2966 60),Z3995⟩,⟨Z1069,Z2083,Z3437,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),Z2094,Z3462⟩,⟨Z332,Z1273,Z2331,Z3719⟩,⟨Z556,Z1510,Z2719,Z3914⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1854 39),(R u60 Z2981 60),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4137 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1132,(R u98 Z2151 98),Z3524⟩,⟨(R u1 Z411 1),(R u82 Z1325 82),Z2375,Z3789⟩,⟨Z633,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2776,Z3936⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4024⟩⟩,⟨⟨Z187,(R u32 Z1184 32),Z2223,Z3577⟩,⟨Z469,(R u123 Z1383 123),(R (R Z2459 u16 16) u64 64),Z3858⟩,⟨Z659,(R u98 Z1731 98),Z2878,Z3957⟩,⟨(R u18 Z983 18),(R (R u39 Z1983 39) u55 55),(R Z3228 u125 125),Z4046⟩⟩,⟨⟨(R Z270 u2 2),(R Z1229 u96 96),Z2285,Z3620⟩,⟨Z530,Z1478,(R u51 Z2597 51),Z3885⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1800 34),(R (R Z2935 u59 59) u61 61),Z3978⟩,⟨Z1044,Z2056,Z3339,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4121,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1087 18),Z2109,Z3467⟩,⟨(R Z348 u103 103),Z1285,Z2339,Z3739⟩,⟨(R (R Z590 u16 16) u28 28),(R u32 Z1515 32),(R (R Z2726 u55 55) u61 61),Z3919⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1868 39),Z3010,Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4145,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3540⟩,⟨(R u1 Z423 1),(R u82 Z1334 82),(R u63 Z2388 63),Z3813⟩,⟨Z645,Z1659,Z2782,Z3941⟩,⟨(R u51 Z935 51),(R u98 Z1942 98),(R (R Z3198 u61 61) u64 64),Z4029⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1196 32),(R u60 Z2229 60),Z3591⟩,⟨(R Z510 u66 66),Z1428,Z2513,Z3866⟩,⟨Z665,(R u98 Z1737 98),Z2898,Z3962⟩,⟨(R u82 Z1000 82),(R u39 Z2014 39),Z3318,Z4052⟩⟩,⟨⟨(R u39 Z309 39),Z1241,(R Z2302 u61 61),Z3637⟩,⟨Z536,(R Z1494 u95 95),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3897⟩,⟨(R u80 Z752 80),(R u34 Z1811 34),(R u123 Z2942 123),Z3983⟩,⟨Z1052,Z2065,Z3372,Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4126,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1103 82),Z2117,Z3493⟩,⟨Z363,(R u18 Z1305 18),Z2344,Z3759⟩,⟨Z620,Z1533,(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨(R u82 Z901 82),(R Z1900 u103 103),(R u127 (R u123 Z3056 123) 127),Z4012⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1167,(R Z2191 u59 59),Z3553⟩,⟨(R u65 Z440 65),(R (R Z1362 u28 28) u31 31),(R u63 (R u39 Z2396 39) 63),Z3826⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),Z2793,Z3945⟩,⟨Z948,(R u39 Z1959 39),Z3220,Z4034⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1202 32),(R u60 Z2235 60),Z3602⟩,⟨Z517,Z1452,(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨(R Z695 u16 16),Z1746,(R (R Z2910 u119 119) u128 128),Z3968⟩,⟨(R u82 Z1012 82),(R u39 Z2020 39),Z3324,Z4057⟩⟩,⟨⟨(R u39 Z316 39),Z1248,Z2320,Z3680⟩,⟨Z543,(R Z1498 u125 125),(R u60 (R u51 Z2652 51) 60),Z3901⟩,⟨(R u80 Z805 80),(R u98 Z1828 98),(R u123 Z2954 123),Z3990⟩,⟨Z1063,Z2076,Z3422,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1115 82),(R u34 Z2128 34),Z3500⟩,⟨(R u80 Z387 80),(R u82 Z1316 82),Z2363,Z3765⟩,⟨Z628,Z1545,Z2757,Z3930⟩,⟨(R u82 Z909 82),(R u34 Z1910 34),(R u60 Z3085 60),Z4018⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4161,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1179 u95 95) u119 119),(R u123 Z2199 123),Z3564⟩,⟨(R u65 Z449 65),(R (R Z1367 u31 31) u59 59),(R u63 (R u39 Z2402 39) 63),Z3835⟩,⟨Z654,(R u98 (R u65 Z1695 65) 98),Z2805,(R Z3952 u112 112)⟩,⟨(R Z967 u115 115),(R u39 Z1971 39),(R (R Z3224 u125 125) u128 128),Z4040⟩⟩,⟨⟨(R u65 Z233 65),Z1215,(R u60 Z2242 60),Z3616⟩,⟨Z524,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3881⟩,⟨Z722,(R u51 (R u39 Z1765 39) 51),Z2922,Z3973⟩,⟨Z1032,Z2028,Z3331,Z4064⟩⟩,⟨⟨(R u39 Z320 39),Z1260,(R Z2327 u125 125),Z3697⟩,⟨Z548,(R u32 Z1502 32),(R (R Z2695 u115 115) u124 124),Z3908⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),(R u98 Z1839 98),(R u60 Z2968 60),Z3996⟩,⟨Z1070,Z2086,Z3445,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1081 18),Z2096,Z3463⟩,⟨Z334,Z1274,Z2332,Z3722⟩,⟨Z557,(R u32 Z1512 32),(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1855 39),Z2990,Z4002⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4138 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1135,(R u98 Z2152 98),Z3536⟩,⟨(R u1 Z417 1),(R u82 Z1329 82),(R Z2377 u112 112),Z3803⟩,⟨Z634,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2778,Z3937⟩,⟨Z917,(R u98 Z1932 98),Z3177,(R Z4025 u112 112)⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1187 32),Z2224,Z3578⟩,⟨Z478,(R u123 Z1387 123),(R (R Z2460 u16 16) u64 64),Z3859⟩,⟨Z660,(R u98 Z1732 98),(R (R Z2880 u55 55) u64 64),Z3958⟩,⟨(R u82 Z997 82),(R (R u39 Z1984 39) u55 55),(R Z3229 u128 128),Z4047⟩⟩,⟨⟨(R Z296 u66 66),Z1235,(R Z2297 u61 61),Z3632⟩,⟨Z531,Z1479,(R u51 Z2598 51),Z3886⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1801 34),(R (R Z2938 u59 59) u61 61),Z3980⟩,⟨Z1046,(R (R Z2059 u103 103) u112 112),Z3341,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4123,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1088 18),Z2112,Z3488⟩,⟨(R Z349 u103 103),Z1287,Z2341,Z3745⟩,⟨Z615,(R u32 Z1516 32),Z2736,Z3920⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,(R Z3013 u124 124),Z4009⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1155 u31 31) u55 55),Z2170,Z3542⟩,⟨(R u1 Z424 1),Z1337,(R u63 (R u39 Z2390 39) 63),Z3816⟩,⟨Z646,(R u34 (R u1 Z1663 1) 34),Z2783,Z3942⟩,⟨(R u51 Z936 51),(R u98 Z1943 98),(R (R Z3199 u61 61) u64 64),Z4030⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1197 32),Z2230,Z3593⟩,⟨Z512,(R (R Z1443 u96 96) u124 124),(R Z2537 u115 115),Z3868⟩,⟨Z669,(R u98 Z1739 98),(R (R Z2906 u119 119) u128 128),Z3963⟩,⟨(R u82 Z1007 82),(R u39 Z2016 39),Z3319,Z4054⟩⟩,⟨⟨(R u39 Z310 39),Z1242,Z2307,Z3639⟩,⟨Z539,(R (R Z1495 u95 95) u125 125),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3898⟩,⟨(R u80 Z755 80),(R u34 Z1814 34),Z2948,Z3984⟩,⟨Z1053,Z2067,Z3392,Z4090⟩⟩⟩,⟨⟨⟨⟨Z88,Z4128,Z88,Z88⟩,(R u82 Z1107 82),(R u34 Z2119 34),Z3495⟩,⟨Z369,(R u18 Z1306 18),Z2345,Z3762⟩,⟨Z621,Z1534,(R (R Z2752 u119 119) u125 125),Z3924⟩,⟨(R u82 Z903 82),(R Z1901 u103 103),(R u127 (R u123 Z3057 123) 127),Z4015⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1176 u95 95),(R Z2193 u59 59),Z3559⟩,⟨(R u65 Z443 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 Z2398 63),Z3829⟩,⟨Z651,(R u98 (R u65 Z1689 65) 98),Z2794,Z3948⟩,⟨Z949,(R u39 Z1962 39),Z3221,Z4036⟩⟩,⟨⟨(R u65 Z226 65),Z1205,Z2236,Z3613⟩,⟨Z518,Z1453,(R u34 (R u18 Z2557 18) 34),Z3876⟩,⟨(R Z697 u16 16),(R u51 (R u39 Z1752 39) 51),(R Z2911 u128 128),Z3970⟩,⟨Z1021,(R u39 Z2021 39),Z3325,Z4060⟩⟩,⟨⟨Z317,Z1251,(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨Z544,(R (R Z1499 u95 95) u125 125),(R u60 (R u51 Z2655 51) 60),Z3902⟩,⟨(R u80 Z808 80),(R u98 Z1829 98),(R Z2963 u125 125),Z3991⟩,⟨Z1064,Z2077,Z3424,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4133 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1120 82),(R u34 Z2131 34),Z3517⟩,⟨(R u80 Z388 80),(R u82 Z1319 82),Z2364,Z3773⟩,⟨Z630,Z1546,Z2761,(R Z3931 u112 112)⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4020⟩⟩,⟨⟨⟨Z173,Z4162,Z173,Z173⟩,(R (R Z1180 u95 95) u119 119),(R u123 Z2210 123),Z3572⟩,⟨(R u65 Z450 65),(R u123 Z1371 123),Z2446,Z3837⟩,⟨Z656,(R u34 Z1723 34),Z2859,Z3953⟩,⟨Z970,(R (R u39 Z1979 39) u55 55),(R (R Z3225 u125 125) u128 128),(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1218,Z2253,Z3617⟩,⟨Z525,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3882⟩,⟨Z724,Z1781,Z2932,Z3974⟩,⟨Z1038,Z2029,Z3333,Z4081⟩⟩,⟨⟨Z328,Z1262,(R (R Z2328 u111 111) u125 125),Z3703⟩,⟨Z550,(R u32 Z1503 32),(R (R Z2697 u115 115) u124 124),(R Z3909 u112 112)⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u98 Z1840 98),(R u60 Z2969 60),Z3997⟩,⟨Z1072,Z2088,Z3451,Z4102⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
