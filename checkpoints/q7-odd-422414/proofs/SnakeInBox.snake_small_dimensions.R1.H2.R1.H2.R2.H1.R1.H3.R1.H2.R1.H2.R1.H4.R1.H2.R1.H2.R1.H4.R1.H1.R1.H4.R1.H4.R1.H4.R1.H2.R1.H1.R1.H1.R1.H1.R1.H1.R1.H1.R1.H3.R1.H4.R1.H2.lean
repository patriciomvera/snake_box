import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1876014) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026554891) (lf 120410953392339) (lf 1056893)) (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 133603213615283) (lf 136903762043033) (lf 3506491)) (node (lf 963853893275631750) (lf 35738222026797) (lf 9298154428528259072156) (lf 3539313)) (node (lf 157236471218190) (lf 12027664485213765386246) (lf 893033) (lf 123155503644696))) (node (node (node (lf 4765048839) (lf 12214681654) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 14564368595) (lf 3326211)) (node (node (lf 792721505079378060) (lf 15033213024) (lf 792721505079378060) (lf 792721505079378060)) (lf 1548469) (lf 51133398212635) (lf 3260741)) (node (lf 14563942553) (lf 106115557187757) (lf 123709823844512) (lf 3506553)) (node (lf 1335331) (lf 1044953874296258696) (lf 2007157) (lf 117658213859356))) (node (node (node (lf 110511187370119) (lf 138550948364346) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622125) (lf 12617996333166656798742) (lf 3408159)) (node (node (lf 14161240211) (lf 16913309820) (lf 14161240211) (lf 14161240211)) (lf 12953510041) (lf 53332555817045) (lf 3359067)) (node (lf 120407060603019) (lf 9298010295745849426076) (lf 57731273482311) (lf 3539327)) (node (lf 1876137) (lf 893005) (lf 139104933028053) (lf 12885426211))) (node (node (node (lf 11476770955) (lf 14631329882) (lf 11476770955) (lf 11476770955)) (lf 105564995911824) (lf 66526426882073) (lf 3457327)) (node (lf 47830433718279) (lf 33539064487979) (lf 139103322218715) (lf 3359079)) (node (lf 121506840682651) (lf 1630403) (lf 59930565173291) (lf 9664512016)) (node (lf 100066766635142) (lf 630801) (lf 68726792364093) (lf 1335402)))) (node (node (node (node (lf 1597575) (lf 16643981358) (lf 1597575) (lf 1597575)) (lf 102815948431499) (lf 133605361377491) (lf 8658034785)) (node (node (lf 3154255887) (lf 14362165334) (lf 3154255887) (lf 3154255887)) (lf 133603213598867) (lf 136904298930377) (lf 3309885)) (node (lf 1253401) (lf 68723570860085) (lf 6376087639) (lf 3473779)) (node (lf 106113677893785) (lf 118210990497927) (lf 1657395038865129520) (lf 10201415704))) (node (node (node (lf 13355786375) (lf 105565599039546) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 14832836821) (lf 3482023)) (node (node (lf 3422740499) (lf 133055940280416) (lf 3422740499) (lf 3422740499)) (lf 1499191) (lf 12765570287955624935450) (lf 3342663)) (node (lf 1946378251) (lf 139100906021045) (lf 106994141352965631956762658) (lf 3375485)) (node (lf 811043) (lf 12175256454401242972170) (lf 68727329415253) (lf 15369207836))) (node (node (node (lf 756688309946753158) (lf 119859653066816) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416622097) (lf 119311441649815) (lf 3522847)) (node (node (lf 46732801187861) (lf 16912449638) (lf 46732801187861) (lf 46732801187861)) (lf 16711606425) (lf 51133398229021) (lf 3539291)) (node (lf 837755303000948874) (lf 175930450911292) (lf 1612345848116068390) (lf 10939924496)) (node (lf 1026919682631073954) (lf 15906480331) (lf 9298276040562678857908) (lf 14362001443))) (node (node (node (lf 13624270987) (lf 1597541) (lf 13624270987) (lf 13624270987)) (lf 63225878454323) (lf 66526963769417) (lf 3277107)) (node (lf 3691175943) (lf 1414163272303001626) (lf 139103053766861) (lf 3539303)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 1384615) (lf 794641) (lf 14020102025498287898684) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 8043744303020015894674) (lf 8657838145)) (node (node (lf 9731956875) (lf 123159932829786) (lf 9731956875) (lf 9731956875)) (lf 8929061900174174208146) (lf 9150593986187843240136) (lf 3440961)) (node (lf 88520954929301) (lf 35738221977629) (lf 6510321753) (lf 3309941)) (node (lf 123708011454621) (lf 598087) (lf 1666395641519685682) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 119859250413626) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 14832803989) (lf 3244301)) (node (node (lf 82814444134824463330082835) (lf 1876070) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 170427993604118) (lf 121510733373595) (lf 3342667)) (node (lf 3959644179) (lf 106115557138589) (lf 827491) (lf 3473789)) (node (lf 1859747) (lf 120410282221707) (lf 112434528969722038816768052) (lf 136349911810076))) (node (node (node (lf 5033271307) (lf 12885737536) (lf 5033271307) (lf 5033271307)) (lf 4362477609) (lf 118761685926038) (lf 3309861)) (node (node (lf 954862087250813074) (lf 136355683172466) (lf 954862087250813074) (lf 954862087250813074)) (lf 12953395353) (lf 68725987057741) (lf 3408225)) (node (lf 981886983751221386) (lf 12953559201) (lf 7047274569) (lf 105562780467216)) (node (lf 30239724199943) (lf 15906480269) (lf 1693423836756607080) (lf 15033172003))) (node (node (node (lf 7453250302387237781643) (lf 868419) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610002451) (lf 123709622509781) (lf 3424567)) (node (lf 100615582834835) (lf 103916399648923) (lf 123709890928797) (lf 3457387)) (node (lf 8117414157133615890572) (lf 1745097) (lf 7315742797) (lf 10200924184)) (node (lf 11879653513) (lf 63228026200147) (lf 139104597409980) (lf 12482723886)))) (node (node (node (node (lf 1543626759) (lf 123157516910646) (lf 1543626759) (lf 1543626759)) (lf 7315234829) (lf 5973385299) (lf 3227907)) (node (node (lf 3288473615) (lf 14630600794) (lf 3288473615) (lf 3288473615)) (lf 1482931) (lf 9150593986187708924056) (lf 3547567)) (node (lf 10805780631) (lf 68723570810909) (lf 123709823844512) (lf 3408249)) (node (lf 123708011454609) (lf 15638012103) (lf 134156727894194) (lf 102265050841116))) (node (node (node (lf 1122313) (lf 12483084346) (lf 1122313) (lf 1122313)) (lf 1360113478899417102) (lf 48934106488855) (lf 3490073)) (node (node (lf 10403111059) (lf 16242221170) (lf 10403111059) (lf 10403111059)) (lf 100617260679318) (lf 120960977617050) (lf 3408215)) (node (lf 50031738707987) (lf 139101174472861) (lf 1876195) (lf 3408255)) (node (lf 1417379) (lf 630859) (lf 136905641320661) (lf 12214255651))) (node (node (node (lf 5033385995) (lf 138551351017536) (lf 5033385995) (lf 5033385995)) (lf 106114751733905) (lf 53332287348821) (lf 3309867)) (node (lf 47830433718291) (lf 1116998272919437480) (lf 68725718491165) (lf 3539297)) (node (lf 10478164998020038606868) (lf 581699) (lf 136904835670185) (lf 119856431841296)) (node (lf 88859811120682653817520134) (lf 1663119) (lf 16712114393) (lf 1876131))) (node (node (node (lf 112709673787531) (lf 16643981379) (lf 112709673787531) (lf 112709673787531)) (lf 92487031319405306755432466) (lf 136904298930391) (lf 3359035)) (node (lf 118209782161559) (lf 103366643761306) (lf 139103053717661) (lf 3408241)) (node (lf 6375530511) (lf 1026937276964864194) (lf 139104127393965) (lf 10201096216)) (node (lf 32438747504683) (lf 63228026183699) (lf 1139544861982818492) (lf 14362001454))))) (node (node (node (node (node (lf 1138823) (lf 835630) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 133605092925651) (lf 8658067553)) (node (node (lf 918828891648401546) (lf 14362124374) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816619585683) (lf 136904298930389) (lf 3522875)) (node (lf 963870386017198226) (lf 35738222026781) (lf 9298167940976408625308) (lf 3359091)) (node (lf 157236471185422) (lf 12027736542807803314182) (lf 7315726385) (lf 10201374744))) (node (node (node (lf 9597689991) (lf 133053121708086) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 14832804051) (lf 3350935)) (node (node (lf 792721505079378056) (lf 15369764960) (lf 792721505079378056) (lf 792721505079378056)) (lf 2007221) (lf 50033349713947) (lf 3293509)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 1859683) (lf 3539321)) (node (lf 319523) (lf 1663051) (lf 68727597867123) (lf 119857237147676))) (node (node (node (lf 92919001391241) (lf 12885450816) (lf 92919001391241) (lf 92919001391241)) (lf 3288719405) (lf 12617996332616565440534) (lf 3440927)) (node (node (lf 14161436819) (lf 868454) (lf 14161436819) (lf 14161436819)) (lf 16711688375) (lf 53332555817037) (lf 3391835)) (node (lf 120409073885339) (lf 9298023808193998979228) (lf 57731273482279) (lf 83572547584016)) (node (lf 1482925) (lf 7315628109) (lf 139104933028021) (lf 12886237248))) (node (node (node (lf 13624254603) (lf 15033172035) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 66526963769429) (lf 3506479)) (node (lf 47832447000599) (lf 33539064487963) (lf 123709890977949) (lf 3408231)) (node (lf 86322065875085) (lf 1663171) (lf 59930564976683) (lf 9664544784)) (node (lf 3288670247) (lf 794697) (lf 14020102025498824900700) (lf 16241279011)))) (node (node (node (node (lf 1204363) (lf 16912449582) (lf 1204363) (lf 1204363)) (lf 102266125508770) (lf 120410953375891) (lf 8658034753)) (node (node (lf 3154239499) (lf 133055269191766) (lf 3154239499) (lf 3154239499)) (lf 6863008549520194945170) (lf 123709622395033) (lf 3350935)) (node (lf 48929945346069) (lf 33539064438813) (lf 778331) (lf 3506547)) (node (lf 123705863938201) (lf 14430036103) (lf 1990771) (lf 133051108442136))) (node (node (node (lf 10134610055) (lf 12482797626) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 16443449557) (lf 3514795)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 30239992635415) (lf 12765570287405265141786) (lf 3162443)) (node (lf 3959660571) (lf 103916399599773) (lf 106994141370980030466244642) (lf 3391869)) (node (lf 1368227) (lf 12175328511995280900106) (lf 68727329415221) (lf 10469818396))) (node (node (node (lf 900812294652502150) (lf 123158187999296) (lf 900812294652502150) (lf 900812294652502150)) (lf 4362477615) (lf 118211661586583) (lf 3178789)) (node (node (lf 86321931657363) (lf 16241279082) (lf 86321931657363) (lf 86321931657363)) (lf 12953493657) (lf 68725718605853) (lf 3244381)) (node (lf 981870491076804746) (lf 1441222253865304112) (lf 1612345298024710182) (lf 9664053264)) (node (lf 1368103) (lf 13758980237) (lf 2039929) (lf 14362632278))) (node (node (node (lf 11476885643) (lf 1876163) (lf 11476885643) (lf 11476885643)) (lf 63225475784723) (lf 53332287234073) (lf 3309875)) (node (lf 5838659591) (lf 1414163272302936090) (lf 121510733389981) (lf 3359083)) (node (lf 8117414157133615939732) (lf 1679555) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 11342766217) (lf 1728595) (lf 139104664527069) (lf 16912449571)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 8929188018558074372242) (lf 3162371)) (node (node (lf 9731956871) (lf 14630559834) (lf 9731956871) (lf 9731956871)) (lf 4094074931) (lf 9150593986187843240088) (lf 3473729)) (node (lf 84122774184073) (lf 68723839311925) (lf 12987084341976450695256) (lf 3342709)) (node (lf 106113677861009) (lf 729161) (lf 1666395090623021106) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 123157785346106) (lf 13355901063) (lf 13355901063)) (lf 26941189316623) (lf 1761367) (lf 3326223)) (node (node (lf 10403094675) (lf 868453) (lf 10403094675) (lf 10403094675)) (lf 1396146124410372118) (lf 120410684874907) (lf 3162451)) (node (lf 3959644171) (lf 139101174472885) (lf 860261) (lf 3539325)) (node (lf 368681) (lf 14698504331) (lf 112434676543674628493180980) (lf 138548935098396))) (node (node (node (lf 1812062219) (lf 12885770304) (lf 1812062219) (lf 1812062219)) (lf 3288670225) (lf 118761685827734) (lf 3326245)) (node (node (lf 954862087519248530) (lf 138554706460786) (lf 954862087519248530) (lf 954862087519248530)) (lf 16711688361) (lf 53332555702301) (lf 3440993)) (node (lf 1286173) (lf 106115557105825) (lf 7047274537) (lf 9664225296)) (node (lf 56628540203047) (lf 1062970472097464460) (lf 1693423836756607064) (lf 15033720928))) (node (node (node (lf 9887797121270329483274) (lf 1597546) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 63225878437907) (lf 136903762043093) (lf 3473719)) (node (lf 118207768879251) (lf 846779546229620890) (lf 139103322218701) (lf 3539307)) (node (lf 1812127759) (lf 1745101) (lf 7315742765) (lf 100065759117336)) (node (lf 1384585) (lf 63228026216531) (lf 139104597278908) (lf 12885426222)))) (node (node (node (node (lf 2617368583) (lf 12214640694) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 6241820755) (lf 3260675)) (node (node (lf 6493974569610265067656) (lf 133055537627226) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058227) (lf 1794139) (lf 3178821)) (node (lf 10268893321) (lf 95509714816837451367415836) (lf 123709823844512) (lf 3424633)) (node (lf 864779649611399312) (lf 13490512009) (lf 134156727763122) (lf 105563585773596))) (node (node (node (lf 84122371432583) (lf 12483117114) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899384334) (lf 47834326425623) (lf 3391773)) (node (node (lf 12013723795) (lf 16643981413) (lf 12013723795) (lf 12013723795)) (lf 12953510069) (lf 120960977551514) (lf 3424599)) (node (lf 102814874558611) (lf 139100905971869) (lf 1908965) (lf 3441023)) (node (lf 1482915) (lf 6241755211) (lf 136905641320629) (lf 12215148598))) (node (node (node (lf 5033517067) (lf 14362001475) (lf 5033517067) (lf 5033517067)) (lf 105564995944616) (lf 53332287348809) (lf 3359023)) (node (lf 1677910023) (lf 1116992775226982552) (lf 105181121517887267174711324) (lf 3162467)) (node (lf 10478164998020038606860) (lf 614467) (lf 136355080077512) (lf 123154966773776)) (node (lf 100616656707719) (lf 1630351) (lf 136905574121688) (lf 835619))) (node (node (node (lf 112710479093899) (lf 16644595832) (lf 112710479093899) (lf 112710479093899)) (lf 102816619602099) (lf 123709622509721) (lf 3391803)) (node (lf 118209782145171) (lf 102816283967642) (lf 139103053652125) (lf 3441009)) (node (lf 157231907782670) (lf 1630279) (lf 138554371768524) (lf 13087473688)) (node (lf 58827026571307) (lf 102157552558725185994768402) (lf 1056863) (lf 14630469678))))) (node (node (node (node (node (lf 1204359) (lf 868398) (lf 1204359) (lf 1204359)) (lf 90067113590792198824411146) (lf 118211795902611) (lf 8658067521)) (node (node (lf 918828892453707914) (lf 15369683030) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213631667) (lf 123709622493337) (lf 3244349)) (node (lf 963870386017198214) (lf 68723839311931) (lf 6510338139) (lf 3391859)) (node (lf 1288081172219478030) (lf 14430052551) (lf 892977) (lf 15369175064))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 16443416787) (lf 3416479)) (node (node (lf 792721505079361672) (lf 15033221216) (lf 792721505079361672) (lf 792721505079361672)) (lf 16443220149) (lf 12765570287955625001034) (lf 3342661)) (node (lf 1269787) (lf 139101174472891) (lf 63229100089443) (lf 3187075)) (node (lf 352291) (lf 58829979623499) (lf 66528306159701) (lf 123155772080156))) (node (node (node (lf 110511187435657) (lf 13087801408) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622121) (lf 119311441748167) (lf 3473695)) (node (node (lf 1220629) (lf 16241279078) (lf 1220629) (lf 1220629)) (lf 12282306713) (lf 68725987057755) (lf 3440987)) (node (lf 120409073868947) (lf 1581121) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 1876141) (lf 7315496973) (lf 9150688575524852891828) (lf 1597475))) (node (node (node (lf 10403045515) (lf 15033983072) (lf 10403045515) (lf 10403045515)) (lf 32439284441139) (lf 53332287332377) (lf 3522863)) (node (lf 3691175955) (lf 32439015923739) (lf 139103053766869) (lf 3424615)) (node (lf 121508719763613) (lf 1728707) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 7046832169) (lf 6510157841) (lf 14020102025498824900668) (lf 16241680498)))) (node (node (node (node (lf 1335435) (lf 102266795671606) (lf 1335435) (lf 1335435)) (lf 94569476931722) (lf 133605092909203) (lf 1056865)) (node (node (lf 3154239495) (lf 136353804124246) (lf 3154239495) (lf 3154239495)) (lf 8929061901273753084066) (lf 136904298930329) (lf 3375425)) (node (lf 1261056275853262868) (lf 68723570860077) (lf 778327) (lf 3539315)) (node (lf 106113677893777) (lf 963880284776317062) (lf 1666395641519816786) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 13087752250) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 14564368533) (lf 3547567)) (node (node (lf 3422773267) (lf 138553498501216) (lf 3422773267) (lf 3422773267)) (lf 170427993702438) (lf 121510733439179) (lf 3195211)) (node (lf 6107144219) (lf 139100906021037) (lf 125359560868002) (lf 3416479)) (node (lf 1400995) (lf 14698520779) (lf 68727597867093) (lf 10469851164))) (node (node (node (lf 1138699) (lf 12885729344) (lf 1138699) (lf 1138699)) (lf 3288719377) (lf 118761685926086) (lf 3227941)) (node (node (lf 99516339626131) (lf 16643981418) (lf 99516339626131) (lf 99516339626131)) (lf 16711688373) (lf 68725987057749) (lf 3318163)) (node (lf 981886983818403986) (lf 175930450911280) (lf 1908841) (lf 100065222246416)) (node (lf 30239724216359) (lf 15906611405) (lf 66528306077785) (lf 14630469667))) (node (node (node (lf 13624369291) (lf 835651) (lf 13624369291) (lf 13624369291)) (lf 32439284424723) (lf 66526963769369) (lf 3359031)) (node (lf 5838921751) (lf 1414162721943142426) (lf 139103053766813) (lf 3391851)) (node (lf 8117414157133615939724) (lf 1745091) (lf 1941613) (lf 10200834072)) (node (lf 15637749927) (lf 50033618231379) (lf 139104664395965) (lf 16912769148)))) (node (node (node (node (lf 873787397950750854) (lf 117659958689846) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094042157) (lf 8929206032956583854226) (lf 3187075)) (node (node (lf 79174434898054) (lf 15369715802) (lf 79174434898054) (lf 79174434898054)) (lf 7852171315) (lf 9150562459341049888920) (lf 3506497)) (node (lf 119307280507029) (lf 68723839311917) (lf 123709890961569) (lf 3252619)) (node (lf 123705863905425) (lf 860233) (lf 134706483585203) (lf 10469359644))) (node (node (node (lf 13356032135) (lf 12483076154) (lf 13356032135) (lf 13356032135)) (lf 25841409253391) (lf 48934106587207) (lf 3490067)) (node (node (lf 12013707411) (lf 1876074) (lf 12013707411) (lf 12013707411)) (lf 12282388647) (lf 120960977617098) (lf 3277139)) (node (lf 6107127819) (lf 106115557073053) (lf 893029) (lf 3359103)) (node (lf 10773348927599370633250) (lf 981896882577490058) (lf 112434676557187076642734132) (lf 376867))) (node (node (node (lf 2885804043) (lf 133053792796736) (lf 2885804043) (lf 2885804043)) (lf 4362477585) (lf 118211594469526) (lf 3326247)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 16711688345) (lf 68725987057693) (lf 3490145)) (node (lf 51131384569883) (lf 12953460897) (lf 8121032777) (lf 13087408144)) (node (lf 56628003266567) (lf 1663175) (lf 1693423836756508760) (lf 1876003))) (node (node (node (lf 86321394720907) (lf 16241279043) (lf 86321394720907) (lf 86321394720907)) (lf 92484965266054652776169490) (lf 119311441764505) (lf 3506487)) (node (lf 100615582834823) (lf 103366643826858) (lf 123709890863261) (lf 3285391)) (node (lf 6375563287) (lf 1876173) (lf 8389501005) (lf 102264782405656)) (node (lf 1908905) (lf 50033618214931) (lf 139104060407996) (lf 548910)))) (node (node (node (node (lf 4764852231) (lf 15369420854) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 7852466261) (lf 3285391)) (node (node (lf 720655664502898824) (lf 136354072559706) (lf 720655664502898824) (lf 720655664502898824)) (lf 12148170901) (lf 51133398278219) (lf 3195205)) (node (lf 14563877015) (lf 95509714830349899516968988) (lf 15101296800) (lf 3449251)) (node (lf 1008911880453062808) (lf 15638143177) (lf 1099011914909499570) (lf 10469531676))) (node (node (node (lf 92918464454791) (lf 133053390143546) (lf 92918464454791) (lf 92918464454791)) (lf 1360112928808026126) (lf 12617996333166656897094) (lf 3522845)) (node (node (lf 14161207443) (lf 16644874360) (lf 14161207443) (lf 14161207443)) (lf 16711606453) (lf 120410617757850) (lf 3490135)) (node (lf 120407060603027) (lf 139100905906333) (lf 1941733) (lf 3473791)) (node (lf 1417385) (lf 7315497035) (lf 139104664576213) (lf 12482723875))) (node (node (node (lf 9597722763) (lf 14362894422) (lf 9597722763) (lf 9597722763)) (lf 97318323159184) (lf 66526963769431) (lf 3408175)) (node (lf 3691192343) (lf 1116998272785121432) (lf 123709890978005) (lf 3309923)) (node (lf 88521223397517) (lf 680003) (lf 136355080077480) (lf 9664503824)) (node (lf 100066833784994) (lf 13557612686) (lf 2072701) (lf 1335398))) (node (node (node (lf 112711552835723) (lf 16913031292) (lf 112711552835723) (lf 112711552835723)) (lf 133602945179827) (lf 136903762043081) (lf 3440955)) (node (lf 118209782145159) (lf 1548349) (lf 9298167940976811344076) (lf 3457393)) (node (lf 1288081172219478030) (lf 56630687899719) (lf 130307430383788) (lf 117657945423896)) (node (lf 32438747488267) (lf 102158438002440724053245970) (lf 25636634718) (lf 15033172014))))) (node (node (node (node (node (lf 1335431) (lf 16241279022) (lf 1335431) (lf 1335431)) (lf 90068884478223274941366282) (lf 133605361361107) (lf 1056889)) (node (node (lf 1171471) (lf 14362132566) (lf 1171471) (lf 1171471)) (lf 133602945163411) (lf 136903762026649) (lf 3277117)) (node (lf 963870385950048390) (lf 33539064504349) (lf 794719) (lf 3424627)) (node (lf 88521223381137) (lf 13490512007) (lf 860209) (lf 10201382936))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 14295916693) (lf 3449251)) (node (node (lf 1204243) (lf 15033253984) (lf 1204243) (lf 1204243)) (lf 16443154581) (lf 12765570287955625000986) (lf 3211591)) (node (lf 1946378259) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 417827) (lf 58829979607051) (lf 66528306159669) (lf 10469810204))) (node (node (node (lf 110512261177481) (lf 117660629778496) (lf 110512261177481) (lf 110512261177481)) (lf 3288719401) (lf 119311441748119) (lf 3490079)) (node (node (lf 46731190542357) (lf 16643981414) (lf 46731190542357) (lf 46731190542357)) (lf 16711606441) (lf 53332555816989) (lf 3490139)) (node (lf 120409073868939) (lf 1441222253865304112) (lf 1612345848116297766) (lf 9663963152)) (node (lf 1876149) (lf 14832738507) (lf 9298262528114529304756) (lf 1597603))) (node (node (node (lf 11476787339) (lf 1876035) (lf 11476787339) (lf 11476787339)) (lf 63225610018867) (lf 66526426865689) (lf 3162419)) (node (lf 5838659603) (lf 1414163272303001642) (lf 121510733455517) (lf 3457383)) (node (lf 6936696433977169445004) (lf 1859779) (lf 1630362445917470762) (lf 136349106503696)) (node (lf 11879653543) (lf 598033) (lf 14020102025498824769596) (lf 16643981347)))) (node (node (node (node (lf 1597579) (lf 105565330604086) (lf 1597579) (lf 1597579)) (lf 1417261) (lf 133605361344659) (lf 1056833)) (node (node (lf 9961448974183116652550) (lf 138552827412566) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 8929043885775664726162) (lf 136903761928345) (lf 3408193)) (node (lf 1261056275853262856) (lf 68723570860061) (lf 1843297) (lf 3277173)) (node (lf 123705863938193) (lf 1646665) (lf 1666395641519816754) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 117660227125306) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488486540) (lf 16443482325) (lf 3383707)) (node (node (lf 5570453523) (lf 835685) (lf 5570453523) (lf 5570453523)) (lf 170427993702422) (lf 121510733439131) (lf 3244363)) (node (lf 50031738724379) (lf 139100906021021) (lf 1876069) (lf 3441021)) (node (lf 1466531) (lf 13758980235) (lf 68727597867061) (lf 133051376877596))) (node (node (node (lf 2885787659) (lf 15369502784) (lf 2885787659) (lf 2885787659)) (lf 4362477613) (lf 972895731106496662) (lf 3260709)) (node (node (lf 954848893111279762) (lf 16912449642) (lf 954848893111279762) (lf 954848893111279762)) (lf 16711590041) (lf 53332555767837) (lf 3375457)) (node (lf 981886983818403978) (lf 12953559217) (lf 8121032807) (lf 102264245534736)) (node (lf 56628003282983) (lf 14832738445) (lf 13872528070710125199448) (lf 14631067738))) (node (node (node (lf 13624500363) (lf 1597542) (lf 13624500363) (lf 13624500363)) (lf 63225878470707) (lf 66526426767385) (lf 3408183)) (node (lf 84023517546404981246148614) (lf 103916399648939) (lf 139103322218709) (lf 3441003)) (node (lf 8117414155484147122316) (lf 1679561) (lf 8389501035) (lf 10939990040)) (node (lf 1450153) (lf 63227757764691) (lf 139104597410012) (lf 12214255662)))) (node (node (node (node (lf 1105927) (lf 119858981978166) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 8929206034056095482002) (lf 3195139)) (node (node (lf 1140973577) (lf 14630568026) (lf 1140973577) (lf 1140973577)) (lf 7852236853) (lf 9150593986187843141784) (lf 3522881)) (node (lf 88520954929289) (lf 68723839311901) (lf 15101296856) (lf 3375481)) (node (lf 123708011454617) (lf 14564270279) (lf 134156727894226) (lf 100066027552796))) (node (node (node (lf 7305658333200028598407) (lf 15369453626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899417126) (lf 48934106587159) (lf 3277079)) (node (node (lf 14161191059) (lf 16241279077) (lf 14161191059) (lf 14161191059)) (lf 12282388631) (lf 990912328639266970) (lf 3342675)) (node (lf 6107389979) (lf 139101174472877) (lf 958565) (lf 3383707)) (node (lf 1384611) (lf 1679437) (lf 139104933028083) (lf 1335342))) (node (node (node (lf 5033287691) (lf 136352327729216) (lf 5033287691) (lf 5033287691)) (lf 106114751766673) (lf 1777753) (lf 3162411)) (node (lf 1677910035) (lf 864791196094234776) (lf 68725718556701) (lf 3514795)) (node (lf 10478164980977407000588) (lf 106115489988768) (lf 8121032745) (lf 117657408552976)) (node (lf 56628540137479) (lf 13624729743) (lf 16712114409) (lf 1335397))) (node (node (node (lf 95117487743115) (lf 16241942642) (lf 95117487743115) (lf 95117487743115)) (lf 92487031301390908245950482) (lf 123709622509769) (lf 3522871)) (node (lf 118207768879239) (lf 103366643826842) (lf 139103322218653) (lf 3375473)) (node (lf 6375563279) (lf 1876181) (lf 8389500973) (lf 105563317338136)) (node (lf 1400875) (lf 63227757748243) (lf 1139544861982818492) (lf 1597486)))) (node (node (node (node (lf 4764917767) (lf 12214648886) (lf 4764917767) (lf 4764917767)) (lf 11611234445) (lf 7852499029) (lf 3293443)) (node (node (lf 792713258540826760) (lf 138553095848026) (lf 792713258540826760) (lf 792713258540826760)) (lf 16443154611) (lf 51133398278171) (lf 3227973)) (node (lf 119307280490633) (lf 106115557187765) (lf 15101264032) (lf 3473785)) (node (lf 1008911880453062800) (lf 14564270217) (lf 133605831098546) (lf 13087506460))) (node (node (node (lf 110510650499207) (lf 136351925076026) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 12617996333166656897046) (lf 3359007)) (node (node (lf 12013756563) (lf 16912449637) (lf 12013756563) (lf 12013756563)) (lf 12953510057) (lf 1810525) (lf 3539287)) (node (lf 102814874558603) (lf 7084401006900703232156) (lf 2007269) (lf 3506559)) (node (lf 1482921) (lf 761933) (lf 139104664576181) (lf 12483584058))) (node (node (node (lf 10403029131) (lf 14630469699) (lf 10403029131) (lf 10403029131)) (lf 105564995944592) (lf 53332287348761) (lf 3440943)) (node (lf 5838675991) (lf 1531963) (lf 123709890977997) (lf 3342691)) (node (lf 103914654638235) (lf 811075) (lf 128108407095464) (lf 15369109520)) (node (lf 92370185240710) (lf 794701) (lf 68727329235005) (lf 868387))) (node (node (node (lf 95118293082253) (lf 119861129461846) (lf 95118293082253) (lf 95118293082253)) (lf 102816485367955) (lf 119311441666201) (lf 3473723)) (node (lf 819738705199775878) (lf 35738222026805) (lf 8265136760400524181660) (lf 3482023)) (node (lf 157236471218198) (lf 56630687883271) (lf 8657936489) (lf 119856968712216)) (node (lf 58827831894059) (lf 102158438020455122562727954) (lf 8658067577) (lf 827438))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff246bc4090899 0x1fca46cc75b049a 0x1d4246dc24d04aa 0x236e46d874b0496) (w 0x1b8246ec0890471 0x1cdc31f48df8e6e 0x197a470c68d0c7f 0x153c45548e38e3a)) (q (w 0x11b43c348e5914a 0x1a32474c54f11cf 0x4dc0bf48eb8e6e 0x1a5e316869691db) (w 0x239e46388e71149 0x191c1a6862b0d29 0x23c609282f691df 0x1a44479c71d0e35))) (q (q (w 0x1bea47ac5d10d23 0x1c8a47bc71b0e3a 0x23e632485d30c5a 0x196a47dc47f06f1) (w 0x18fc38b48fd8e6e 0x240638e86d291ff 0x153c2e749038e36 0x225c09b8838920b)) (q (w 0x242631f86ce920f 0x242e31787350bf9 0x1cd2486c7370e2d 0x17f4367890f8e6e) (w 0x244e46f87169223 0x24562a789050a8a 0x1d8248bc7370cf1 0x1b34328491987d2)))) (q (q (q (w 0x246e1b481b50d46 0x152c48ec6290dcd 0x243e4878716923f 0x248e48289218bfa) (w 0x196a492c7170ba1 0x2434336492791d6 0xde41d78014921b 0x1bda494c3850716)) (q (w 0x24b639a892b8e6e 0x8da324c62d0c91 0xfa43b3492f83a6 0x24ce47e86f69263) (w 0xd3249ac28505e9 0x1cfc2fe49378496 0x24ee323862b1273 0x24f633086ff0c89))) (q (q (w 0x24fe2a581cb0571 0x114a4a0c3e90ea1 0x4dc0c0494381ee 0x174130822e928b) (w 0x340e480670122 0x141c2858890928f 0x252e0ff82389293 0x25360d782890029)) (q (w 0x9dc32587250ccd 0xc141a34667836a 0x254615185c8929f 0x17fc2d783090bc9) (w 0x91c2ab858892a7 0x24ae49586e092ab 0x255e2ea88f70b11 0x25662ff856f0a9e))))) (q (q (q (q (w 0x23c24adc93d0301 0x3740c1495d85fa 0x258614c828a92bf 0x258e10e82210be1) (w 0x8ea4b2c9170d19 0x62c42549678cbe 0x138442c49698312 0x166a4b5c8491096)) (q (w 0x23840c1496d8b6e 0xc8c420496f8696 0xb2c0e4497190b2 0x25d6245851e92e7) (w 0x25c419c832f1051 0x21743e5801492e3 0x1b5636b86d492ef 0x189c33846958d2a))) (q (q (w 0x1cac396868e92f3 0x25f639b86c092f7 0xce40b8497f8d9e 0x1cb433d498189ee) (w 0x524c2c6411307 0x523e7c8610f9e 0x524c3c7ed10fa 0x524c4c8450f86)) (q (w 0x523e9c7d310ca 0x26023dfc82d0f7e 0x188c35249818322 0x1cee39d85fc9317) (w 0x12141bc84f30a39 0xde24c6c51f0916 0xd5a4c7c4f309de 0x264619b85f5044e)))) (q (q (q (w 0x12ea4b9c2d112e5 0x26562748993875a 0x147247dc47511f5 0x18a4330499789c2) (w 0x1a4c4cdc23b1333 0x18bc32d823a933b 0x53c005814c933f 0x53e286888e829b)) (q (w 0x268600780130291 0x524d1c50d108d 0xd9425a47d98fb2 0x1cdc33649a586c6) (w 0x26a648682b0934f 0xac44d5c9a70d19 0x23e647c817a935b 0xac44d7c62b0ce9))) (q (q (w 0x14fc2f749b18c8e 0x1c7435d49b38a7a 0x190a4dbc643136b 0x1eec00a49b992f2) (w 0x1bfc39e47bb9026 0x26f62fe86611377 0x18b433249bf8476 0x1afc4e0c23b0ccb)) (q (w 0x271627483789387 0x206440a845d1049 0x2726396872a938f 0x25ca315c62b0c8d) (w 0xc8419288c10fda 0x9e430e86688c8f 0x1f2c0e442798c9e 0x1a6c1b4461d910a)))))) (q (q (q (q (q (w 0x6b40d782f48f97 0x14f429f85f09397 0x25ce4e58973139b 0x1fb646087ed0391) (w 0x272e16582d112e6 0x188e0da86230ca5 0x1662329c3b30975 0x274629c89cf8a7e)) (q (w 0xd2a4e9c32505ed 0x102c22846958d2a 0x6ac0d782b893ab 0xd841b2845493af) (w 0x276e4c1866e93b3 0xd2a4eec5b70b31 0x1cb436149df933a 0x5ea35cc6b913c3))) (q (q (w 0x263c28b49e39372 0x279e2db85da93cb 0x27a6303860f10ad 0x22aa4f5c98f0a39) (w 0x19c24f6c6070c1a 0xf1c28e48e391c6 0x27c628687f893df 0x22121c6c3610719)) (q (w 0x19140c149f38a1a 0x21fa330c6610c52 0x12d24fac50d0a16 0x143442e49f78766) (w 0x23141f9889693f3 0xc1418187b293f7 0xd2c475873493fb 0xc0c3d547358bfa)))) (q (q (q (w 0xc5c40549ff9072 0xc5c4674a018f2a 0x142c44e4a038f5a 0x281e2a78548940b) (w 0x60a504c50d1119 0x1fdc00a4a0b91de 0x275c00a47b78f6e 0x141c44049d793b2)) (q (w 0x141c4524a0d8a1a 0x284629288a6941f 0x34a509c5071152 0x141c45140d3853a) (w 0x1e940968890942b 0x14e429f8596942f 0x286e330823a9433 0x1cfa0efc1ab03bd))) (q (q (w 0x24ec0c1473f8dae 0xc7c13d82f4943b 0x288631486fc943f 0x288e3fc845d1011) (w 0x1e9445684cb1121 0x1bae39b86ea944b 0x7fc1754a278e2e 0x70c16d4a29861e)) (q (w 0xbdc4194a2b837a 0x28be124834c945b 0x17ec124899d0699 0x24ce4998588933b) (w 0x1c0a383c71d0e0d 0x70c16c47038e6e 0x7a40ee42d9837a 0x28c61c580368e6f))))) (q (q (q (q (w 0x28ce1b08365089d 0x28d62f3897b0691 0x28de40b81d3112d 0xde24cec1d31339) (w 0x19ba51cc3a10802 0x28f63828a3b8e5a 0x7dc51fc26305e9 0x290e38b85d49483)) (q (w 0x291614c82a105ed 0x17442f189c90e31 0x29263468348948f 0x8f2525c96505d1) (w 0x1c9430948e391c6 0x6d4000864b149b 0x29460fd8201149f 0x229a529c5a50ba5))) (q (q (w 0x11b42e94a558a0e 0x1c16396870494af 0xaba52cc7030e2d 0xe8c2b24a3d947a) (w 0x8e4493834a94b7 0x1854309800094bb 0x18bc33682ae8c27 0x1be230ac71704c6)) (q (w 0x168c2c846f99392 0xac448685d494bf 0x2986396865c921b 0x108c2814a638cf6) (w 0x25964b282ea94cb 0x2022533c1ab03b9 0x52534c83f03fe 0xbb2535c02b0172)))) (q (q (q (w 0x74c11e4a6d84de 0x18b6316868294df 0x1e8a341c5a30bcd 0x245c3944a71861e) (w 0x29d626a85e294e7 0x290a53bc2fb1065 0x153c2ea4a438a9e 0x29ee314869294f3)) (q (w 0x1bf253ec5a10bdd 0x17ca37ec34d14f6 0x1e0253dc5a105fa 0x141c40c4a7f8a0e) (w 0x139627289c49503 0x24cc11c49c5896a 0x2a0e2fd87fd11b2 0x1712542c5070fa5))) (q (q (w 0x278c1574a878856 0x15b453e49e381ba 0x141c3fe4a7d8b1a 0x2a2e044875a9513) (w 0x12e2546c5a10be5 0xe142724a8f828a 0x2a4e4ed82e69523 0x19fc37fc6ff0de1)) (q (w 0x2a5e39686ec952b 0x2a561758a950acd 0xb9a54cc56d0be9 0x29843764a9b8c5a) (w 0x29862b582390ddb 0x12f254ec42f0be9 0x1aca54fc36306ca 0x1c9435546b38e4a))))))) (q (q (q (q (q (q (w 0xda41d4869b0d57 0x2a8e27085169543 0x17ca552c39f0149 0x17ec53c4aa7864a) (w 0x2aa62b785e894f3 0x11441c2847106f1 0x542058aab88aa 0x142c42483b3075a)) (q (w 0x2ab63e1884f108a 0x262428583b31091 0x142c4244aaf81f6 0x268c5578aac9563) (w 0x2abe1c28452955b 0x108c28b4ab388ee 0x2aac1bc8ab58842 0x2ab44254ab79566))) (q (q (w 0xeb45584aad8a0e 0x1154210847706f2 0xc44d1803508a6 0x2ab64278845155a) (w 0x2ab455cc5071095 0xd401683dd155b 0x2af620484bc9577 0x8ea372c71d0dc9)) (q (w 0x137c28b49339266 0x1114560c379157f 0xe82561c401070a 0x7b40f5837908ee) (w 0x2b0c25d81df09be 0x111428b41eb8802 0x7ac257806507ba 0x213c422840b1312)))) (q (q (q (w 0xf741c2837883d7 0x12f44fb806509be 0x2b0e26f837883db 0x2b1623884dd0a2d) (w 0x3ec55584df0969 0x7ac56281ed002a 0x141c285884b1092 0x213c4228aad1576)) (q (w 0x1e6a0f5c9a30f86 0x10a41bc41ed861e 0x7ac3e181e0955b 0xb401a83dc83c3) (w 0x1142563c1e11577 0x2b141bc4ac98172 0x142c4258849075a 0x213c42283850a0e))) (q (q (w 0x215a562cac71346 0x2b2e2d085a30bb6 0x8dc2a385610b11 0x196c37086fb159b) (w 0x1c5c38d862f0c4e 0x27c2a788db14f2 0x2adc23c83cb10ae 0x115c0f385071096)) (q (w 0x114c42881dd10a6 0x213c42285fb0fe6 0x7ac4d181cb0f86 0xc40168ac5158e) (w 0xde20eec1e1004e 0x11520f0c47108ee 0xe7c51841e78716 0x24a41bc898908a6))))) (q (q (q (q (w 0x213c42284010816 0x7ae1d683b30f86 0x21140f58aab1571 0x7761d681dd109e) (w 0x268a0f5c48906f1 0x1b0a0eecab103ba 0x78422746e19476 0x213c42284ad1346)) (q (w 0x2ac41d681dd07ae 0xf5e13182b883bb 0x77428b81e11345 0x213c4228ab1075a) (w 0x6f416e41dd9572 0x24a60f08516889f 0x168c2e98a590b21 0x29660ee83dc9477))) (q (q (w 0x8e455bc1ff1051 0x66c46d865b0286 0x262438b80930c5e 0x12ec429806514f2) (w 0x102c28e88510fe6 0x2964043885708ae 0x774229847b08f2 0x2ae44d181dd096a)) (q (w 0x108c1bc465b9562 0x78426f8ab094b3 0x211422985071096 0x196e4d1865b109e) (w 0x2b162ed82a30b8d 0x137c1bc8ab31345 0x2124427884509ba 0x8dc2a18566958f)))) (q (q (q (w 0x1bdc32e86f10b12 0x19fc31786250c52 0x15bc17586790cf6 0x18960ff85fb061e) (w 0x145c25a84451345 0x212432d81dd158e 0x196e26e8ac283bb 0x77233cc9c10e45)) (q (w 0x11842e941dd8a16 0x9840de825e8cf7 0x7760ee8ab884bf 0x74c2a386e512cd) (w 0x3e41d0880f0a9a 0x2440cd88db022e 0x147c4298525002a 0x1fcc42880870056))) (q (q (w 0x12b420483dd10aa 0x1f0c1c2844d017a 0x13741bc84e303ba 0x213c55c84df03c2) (w 0x98c17d4117908a 0x2144292885284c3 0x259e4ed82ae8de3 0x7844e0c3ad07b9)) (q (w 0x2e44c48033089a 0x1f0c427884514d6 0x12dc1d689288f87 0x77442788450f86) (w 0x24a23e1c1171572 0x213c42284b70762 0x24a63e181171572 0x1f0c494806d0969)))))) (q (q (q (q (q (w 0x145c55c47c3822e 0x1f0c0ee8447022e 0x77653e8564822f 0x1bda3e1c4470a2d) (w 0x16842ed4929934e 0x16242f18a6b8a9a 0x29f62fd86f70e52 0x1bdc32f86e71599)) (q (w 0x19cc31786270c52 0x153c158866d0ce2 0xb5a313c1d30bf6 0x45c55846298532) (w 0x176c0fa855e822f 0x19b612686268c5f 0x1622338c02b07b9 0x45c4d14ab18a86))) (q (q (w 0x74c33c8a78822f 0x268e0f481de8cf3 0x1dbc00a4ab98572 0x9bc4b3476f8ef6) (w 0xa841ab496794da 0x4526869a94db 0x9b4527469b86d2 0xa942e44a4d84ca)) (q (w 0x6dc00a4ac78bda 0xd5c0f782da836f 0x176c29f8ac4959b 0x2b460ff8a94959f) (w 0x147a569c2850571 0x2b561b78373092a 0xbea4f7c9ef0769 0xc8417c4ad7850a)))) (q (q (q (w 0x2b6e21585ee95b3 0x1fea56ec4210969 0x176a56fc7f90a12 0x14e429645598ab2) (w 0x70402383788a5b 0x1a5634a8512808f 0x250a570c40908a1 0x10bc2cb494391f6)) (q (w 0x2b9620384b915c7 0x17ca525ca4b0695 0x7d42ed4ae789c2 0x11541cb845083eb) (w 0xabc4d5834c95d3 0x2bae044874c9357 0x17cc4054aed8fde 0x9e613c81b495df))) (q (q (w 0x144a578c3cf013d 0x2bd60bf8af39212 0x2bde25e83c70971 0x2be628680df02fd) (w 0x190257dc2850b3d 0x66428e4afd8e5a 0x17f448785d295ff 0x144a580c5a3121f)) (q (w 0x278439c4b039222 0x13142fe84a5160b 0xaba583c5050c06 0xfcc13784a70dc2) (w 0x2c264c282ea8dc3 0x1142585c12b15f2 0x26e40c14b0d88f2 0xc5c1a44b0f855e))))) (q (q (q (q (w 0x16542e24b118c0a 0xb942c94b13853e 0x15bc2b242e58ad6 0xa41cd804a962b) (w 0x1b0a58bc1f30053 0xfb434d4afd95fa 0x12141bc43ed87ea 0x120c0f543f58916)) (q (w 0x2c66095817e83d7 0x29405080230095 0x129c4bf85128047 0x188434586b092ff) (w 0x166258dc0010756 0x26bc35e4b1d850a 0x2c7e49d817e935f 0x144a4dcc9b9055d))) (q (q (w 0x60a35dc6bb1202 0x2c0a480c43f136e 0x1ce42fe4b21897e 0x2c96395872d1647) (w 0x1cfc35e4b278bca 0x24ec476473f8bfa 0x2cae26a8b029653 0x202c596c32f0f29)) (q (w 0x2bbc597c4c5098e 0x2c942f14aef898a 0x2cce2628b029663 0x1ce2577c4bf15dd) (w 0xda2395c72b0e5a 0x26ec37346a58d4a 0x1b9e2a785450bfa 0x1af24ddc1971319)))) (q (q (q (w 0x1cac2f446bd8dae 0x10bc28b472b8bfa 0x65428f4b358856 0x2ce63168740966f) (w 0x2c4259dc5fd05da 0x1a6433b4b3d8d2e 0x17f415787410cef 0x1e525a0c0e3167f)) (q (w 0xcc2284b43861e 0xc3c1744b45889a 0xf601e809e968f 0x1c6e38d871d0d89) (w 0x113238ec4570a2d 0x11e43174b4988ae 0x2d3623c85169697 0x17f25a7c1371675))) (q (q (w 0x3b40bf473d8e7a 0x2d4e1e6851696a3 0x17f2490c9210ba9 0x153c2a2492d925a) (w 0x1dc422f8b0296ab 0x2d664da843e96af 0x1a7c1b446d38da6 0x2d6e07682ae8d3f)) (q (w 0xbda37cc6f90bc5 0x16dc2f74b5d854a 0x2d8609b82ec96bf 0x202c3fe898f16bd) (w 0x1fdc40086010c1a 0x2d9609b84a896c7 0xda25b3c5810a89 0xa7c2e446a38d46)))))))) (q (q (q (q (q (q (q (w 0x19525b4c5970b3e 0x1dc232ac3691316 0x115c236845101e6 0x4b459687f09317) (w 0xd2c3f94b2d826e 0x1b1e36b86c696d7 0x17f25b6c1470979 0x23ac3604b399672)) (q (w 0x1b9e37388028d83 0xba2475c9231005 0x2d544014b6f9672 0x2dce27785ee96e3) (w 0x129a5bac4570a3d 0x4bc582c5fd160a 0x1474214851e96ef 0x2dee19182f696f3))) (q (q (w 0x1b0c5bec12d094d 0x1b0e2fe87390e5a 0x1ce627a8795097e 0x20225bfc8eb1011) (w 0x2d8e5b18b818c0e 0x14b2069c0b501a5 0x6bc148452d8362 0x10461b284108523)) (q (w 0x171a2e2c53f0b89 0x6bc14745c78a7e 0x10561b28414851f 0x832105c1ad0415) (w 0xd94209420d835a 0x105e1b284168827 0xa2a146c1af0519 0x14fc4a8428b835e)))) (q (q (q (w 0x172629f85c892a3 0x15f21dac3630769 0x14ec2ae457d8a7a 0x156e29d855a8abb) (w 0x15ea2afc53b0abd 0x6bc4b0457b8a7a 0x2e0e1a288da92c3 0x2a1a39bc1ab0e6d)) (q (w 0x14fc5894a878a7e 0x2b1e2178ac69627 0x2412103c1a5040d 0x14dc2d949058c0e) (w 0xeae1ad83aa8b67 0x16d21d4c35b0751 0x14dc2d845b58a6e 0x9de0d382768b63))) (q (q (w 0xffa13ac1a704e9 0xd741fd43ff86ba 0xff61ae83fc87f7 0x762102c1a50409) (w 0xd641c141d98346 0xe061ac83808707 0x149a294c1a90a51 0x6a429545278352)) (q (w 0x257e283895e8a57 0x23b252bc60914ad 0x181c4aa48ed8a16 0x2456303891492ab) (w 0x199a323c6471395 0xd6c58d4667834e 0x2aae4ec8aaa9397 0x1a52528c1a514a1))))) (q (q (q (q (w 0x141459946958c22 0xfb61ae83ec9637 0x24bfc50512fd 0x1884000461f8c3e) (w 0x185e30b80008c43 0x230cc6190001 0x18d405840018c36 0x186e32581b48163)) (q (w 0x6d231ac64d0369 0x19440da464b8c9e 0x193634e8368836b 0x17f21b4c6a106d1) (w 0x1cb431d45fd8e82 0x18e636b86388c77 0x18f2058c6d70161 0x1c9436d463d8d32))) (q (q (w 0x194639286568c9f 0x185a32bc7270d59 0x1c9c32646178e4e 0x186638a86188c9b) (w 0x1a7a31ac7150c69 0x1bd400046998e2a 0x192e37a864a8003 0x187a1b4c6f506d1)) (q (w 0x1b34351461f8d9a 0x18ce34586328d3b 0x52310c68b0c41 0x6ec00a41ab8356) (w 0x6c60d880148377 0x520d0c1a10029 0x6bc00a41ad835a 0x6e60dc8014835f)))) (q (q (q (w 0x52345c7d70029 0x1f9400a469f8fba 0x1a8e3c980148d43 0x52356c7e90029) (w 0x1d2400a46cd8fc2 0x1e00381c8802b 0x722006c00d0391 0x1f1c0e440118022)) (q (w 0x14a61af85288393 0x14aa293c35f0a4d 0x14c4294452b86be 0x149e29885268a53) (w 0x1f62295c5310a55 0xd9c29646d790d6 0x1bd62128b128db7 0x6c238ac53f158d))) (q (q (w 0x1f140d041b186ce 0x1a2e434868a8343 0x1a7a0e4c86b0391 0x21dc350469f90de) (w 0x1a8e3cf86a28d43 0x1b32356c87b0d59 0x1d5400a46cd90e6 0x1c96302894e802b)) (q (w 0x2d42393c32512e5 0xd8c4f7472d8a1a 0x1d263018b1a8e83 0x145a370c5090dc1) (w 0x4bc5a34793878e 0x1f1e15b89608f8b 0x1f5e3fb852d0b2d 0x1fdc4008379166a)))))) (q (q (q (q (q (w 0x1f7648589248fb3 0x20041bc8ab50fb1 0xb415c47d98fee 0x3400381ae8fc3) (w 0x1fa609b8af88fcb 0x13d428e818b0ee2 0x18ac4c187c50f2a 0x14723e2c9391646)) (q (w 0x12fc28e486989ea 0x21be06e8b3e90d7 0x1fba492c50b0ff5 0x1ce428b486f90de) (w 0xf7239cc3eb0a16 0x12ac04389738746 0xa143f881370302 0x24e431586c710de))) (q (q (w 0x11ec3b8850b04c6 0x30c2088739088a 0xdcc3fb852d0b32 0x1f5c1f587fb0fb2) (w 0x129c09787948e73 0x18ba3ebc4bf09ea 0x1ce430388091002 0x1044061859890df)) (q (w 0x2024437847913df 0x14b439c85970c0e 0x1ce63ec83730fee 0x20045b484f30a2d) (w 0x1f643fb852d06e6 0x1fec28588ea90df 0x20242d08ab588ae 0x242a437c73910de)))) (q (q (q (w 0x1fec563c7290a16 0x2c6e2b785e29627 0x168440284bf1626 0x1ce443785b71016) (w 0x2d043f74b138a2e 0x1dc43e287f1050a 0x11e424687f915be 0x14b42cf82631626)) (q (w 0x202c3fd87d90fee 0x1f1639c886f0b6e 0x1e541878ac70bcd 0x179a437c4bf09ea) (w 0x2b1e25f84f51686 0x70c589c06b0419 0x1c542e482f705ea 0x2f455c4b33931e))) (q (q (w 0x1ac0a54b35800a 0x8741064b4385ee 0x2d4617d8b4785ee 0x1a325c2c00b0182) (w 0x20045994b879216 0xdec1ee4b338fee 0x2ccc43787f09713 0x20043fb898f1016)) (q (w 0x16542d087fb06e6 0x1f6439c87c50a2e 0x179c4ae84a690df 0x242c591872913c2) (w 0x12fc40583eb0ff6 0x2cce34b834a92bb 0x25763fd850b12b9 0x1ca44be850b0fad))))) (q (q (q (q (w 0x1fec4ae87f1158e 0x16dc28b880b07d6 0x16542d087d910de 0x20223ebc7390f8a) (w 0x1ce42d087d7156a 0x38c59a87ee90df 0x1dc449c86bd087e 0x12343fc8adf0822)) (q (w 0x1f5c22b886f08f2 0xdcc3e283eb0b2a 0x202a3e2c7390fb2 0x2e042db87d78c02) (w 0x2be239cc7390f8a 0x21be49c87c58c56 0x257626f83ad0969 0x12521d8c3b10975))) (q (q (w 0xdcc28e85170242 0x1f644ae840909be 0x1cfc21f41218e72 0x2ad614287ef01c6) (w 0x1cfc563c0df087d 0x12343b889f10e7f 0x1fe40908abf08ae 0x1ce44ae83eb0812)) (q (w 0xf245b1495d8fb2 0x4944c94abf896a 0x1afc32484df15f2 0x1dc455f83eb158e) (w 0x2d3422b848d0ff2 0x25742fd81210a2e 0x4863ec873909be 0x2b8a39cc12d0e59)))) (q (q (q (w 0x10942cf47d98846 0x1bfc39e495d8b32 0x15f24c9c805162a 0x2dcc55fc5f30456) (w 0x3ac073862095bf 0xc543114ae38306 0x2d8e19a8356862b 0x14725b9c0bd0821)) (q (w 0x2e3627a8b8b831e 0xd325c7c1e50c45 0x1a442ea4b91970e 0x188435b4691869a) (w 0x4400387b69727 0xfac2cd4b95801a 0xbd42bc8b12972f 0x2e6e2fa8b9985ee))) (q (q (w 0x2be25cec0870301 0x1dc43ca8b9f825a 0x1caa5d0c1970322 0x2d62395c8050ade) (w 0x17d25acc64308c2 0x19404a4ba3864a 0x2e9e1e485f4974b 0x12e25d4c05b0751)) (q (w 0x2eae21f812507d6 0x18ac35e80df15f2 0x2d1c56b4bad9272 0x1c6c4824b47850a) (w 0x1c6e1f98461094e 0x2dc42f189c90dc5 0xdec40285250ade 0x4b438d87f9089a))))))) (q (q (q (q (q (q (w 0x10a425f81970ee2 0x1fec27887950846 0x48440385a309ba 0x20041bc84ef1016) (w 0x179a38dc8030fee 0x1c6c3f98a01164a 0x13c421484bf0a3e 0x202c09088070b46)) (q (w 0x1fdc400837909de 0xde426e87fb0a16 0x1c6e40487f71002 0x1b0e3fc83f30d85) (w 0xde421784290c5d 0x1c6e38d87f71002 0x129a5b8cb870691 0x1dc40968af915fa))) (q (q (w 0x1c6c28b4baf832e 0x2ece19785f29763 0x2d625dac71b0a41 0x1dc41f98ba101be) (w 0x115c39f4b59832e 0x17cc17e8b70976f 0x2eee2d0858c9773 0x240623080df1201)) (q (w 0x201c3fc83f3176d 0x2ee44054bb78242 0x12145db87709773 0x20041bc8bb508e2) (w 0x2c045dc4bb58fee 0x10ac3fc8b590fe6 0x2ed45d8845708e2 0x1c6c3fb880106f2)))) (q (q (q (w 0x2d6609088071012 0x14944828a271629 0x1b43db4a278b46 0x2d1425a84b90172) (w 0x15bc5934bb588a2 0x12e4092886e964f 0x108424287f90ee2 0x2d643fd8bb108e2)) (q (w 0x1c6c3fb880106f2 0x145c23889f0890b 0x1fdc4008379090a 0x15d448d44858e36) (w 0x37c50e471b8aee 0x1884354838296b3 0x2ede55f85ee8707 0x120c5d84bb98b82))) (q (q (w 0x1fdc4008379090a 0xe8c09284ba890b 0x2ef6092872c9763 0x129a5dfc3eb08a1) (w 0x2cd25e0c12d0996 0x236c1a64b358186 0x2f160c887f31787 0x2f12152c2a50b89)) (q (w 0x1c1c3624bc5831e 0x2f2611f8356978f 0x5c40b680b301a1 0x2f3601784549797) (w 0xa962f782a50be9 0x17d25cac8011729 0x1632597c4bf165e 0x13ec1bc4bcf893a))))) (q (q (q (q (w 0x1e542fa84f989f2 0x20043fb812d165a 0x2b6e2148ada97a3 0x115c5e9cb030ff9) (w 0x2b6e56d82a497ab 0x12aa5ebc2e50955 0x2f420a4bd9826e 0x165a5edc453089a)) (q (w 0x16625eec5bd0806 0x61c3b84bdf8b7e 0x110405583fe97c3 0x6341ab43ff887a) (w 0x1a6436584da97c7 0x10fc1f5859689b7 0x163405783fa8d97 0xf2c04e4be58b1e))) (q (q (w 0x2fa606a817e97cf 0x15925f5c37b08a5 0x2ed21ddc3c30776 0x2bc5c943c38812) (w 0x75c2c6858f17ca 0x15142a5804d0b9a 0x3e41bd87b70fde 0x262c228844d168a)) (q (w 0x117422b87b50fea 0x2be236877108c6 0x8324c5c5a31635 0xbe25c9c2fb065a) (w 0x165417b4bb5864a 0x1b4c2894bed8be6 0x2fbe26a85128da7 0xbec17c829b051d)))) (q (q (q (w 0x2fce1c4837897e3 0xd325fac2f10be9 0x3cc3db4bf78d1a 0x3042094bf981ee) (w 0x115c28c4bfb8976 0x2ffe0c8851c97fb 0x2e12600c3050e69 0x86c5894b858186)) (q (w 0x3545df4c0385ee 0x98c1f58590977f 0x301e1968b94980b 0x29ee4878a7b0691) (w 0xde255ac3eb1569 0x772273c4eb09ce 0x12e425d83eb0746 0xae414c829083bb))) (q (q (w 0x1fcc16a87709813 0x11f423983789817 0x123c2438378981b 0x30462178ac4981f) (w 0x12e25fdcbfb0969 0xce42fa4c13827a 0x170c19485f2982b 0xbe405f828e982f)) (q (w 0x18843584c1985ea 0x186c32882049837 0x1cec383858c840b 0x307614182b88ca3) (w 0x121260fc125163d 0x145a610c37106e6 0xf1c5a64c23897e 0x157c0df85c6984b)))))) (q (q (q (q (q (w 0xcec19e8b94837f 0x80c1fc86208677 0x2cbc35287f117ae 0x1fd43ff84c30982) (w 0x15942b6856b0f6a 0x1dc41f9873e8b8f 0x1cfe23c848d0ff2 0x17ca597c40f0b3d)) (q (w 0x3740bf4b958456 0xf341e484b497af 0x30a62748b5e984f 0x30ae2048c271819) (w 0x166a616c28505ed 0x30a22ddc5bb0502 0x1fba614cc0d1856 0x30ae13182b7167e))) (q (q (w 0x26a617c3130691 0xa84603409b80fe 0x27be4f78596980f 0x2a82615c0d51855) (w 0x159c2d48aa180b6 0xeb45fd4c318bc6 0x30d60f1891a9867 0xee410885a90b56)) (q (w 0x159c2f1858907c6 0x14942b789930a8e 0x2a5c40288030e56 0x2c8c37b87290dca) (w 0x1fd43ff890b0e76 0x202c2a688070f6a 0x178c2b78804986f 0x1684405890b0e52)))) (q (q (q (w 0x18ba61bcc370bb6 0x1fba2e0c3710b82 0xe9c161862103ae 0x16041a685650fe6) (w 0xfc41fc86a50b0e 0x15441db85a10b1a 0x15142a583790c5e 0x17045ed837b070a)) (q (w 0x2a5c40288030a4a 0x2c8c34686e50e0e 0x20043fb890b0e76 0x126c3da87f50ffe) (w 0x1eda1f8cc37100e 0x1ff261bc0930122 0xeaa1f8cbd507e2 0x15121d5c7cb0d56))) (q (q (w 0x176c309854d06fe 0x16342c985a1015a 0xa542da4c398a4a 0x1f2a61dc58d0b26) (w 0x201440183a51872 0x1c1c25284a700b2 0x116c22c86c70dca 0x1ffc58189390e76)) (q (w 0x201c1f987b50fea 0x2f543fe83f10ff2 0x2ee65dc837887e3 0x30c261cc3731865) (w 0x1fd43ff89930ade 0x2c8c54b890b0e52 0x10745814c31900a 0xfac353858d0c9a))))) (q (q (q (q (w 0xdec010844d0702 0x1fd43ff85450a8e 0x1cec38386e50ff2 0x113454884b4987b) (w 0x16841d1858d07d6 0x15342c085db0aca 0xf8c618880b187a 0x2c8c3838a9707be)) (q (w 0x1fe440285250e76 0x201c3fd88010fee 0x161417e8b6a987b 0x15b434685f105aa) (w 0x30c61dc8c3096d7 0x200c292899307c6 0x10e450e4c3f900a 0xdec1ee80871606))) (q (q (w 0x242c5b58b568873 0x10e41d185650bae 0x1b94292854d0a8a 0x201c5918a970e76) (w 0x117c1a68c0a96af 0x242c3468b030b0e 0x1cec37284390a8a 0x2d9c21a8b028873)) (q (w 0x163421c83a30aca 0x202c5ab85db0b42 0x1c1c3728525187e 0x20145918a970e76) (w 0xfc44038803187a 0x2e721f8cbd50ffa 0x139c25d4439824a 0x16ac133858e96af)))) (q (q (q (w 0xdc41c28bda96cf 0x240e481851296d7 0x108c2128b2d0be5 0x2f6c229844d17d2) (w 0x1b9c4c5837b1016 0x18ac48587290a4a 0x1fec40388031272 0x1b9e4048b0308ae)) (q (w 0xe0435383df0c99 0x17342a285470042 0x118c05783eb0b1a 0x1b9c24d8b0308d2) (w 0x1b9429287f50ffe 0x2024401873b0e0e 0x290a057c433100e 0x290e40186e79216))) (q (q (w 0x201440480af1446 0x2e7632686a6815f 0x2be1f880af0ff9 0x93e12782510c45) (w 0x60a128c32505e9 0x1c442d843f181da 0xf1c55645b18d3a 0x12b455f8b5e97ab)) (q (w 0x27ba55fc5b7075a 0x95c3234be98b42 0x1b2a605c32506ae 0x23ac49c85a10d7a) (w 0xa5c20e85b08d97 0x17a42f183df187b 0x3ec2284c3f87c6 0x16e42cb4c41881a))))))))) (q (q (q (q (q (q (q (q (w 0x17a461e85e28b73 0x242c3948c3e987b 0x1ffc40588050ade 0x2bc2c587fd0fea) (w 0x12943fd4c3f97a6 0x30dc1ee83a3157e 0x24e436383e90e96 0x165c2cc80c307d6)) (q (w 0x176c317852d0732 0x1fdc4048c3f0b6e 0x115c05787fd1002 0x740c14abf97a6) (w 0x78c2a48381003e 0x1a7432681b50d4e 0x178c1ef82150b5e 0x1ca431586e50b12))) (q (q (w 0x24e439d872b0dee 0x202c402856f1216 0x11a43da87f50ffe 0x200c2a7846308ba) (w 0x7655f87fd17a6 0x15240c181d7011d 0x2fe41bd87ef009a 0x114422680d501f2)) (q (w 0x2f441e68bec83af 0xde409b87f1165a 0x4941d183dd070a 0x103425384a5186e) (w 0x1a9431981d707d6 0x20041f483df0e96 0x2f742a787f50ffe 0x11a423188030a5a)))) (q (q (q (w 0x24e4363862b0fee 0x11b43b8873b0dca 0x75e22b85cb1446 0x1fdc46b8a910785) (w 0x75c3fd4a919002 0x172c511801d1522 0x1ff45e98457157e 0xadc2ce401d815e)) (q (w 0xdbc1b98490815f 0x124614d828a83af 0x9d22cec3c714b1 0x1a7438846698cd2) (w 0x159c1f18aa094b3 0x14945918993152e 0x20142b787f50ffe 0x131426884cd1006))) (q (q (w 0x202c40387fd003a 0x79c06a8b1e9523 0x12e4092813d0f6e 0x1e5425f840913ee) (w 0x13143fd8a9109aa 0x2a863fe801d1016 0x28a55fc40f1825 0x10fc01f80df17c2)) (q (w 0x12e457283eb06f2 0x23a01fc8010fee 0xfc092818100aa 0x1edc2a08589047e) (w 0xecc1d689930ad2 0xdec1bf83dd0746 0x30dc31986b307fe 0xf8c3a586a50f96))))) (q (q (q (q (w 0x1fd43ff856f07d2 0x2afc2c584d1099a 0x14b425f84d50f2a 0x1af431586f70fee) (w 0x242c5918a971272 0x13143fd8a91100a 0x1fe4401880b003a 0x1ff428887fd1542)) (q (w 0x108420a403f803a 0x151c0108544811f 0x12742b285c70b02 0x17742928a431876) (w 0x2a5c49c86c71006 0x1cec3728b230e0a 0x1ffc1f1869d0e22 0x1ff426184c10fea))) (q (q (w 0x201c01f8805003a 0x14443fe43ff8ff6 0xffc2e3c01d0a83 0x24e43638bd887ff) (w 0x1ede38b85ce8c67 0xc9431082030fe1 0xd2c5f287f307ee 0x151c17e85a10042)) (q (w 0x16042fa85ef0a8a 0x15ac2b2856d0b0a 0x1a943e583a30d66 0x1ffc1f5841b096a) (w 0x126c25f87b50fea 0x30ea359c5250776 0x163420f8a5994b2 0xeec52183e30d66)))) (q (q (q (w 0x1a3454b87050dca 0x14944858b230e76 0x1ff43fa87ff100a 0xffc01f85dd003a) (w 0x742a088071006 0x16842db8b7e87ff 0x260c25082e88a83 0xfac1318b230c66)) (q (w 0x165c2cc82fd0fe2 0xffc25f85f315de 0x14b43fe801d007e 0x171c2a044a18fee) (w 0x15f22e3c3ff007e 0x171c250463386e6 0x161c1a644a18ff6 0x242c479868d0baa))) (q (q (w 0x23fc52b45c78e76 0xe1422a80d502fe 0x2f742cb84990b42 0x49447d87710a5a) (w 0x12d425c8809075a 0x1fdc1e184091852 0x7425f87fd1002 0xf0e250803f07fe)) (q (w 0xb54603822b067d 0x1dc42f9833b059e 0x117c2db8b5f03ea 0xb3e3fc84571446) (w 0x4941788b6f0fe1 0x8ac131857d132a 0x17bc2f9859905fa 0xb3c19dc52d0a82)))))) (q (q (q (q (q (w 0xfc1ff84a10786 0x7425f87fd0fee 0xfe1f9843e803b 0x23aa167c3f30879) (w 0x103422643c38b46 0x24ec21c43ff870a 0x16a406c869a8873 0x163421f801f06fa)) (q (w 0x1fe43b883f3059e 0x1ffc22b8479091a 0x30d2250c7b50fea 0xa5c10885a90722) (w 0x178c2a285470b12 0x2b3c25f854d0e56 0xe942b384a10a2e 0x2a5c4e48a21074e))) (q (q (w 0x264c35e86e50e0e 0x24e439d8b230e7a 0x1fd43ff88070a4a 0x200c00e8c210f6a) (w 0xe9640588050ade 0x6443f988db1721 0x147c28b8501031e 0xe94090836f0912)) (q (w 0xe963fd801d1842 0x168c4c58bcf1325 0x1cec38387fb0a4a 0xe944048b231392) (w 0x128640588051006 0x115c23b8be911d5 0x20243fb852d1842 0x12844038121074a)))) (q (q (q (w 0x2f1428043a5803a 0xdbc1d2851f0a2e 0x1a5c25088070242 0xe9600e8c210bfa) (w 0x7ac23c84df17f5 0x12841e188088943 0x308440087f708ae 0x264c1d183a5003a)) (q (w 0x201440188070a4a 0xe3c61843c39016 0x145c25f84df090a 0x201c29289930786) (w 0x202c4028803003a 0x1b2a1e1c3a50936 0x20243fc877101be 0x115c24484770916))) (q (q (w 0xf0c09087f70a5a 0xe1422644a1803a 0xf8461e46b38812 0xe3c3fa87ff0b96) (w 0x1b2c23088088d97 0x16643b8874b156a 0x16840cb81990b2e 0xc3c2f187f30fe2)) (q (w 0x2c8c39589c91402 0x138c3ca86b30ff2 0x128428f8517097e 0xe941e1858b0242) (w 0x202c402852d0ade 0x721d2c7f7003a 0x20221e1c4570e7e 0x1fec40383c31486))))) (q (q (q (q (w 0x2dac36143c388ae 0x201c4c784bf0ff6 0xf0c28b84f70f2a 0xe9400e87f71002) (w 0x14b42a089ee8787 0x30843fb845708ee 0x741e18121074a 0x16646158ab28943)) (q (w 0xe9461085b713de 0x14b400e83c30242 0xfac5be46c38fee 0x2f0a365c385089a) (w 0x1fcc2308771032a 0x1fe44f78ba10a82 0x1a5c32486c70d96 0x1b0c40485fd1272))) (q (q (w 0x12fc27b87950a5a 0x3084250851f0a2e 0x4841d287fb0fee 0x2b9a1e1c01d0786) (w 0x15f40e1822b0b8a 0x128627081eb054a 0x12d4222843907b9 0x12841d6899517f6)) (q (w 0xe941e184e10a2e 0x743fb88011842 0x138428b84570676 0x1fdc00e83a50786) (w 0xcee2eb85f0803b 0x1b821d2c3f3175d 0x263a1e1c0e3025e 0x10e628f851d0912)))) (q (q (q (w 0xbaa250c0dd161d 0x19dc15845418c5a 0x1b86306801c8d87 0xe960c883a50f29) (w 0x2b1a395c7d70039 0x1cfe5d08643136a 0x1cfc3a5c60f0fe5 0x1dc4403851d07e6)) (q (w 0x1234090898f0ff2 0x20043fb848908f2 0x1b843fe87fb003a 0x745c084570e56) (w 0x2dac1d287f88e7f 0x1cfc28f87fb100e 0x2004395898f097e 0xe9637087fd0fee))) (q (q (w 0x27bc0bf8afd0d95 0xb0c3f7852d01ba 0x1dc409683a50b6e 0x12fc28f87fb032e) (w 0x1fdc400898f09de 0x1cfc28b84f70f2a 0x1d2c39586e10ffa 0xe9600e8b81003a)) (q (w 0x120c27081211865 0x1ff424481eb08f2 0x1fdc300880b0c1a 0x2e041d2801d1002) (w 0x13843eb452d803a 0x14b430687fd0a2e 0x17c200ec01d074a 0x2e408043a5844e))))))) (q (q (q (q (q (q (w 0x1b2e1ef86a48a5b 0x6aa370c12f094d 0x114a018c031017a 0xcbc3cb41ab8716) (w 0x1cae26284c7104e 0x114a39fc3e90e99 0xc3c2f4474b88f6 0x15542ab871a8f2b)) (q (w 0x1ed639f88188e37 0x18823ebc0ad0ccd 0x253a3fbc1310266 0xde23fec30512ca) (w 0x145c278c4f509e2 0x90412281b49003 0x4400687ba91d7 0x165a4a7c007103a))) (q (q (w 0x10424b2c42b0842 0xa6c2f949938842 0x10a62148ac29403 0x288e25d80c10969) (w 0x125a521c42116e5 0x253a249c49306e2 0x95c5b14497903a 0x295e5c683f4929f)) (q (w 0xcbc548c13b02d5 0x2840f880289543 0x3345484029813a 0x92c2a78690819b) (w 0x175448985488d23 0x5b405981709227 0x88c11385f48167 0x2ad647989049523)))) (q (q (q (w 0x2afe04980910f75 0x204c3dd894d165d 0xbe405f82f49587 0x4b42858180958f) (w 0x2cb60328a8495df 0x2a021ebc3d71501 0x74c1eb4b638572 0x1994381823b0b26)) (q (w 0x2b421ebc7010dee 0x19c40f34701861e 0x29cc5544ad18716 0x2eea539c30f1452) (w 0xbf437785f30e0e 0xe2c04983dc96e7 0x2dfe27284b896fb 0x2a240e989a914f1))) (q (q (w 0x3f454249a9941e 0x7725c0ca0d01f6 0x151a0eeca970e0a 0x2e925d0c6ef0dca) (w 0x2e9625e83dd15a2 0x18ba5d7cc110bb5 0xa3a0dfcac5037e 0x9842c94ac5853e)) (q (w 0x1134018845284c3 0x51c0a28a848063 0x139c3d28a731066 0x12d44568125097e) (w 0xe141ea89c5097a 0x28542fd845503ce 0x141c4328949141a 0x2a125ddca551512))))) (q (q (q (q (w 0x12c405c814715a2 0x2f0e5dd8949141a 0x115c60689a91155 0x2e042268a811353) (w 0x2bdc25e83b307aa 0x21944a48a0d142a 0x2f165dd80d50a0e 0x2b445e7c0911509)) (q (w 0x28342248ba507ba 0x25242588bbb0172 0x29cc4564ad1978a 0xe1427384e50f4a) (w 0x2f0c4198ad1089a 0x283450a85fb097e 0x2a2428388651292 0x2b465e2812514aa))) (q (q (w 0xeb454089a91689 0x27dc25a8b81150a 0x3545e280b915a2 0x25245068a151776) (w 0x22b24d4c50710ca 0x2b462b6856f15b6 0x21c46c83d70b11 0x2b441ee8abb16fa)) (q (w 0x22a41f585fb11ca 0x12cc22384450a0e 0x10245098a551512 0x283c50689491352) (w 0x2a044ce811687af 0xa8400382c705a6 0xf745be80870eb6 0x11142f785f30af2)))) (q (q (q (w 0x25244d48a890966 0x219450a8c0d141e 0x2e9650683d70a0e 0x31c06b826b0161) (w 0x1e9434c86350c32 0x20cc1d481430d5e 0x159c0ff820103f6 0x2284431849b0aca)) (q (w 0x141c45483eb0fa2 0x284c52a8a89024a 0x28344a489a90812 0x1c2437f870b141e) (w 0xf5c2ec8ba48163 0x151c1188566818f 0x288448e86ff0b12 0x74c5b146358bf6))) (q (q (w 0x2d8e5448a0f0396 0x1bdc2c48b7d11b1 0x98c5b1854711be 0x17ec31a87090b26) (w 0x2a2428388a907d6 0x26a42048a1314aa 0x2e965078a0d1292 0x7ec2b386ed046d)) (q (w 0x2d8c35286230486 0x163413182950b52 0x154c2a880b10b26 0x31c456856f174a) (w 0x303424083b714fe 0x218c50a801707ae 0xfac3e888a110ca 0x12cc22385071152)))))) (q (q (q (q (q (w 0x10245098a551512 0x283c50689491352 0x2a1403283dc8163 0x2834222840b0162) (w 0x2c64a489a90966 0x2c44a483d90975 0x15940e58ba0818f 0xe7c4728ad1006e)) (q (w 0xecc1bc8c0d150a 0x31c25d83a3075a 0x2c452a8a0f1426 0x102c2838865142a) (w 0x11144a484010812 0x2c64d48a0d088e 0x31e1ee802b1659 0x26a4205838508a6))) (q (q (w 0x31a1ebca0d1292 0x25244d4840b0896 0x2dcc45640c7941a 0x7fc3808567152a) (w 0xf4c41987a50ada 0x2a1402f81470282 0xfac06384530716 0x49454488a90816)) (q (w 0x102450983d706f2 0x2c425d8a0f14aa 0x252450689a90802 0x31e2838865142a) (w 0x2a5c0ee8b151159 0x284c0e985470dc6 0xe842a68a0f1512 0x114c5c080251502)))) (q (q (q (w 0x29541bc8a85070a 0xe8c1d683b30966 0x219450a80b1018e 0x102445484010816) (w 0x141c50689491352 0x7fc5f888328163 0x102420585071512 0x26a405884af141a)) (q (w 0x176a063c1f71292 0x16842a688e5181a 0x1c14372858d0a8e 0x21c537865d0cbe) (w 0x2654272838507ba 0x22a41f58865142a 0x74c28384af0812 0x2c42568a0f1512))) (q (q (w 0x77650689491352 0x8f42a580871711 0x1bcc37786650dca 0x774456856f0ace) (w 0x74c28382a9018e 0x2c42568a0f1512 0x141c45389491352 0x17ac2f68946818f)) (q (w 0x176c16182c71702 0x239460682bd08a6 0x26a425789950a9a 0x28544a484e5070a) (w 0x141c50680b110ca 0x7fc1318a7683bb 0x1c1411e859303ee 0x151c37486e30cca))))) (q (q (q (q (w 0x2c425788a907d6 0x10242838a1314aa 0x283c50689491352 0x23644a5883287af) (w 0x2e04033809105f6 0x1c142c9826316c6 0xfac37486e30cca 0x295405884af1152)) (q (w 0x25244d484091426 0x141c0438a0f141a 0x2ccc38645a99512 0xbf41928593022e) (w 0x188c30b82f904d6 0x7ec10082311066 0x218c2fd81f703fe 0x22a41f587d11142))) (q (q (w 0x10245098a55095e 0x2c44a48a0d1352 0x283c0ea81cf0a0e 0x102c0498bce84d7) (w 0x1b8e50689491352 0x16402880c902ad 0xea432686230c76 0x29841de85730cba)) (q (w 0x1b8c46c8a830472 0x1a9c354865704d6 0x7542d485450702 0x2a240ee83d7039e) (w 0xe143d283dd010e 0x285427284ed071e 0x2284431849b0a1a 0x2a0452a84bf0fa2)))) (q (q (q (w 0x141c4328a13018e 0x2c42568a0f0812 0x14650689491352 0x7fc38482611065) (w 0xfac541863503ee 0x295405884af1152 0x26a420485071426 0x2a245078a0d1292)) (q (w 0x1c32064c6e3010e 0xb0c2c98117167a 0x77a0abc2b904c6 0x1e940ab8abb058e) (w 0x2ebc2238c0d09d6 0x2854064854d11ca 0x31c54088a907d6 0x15bc50784091426))) (q (q (w 0x12b452a8051115a 0x26a450689490162 0x1cc2063c50710ca 0x23942b7898b0c6a) (w 0xe1422281bf1156 0x17ec54480c707ba 0x12fc4548401142a 0x283c2048a1314aa)) (q (w 0x25244d480b1095a 0x141c02888ad141a 0x88c14d834280a3 0x31e05d81ae8163) (w 0x167c2cb829f0515 0x55e4d683488193 0x167a0eec4090b3d 0x77e2048597053e)))))))) (q (q (q (q (q (q (q (w 0x10240ef828b0b3d 0x9ae2fd89aa84c3 0x229a1ebca6305d5 0x108422945a983fe) (w 0x20ca31dc38b03ce 0x7f430f45a98b52 0x298c173464d91d6 0x1b8e4d18c088caf)) (q (w 0x1ba60ea81cf149d 0x17cc2f883cd09fd 0x2196292858c8e03 0x16424a4c24d0e9d) (w 0x2e741c049a984de 0x1c142c849ab86b2 0x28363328236935b 0x8da507c26f0559))) (q (q (w 0x306c1d44927924e 0xe741cc84529427 0x18643188072873b 0xa841a882d680e7) (w 0x8b4038463183ea 0xb46044a158442 0x195c11e4a4f8dc6 0x295622b8bea8caf)) (q (w 0x156a530c5a30ba1 0x2e4c17b455b873a 0x104c21184ba94c7 0x12fc25d4a7796da) (w 0x2a06211841294ff 0x2dfa541c1d31149 0xb9a542c379080e 0x142184c2650612)))) (q (q (q (w 0x269c1584a898a3e 0x2b462bc85f4952b 0xe32596c51d00a1 0x8bc0064b338732) (w 0x2d8e2b785e4967b 0x163a5b9c3970719 0x198411e4b818a4a 0x26f64de823c8cc3)) (q (w 0x21224dfc1d3137d 0x2a0c40c4b938e92 0x2e7630789369507 0x17f25d0c0ed161d) (w 0x1c3504a9b9536 0x1efa5d2c8b9001a 0x4441b800d000e 0x12bc21184149777))) (q (q (w 0x17c421785c49787 0x444c44bc58bea 0x2f461f4884a979f 0x213c003800d179d) (w 0x16644ae8950979f 0x240e48185d297a7 0xbd25e8cbd10ea1 0xcb460c4bd98542)) (q (w 0x2f96211841097c3 0x258c1108a9d0b89 0x2fa64b1820c953b 0x17d45f5c2210af9) (w 0x2fb65f48373085e 0x2f625cacb950bdd 0x131c3d94bd98532 0xfa43a74bf9898a))))) (q (q (q (q (w 0x30462bc85f0980f 0x304e3d8846d0ed5 0x306e44e846d0efd 0x1b7e31186df0a51) (w 0xb5a4f5c47713d5 0x10141bc42d783ea 0x291414782f6880b 0x1e8c26a889e9843)) (q (w 0x168c4654bf997f2 0x1da42d187649853 0x30c614782fa9857 0xfa61ac5b70be1) (w 0x149440f46bb8d76 0x310e1f48742987f 0x2e5a622c3cd0af9 0xdc42804b978b42))) (q (q (w 0x2fe45124c4786de 0x2fe6623851c944b 0x31162f88c450be5 0x12fc5fe4c478546) (w 0x11445a280fe97fb 0x312e2a785889893 0x66428f4c4d8496 0x31460368148989f)) (q (w 0x12e2629c7070b25 0x30344c94c558286 0x31660ff856698af 0x17e627c833d0bf1) (w 0x1cf262dc6111721 0x1dd248fc525123e 0x1dca62ec83f08c2 0x1b8262fc82508c2)))) (q (q (q (w 0x11843564c6187e6 0x11843c04c638ede 0x117c4554c6588ba 0x1df2633cc650f1a) (w 0xa42634c88108da 0xa4614f85950186 0x2232635c96b0a2d 0x22aa636cc6718d2)) (q (w 0x275c4bb4c6f87d2 0x31ce36d859e98e3 0x21263ac3f50a3d 0x4ac3cb4c7780c6) (w 0x31ee271851c98f3 0x188263ec4f518e9 0x10a263fc6a50116 0x111c521442988ee))) (q (q (w 0x2f0e0608bc29487 0x2f52632cc6518d1 0xd942ce4bd586c6 0x2d962858b648b3b) (w 0x1f92066c3270199 0x17fc34147e58022 0x2aa63008aa88d07 0x2f0201fc509007d)) (q (w 0x142c4a24bc18a16 0x30be2ff8c2e928b 0x315a1f8c50d07e1 0x181c6264c5786ca) (w 0x31a63088348989b 0x2da24a1c0091285 0xddc2e04b699432 0x16c629b85b08b83)))))) (q (q (q (q (q (w 0x29ca1d5c35b0755 0x7142fc4a738c02 0x248e30389228bf3 0x2402640c5ff1601) (w 0x181451a49018a1a 0x1c6e299871a946b 0x2b8a374c1a30dd1 0x14344374ae38a1a)) (q (w 0x40c002810490df 0x4160e487e48207 0x2daa167c509059d 0x181c4c547e588fa) (w 0x1ff630287fc9317 0x1a42600c6051801 0xc0c39a46918c1e 0x1b425883b49907))) (q (q (w 0x2eee41b8bba8963 0x32164ae85c90b31 0x5225e6c02b1799 0x20ba643c003000a) (w 0x1dd4092886f070a 0x1384420486f832a 0x53443786050a2e 0xe5c0cc8829031e)) (q (w 0x322625f84b890df 0x144a645c5250a8d 0x1c8639084d50daa 0x323642c856f0acd) (w 0x23525eacbd50a39 0xec2647c8c90a9e 0xec60078a8509ca 0x16221bec37d07d9)))) (q (q (q (w 0x153c46843ed8df2 0x153c46646f9918a 0x31844b54a859186 0x443564c61897e) (w 0x324645e8007001a 0x22a4448803f1101 0x222c2d1888e9927 0x325e2128450992b)) (q (w 0xbda64cc0b905ed 0x70c50f8b139626 0x13845d14a1f863e 0x32761428bd29937) (w 0x230264fc4f503c1 0x328645e88b90b46 0x1ab44c385a31749 0x3284003800d0022))) (q (q (w 0xf9e1f3869c9947 0x1c00680110361 0x9ec0824ca58a72 0x1ec4265889c994f) (w 0x81610882049953 0x145a108c64b0d0d 0x1a1e1d6864b83d6 0x32ae41185a31049)) (q (w 0x2b1c17c806d0295 0x32be06f803e995b 0x6fa658cc5f1029 0x32ce5a6842f885e) (w 0x167a65ac54f0ba1 0x10242cb4cb78182 0x32ee2048b449973 0x49e09481270c41))))) (q (q (q (q (w 0xbca65ec1430975 0xbea65fc3230276 0x70c6234cc18172 0x1bd45e185f29987) (w 0x27641cb8aac998b 0xfa556c45108aa 0x18cc2e24cc788c2 0xf72319cc45178a)) (q (w 0x89c5e24cc9870e 0xfac6444ccb8c66 0x17fc59286829913 0x129c5cb85e68d07) (w 0x24e448586c70e52 0x1184071890c964b 0x2e5e13782ae921b 0x333616982cd1949))) (q (q (w 0x2c72667c32905ed 0x1bc55e4b5d96ba 0x14343be4cd180d6 0x3356161878c99a7) (w 0x1dba66bc50b0efd 0x1c3c2800d0022 0x1c3664cd98f0a 0x336e45a8011001a)) (q (w 0x337600880070359 0xb0c15f8ca51909 0x338609587a299bf 0x3382671c181128a) (w 0xc942f84ce1826e 0x3b406e877c99cb 0x20340ff882099cf 0x4400387d299d3)))) (q (q (q (w 0x17c04147d3801a 0x1e62041c17102d6 0x37c4174ceb825a 0x37c40a4ced8eea) (w 0x1e1a677cce70ee6 0x2512678c1d301ba 0x52679c239127a 0x228c3e94cf5801a)) (q (w 0x44003869e8fa7 0x33e64588cf7801a 0x15a25d2c0111749 0x33ca67dc56d0746) (w 0x28342fe4cf38112 0x20940e988c6941b 0x33ce0ff8cf299fb 0x102457b8aad0971))) (q (q (w 0x340627b851699ff 0xac2681c6010e79 0x1bf46264d0581da 0x249c1a346fd8496) (w 0x249e125834a868f 0x341e07980f70359 0x324a684c08b0c3d 0x2245054d0b8d7a)) (q (w 0xfcc4d44a0b8492 0x14fc29d85da9353 0x19c02e8b3c8a77 0x20840e988c29a1b) (w 0x96a687c23b1296 0x15bc62c4d1183de 0x2740f8825a9a27 0xdb45b44d158142))))))) (q (q (q (q (q (q (w 0x24d21b6c36706ca 0x166a68bc3210412 0x2ec2284d19850a 0x347612b83569a37) (w 0x602227c1c3089d 0x348609b8d1f8112 0x1a92189c3130629 0x1b7a18ac4d1099a)) (q (w 0x762268c5a30b5e 0x6e11b82390036 0xc520ecc6ff0acd 0x2ec42b54d238c42) (w 0x2ec648b86eb05d6 0x2dc2692c1330c25 0x1e82693c3050c0a 0x7646814d298256))) (q (q (w 0x15042fe4d2b8ade 0x34b633b8a0e8a83 0x5d65cb817505d1 0x5d252bca570a3d) (w 0x292413789a7122e 0x2574208417596e2 0x158c2544d2f8b3e 0xcd430e45638bd2)) (q (w 0x34ce168861c9a63 0x6241658357066a 0x34de2718bfe9a6b 0x2cb269cc12b0f42) (w 0x14469dc4e30322 0x34fe16a8cee9a7b 0x30ca6a0c3e91101 0x34c2619c37309be)))) (q (q (q (w 0x21ac5544d318662 0x4dc69c887e90d7 0x35066a087569a73 0x27d26a1c0e90c25) (w 0x8940b34d4598f6 0x14861fa85209a8f 0x14726a4cc6d121d 0x174a6a5c4f70316)) (q (w 0x131c3704d4d8e3a 0x35460c5898c9a9f 0x354e02884e113e9 0x17ca6a4c0511a91) (w 0x9bc5b74d558b6e 0x35663038cb49aaf 0x30026adc3370c39 0x19345374d5d8496))) (q (q (w 0x9b407481790476 0x74c15682b104ca 0x1a3444388fd134e 0x220c42d8d270692) (w 0xc1430288150f92 0x20bc3fc888f108e 0x193654982ac8c0b 0xac2549c1cd0559)) (q (w 0x357e11e8d2782e6 0x7fc175888703a6 0x2f2411b4d619112 0x2cea5e4c2fd03fe) (w 0x1df26b1c13104da 0x252c4af823f1a6a 0x17f433289390c56 0x257e18787a10c06))))) (q (q (q (q (w 0x6345e4c1cd1791 0x22430987570c36 0x358c4af808b011a 0x3584187830d0f42) (w 0x216c44481ff0612 0x1fe440a87c91106 0x18b433b86650c0a 0x223c44086030bfa)) (q (w 0xaca4afc82f00a2 0x222269ac23d02e6 0xaac0c24d6183fe 0x4c46924d63847a) (w 0xc340e881cd0c36 0x2cec17383091a6a 0x17f431686770cca 0x359653788869a4b))) (q (q (w 0x359e175867f1332 0x21aa6b4c4bf1551 0x359c04487570332 0xbac48b87291112) (w 0x257c69c87f9102a 0x359e447882f0c0a 0x22c0468bc91499 0x18ac33288891ac6)) (q (w 0x216c49c85fd1676 0x1fe440a87c91106 0xc3444685ff1a72 0x359c18787a10322) (w 0x257c302882f111e 0xc3c3d081911a8a 0x1814447882f1ace 0x3946a1430d92be)))) (q (q (q (w 0x1fe46b0830c9793 0x74c443430d905e 0x260c3008b229a87 0x18ac69f81849a8b) (w 0x61640a8d650cc6 0x1d5c28f8b8d03d5 0x1e840c881850112 0x22146a282eb061e)) (q (w 0x7aa0c2cd3910ba 0x66428f8b2d09be 0x359418783d69a7f 0x1d5c69d80890f42) (w 0x22140c289f51a7e 0x61669c881510ba 0x7f40e881cd1499 0x35840c241fd83f2))) (q (q (w 0x257c44787f9061a 0x2a6a0c2c82f0c0a 0x7ac28f430d83fe 0x257e28e84f50c0b) (w 0x2a6e30d864f0a4d 0x316a494c9290559 0x1b6c4f74c5b8496 0x34fe507888a9a77)) (q (w 0x22240ff8d5f05d5 0x17f44c186650cee 0x356a6a2c1d31646 0x35144434d5b8666) (w 0x169c2c74d458c12 0x149e36e81b50a4e 0x1fe440a8d45105d 0x3516440888d00a2)))))) (q (q (q (q (q (w 0xac404580191499 0x357e3e4888310b6 0xab413186db13b9 0x20542fe867703a6) (w 0x74c2fe86771a7e 0x258269fc60d102a 0x34b42fe4d638186 0x34fc4434d2d8c1a)) (q (w 0x35143fc8051105e 0x342269fc881030a 0x7e411b4d09811a 0x118c2d941f9842a) (w 0x187c2e885d50e22 0x646af808b03ca 0xb8411e82370562 0x1f2442d826504da))) (q (q (w 0x2234304858b0bba 0x74c0fc88f31102 0x1cec3328677055a 0x14444686090bfa) (w 0xa2a0fcc1d31102 0x165c0e18d458186 0xf3436d857d13ba 0x7e42db8c351aaa)) (q (w 0x34fc17e8185105e 0x222a0fcc7f9102a 0x20bc0e981f91a5a 0x220402887f9102a) (w 0x14a468486dc83f3 0x7e60fc88869a5b 0x34fe3e4885b1a11 0x34fc53788fd1491)))) (q (q (q (w 0x22240ff834711d6 0x1f24441826504da 0x19321a3c1d30c16 0xd1e0e983471ac2) (w 0x19361248b8b0ead 0x193411b88fd17ed 0x13dc0e9860b05c2 0xb861a383030f42)) (q (w 0x7fc176817714dd 0x26644c185fd1112 0xab4339866f0cee 0x221c30581d305c2) (w 0x6140fc888d108e 0xb8641788150ff2 0x19744c18d3905d5 0x19dc69382ea868f))) (q (q (w 0x23ae59185fd1306 0xac2524c19719dd 0x5dc0bc82eb13b6 0x7fc1a3823d11d6) (w 0x181c40a88891a86 0x23ae4dd8cee868f 0x217444286770562 0x16846a649db902a)) (q (w 0x17f44fa8d5315ce 0xbf46a189db0e46 0x22343038815068e 0x7e40c287f9105e) (w 0x2244ef42e185c2 0x123459b43478492 0x276c677815693b7 0x55e40a83470eae))))) (q (q (q (q (w 0xc0c6aa84f70f41 0x350c0ab434785fa 0x211c3078347102a 0x21744428d5082af) (w 0x2cfc326826a93bf 0x1e8427b89df19de 0x205413781750606 0x9ae27b851c82eb)) (q (w 0x55c445860f02e9 0x7e40c287f9105e 0x34ea0abc84705c2 0x356c6aa8ae709de) (w 0x7e40c285b705a6 0x259a0bac15705c2 0x205416a8cef1ac2 0x55c0ba888b1a72))) (q (q (w 0x7e43fc882f05c2 0x5d649e823882af 0x34aa0c2c1ff05cd 0xa842f841f98a4a) (w 0x14942c942e18546 0x170c14d8c448c9b 0x2e1c49b493d8386 0x277e13e8bde92cf)) (q (w 0x16ca537c4bf0be5 0x16ce2e885d5083a 0x20ba5c3c0890ead 0x92c39a4b8b9a52) (w 0x34a62e18c449a4f 0x14945918a970ad5 0x22040288c5a9a73 0x145a62dc8470ff2)))) (q (q (q (w 0x29ac2f24d3b89c6 0x34fe6118aa894d7 0x2b9c6a6ca870a2d 0x357e619864a9aa3) (w 0x138442e888516be 0x223c6ae87f89ac3 0x1ff26b2c847105e 0x22240ff894b02ee)) (q (w 0x1c9434688fd0ff2 0x359e12587f882ef 0x20bc4478d6502ee 0x183c4b34177908e) (w 0x14726b2c8470ff2 0x23cc2e84d6b832a 0x168447a834a9adb 0x15b42fa85ef05fa))) (q (q (w 0x17ec443854f0dfa 0x35944fa84e10ff2 0x23d64238c5b02ee 0x2ec45108ab1046d) (w 0xd2c346869311fa 0xd1c6af4bb183fe 0x221c444856d1762 0x21744428d610ff2)) (q (w 0x27d447a888d09c2 0x5dc62d8847105e 0x211c6b38d650bf6 0x7fc1eb894a82ef) (w 0x13145798d20868f 0x86403943d78c06 0x35c06d83c5009e 0x2c640ad82eb0bd2)))))))))) (q (w 0x192431e862d1392 0x4ac18786d90da2 0x34c468e861c809f 0x55c0bb82bb057e) (w 0x18746ad8d1c80e7 0x55c0bb82bb057e 0x2b7 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,747804643539490373091471999016),(14,770094),(17,60452784991338113027678348),(20,7342524800849396482188),(24,7969961822627082592394),(30,6494015102006911402119),(31,12618090910408166268950),(35,7822338328240803946633),(39,480499972275831630055824948176980984143888),(40,1835103),(57,7896044221049846505558),(65,544755279439118145865691332752),(71,1089990971155439762),(77,53199119357155448965939336),(87,9003105606938620518551),(88,9298023808193931911324),(89,8117414157133615882380),(99,873796744135131270),(100,8966135548799832473746),(102,8117409665079062012051),(105,116560246309013),(129,117659959230615),(130,1026919683100868776),(139,12885680192),(144,133605763907630),(147,15089733908563463725062),(166,119859250954395),(167,138552827412575),(171,117660227911766),(173,9335016373882610393174),(186,1292559484488859662),(187,117660630597718),(194,11585037196439035723823),(208,80273610948643),(213,118761685434503),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(218,14905419600110310195234),(219,873791246241448070),(220,873793445264703622),(221,873797843311214726),(223,76171514204266814009671880),(228,107214464712872),(235,1117015867454570701),(236,1914089222441812010),(238,1094498968963571890),(239,1094498968963571893),(240,8412728726839155589314),(243,118211594076295),(245,9187505493132019597506),(246,7084252354570109820987),(250,136905573990569),(252,4612203991215320580138),(254,2028404386284037923464322595741730),(258,2028392006581302911773276692037642),(259,10994736874783114616842),(261,12483657899),(262,11544125578),(264,11695686131284848214050),(295,15089887047994768236578),(296,1139516821147631786),(303,12886352016),(304,73450582456316567458594962),(309,139103321718941),(314,11289668611578937106450),(315,11289920813158069854226),(316,2312442300355490579888528234397714),(325,837769598330101906),(326,1089973376620331187),(327,1089971177462849682),(328,134704335896755),(338,9335169527061367455956),(359,12618090910408166268998),(363,75264635255001721230229656),(364,136352328237229),(368,16980476085),(370,7505387856700126030729720984199195),(388,11585118260682304167978),(390,38689574254271261716135983),(393,123617277192009961460531234),(394,123315045737123898500644930),(413,1139547610761994428),(419,32340979549718945017839630),(436,14794739153262386675778),(438,138555110088899),(446,17115838912022541379696567684838801414),(448,1468220762355195910),(449,252561531298705554139634548742),(454,117661167575174),(462,128107534688406),(466,1139544858761240749),(468,1486237360156401674),(469,32040223946946570214768650),(472,76473524235186243129000075),(474,119860459298954),(477,1630361895557636173),(481,284754017687187866719820685337),(491,309514329740868485288225529873),(499,14942313105852063039505),(502,38690238436163498361454640),(504,157236001693710),(506,8412728726838417309849),(509,12470404365078758055954),(510,12470512451469814947858),(511,1094493471136882835),(514,68916704768357243050016915),(520,981902380739747986),(521,1089988771796639890),(522,1089990970819895442),(523,1089990970954113170),(532,68917073748282960992985282),(535,623997044472097261801946415304),(540,9335174022963675021472),(551,136352328163480),(578,1013422079767216174),(584,851282596369686674),(585,1117015867454570648),(587,819754099772031030),(592,423368604898238478),(600,121509726740635),(616,2535600817310809674953263623241762),(621,2515266406971510306941989988876316),(626,9335079443522806939842),(627,8412710713539151020189),(632,8412728729037172129949),(636,9335079443521531822237),(656,68917073743771113484451993),(659,549957784193497929607120731413282958934050),(660,194621209362531),(661,194621209395299),(662,963855542610223238),(669,16711983320),(672,4722789854223926640666),(684,1121530462131003561),(685,136355079970966),(686,16644907176),(687,15638003880),(689,517286689427102108695301729244003095109658),(701,16913375436),(702,15906472108),(718,1026942225236975816),(724,1008908577555210283),(728,297140974714950986839901093940),(729,931043344366755122988932988980),(730,13724936103172250435636),(732,1121529913046376658),(733,1121529911972421813),(736,139104932790485),(738,1117027414004367540),(739,576527279065858113),(740,1135043461982617780),(764,76473561164692741804105885),(766,28992077918),(770,9187505493131147100320),(777,14351864145614343323654),(778,207269954773014),(779,14499438098204019736582),(780,14647012050793696149510),(781,14315123789751604543522),(782,963869287847886934),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,2535566150758210876561710335107098),(787,299613832073193869244570656790),(788,864791196027125912),(789,3514655),(790,3547451),(791,1121530462936432840),(792,75264635255000071962632344),(793,9335169527058145902764),(794,1052281678337774491418489511983),(796,3514649),(797,118211795402887),(798,3547421),(799,3383583),(803,869297543963680892),(804,3547423),(805,9187505493132220924098),(806,13651108587333000773682),(807,3187043),(808,4722888963654916227154),(809,120960977158283),(810,10884029409635961733186),(811,18136064235225958058344462),(813,8412728729038447247554),(816,3468199578132176617486),(818,3547439),(819,282280554095039643588122443794),(820,14757656497436332810258),(822,299613832073193869244503343121),(824,111063963197575),(827,3547447),(828,299612622852194824238651531278),(829,13872528070710125060121),(833,4612231017210527318076),(835,75264044999739154816917698),(837,80273610948709),(840,544992185666773039),(842,29319919527920163474604080),(843,3547457),(844,14647165200672710262850),(845,2028448957264014187361744988487686),(846,14942313105852063088706),(847,80273610948710),(848,1089951383434608754),(849,702641815480746012),(850,15052993570294320398402),(853,3187019),(854,1116972981198831736),(857,1094495120471548105),(860,2842967),(861,2596433184796368979650289248952342),(862,3514711),(864,2842945),(865,238047958712342),(867,3514715),(869,15052993577441682849858),(870,80273610948714),(873,316941969976585270539126980630),(874,3514721),(875,125903880405126),(877,227),(879,282281160255261575416230772770),(880,104575551798932480008347677),(881,8929061901821495361670),(882,3449191),(883,576527279669887064),(884,2089335797133173826439968242941962),(885,3383659),(886,2973999),(888,105560834596928),(890,136355885244595),(892,136355683123305),(894,4722911477805097689135),(895,3481963),(896,76473561110659443088392348),(897,3383667),(898,3416435),(899,3449203),(906,136355885326525),(909,309521583849251543470790049826),(910,15101296729),(912,113945981428164955405484061),(914,1441220604597854256),(915,1139516821147582617),(917,57128644878783260614418486),(918,157236001693722),(922,576512433712496688),(923,1491111),(924,1288079527045947421),(925,28186771550),(926,28455207006),(927,100065222598710),(928,1013429776550199434),(932,68725987041368),(933,1013428126947156118),(951,684627416971264024),(969,123709555318987),(970,114852675792881974466011165),(986,123157517303862),(987,15200693644017212915800),(989,819735405792378934),(991,837749804301860922),(993,1013430876867551383),(994,235851082842137),(995,102266595106962),(997,14315123807345938333762),(999,981864992377716826),(1001,1008905284121591904),(1003,282280554095039643588122443803),(1004,133605831188693),(1006,576527280542384222),(1008,824256598411174023),(1010,1121529362753708233),(1012,1288079527045980185),(1014,1135006073687965820),(1019,15089733922307694616582),(1022,4611978784841981575194),(1024,8412728726288393060509),(1074,13651113095330943262802),(1076,123708816752797),(1077,14020538893904737296444),(1079,557133773543498658208816439354),(1131,1094495120471548102),(1132,123154966773809),(1133,12886081585),(1134,1360113478899417105),(1135,3383655),(1136,2629919),(1137,1400645325454360590),(1138,136354475090016),(1139,1117015863091576921),(1140,684613670861021273),(1141,626466576952119163117052018711),(1142,157236270161942),(1143,157788509052976),(1144,103366643826715),(1145,3449209),(1147,3088753),(1148,38690090862199908333699086),(1149,8412692696941886718105),(1150,3383599),(1151,3088671),(1152,544983389170769934),(1153,38690090862204860700000344),(1154,1693419988130259032),(1155,119859250511899),(1156,2892063),(1157,27717009502),(1158,38690090808156164995727385),(1159,576527280542302296),(1160,23690477662),(1161,38690090808164963303604262),(1162,4464634540025912688710),(1163,3383611),(1164,9664512097),(1165,2028448957264014187371642338213922),(1166,3481959),(1167,38689869460746878073749542),(1168,576527279736995928),(1169,544999333499224152),(1170,14630510638),(1171,1441222253865304111),(1172,202863586721830),(1173,3023207),(1174,24764219486),(1175,11142297321521979711530),(1176,136349106503777),(1177,38689611192788807533772814),(1178,1094478076094898346),(1179,175930450911279),(1180,28723642462),(1181,19261292638),(1182,139104932503731),(1183,108205613165563492789141574),(1184,105562780737600),(1185,8412683683694915035271),(1186,157236270161934),(1187,584376614398814023617080320139),(1188,837748699420827695),(1189,11142315338119512449038),(1190,8965991420966902775942),(1191,869289846577012881),(1192,138555110105300),(1193,14020088512500382261301),(1194,1657391190573965353),(1195,4722911477805164986416),(1196,4612231012813084753968),(1197,166582320054286),(1198,133605831123122),(1199,9187505493130475733149),(1200,102266796662930),(1201,139104596893867),(1202,133605831155925),(1203,70375052943407),(1204,725165861937872960),(1205,8154325639884241059904),(1206,1139547611231568050),(1207,38689094508320955335622670),(1208,851266649557827642),(1209,13288718411),(1210,123708548317337),(1211,963850593868234838),(1212,3449143),(1213,3121473),(1214,3383643),(1215,38689205310399632647012378),(1216,9335065917326600863884),(1217,3416379),(1218,2580767),(1219,1134987379708313724),(1220,864771402066083904),(1221,14020088512500852416604),(1222,9335079445720152146073),(1223,9335079445721964413122),(1224,1139531664957218976),(1225,981904030141407378),(1226,139102919434394),(1227,139103322202272),(1228,3481903),(1229,1914056233065955342),(1230,31133345029214921566593038),(1231,1860013037537509390),(1232,107214867234971),(1233,1368198),(1234,14765744323),(1235,3383607),(1236,111829918476942290041921591),(1237,30226318708690562383929350),(1238,1878064824006098994),(1239,2810167),(1240,157783609884694),(1241,16980418780),(1242,3449175),(1243,2810143),(1244,157783609982998),(1245,9335079445720152416409),(1246,4722789847075960176654),(1247,38689426680315922522431502),(1248,120410282180750),(1249,1544761063621574670),(1250,76472970792326687528386754),(1251,9150593984536427307062),(1252,3416445),(1253,32039338462675541940060166),(1254,16980418748),(1255,133606032556210),(1256,16309330098),(1257,1139516821147631770),(1258,986407080079573139),(1259,7932924192900087103622),(1260,14430003350),(1261,136904298406033),(1262,1139547611231699122),(1263,1139544311555612853),(1264,3416411),(1265,247725469041106958),(1266,9335079445721628868802),(1267,1139547611231748312),(1268,16644571265),(1269,76472970819352134455672992),(1270,16644833409),(1271,9003105606939157643476),(1272,14362075182),(1273,15369683039),(1274,14631485535),(1275,120960977617035),(1276,14362894431),(1277,1089990963436904531),(1278,1134992872366907451),(1279,837755299443515453),(1280,1139544860908757171),(1281,1134992875118403645),(1282,136354072559711),(1283,1612355193964904486),(1284,136353804124255),(1285,4722789856971900239889),(1286,4722789847626051567654),(1287,1396179110363324454),(1288,1008869545362612320),(1289,222852179429249994760906686470),(1290,8744666513181148037259),(1291,1008926173768187931),(1292,16309330130),(1293,3468204084480583057422),(1294,70375052591118),(1295,869297544702107826),(1296,3481969),(1297,120960977551507),(1298,1135030266030686301),(1299,37783396492995787353686090),(1300,94905289007684416478355482),(1301,136351657074840),(1302,8264988119618695200826),(1303,1441222253865197585),(1304,7932847631706153353351),(1305,118761685803158),(1306,563013731270271036),(1307,981884780365078567),(1308,38552236809435220029373138482631295112),(1309,38690238458685343715180594),(1310,203963098349590),(1311,103366643761203),(1312,103366642786347),(1313,119861331779735),(1314,12550840474),(1315,38690238458685894813352028),(1316,8301998709604642725911),(1317,38688024574646132423393306),(1318,16616688732438838669006218255830958086),(1319,8929061901821495361679),(1320,2170465435547780508135207559380998),(1321,13872528070710057959509),(1322,118207567044679),(1323,68917073626653331433922705),(1324,503638508511097500995821946896978467684418),(1325,1630414672786972770),(1326,38688024574640084908064782),(1327,13651153631026661179442),(1328,13872528072909484089448),(1329,1139513522008572042),(1330,9298167940976341516444),(1331,12215189671),(1332,1116994970223206443),(1333,940909693458729988911014944828),(1334,106115020226720),(1335,139104597016669),(1336,8043483046404751335483),(1337,37782879880552540019073050),(1338,114852675792886373586575389),(1339,599229175598864247485581377675),(1340,1693419987257778264),(1341,792358097817877920942008238145),(1342,1020137855972980806358955425840),(1343,120410080493661),(1344,1089992620221554834),(1345,1008906378531954727),(1346,16643866729),(1347,1117027414004408500),(1348,14496825439),(1349,1008885487811026959),(1350,139102986403957),(1351,990912328639144083),(1352,139102986313901),(1353,1396146124410445865),(1354,227052842434582),(1355,3416427),(1356,139102986403949),(1357,262474119626695491017844785186),(1358,76473708765660331235451051),(1359,14698438810),(1360,76472675500278829288685715),(1361,139103322202328),(1362,8006792248282808721548),(1363,1139544860908855483),(1364,1711436585058926652),(1365,8412728725739308417174),(1366,8412710711340798935190),(1367,118761685852310),(1368,111225898257474144967196711),(1369,123709488177302),(1370,1896081971361931352),(1371,7084387452663326171179),(1372,100617260548230),(1373,13557358727),(1374,1094495120404332698),(1375,819735406262214710),(1376,68917073739274112135135426),(1377,601707171482019217629267410998),(1378,1103514961828012178),(1379,103366643761299),(1380,972895731106144403),(1381,70125667395848190443806784),(1382,74960522106096258303393944),(1383,9298280542513307254996),(1384,1139531665762648237),(1385,1094477526070509718),(1386,9150598488137598763160),(1387,1094477526070542490),(1388,869297544030929050),(1389,9335169527061367455961),(1390,990912329109119178),(1391,9335151503315935338700),(1392,1094495120471548054),(1393,123623216985055448723996682),(1394,1094498968963555482),(1395,1139544861244612796),(1396,118211594494102),(1397,819734300642893839),(1398,100065222246415),(1399,157236269916174),(1400,8154384215269987958920),(1402,38689205319407381657108502),(1403,120410617782426),(1404,157236001456153),(1405,1094498968359362743),(1406,2842911),(1407,123709823656081),(1408,4722929499351238295640),(1409,576514084926357592),(1410,4722789871818260496410),(1411,563003285842837578),(1412,1292566082363932698),(1413,3210003717241516040217),(1414,1121520016703504534),(1415,423368604898213902),(1416,175930249584669),(1417,846779546229637291),(1418,1630371791766306890),(1419,13355909257),(1420,1288081174434127894),(1421,14020102025498824892508),(1422,1099011914909311159),(1423,70375052623894),(1424,995365892903387224),(1425,27918336094),(1426,4929066279031579845472555744329754),(1427,4722929496601922355260),(1428,576512435457318934),(1429,4722929486155689426973),(1430,14765260895),(1431,1094498968963268755),(1432,4722929496601989464156),(1433,128107467563142),(1434,14161469587),(1435,123709554892945),(1436,21140340830),(1437,4722789853673566847002),(1438,4787213223945863495938016134922379),(1439,576512433041326102),(1440,4722789869067065245721),(1441,65893393987040003142942866),(1442,118761685926023),(1443,1094477526070411402),(1444,118211594469465),(1445,9187577552375861928136),(1446,136904298954967),(1447,4722789871266356936746),(1448,102816283836554),(1449,130307229155533),(1450,1612355193965133894),(1451,68916852301775236653883546),(1452,576512435188604942),(1453,170430141227058),(1454,73450582312183786861117594),(1455,1139547611231781084),(1456,1414180314733232170),(1457,14020102025498824892476),(1458,1558296054712582203),(1459,13651153627726985224245),(1460,9298276039463033012434),(1461,1089990971088363721),(1462,986403780672577675),(1463,4722789854223926706202),(1464,70375052943420),(1465,119311374540934),(1466,15100805209),(1467,38689094629935189986861085),(1468,15101239456),(1469,869297544366366874),(1470,118211057164423),(1471,76472970792326687394119834),(1472,13651113095330943262770),(1473,9664208945),(1474,14161502355),(1475,963849490866233359),(1476,13557153863),(1477,963872585308356635),(1478,123708816728209),(1479,123616539322239865447612450),(1480,70375052943408),(1481,8043645175991806656576),(1482,139104597278893),(1483,1396179110363324438),(1484,9335119967121279770802),(1485,9335043405927614472370),(1486,21475369007),(1487,1288079527045734425),(1488,423386197420032014),(1489,1139540462862344379),(1490,8929251051358054056050),(1491,1139531665762771132),(1492,1486237360156401707),(1493,846817485871376203669716557846),(1494,66499000329221324648669209),(1495,76171514204269013838307544),(1497,1139544860908806301),(1498,1139516821147566234),(1499,139104597278924),(1500,76473745596115677668245698),(1501,837768498281513018),(1502,157240565358647),(1503,118761684885527),(1504,1558314196654506013),(1505,133055739748507),(1506,9335169527061367193780),(1507,3039579),(1508,14351864157160289263626),(1509,544757697290793403921059741836),(1510,118211594018951),(1511,864790096045736000),(1512,123158188392512),(1513,1135043461848514738),(1514,8412728726838350250144),(1515,1288081174165667865),(1516,12550840490),(1517,8929206035155875692742),(1518,1139544311555875029),(1519,1139544311555596466),(1520,76473487157030168680571050),(1521,869298093987963025),(1522,995415378779332754),(1523,7564079388915934544008),(1524,139104596877450),(1525,15906472107),(1526,1139527816330961034),(1527,106390195055573523063570461),(1528,8929066404872709161106),(1529,68916704772860842610278535),(1530,9335115471767922434203),(1531,226507985788976),(1532,9298172442926029996188),(1533,8929215044004330766538),(1534,123705796304985),(1535,123709823656093),(1536,563001634830377008),(1537,846779546229678251),(1538,1666447872617250931),(1539,102264245854266),(1540,8929061901822569136274),(1541,76471679376098848704438396),(1542,9187505488733838868674),(1543,9187505488733100589209),(1544,1139544859902181549),(1545,9150287705671201398812),(1546,1139540462862344349),(1547,1139547609687875765),(1548,8929070911221921120426),(1549,9150566928848098377817),(1550,842273746773524627),(1551,85220741857302),(1552,8929070911221920907410),(1553,15101263965),(1554,1121520016703463627),(1555,130306826453197),(1556,1089939837421527146),(1557,9298248963432396005392),(1558,1094478076094898330),(1559,1441220608355999797),(1560,73146911988722732079726738),(1561,1089994819580379341),(1562,1139547611231781052),(1563,80274080784430),(1564,1089992070801309901),(1565,921139219441970303187357958226),(1566,4237315833064303522959802078134545244209348674),(1567,819718361281486902),(1568,1094493471136735379),(1569,83572548182040),(1570,139104597016748),(1571,139100838863020),(1572,7969961829223346929810),(1573,13577380165530235494448),(1574,13577348633185682464815),(1575,123709555220625),(1576,914332989407846546),(1577,1896078671618916402),(1578,990912328639144093),(1579,75264044968212307621019794),(1580,13355929156955920621615),(1582,9150422813659485626426),(1583,9150404799260976144438),(1584,470987519636492079525322432230593709695005),(1585,74959009283906837427200087),(1586,1008923974476701785),(1587,1117015863091470423),(1588,175928370536508),(1589,68010047211522038222766144),(1590,1117015867252736089),(1591,136354475212817),(1592,6752183951195412414550),(1593,16309174450),(1594,8412728719690920362137),(1595,918845935957803149),(1596,819740898048262171),(1597,123709756276893),(1598,68917073748269213271957657),(1599,16617053857906804222925970537476907014),(1600,563016481593081944),(1601,4722789856972705759261),(1602,9298276039463032750258),(1603,102265051635847),(1604,120406858768467),(1605,13208386729564038815782),(1606,109417084698887048829337642),(1607,138555109113961),(1608,1116991675178483832),(1609,846824135148410040490903928854),(1610,9298249001915302977622),(1611,1103500670391722134),(1612,846779546229465235),(1613,9335115474518849102011),(1614,9298276039463032807607),(1615,68917073748281861346967709),(1616,1135043461781430389),(1617,76171477310752275358351477),(1618,124806650757288),(1619,8412557571359201657000),(1620,9150566931049000927325),(1621,9150675031733708955702),(1622,8043694750228364476572),(1623,12618090910408166268953),(1624,9150548930945954291766),(1625,5111783788315420768683744057549000),(1626,1693423836756607079),(1627,1094498966211616915),(1628,1099011914909573335),(1629,1094495120471548039),(1630,990912328102273181),(1631,7121285483450149871763),(1632,842270998262898835),(1633,16980082869),(1634,76473708765672976156090523),(1635,103367622207080622914215958),(1636,111064164450439),(1637,9335169527058145902769),(1638,136904432951468),(1639,1139513522210095258),(1640,1094495120404078731),(1641,117657945497624),(1642,869295343597977624),(1643,119856968753176),(1644,810742502202212376),(1645,98967590600810),(1646,68915929865476964667949194),(1647,76171292622636806326075564),(1648,119857236893723),(1649,10552519480648845975566),(1650,1139544861982597307),(1651,117657945169943),(1652,837769589873303595),(1653,837755298705260571),(1654,963872585039691799),(1655,117659959230487),(1656,684577383084515351),(1657,3948013091778749390865),(1658,564555065922452710034360025104),(1659,1026919682631073894),(1660,98967590600806),(1661,1630433370859986986),(1662,1116992771199459367),(1663,8966144560948835467414),(1664,139103322177693),(1665,28455182430),(1666,170430141227046),(1667,7932973744041330139274),(1668,14942159963120948363279),(1669,1062225701984066208323351543830),(1670,584376614251204040031361687691),(1671,11142653108091565236238),(1672,12886352044),(1673,13356005718149585920047),(1674,7084324431411037716620),(1675,8965986917367544127627),(1676,1099011913835569335),(1677,972895731106341011),(1678,869298093786661009),(1679,1288081173628796945),(1680,10551960998558575222801),(1681,20771215915288153484462596383238602758),(1682,174245343079428345645767602044337928880162),(1683,576512433712496687),(1684,1139547607540342956),(1685,563008783870836778),(1686,282281160218219465731658104847),(1687,8966135553199758000274),(1688,7896075762190894997590),(1689,7896075757243361075286),(1690,767614100285683728870908674075),(1691,123709756547229),(1692,38689869460746878073782314),(1693,123709756735645),(1694,120409476538463),(1695,14020538924691062874172),(1696,123159664787542),(1697,963817602948653095),(1698,950361788171845811),(1699,56826044448500371395133588),(1700,74961665921305922442829940),(1701,139103321694361),(1702,9150688575524651630772),(1703,104575662488404121520398365),(1704,626472622208456088660347420852),(1705,139103053725791),(1706,1139547611231649980),(1707,38689869402176441069002778),(1708,206716307144807),(1709,9335016377732847435862),(1710,563001634830377007),(1713,116010960470195),(1716,1711489362825142332),(1717,123709823328401),(1718,1896085819988279400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8663d785a30f65 0x16421e2cb9310b1 0x8741a146d187e6 0x1cb21a1c2f705f6) (w 0xc6a47ac0ed1372 0x2244b742118422 0x26e60448a1c8637 0x1d12124c2490635)) (q (w 0x4b457a431b8112 0xfcc4d6864095e7 0x1a345174af595de 0x3466e4b939216) (w 0x106c26d4bb18392 0x27be2db89ee98b7 0x129a66ec1270d49 0x52a6afc6c7086e))) (q (q (w 0x20626b0c011001a 0x23463f4d6591ea 0x2bbc1fc84190772 0xe4c32484a70952) (w 0x2c8c2fe8b0313c2 0x1d9a1fcc12d098e 0x1a5c5174c7f8112 0x24e46af8b1e945f)) (q (w 0x359e0968d5f9606 0x10fa579c4c715e5 0x2c0c58f86bd093e 0x286445c449f9272) (w 0x2c1068ac69adf 0x2c4c17a4d71851e 0x2e9645c8ba49627 0x1d626b9c4ff1365)))) (q (q (q (w 0x52a6bac769098a 0x358417d4d7780ca 0x19245774d619762 0x357e09b8d5e9af3) (w 0x1e626bdc12b163d 0x98c5b74d679ace 0x14dc29985ce9afb 0x360628884a69aff)) (q (w 0x360e43f80ed102d 0x34126c2c6771a09 0xf8c3524d8792f2 0xee42544d898982) (w 0x362e2618b2313c2 0x5b26c6c2091a29 0x24404e4d8f80fe 0x140a54d9180ea))) (q (q (w 0x329c6674d938006 0x4146b04ccf801a 0x3656590816c9ac3 0x33d2189c3130629) (w 0x54218ac0070022 0x209a0a8c003000a 0xbf41174cf58e92 0x366609b880c9b2f)) (q (w 0x233219ec33d1b1d 0x238c1594a6994d2 0x349e3078d2691c7 0xab26c7c62b1289) (w 0xa0417b4d9b84c6 0x1c00886a29b3b 0x131444c4d9f801a 0x358c2cc4da1919e))))) (q (q (q (q (w 0x25c43cd4d638b2e 0x368e06082f692e3 0xaca6d2c08707b9 0x1a926d3c2f504c6) (w 0x2340b986211b16 0x7fc5a74da98116 0x2d3e13182851052 0xdf621f837d0881)) (q (w 0x1e6a5b0c1ff16c1 0xe9c2554dab898e 0x86c5d843a7826a 0x36be0e98c8a9b5b) (w 0x1d8a251c4a30b25 0x23326d8c83b1a42 0x20fa6d9c8c3196a 0x32926dac839196a))) (q (q (w 0x32426dbc3370666 0x31126dcc3370666 0x28a26ddc1c30666 0x23543d88dbd8256) (w 0x7fc32b4dbf907e 0x36c66d888988caf 0x359a6e0c3211a39 0x35458c4d679abe)) (q (w 0x1dfc59487749b87 0x117c06f849e9b8b 0x371e4dc8756893f 0x95c12c82bb1921) (w 0x1c3e74dc986ae 0x1ec26e5c011001a 0x20c26e6c89d15e6 0x371424f87a31af6)))) (q (q (q (w 0x1dfc2638d669af7 0x359e6bd80df0ed6 0x35ee44e8137107d 0x20fa6e2c8951b95) (w 0x2ec41284dcb88da 0x37464e68ca71b9f 0x1d3a18ac75f0629 0x11b446a475f8112)) (q (w 0x372c3ba4dd38f1e 0x375626a87b09b97 0x23526bac3e91ae9 0x2243a14dd59baa) (w 0x1d5a6ebc18115f2 0x42c0ac4d1f9a3e 0x223c5cf87b28217 0x32045d241598f1e))) (q (q (w 0x223464a85e69bb3 0x49457c4ddb911e 0x5b421880d09bbb 0x4c4691443182ce) (w 0x2c7c1f1808b011a 0xcd45f14d23943a 0xcd41988ba497c7 0x2c7c4da8baa9bbf)) (q (w 0x12fc5d64bab8e76 0x1eb45f18cda975b 0x37865d68b0297c7 0x378e19a83311b89) (w 0x1f3442f88931a45 0x378406f84c51062 0x379608289dc9a47 0x40400580b9168d)))))) (q (q (q (q (q (w 0x2c0c691889e9bcf 0x348e22f8de1093e 0x10fa6f0c45f1bc1 0x26d41df83e318b6) (w 0x1cec42f889302a6 0x378424f8d671606 0x117c0848d230bba 0xac569485f81be)) (q (w 0x287c36d8c8498b7 0x359e14282c31a47 0x248c44b4de990be 0x227c44d889d0b46) (w 0x37a41618de1093e 0x15e45f54de188be 0x2ed417b8ba3194e 0x2c7c5818125097e))) (q (q (w 0x217c6f08325139a 0x217e15f80df08be 0xc326f0c96516d1 0x22244878b030bbe) (w 0x223c417888d18da 0xb0c5e982630a1e 0x63403945df8db6 0x235c1ea84b480e7)) (q (w 0x37a620489650fb2 0x1b6c6f482c316d1 0x217c08485df0812 0x4dc236897e8bbf) (w 0x1fb45dd8c91098a 0xd546a3497f9b8a 0x35d42894d47866a 0x210409b889e9bd3)))) (q (q (q (w 0x24c623689309bd7 0x253a03bc077013d 0x1b6c5e9494f831a 0x37be16182b71bdb) (w 0x1d5c027894f0f41 0x31b426283d70a26 0x1f2442d882f0c3a 0x424287887f111e)) (q (w 0x8e41268758809f 0x18b41768173026e 0x24c46f443d78cca 0xf5e0ff83d69263) (w 0x24462ef89111261 0x4144bf83eb1431 0x2c5c1cf84529263 0x24403b497f8096))) (q (q (w 0x126203bc9d712fe 0x24c2298a31073e 0x95c03b838b0c76 0x37b414382b51262) (w 0x143c6f7804f1222 0xaec2ef885f0212 0x4dc3a7404f8586 0x60c0bf80890eb2)) (q (w 0x13e15f804e80ef 0x337a15ac3730931 0x1b6c64e45df8576 0x13e6b3804e9223) (w 0x24c63f68dd91921 0x23324bfc93b00ed 0x32044454b179b7e 0x3244236893099bf))))) (q (q (q (q (w 0x86426a8c8e9b7f 0x1cec479890f0baa 0x86448287aa9bb3 0x21040ff88ce9bd3) (w 0x144c6ec8dd49bdb 0x233453481f89bab 0x7e646a88d1118e 0x2cd460480350dc5)) (q (w 0x287e13d8a1e9bb3 0x1d9c48c8c2b1209 0x36fc4a78dd49bdf 0xb0c49c86d50576) (w 0x36fc1f48dee9b7f 0x13c161890b0e2e 0xf7c4d54dbf857e 0x15bc2b382350a96))) (q (q (w 0x287404688cd0a4a 0x2c8c54b88bb01aa 0x23326eac73b0dca 0x2ae413185930a4a) (w 0x114422983eb0716 0x234459187051baa 0xb0c6e98c6d11ce 0x115c02781090a1e)) (q (w 0x36fc236846b08ca 0x1c55c404f90be 0x12bc6c94dbf820a 0xe946224dd582c2) (w 0x1eac5798896874b 0x35266a4888c9bdf 0x3464889230d3d 0x253c4878dcc9be3)))) (q (q (q (w 0x3f40ee897f1be2 0x2cd42d0853f1a92 0xadc36d859f0b32 0x35415d82c3057e) (w 0x352642f81090a1e 0x114422a83970931 0xdbc1da8aba9be3 0xc1c580310932)) (q (w 0x221c373888c8063 0xae40188ab88933 0xf5c603403193b2 0x25fc2898db10db2) (w 0x17cc4a784bf1276 0x35ca1ebc339188a 0x1c0419b810506ea 0xc4131829107ae))) (q (q (w 0x12645ee8df10812 0xaec16182bf0db6 0x217c084850f1a92 0x1a643424375809e) (w 0x129c149831d0986 0x27845b082eb1a9e 0x4dc47686411306 0x167c1078c1b07d6)) (q (w 0x29a44668c9103ba 0x31b46e588791176 0x277c16182bf056e 0xd1428780d50db6) (w 0xa4460843d78bba 0xe14204803106f2 0x3244229845117ba 0x31b445e887b1b72))))))) (q (q (q (q (q (q (w 0x1b6c4ef82c3057e 0x1194235846d07ae 0x424287837508ae 0x133c4d54031809e) (w 0x151c2a287a103aa 0x31643ab858100e6 0x2a5c37283e907be 0x1cec581852507c6)) (q (w 0x221c41788891646 0x1fda039c8831116 0x35458f8a1d011a 0x1c4461d83eb08a2) (w 0x15ac1de869d0d4a 0x149454b870518b2 0x22ec53488cd1646 0x239c46888790fce))) (q (q (w 0x28e21bacc6d1b96 0x265425c844b088e 0x2c7c08781250072 0x269449c863901aa) (w 0x2a1c64b85c48073 0x36fc19b85f307af 0x5aa01cc9b30072 0x1b9c6f74685831a)) (q (w 0xce434246999b9a 0x25fc09280c50d32 0x24e431c8b1f021a 0x1ea2062cb03097e) (w 0x35fc3ea886707f2 0x36e46df8ba51b8a 0xf5c5378339066e 0x12fc01c80c501aa)))) (q (q (q (w 0x1cc4858b030e2e 0xb0c15f855d0576 0x11ac23683748073 0xb0c01c845708ca) (w 0x217c084850f0062 0x6b2018c04f0bba 0xe65d183571baa 0x88410d8365166a)) (q (w 0x1ac36d820d15f6 0x1ce142893505ee 0x3160278031064a 0x4361eb8aad0be5) (w 0x2ed415b8cc508a1 0x2f14636822105ea 0x43424c43758c66 0xbd45da82b7198a))) (q (q (w 0x18cc5e285790442 0xc944e68a1f0586 0x287c161837487af 0xc9406283d708ae) (w 0x143c42f804f0062 0x30401c40318212 0x2bec17b821b0442 0xc941428d17126a)) (q (w 0x22412683468073 0x3161868bba809f 0x347a1bac22704b9 0x4b441843d79716) (w 0x2ce458b44998f32 0x1a662b78c288d0b 0x231446185a316c5 0x253c62147019192))))) (q (q (q (q (w 0xb0415f82bb19b2 0x342433547f78062 0xc1c0c0827710bf 0x2cec2a0862b0152) (w 0x1e240ff8b1f1272 0x1de43b682a90b16 0x1dd43fb876b0256 0x1ba450648bb8062)) (q (w 0x34240da82470f0e 0x60405482690116 0x24e40ff862b1676 0x22ec3c58789163e) (w 0xaec15f8cd9041e 0x1de43ba876b0256 0x1fdc01887830eda 0x23b43d147f78582))) (q (q (w 0xc466a48bb9632 0x25fe2b78b309277 0x174249dc2c11275 0x3204485871711d2) (w 0x1fdc488878b0b46 0xc43c7893b0b96 0x82409f8ad891d3 0x23a616088e89223)) (q (w 0x367a49dc95b0471 0x1b6c01c495b8f52 0x1b9a51cc77b0073 0x1dbc0f3878718da) (w 0x2b1c15b8cc5028e 0x8843bf82f5176a 0x28e43c58bc507f2 0xfa43a1894f0ed6)))) (q (q (q (w 0x1e0c3b687790f1a 0xb0416182bf19b2 0x143c47483250576 0x1da2018c7f70062) (w 0x117c3d0476f87d2 0x11b462147f78ed6 0x1a7c37386ac91d3 0xf1e1e384b09473)) (q (w 0x353a258c2a11985 0x141c58c4a6f8a0a 0xe9e28583a68a0f 0x2d7259cc0bb1931) (w 0x180c53a4b5d84f6 0x2d8e3038c4a94eb 0x81256fc4ef15bd 0x6a42684205834a))) (q (q (w 0x2e862868ba089a3 0x7f252bc18714ad 0x2a7c5ab41fd834e 0x1bf630786fc96af) (w 0x2bca526c1a71499 0x141435d4af38a0a 0x304608b8c608d77 0xfe21bec50906f9)) (q (w 0x16f456f43f98a0a 0x134629b84d08a0b 0x2e42284c50b1a41 0x142c5a745bd8c16) (w 0x21d4167885a95bf 0x8845d84b4f86b2 0x30a60828dce9723 0x310e444824d1295)))))) (q (q (q (q (q (w 0x2ab2625c21b0419 0x15bc4534c619786 0x32664728920992f 0x23404583f70705) (w 0x15540c1843f0882 0x1e0449185cf01be 0x1f44455886318ce 0x17f4324890b0e2e)) (q (w 0x22a21c1c73b136a 0x2c0601888ad1602 0x22ac58082c118d9 0x25a43d24b018062) (w 0x319e06f812b0f02 0x1e3a13ac31904e9 0x30ac2d1808916b2 0x375c0aa898a9987))) (q (q (w 0x323c6f488c30e02 0x2d660448b5899ab 0x179268bc7450ed6 0x5562b7898b02aa) (w 0x330c2e7892319a9 0x17f438b87290c92 0x2d643c54cd59216 0x335666a8d218eca)) (q (w 0x335666a8cdf111d 0x1d9c3c68b591119 0x317266accd516b3 0x494095826305f6) (w 0x8e46eb859103ee 0x26643248707086e 0x1cf42fe873b143a 0x1d0c2d18089049a)))) (q (q (q (w 0x11843b5878b0f1e 0xf8466e8d1e99bf 0x17f46e3864901b6 0x1e843ab846708de) (w 0x1df43e4888310b6 0x33565ac8cd519be 0x337c6908cc3121d 0x164413a8dda99bb)) (q (w 0x1a9433583fb09b2 0x4ac093861f0d6e 0x11bc68f8aef0252 0x18ac394870708ce) (w 0x1cec64080db01ae 0x22450e89391216 0x32543d0888b0eae 0x223c3e4888310b6))) (q (q (w 0x2d641548cdd0efa 0x2c040c88199032e 0x9d60a18b7a8253 0x34641fdc71505ed) (w 0x2eac41983eb050a 0x49450b812b087e 0x1e9449c8b1f0d7a 0x2240c6875a8d6f)) (q (w 0x1e0406f8a1d0d6e 0xc4094888118da 0xa141fd4cdd8582 0x1d643a78d191756) (w 0x60c21f808907d6 0xfee49c86bd0c56 0x33b4142835105ed 0x1d9c23087429757))))) (q (q (q (q (w 0x2eac0c183fb0112 0x375c092812d0256 0x65c49c8d170c56 0x4a466e81910332) (w 0x18ac6b383d687f7 0x64409483fb1272 0x1e02094ccdd0332 0xfee50e80df0582)) (q (w 0x287c5da8beb1789 0x4944198995064a 0x37c57c812b1926 0x63463687810f4a) (w 0xfec044875b0326 0x220449c862b0d7a 0xafc5c843fb8062 0xc945e289cd176a))) (q (q (w 0xc942708d509757 0x375c68f4c93943e 0x2eac09289390c56 0xfec0cb8199143e) (w 0x26e43a74cdd8252 0x375c68b812b19da 0xf5e49c862b07ae 0x6440cc819719ba)) (q (w 0x6021fdc12907f6 0x24e43158a1d18ce 0x174c47f8af89373 0x16841608c6d0f02) (w 0xbdc0358be9024a 0x22ac1928285126a 0x37c35b48ff9102 0x64c0c68c6d0f02)))) (q (q (q (w 0x20cc4dc80890eb6 0x4a41fd834511fe 0xe235bc0311102 0x2e8c270814b0026) (w 0xbdc035820d0442 0xe61928285126a 0x6440cc819707ae 0xb0c09483fb0d6e)) (q (w 0xf5e06f8b188253 0x1d8a1fdc3650b2d 0x2d8a35bc1ff049a 0x125247fc56f125a) (w 0x2fe424ac51f16f2 0x1a0c5fe8c80925b 0x1e8426586829373 0x223c446887f1a62))) (q (q (w 0x132c3cc4bf985fa 0xfcc5bb4bfd9062 0x2dde44e8ca9107e 0x1874633c461121d) (w 0x337666c8ca31922 0x26e251ccc631471 0x2ddc46a4c6385fa 0x342c49c4b778f62)) (q (w 0x2204636878101be 0x32fe1418cbe99bf 0x33b64908c81191d 0x342e6408af90f1d) (w 0x32546858af90f15 0x32fc2188125121e 0x14745bc84570a02 0x18ac15d8ad50a3e)))))))) (q (q (q (q (q (q (q (w 0x56444f44319272 0x86c2188b5882b3 0xd5c15f825d044a 0x10c6094803119be) (w 0x18745bcc0df198d 0x37145d28cd91922 0x1cec4da843104ae 0x4a415d82bf06ae)) (q (w 0x222c5cf87ae8863 0x2e7c4ad4cbf8f16 0xafc6e28cd90c3a 0x18ac1908323063e) (w 0x2bba218c9390862 0x227c3d98d0b8112 0x342c3d74d178ed2 0x10c268fc7651136))) (q (q (w 0x2dd464044318582 0x21043f4889e9a43 0x21fa698cd210f1e 0x14263ab882f0a12) (w 0x1e2c41e87e91135 0x95c5ac85091a62 0xd5c15f82bb19ba 0xc466f84310252)) (q (w 0x3372284c9390c56 0xcc419a87e9857e 0x336266ec50919aa 0x24b41988de316f2) (w 0x562496c73b136a 0x18ac496894f1372 0x32420acc2fd1272 0x5645bb8331066a)))) (q (q (q (w 0x377c65f415997f2 0x337415f81591136 0x4a449c862b0a12 0xb040188cdf0862) (w 0x2b640a18cd482b3 0xd5c15f825d0436 0x335212ec1590252 0x187212ec25d0646)) (q (w 0x95c4988cd908c2 0x10c615f83570576 0x187434184611759 0xc8418f8cd90fda) (w 0x142615f843105fa 0x3724190831f1921 0x4a412e82bf0a12 0xfac62a425d82b2))) (q (q (w 0x22466a890109c6 0x2344445878b0eca 0xc8418f8ba48a13 0x234428482bf0862) (w 0x2c040ac812904ba 0x168c1c1425d8582 0xc44558881115a 0x1e3c661867a8707)) (q (w 0x242c38b8d21111e 0x1426094838316b2 0x37c1988b190f65 0x223c3c788410fda) (w 0x24e4315822318c6 0x21041eb87b29203 0x26e44a7888f0f1e 0xbf44808a6d0fd2))))) (q (q (q (q (w 0xe0c49c862b0862 0x4a428482bf04ba 0x253c1988c908707 0x372406f8b190f62) (w 0xe0c446878d107e 0x18ac0948509057e 0x1eba198c25d1272 0x20f406f8b1918f6)) (q (w 0xcc4454878b1116 0x18ac0ac81290062 0x31d20acc25d1272 0x56212ecd6b09be) (w 0x338a0acc2c30582 0x146a198c9390c56 0xe921c1c4e115b6 0xf5e28e84ef0b8a))) (q (q (w 0x56415d8ccb06ad 0x69434d44318252 0x3842a084c900b6 0x2d3c37084ab01b2) (w 0x11841f98cc7025e 0x2c8c4f0873b136a 0x37142be838281b3 0x14cc2aa85a501b2)) (q (w 0x2b542308921121e 0x2e9466c8bbb12b6 0xce46dc8d5b0fa6 0x10c417e8325066e) (w 0xaec01882bf0582 0x366161812902b2 0xa1449a821b0bbd 0x22ac6368c9881c3)))) (q (q (q (w 0xee41af865482b3 0x7fc68985690036 0x16b466d801b8ade 0x14cc2ab854f0aaa) (w 0x248448789990dfe 0x33645dd84611a06 0xaa43f68c910c3a 0x246a1c1c2c10576)) (q (w 0x16b42ab855507c2 0x1d3c33d85d50b5e 0x20d441587bd18ba 0x20bc3ba883f1082) (w 0x6a218c90b0e2e 0x155c2a785550b5a 0x24844878d7f191e 0x2c8c54b890b0e2e))) (q (q (w 0x2dd4264c73d1332 0x15bc5588d128a13 0x283428488d5118e 0x2a5c48586f703fe) (w 0x118437345099646 0x23343c488c30a37 0x15bc5b145098a12 0x223c44688871112)) (q (w 0x142648586f70a12 0x25544a985310dbd 0x142232ac56f1a26 0x83c12b84310552) (w 0x3840ac823f0706 0xafc09483570582 0xd3c070c03101b2 0xa1419085de8863)))))) (q (q (q (q (q (w 0x20fc4ac88388bbf 0x20bc62e883b1082 0x36407085df0582 0x6d41dd869c8dbf) (w 0x16bc2d684d11552 0x2c8c4878729152e 0x24842a785551216 0x317410786df048e)) (q (w 0x20ac3de8bbb1076 0x20bc41f8841106a 0xb0415f8a6d05fa 0x38409484310bbe) (w 0x31944ac43bb81b2 0x142445288ab114e 0x1e3c58587b289a3 0x1342284c88f1bda))) (q (q (w 0xcd428480310552 0x177c1dd82bf0706 0x38417e82c101b2 0x146c32a43838252) (w 0x1d5c3a387430ec6 0x2a5c48587290dee 0x14c433344d19646 0xbac6898953015a)) (q (w 0x14262b7830d03fe 0x1c6c34e84d90f29 0x16b449081b50aaa 0x1e2433d84610b5e) (w 0x1f7c43888b317c6 0x1c5c26885091112 0x2a5c4c1890b0e52 0xcd434244d19646)))) (q (q (q (w 0x13662ef82bf1922 0xc3417582950fad 0x233c6f6878f0cf6 0x136426888bf111e) (w 0xaa412682470486 0xafc53682fd0b16 0x260c48587170582 0x38409485df1646)) (q (w 0x10c41dd838301b2 0x147c552802281c3 0x37421c1c2290047 0xc9449a83570436) (w 0x319c3ba43bb8576 0xe942d0882f107e 0x36415f83bb06ae 0x10c609480e10582))) (q (q (w 0x1c00680111471 0x243c63f40118c3a 0x36cc4a5851f08ae 0x242c39e87171332) (w 0x168411f801104ae 0xd5c0ac83a50a7e 0xb0401882bb057e 0x46218812901c2)) (q (w 0x98c2cc87150a39 0x2eec3e98cdb061a 0x4417e83371b6e 0xaec01882bf0776) (w 0x4606c80e10252 0x3665b188f71209 0x19a2070c283035d 0x33b437c41298002))))) (q (q (q (q (w 0x168c3c741599242 0x10c60958af8861b 0x1346464830f0e01 0x1e6226cc0110039) (w 0x153c0c685d50e42 0x21044198839180e 0x6343d54509907e 0x23244528b2b1232)) (q (w 0x272417e886a8a37 0x175411f871906ae 0x23222aac54f12b2 0x23fc45345df8dce) (w 0x199e45288ab115a 0x199c1aa8b7502b1 0x2272334c23f0062 0x2bbc28e851f0852))) (q (q (w 0x1d9c49c80890c56 0x22f443d87b11b92 0xc4333834f0cd2 0x10a626c8355047e) (w 0x168c2c48d6d0df5 0x201c402854f0ade 0x19a6404880b1006 0x22f443d886906f1)) (q (w 0x115c238847702b2 0xc421486670a3e 0x136411f83550cd2 0x168c47287dc8853) (w 0x19ee4548667915a 0x1eac04481550301 0x153c2e688c30ec2 0x1a642e841558df2)))) (q (q (q (w 0x1c5c37b81550b12 0x24e4315890b0e52 0x151c01089aa82ab 0x11bc23383e116aa) (w 0x1e3c64787690a4a 0x234c45f88cf1192 0x8639d86e502aa 0x9343b08c2b1969)) (q (w 0x242c0ac87170042 0x10cc33d81910332 0x1ac41d440218062 0xf8410081d5024e) (w 0x8ec0c08aef162a 0x2a5c4cc862b0472 0x1cf449c824d0112 0x14943d887671646))) (q (q (w 0x231c46681910332 0x22ac3f3887911aa 0xc426c802111a2 0x336c6518b268043) (w 0xbf419082bf0fda 0x10a40108a6d06ae 0x199c4554021803a 0xa1469141559152)) (q (w 0x173612687608853 0x8616084290041 0x1eaa28dc8e70a35 0xe02268c83909a2) (w 0x126c1d446678d52 0x15c40e7891a8cf7 0x1a660c8851e8d0b 0x64469f830f0431))))))) (q (q (q (q (q (q (w 0x20f423681550a3e 0x1ca42d1878b1196 0x1c5c2e8815908ae 0x370c22946a99216) (w 0x2d5434c837b0432 0x21046e9852502aa 0x174435488d3119e 0x192416084d90a9e)) (q (w 0x1b9448587170bfa 0x840ac84570e76 0x239c34c84d082ab 0x55422b890b0e52) (w 0x556160802102b2 0x8663b3819118dd 0x556010815503f1 0x17a42d08cb917f9))) (q (q (w 0xfa445341f98bca 0x168465c44d18ec6 0x132c2f288970d33 0x22b2354c30f0f2a) (w 0x115c28f86df992e 0x242c37b86e716c6 0x119c0d9801a8e43 0x1e1c264865508de)) (q (w 0x22bc46488391186 0x1ca454b87210fb6 0x242c59186650dee 0xaa400e80310bfa) (w 0xb040aa858b0042 0x142200dc355047e 0x11420d9c8331b96 0x20c45e083eb015e)))) (q (q (q (w 0x23cc2e885a11972 0x115c37b86fb12fa 0x15bc2a7895916c6 0x16b426b85e2815f) (w 0x6d41f083e68993 0x20ac41a831907c3 0x7e405782530f7a 0x6443a787990992)) (q (w 0xb042b781b30332 0xafc15d8bbb041e 0xbf419a81f8815f 0x1b6c26c80af06ae) (w 0x2eec2b7801b02aa 0x2be01082bf0576 0x6643a7825307c1 0x115c23688330a3e))) (q (q (w 0x17442ea85ad0b5e 0x1cbc51088f30b12 0x1dd410780af0e62 0x20d441587bd1776) (w 0xafc16082bb0042 0x1e92057c56f0a9e 0x2644a241b39826 0x23a4448875b03f3)) (q (w 0x1e540d94253831a 0x1d120d9c253144a 0x64418787a303f2 0x15bc0d98d3f0332) (w 0xcd43e941b388ae 0xbf45548a250a22 0x32e40d983570a3e 0x115c2c485d10b42))))) (q (q (q (q (w 0x288432487170e52 0x340c2fe890b0dce 0x1b6c26c856f015e 0xafc16082bb02aa) (w 0x42a057c54f0036 0x4dc45d830f0996 0x147c44c81910f5a 0x174445385a11972)) (q (w 0x18f438b845708da 0x17f448586e70c92 0x1364057883b0f12 0xb040aa80210db6) (w 0x345c40540af8a9e 0x32e428f81990322 0x374c2e888ad0b42 0x1b9c324871708ae))) (q (q (w 0x153c05785fd1216 0xb040aa86db09b2 0x42e0c8851a815f 0x42c1ab833519ed) (w 0x242c39486a90f56 0x22c441c88c30ade 0x1b6c26c80af1192 0xb0415d81550042)) (q (w 0x32a200dc01b057e 0xc3c3ca85e50d32 0x253c10c40af8f62 0x42e15d82bf1922) (w 0x29a468985431419 0xd5c11f8589003a 0xafc64883350216 0x1bfc39480af0576)))) (q (q (q (w 0x1364681890b1442 0x2354466856f107e 0x1b6c0aa801b118e 0x36f4465401b8042) (w 0x1d3a010c7af107a 0x2be41887991a16 0x94415b8cc50219 0x2f140de85791722)) (q (w 0x273450f8bab0c66 0x2d8c44e410b864a 0x42c26c410d912e 0x6c19280730036) (w 0x252c12b8a8a80e7 0x8fc41987d3114e 0xd3c2fe866507ae 0x6c1aa82bb057e))) (q (q (w 0x556039801d0062 0x31642a385a70d09 0x14942e8846708de 0x229c10788e50dce) (w 0x228443187d10f02 0x1f4c45488a51156 0x23cc5918a971066 0x26aa0d9c73b0dca)) (q (w 0x11bc06d85350ae2 0x2c6462c8b5508ce 0x2e944ad85250dce 0x336c67c8c9119b2) (w 0x2a5c49c862b1776 0x36e39d86e51646 0x2a1c2e284ef0a2d 0x2f6c1b0898e83f3)))))) (q (q (q (q (q (w 0x1454277821996d6 0x7140fc8ae70be6 0xafc0d9819101b6 0xc400d82bb0582) (w 0x1cc00e80110866 0xafc06d41b386a2 0xaec19c83370582 0x6c0aa81b306ae)) (q (w 0x1cc00e80110866 0x5563e184b481b7 0x1664448826316c1 0x23cc2e885a11972) (w 0x23942fe873b0c5a 0x1b6c41988ab114e 0x714559898e8367 0x31142f98365056e))) (q (q (w 0x3382129c5970b32 0x2764559812516fe 0x98c15b859505da 0x1d4c42f43d78a7e) (w 0x69c054829304ee 0x22ec2a082ed0112 0xf5c0ee8ce119c6 0x23cc6da8db303fe)) (q (w 0x17f439d862b0c5a 0x1b6c2c582a91272 0x1f41e943d78b42 0x263c4eb83d50af2) (w 0x2acc0f384551556 0xa1c2ca810513b2 0x94a03ec53f056e 0x6cc0c8819907ae)))) (q (q (q (w 0x7400880310db6 0xd4400d80db00e6 0xd944f5851e87af 0xf8629f807d0b3e) (w 0xcdc13180c519b5 0xf84129859905fa 0xc436d82bf0366 0x36c039801d0022)) (q (w 0x4600d83d70576 0x16842fa856d01b1 0x332c15f83ba8037 0xc615d832506ae) (w 0x812039c3371a39 0x159c02d829303c6 0x289c2f2858f0a8e 0x19a4402856f0a4a))) (q (q (w 0x1bac46f854f0ffe 0x1c644e487170e06 0x201c2d18803120a 0x153c530405b9012) (w 0x239c6e987170f16 0x3160ac890b08da 0x3ec2cd842b1be1 0x36e2068c41050e)) (q (w 0x26220d9c0fb13a9 0x3120f1c69f0d22 0x2d7464240c58a1e 0x2b4a102c2850db6) (w 0x3146f383bb9346 0x301c600894087af 0x21221f0c76f11b6 0x177c3a488311aba))))) (q (q (q (q (w 0x119e59084ba87cf 0x441f3846f8766 0xf5c00e850f18da 0x67401483dc8993) (w 0x31b41f083e70282 0x17c032801d0a1e 0x441eb84c900da 0xa1c2078c7287c3)) (q (w 0x741f383e103c6 0x31b406283d70022 0x3ec55c43d78a1e 0x307c10243e18506) (w 0x3141428ab901aa 0x12d403681e28993 0x12fc20480db0972 0x143c0088b0307ce))) (q (q (w 0x132400e83d7018a 0x3004617824e818b 0x242c34683df0d4a 0x1e0c3b687790eee) (w 0x118c2348dcb1ba6 0x4426480c508da 0x36e4d18c1c818b 0x301455c424f81e2)) (q (w 0x211c2d180f908a2 0x115c5ce885910aa 0x242c346801d08ba 0x3140088b230e0a) (w 0x6c464e415982b2 0x51c36d8d2e87af 0x3e41eb820507cf 0x56414283bb049e)))) (q (q (q (w 0x1b9c4284205818a 0x1784626883887af 0x2c0c37b85df1aba 0x441eb890b1a4e) (w 0x2d5a1ebc205003a 0x4e430944c98282 0x281c25387cb03aa 0x24e448e86c707be)) (q (w 0x2124681804d098a 0x214442c88291312 0x259c421884d0f82 0x31042348463003a) (w 0x1024229837b07d6 0x11740bb80f908a2 0x8140ac83d708ae 0x29da062c011018a))) (q (q (w 0x12ea0acc8490766 0x1bc58e8d2f0bda 0x75617b82fb0db6 0x81617c832d199d) (w 0x21540ac84c70d75 0xa140ea4159908e 0xf5e037846683ab 0x12f4233c44b07b9)) (q (w 0x212226bc0910766 0x4fc0a3879b15e6 0x1ddc23686e689b3 0xfe4424450990a2) (w 0x4fc0a3851b8f36 0x61c03a8d948b5b 0x5642d7c79b065e 0x3c44c484d903aa))))))))) (q (q (q (q (q (q (q (q (w 0x16ba078c0d501f2 0x1f04426884307f2 0xf5c162820482b3 0x213c4c481591092) (w 0x93c42a83e90ea2 0xfa43a880f10776 0x210c2d64159803a 0x146a0eac7c1109a)) (q (w 0x7544c481450276 0x3c41dd885502b2 0x213442183e90ea2 0x333a078c01d0f82) (w 0xb140acc2050412 0x26241dd885503aa 0x1174423824f01f2 0x1424427801d01e2))) (q (q (w 0x1d82078c0c50022 0x17da0eac6911416 0x12fc17e8c4d0ada 0x2c0c39a86f70b42) (w 0x816125890b1246 0x3c607889670039 0x93e1c2899506f1 0xa0c0d643d78802)) (q (w 0x1bf226cc2f905ee 0xa0c53145098ada 0x16b623788488a37 0x1d4459484d71091) (w 0x16be06a882907d2 0x177e41c8b29112d 0x1a446e58b291835 0x135c0ea45e18bbe)))) (q (q (q (w 0x75426b88e883ab 0x4408085af0bc2 0x35400580f1003a 0x20a459485ac83ab) (w 0x8142ef44d788ba 0x12fc36945ad88ba 0xecc25e84bb07d6 0x5dc22e84d70b5a)) (q (w 0x4406a81d501f2 0x756078801d018a 0x35c28986211b11 0xcf468a44d788da) (w 0x131c3cd818700ea 0x2cea2d6c513097e 0x36a450380a9046a 0x117423184691356))) (q (q (w 0x23426b87770b5a 0x1b943a88945010e 0xfa46c586cf0c56 0x2ca448589390e76) (w 0x21444148849026e 0x74421884d0f82 0x740088967009a 0x114a2d6c0c501e2)) (q (w 0x11740bb845107ae 0x213c23783d788ae 0x10246ec446f801e 0x11740bb845108a6) (w 0x81600e820508ae 0x12fc27689ff0d29 0x22c41eb824b0ca6 0x7542d6846f040a))))) (q (q (q (q (w 0x3c400e80c50022 0x36246af40c5801e 0x1884000863701de 0x2514046808b09ae) (w 0x24e46c586cf0c56 0x3be09b8b291216 0x5dc3bb80f913a9 0x1b9c22b845d08da)) (q (w 0x7415480ef1092 0x20a43e0884d1086 0x21440088989014e 0x259c06280f10022) (w 0x102437140a7803a 0x11441f58d811092 0x11b40bb877701f2 0x1b1c373845708ba))) (q (q (w 0x49400588511272 0x11742288176818b 0x2e406086e708ae 0x259c42880c51312) (w 0x3c400e8011014e 0x3160c38166814f 0x12e2077cdab1091 0x11404e40f189da)) (q (w 0x444b3885683ab 0x2cba053c0a71012 0xfcc3264205850e 0x215448f885287af) (w 0x2cd42cf446f90a2 0x1a3453d44d7850e 0x2c53b45ad9216 0x2a7c26c82f900de)))) (q (q (q (w 0x16be14f8a0089b3 0x177e42c84d50f35 0x12da2f0c0bf196d 0x12cc55d45ed875a) (w 0x17de36d859f0572 0x5da31bc5fb1495 0x321c69e863d8a1a 0xac01983dc8c9b)) (q (w 0xa1457d85f70966 0x18d22fbc64d0db6 0x1a3c34989c914d6 0x17ec18b856f0696) (w 0x354c28b434b8496 0xd2a334c0510cab 0x1e84444888b0a4a 0x45a342c50d110e))) (q (q (w 0x19a40a786850586 0x27c42fb8c3303d6 0x24326814313e6 0x12bc5a645f780a2) (w 0x17dc07e847908a2 0x19364fa85f780a2 0x5445698bc31699 0x11e42288453006a)) (q (w 0x1442fb864d01fa 0x17de286888882a3 0x12ea326c3ad03d5 0x1e82343c0510d0e) (w 0x14345c5882f14e6 0x138c34cc14f0d2b 0x1a1c354c4bf09c2 0x1a1e4f980510012)))))) (q (q (q (q (q (w 0xb0c08b8d3b0d09 0x54434385f68da7 0x1b4c4f8468793e2 0x1444f981eb029e) (w 0x1bee28b80508dd7 0x7ac33486d3029d 0x27cc4f88b471866 0x14400480030d0e)) (q (w 0xe24560415182a2 0x1144229853b0802 0x240a880fd08f2 0x6aa0a8c9f500a2) (w 0x5441c4c0fd08f2 0x6c2f9415180a2 0x354c54c8b628037 0x23f417e888f0dee))) (q (q (w 0x93462183470c4a 0xd1e09585f70112 0x2bfc0ad84bf0d31 0x1e841a387570332) (w 0x34f42868887105e 0x17dc4f881511412 0x9aa0adc0510c7a 0x324c028426b8322)) (q (w 0x10a469e8038868f 0xe60ad805102a2 0x149431a871f0ba1 0x221c445856f0a9e) (w 0xd1c286814f192a 0x28242fd89f10072 0xe60ad85f702a2 0x19540adc4570d21)))) (q (q (q (w 0x544504811713e2 0x15bc37e434780a2 0x221c1a3814f0853 0x17dc0a88a090a1a) (w 0xe64f88039022e 0xe407e840903cd 0xeb452783dc868f 0xe2c31d83790c7b)) (q (w 0x3f400480051566 0x14427089b30072 0x18d438f4655868e 0x153c48285250ade) (w 0x22d445c88c11942 0x78424288bd1162 0x121622b80510bf6 0x54400480050c7a))) (q (q (w 0x114c0288ab3068e 0x18d601c80fd0716 0x2d14229840117e5 0x18f6004805103c2) (w 0x66a31ac6550c69 0x12ec0a18b7d0216 0x2d4c1e4847b0a3a 0x26cc31e8373054a)) (q (w 0x3f40a8805109c2 0x18f631a83470072 0x8e446985610b25 0x153c2fd895912ae) (w 0x1c5c38187230cca 0x30ac5c0456194f2 0x1c0c2b0824d0eca 0x233a2b0ca790e2e))))) (q (q (q (q (w 0x1c0c2b088cb14be 0x202a2b0ca790e2e 0x232202dc5fb00b6 0x17ec2b088c51476) (w 0x80406b8a128ac3 0x1bfc11c817b162a 0x1c3438486650c92 0x1e3412685250b26)) (q (w 0x231c46a88cd11a2 0x15843f388790ece 0x21c15c826300b6 0x2df41ee8abb024a) (w 0xedc26f83ad0976 0x54400b8009090a 0x18d416f83470936 0x1443a58ab30c7a))) (q (q (w 0x114c22b81e707d6 0xe601c80fd0716 0x21a206bc4b307b9 0x18da1a3c0510322) (w 0xe44fa456193fa 0x114c2018bf28c6b 0x2402881e1168a 0x94e19b82528c6f)) (q (w 0x1d641268ce10c49 0x226441887a3113e 0x142c44b46258a16 0x6643a08b7c8c7b) (w 0x36fc1a382530c4a 0xae413e86f5057e 0x18f40a886db0006 0xdbc09081e70072)))) (q (q (q (w 0x14431a80fd0c6e 0x17d419b8dbe84a7 0x142c44f465593be 0x66432a86248cd3) (w 0xd1c3a083c90b3a 0xc12981db1576 0x79c01c863d0db6 0x18dc1b780510242)) (q (w 0x45a129c63501fa 0x48412983478d22 0xe431e8151140a 0x115c028863706de) (w 0x18d407e838b08a6 0x364c0c882dc8243 0x298c4c781db0a3a 0xa1464e8ad317be))) (q (q (w 0x1b6c0a880030242 0x10541c5874b1566 0x24028800503ce 0x18d407e80390c76) (w 0x54628588948243 0x79a01cc0390242 0x486002863b082a 0x40408e81190a3d)) (q (w 0x1b6c01c805109ae 0x261c58d86cc823b 0x2dcc28b41db8bf6 0x14425d806507ba) (w 0x2ae40d786a90766 0x1444f883bb09ae 0x1b6c2fb89f90072 0xadc2cf411d823a))))))) (q (q (q (q (q (q (w 0x137c4fb42538812 0x94c4ec8aab035e 0x81450c803900a2 0x47436d84090b3e) (w 0x94e28587ce823b 0x1bc1aa82bf1679 0x7cc04f463580c6 0x66c22782dd1a22)) (q (w 0x1a603480630c6a 0x66c1aa82bf1a19 0x17ac03483dd0122 0x147c28b871509ee) (w 0x3e402889dd13be 0x4744fa80fb04a6 0x32034c53f0072 0x63c12f822f058e))) (q (q (w 0x18c2bd850102ca 0x251a12fcc2500de 0x13d40b2857b058e 0x97c1ee80910336) (w 0x2d3415e851f0586 0x290c225806912a2 0x16642cf895d0a7e 0x3ec12980f900a2)) (q (w 0x1b6c01c811d13ea 0x1d64670804e80d3 0x142c44c87fb1062 0x1a615b8068809f) (w 0x142c4188ce10ac1 0x29c441841658496 0x6440cc850b009e 0x59408b425f80a2)))) (q (q (q (w 0xdec48a8a048a03 0x115c23c85a10a46 0x31042cd859f08aa 0x15860288287081a) (w 0xbf40278981068d 0x544028898f0be6 0x13d43124635924a 0x2494028825f0a3a)) (q (w 0x18d41a386258cd2 0x249413e859501a2 0x17404883bb1572 0x11ec2228a0507ba) (w 0xde41d7845708f2 0x14455989d90806 0x18f42b0825302a2 0xe408e89f500d2))) (q (q (w 0x15864f28050868f 0x18de3348d6704bd 0x2ae4492826302c9 0x18dc08b80390776) (w 0xd1c2b0851f1002 0x27640288ab302a2 0x59608e89f500d2 0x1f434882bf022d)) (q (w 0x11c413e85c9124a 0x114423c8a0508ae 0x5942cf859700a2 0x4744fa80690c7a) (w 0xcfc62240698db6 0xbec190820c80fb 0x289c445411d89b2 0x53c0b2c50d110e))))) (q (q (q (q (w 0x12f425c83a309c2 0x40450480b9017a 0x27e422b83f503d6 0x27d40288c3313e6) (w 0x13662868976868f 0x12fc063811d0d29 0x12e4270814f09c6 0x27d426c80b9017a)) (q (w 0x27e401c80690bee 0x221a063c05113e2 0x10a408b411d8a1a 0x47450480c70c6f) (w 0x2f425c84e1029e 0x27d402884d90172 0x30cc37580390bee 0x12e4270806913f2))) (q (q (w 0xe426c80b9017a 0x2e64f889f500a2 0x36c05f86a90971 0xe44f88ab9166a) (w 0x31e2fb89f500a2 0x1bba28dc1450a35 0x153c2fd8b151ada 0x2e4063463b8a4a)) (q (w 0x29da05cc03909b2 0x2a22063c00b028e 0x1b8c1a38101032e 0x2c01c805102ee) (w 0x27d405c83b3018e 0x2e62fb850d00d2 0x15f419c81491329 0x9440fc85ef0be6)))) (q (q (q (w 0x6b40dc81af0376 0xe402884e1134a 0x6ec07c82dc868f 0xd1c6388039036e) (w 0x269405c843300d2 0x2d3401c805109c2 0x6ee02884e10172 0x102c51183ad1555)) (q (w 0x13844d981bb01f6 0x13a0ddc0510172 0x36c2f982fd0672 0xe457f82bb03f2) (w 0x3ec559898f00d2 0x1440a880130172 0x11442848ada809f 0x263c31e8925166a))) (q (q (w 0x54400980fb1566 0x2aaa0fcca0500a2 0xd1e5598013080a 0x1a402781f9022d) (w 0x2acc4c78b4d0172 0x544129801301f6 0x2e401c80510376 0x5560aa8050809f)) (q (w 0x173c1bd83eb1691 0x1c0c4798b5510ca 0x17ec394872f11be 0x18ea0ddc54f0a4a) (w 0x31c42d181550746 0x168c0dd81db097e 0xe436689870866 0x7e65a6805083b7)))))) (q (q (q (q (q (w 0xf7408b834b186d 0x3e425682c30336 0xe64559844d1512 0x138c5d781bf0d46) (w 0x1ab423c81f909ba 0x1b344c3852503b6 0x144350869f0dae 0x13c05c80690072)) (q (w 0x230451388bc83b7 0xd1c45888b9116a 0x12121a5c3a3075a 0x11dc1a58a2309be) (w 0x3ec0d9845708f2 0x1a402881db0026 0x226a0d9c04f0172 0x30c55c41db8a16))) (q (q (w 0x97c31b434b81f6 0x18f401c892501b6 0x19a402880fb0a3a 0x142c44c425f8172) (w 0x98c3128500880b 0x249455c80db0052 0xf3c27a863d07b6 0xd2c22a851508f6)) (q (w 0x5441a3840504be 0x2e407d803900a2 0x97c59a845084bf 0xe412980fb009e) (w 0x6fa12fc0b90366 0xdcc12f8a0508f2 0x94c07d8ab3068e 0x14402781b302a2)))) (q (q (q (w 0x13e05c80690072 0x1b8a07dc50b0eb1 0x5560aa84bb028e 0x138400580390766) (w 0x2e4034804f00a2 0x1a401c81548367 0x13c1d9800b0172 0x157402483a082ab)) (q (w 0xf74048819b057e 0xde40f0851f070a 0x13c007803900a2 0x262a01cc0b901f2) (w 0x328445e825f8376 0x22c445c88b51182 0x2e40348039068f 0xb0c0cd4039897e))) (q (q (w 0x2a241c283dd0122 0xe423c853b06f2 0x13c1d981b3001e 0x55427184dd09be) (w 0xe605c80f900a2 0x328445e81bb0bc5 0x23042b788b90bf6 0x6ec23c853a8377)) (q (w 0x2acc1bc88b1116a 0x12fc26f84dd0072 0x2e4034805102aa 0xe60d9804f001e) (w 0xfb20aac5a304bd 0x2a1c31a41b38bf6 0x33c0cd8bb50576 0x5341058457140a))))) (q (q (q (q (w 0x45c57f81910216 0x15e41e8851d0d22 0x11c423b81e115b6 0x3c034845708f6) (w 0x54431e804f0016 0x281402880b9124a 0x33e02885170072 0x33a085c47716d5)) (q (w 0x544027800f131e 0x1a405c80390216 0x93407d40cf80a2 0x19a4202895901f7) (w 0x1a4408b8aff124a 0x18f40288457124a 0x1bec01c80cf140a 0x19a425f8154829b))) (q (q (w 0x2e450280cf029a 0x101403481db0c7a 0x158465940cf8072 0x3c06784791696) (w 0x2e40858151009e 0xe6034803900a2 0x13e1b283610899 0x1a6007801304a5)) (q (w 0x70c1158a8715cd 0x15f405cc4e115b6 0x14461984e115b6 0xdcc1e48bfa819f) (w 0x6ee1b1864c829b 0x1d5a129c40b151d 0xd2e126825f8a1a 0x9421f6c199022d)))) (q (q (q (w 0xac226cc325198a 0x782280c1d301ba 0x1e1a284c363075a 0x3743c4455d93c6) (w 0x189606e88f88ac3 0x14423b83ad0909 0x28845b187008c6b 0x1a3c3498a691392)) (q (w 0xb7c18287250ffa 0x1da44ce880a860b 0x15b418288271192 0x57408b83d31706) (w 0xb7c0a48b8d0322 0x147409280390bf6 0x236c313415d80a2 0x1dd45c6819101ba))) (q (q (w 0x203441c883b107e 0xc1601c80510292 0x1d342b7824d01b1 0x2084655881f157e) (w 0x1e1c2d1862481b3 0x5ea312c5fb118a 0x192438188650ac2 0x168c48287230e2e)) (q (w 0x19b43b245618c4a 0x232c35080dd16fa 0x36431285610f16 0x266a06cc0870072) (w 0x5ec3b38645049a 0x1ab467e80dd16fa 0x5ee01c88250f1a 0x3745be866d0ed1)))))))) (q (q (q (q (q (q (w 0x209c464878f130e 0x16c0bd80d9119e 0x21c032848502ba 0xfac222812507ba) (w 0x18d451184b50976 0x11ec22b89a50072 0x16e0288b4d08ee 0x207c462826f0ab9)) (q (w 0x202200dc0390036 0x2e0c00d40d982f6 0x2e340c8815f022e 0x49402882df0292) (w 0x50c26c819a8037 0x5ee18287f082bb 0x57461b8b7d03c5 0x36400d817b09b2))) (q (q (w 0xf740438065041a 0x12d425d8445024a 0x147428481e11446 0x269402d89b30172) (w 0x14423d8457169a 0x205200dc0510a2e 0x59202dc0390a1a 0x26940f58a0908ae)) (q (w 0x17dc0a789f31866 0x12d41d180510036 0x2fec1d1816481b3 0x282422b80d90842) (w 0x14461989a503d6 0x6c2fb814f13e6 0x30cc4d281eb019e 0x145c00d89f300a2)))) (q (q (q (w 0x143464a401b80a2 0x3661d980c6819f 0x57601c850b102d 0x237c2a381d31249) (w 0x149453c854f0e2e 0x76c28b84570c7a 0x2814202805102ba 0x2403441658036)) (q (w 0x1445a6816480d3 0x145a00dc01b13ea 0x286402881658a12 0x5ee00d8409096a) (w 0x1441a586fd07d9 0x15bc4ac89f103c7 0x17dc028851d023a 0x115c0bd814f1412))) (q (q (w 0x12d20bdc0510a2e 0x6c4d9840902ca 0x19e200dc05102f6 0x6641ee834b010e) (w 0x1a44489811706f6 0x4744f8854f03a6 0x59602d80510bf6 0x27c40e98cef0561)) (q (w 0x1c8c33b811d060b 0xfd45db85a10ba6 0xe42fd8165075a 0x115c02d89b3134a) (w 0x1440bd851d0a2e 0x8ea00dc01b1412 0x66412f834b012e 0x1a340878b9d022e))))) (q (q (q (q (w 0x19d44d389990c72 0x74c02882b10ce6 0x16c6778cd313e2 0x115c246811d0072) (w 0x6c0fc8b2d0a2e 0x1404492401b80a2 0x18f453c87230cee 0x281423d8cd708ae)) (q (w 0x5744fa8051169a 0x6e02885170036 0x2400980ff13b1 0x21ec1bc409783c2) (w 0x43e23c8477117a 0x12fc01c8347012d 0x11e400d84df09c2 0xd1a04bc05108f6))) (q (q (w 0x46407f41658a76 0x102c25683dd0056 0xde41c28ab3089a 0x12fc01c804f02ca) (w 0x147c26e84df09c2 0x25e028801b012e 0x28640f086b306f1 0x11e402741658812)) (q (w 0x138404b816506da 0x14400d84dd09be 0x1c644e48b1a812f 0x115c2fb85d302cb) (w 0x13840a784bf0bf6 0x5ee04b80510036 0x144271850d0f41 0x17da0fcc0970036)))) (q (q (q (w 0x4742a785d102ca 0x33c0a784bf0bf6 0x25c00d805109c2 0x33bc54a8a7c819f) (w 0x45c0cc81970696 0x15bc4f8868503a6 0x7ac28f811d0bee 0x12fc01c80cf1412)) (q (w 0x13840a7805b09c6 0x14400d84df13e6 0x1662067c09713f2 0x47436d8a790c2a) (w 0xfd40bd8cef0b42 0x27cc02d803908ae 0x27e4028801b09be 0x59604b8a09019e))) (q (q (w 0x1bdc28f81e316c5 0x27c40e98a0711be 0x474028805b06f6 0x74c499417b812e) (w 0x21c28f89f103c6 0x2da4256817b07ba 0x15bc08e86db0a9e 0x16c26e85fb0bee)) (q (w 0x14400d84e1029e 0x25c0b28a09019e 0x45c16a830482cb 0x1ccc34b86771622) (w 0x17ec2ed85a10bc6 0x53c02d84bf0072 0x7ac08e81f909c2 0x6c4f984df02ca)))))) (q (q (w 0x5ee04b805113f2 0xfb20f1c99f14f9 0x147c1a581f98496 0x5944fc89f303d6) (w 0x27c4028801b09be 0x12b41ee425f812e 0x16840438597060b 0x74c12f81b303c6)) (q (w 0x5ec2a6839913e2 0x12fc2fb856f0db6 0x474270814f00b6 0xde4067816503d6) (w 0x6c4f984dd09be 0x16e04b805113f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1116998822741934174),(10,657604719695413264),(13,1802335),(14,770094),(16,94909605901635366624837679),(17,68008571363929545369591948),(20,7342524800849396482188),(24,9335169500120043937952),(28,1499231),(30,6494015102006911402119),(31,12618090910408166268950),(35,7822338328240803946633),(39,14497276099),(40,1835103),(45,1794143),(52,14631329887),(57,1139516820207960209),(59,86446239720610825192726550),(62,76473560966526660678877340),(65,544755279439118145865691332752),(71,1089990971155439762),(77,53199119357155448965939336),(83,9150409292967616192606),(87,86446239720617425618026543),(88,9298023808193931911324),(89,8117414157133615882380),(92,76473708765680674818171053),(98,56825306493165181198278796),(99,8929210537655118815371),(100,8966135548799832473746),(102,8117409665079062012051),(105,116560246309013),(107,986404330159693966),(108,1089991520709730443),(109,842273745699758214),(112,7158178974346951868550),(119,8043645193034236928064),(120,1139531116342124698),(125,981863889979711535),(129,117659959230615),(130,1026919683100868776),(133,1089994819513278665),(134,13577920650811833794608),(135,8302012232500166361208),(139,12885680192),(144,1089990971020722311),(147,15089733908563463725062),(148,1338782651207984607975840436797446),(166,8929291605748087439565),(168,15369715807),(170,532352000289206513993977159772),(171,117660227911766),(172,76472970648196653763477643),(173,977347646505623599),(174,14630510646),(186,1292559484488859662),(187,117660630597718),(194,11585037196439035723823),(208,80273610948643),(213,118761685434503),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(218,14905419600110310195234),(219,873791246241448070),(220,873793445264703622),(221,9187505493132153921739),(223,76171514204266814009671880),(228,107214464712872),(234,7416311777693990502540),(235,1117015867454570701),(236,1914089222441812010),(237,133055537627231),(238,1094498968963571890),(239,1094498968963571893),(240,8412728726839155589314),(243,118211594076295),(245,9187505493132019597506),(246,7084252354570109820987),(250,136905573990569),(252,8301759992430273634351),(254,247607957310063223079140941863),(258,1094498968963309715),(259,10994736874783114616842),(261,12483657899),(262,11544125578),(264,2515266397298923014271456770277404),(268,5132048861619960489594116921549012),(292,38689094508320955268513809),(295,626466576730762747728172171418),(296,1139516821147631786),(297,990912328974688403),(302,68917073739262014017183889),(304,73450582456316567458594962),(309,139103321989277),(314,986394433817034909),(315,11289920813158069854226),(316,2312442300355490579888528234397714),(325,837769598330101906),(326,1089973376620331187),(327,1089971177462849682),(328,134704335896755),(338,9335169527061367455956),(346,9150593986187239162008),(359,12618090910408166268998),(363,75264635255001721230229656),(364,136352328237229),(368,16980476085),(370,7505387856700126030729720984199195),(386,995415928333713550),(388,11585118260682304167978),(390,9297843626821280489496),(393,20771215915288153484462613428554760226),(394,810742502202146832),(397,702640709861343247),(408,8043483048054287196174),(413,1139547610761994428),(414,76472675437228434505547921),(417,76169411027718040785748122),(436,14794739153262386675778),(442,130304007536784),(446,465523393786755840861655188370248951742470),(448,1468220762355195910),(449,557130145917431043984123429009),(452,1121520016703283335),(454,117661167575174),(462,128107534688406),(466,139104597016753),(467,1558304301049856011),(468,1486237360156401674),(469,32040223946946570214768650),(472,76473524235186243129000075),(474,119860459298954),(477,1094477526070378630),(481,284754017687187866719820685337),(482,9298140903428007329856),(483,14832722075),(491,111829881547431942942285874),(496,968376736503980166),(499,73450139590323267307716747),(504,157236001693710),(506,8412728726838417309849),(508,2596433185703174020308357112676381),(509,134156727894211),(510,12470512451469814947858),(511,1094493471136882835),(514,14630600799),(520,981902380739747986),(521,1089988771796639890),(522,1089990970819895442),(523,1089990970954113170),(532,4612231012813084565551),(535,623997044472097261801946415304),(536,1288077326143430681),(540,9335174022963675021472),(551,136352328163480),(563,968389931918614670),(567,73147096212921803585617958),(584,851282596369686674),(585,1117015867454570648),(586,9150598488137263218840),(587,819754099772031030),(588,981886983817609243),(591,4722803383716654276633),(592,423368604898238478),(593,111829881506892948152139803),(600,2072757),(612,8412701696994047139979),(616,15033565290),(619,133605830877331),(621,2515266406971510306941989988876316),(626,9335079443522806939842),(627,8412710713539151020189),(632,8412728729037172129949),(636,9335079443521531822237),(640,1396172513025056793),(642,1139544311488749772),(643,1288082823701569558),(653,9335038892432046579850),(656,68917073743771113484451993),(659,549957784193497929607120731413282958934050),(660,194621209362531),(661,194621209395299),(662,963855542610223238),(669,16711983320),(672,4722789854223926640666),(682,4564020054038545716258760291049560),(684,1121530462131003561),(685,136355079970966),(687,15638003880),(689,517286689427102108695301729244003095109658),(701,16913375436),(702,15906472108),(718,1026942225236975816),(724,1008908577555210283),(726,76472675234545006568734785),(727,139102986346675),(728,297140974714950986839901093940),(729,931043344366755122988932988980),(730,13724936103172250435636),(732,1121529913046376658),(733,1121529911972421813),(734,66526762246192),(736,139104932790485),(738,1117027414004367540),(739,576527279065858113),(740,1135043461982617780),(742,79171682705455),(751,9298023790046486437952),(752,133605830647955),(758,990912328639291546),(764,76473561164692741804105885),(766,28992077918),(770,9187505493131147100320),(777,14351864145614343323654),(779,14499438098204019736582),(780,14647012050793696149510),(781,14315123789751604543522),(782,963869287847886934),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(787,299613832073193869244570656790),(788,864791196027125912),(789,3514655),(790,3547451),(791,1121530462936432840),(792,75264635255000071962632344),(793,9335169527058145902764),(798,14630568031),(799,3383583),(803,869297543963680892),(804,3547423),(805,9187505493132220924098),(807,3187043),(808,4722888963654916227154),(809,120960977158283),(811,32340979549720044529565710),(813,8412728729038447247554),(816,3468199578132176617486),(818,3547439),(819,1837515931799576582),(820,138553095848031),(824,111063963197575),(827,3547447),(829,1486308278656393226),(833,4612231017210527318076),(837,80273610948709),(843,3547457),(845,2028448957264014187361744988487686),(846,14942313105852063088706),(847,80273610948710),(848,1089951383434608754),(850,15052993570294320398402),(853,3187019),(857,1094495120471548105),(859,648550785223090219),(860,2842967),(861,316947410253454002462005059606),(862,3514711),(864,2842945),(865,238047958712342),(867,3514715),(869,15052993577441682849858),(870,80273610948714),(872,13651113095329869389874),(874,3514721),(877,227),(879,138553498378336),(880,104575551798932480008347677),(881,8929061901821495361670),(882,3449191),(883,576527279669887064),(884,2089335797133173826439968242941962),(886,2973999),(888,105560834596928),(890,136355885244595),(892,136355683123305),(895,3481963),(898,3416435),(899,3449203),(909,309521583849251543470790049826),(910,15101296729),(914,1441220604597854256),(915,1139516821147582617),(917,57128644878783260614418486),(918,157236001693722),(922,576512433712496688),(923,1491111),(924,1288079527045947421),(925,28186771550),(926,28455207006),(927,100065222598710),(932,68725987041368),(943,837748699420811279),(969,123709555318987),(986,123157517303862),(987,15200693644017212915800),(989,819735405792378934),(991,837749804301860922),(994,235851082842137),(995,102266595106962),(997,14315123807345938333762),(999,981864992377716826),(1001,1008905284121591904),(1004,133605831188693),(1008,824256598411174023),(1010,1121529362753708233),(1014,1135006073687965820),(1019,7895909108658951888924),(1079,557133773543498658208816439354),(1117,10552519480648845975574),(1131,1094495120471548102),(1132,123154966773809),(1133,12886081585),(1134,1360113478899417105),(1136,2629919),(1137,16624574905800796888285198),(1139,1117015863091576921),(1141,626466576952119163117052018711),(1142,157236270161942),(1143,157788509052976),(1144,103366643826715),(1145,3449209),(1146,47832447205402),(1149,8412692696941886718105),(1153,38690090862204860700000344),(1154,1693419988130259032),(1155,119859250511899),(1156,2892063),(1157,27717009502),(1158,38690090808156164995727385),(1159,576527280542302296),(1160,869297544030822539),(1163,3383611),(1164,9664512097),(1166,3481959),(1167,38689869460746878073749542),(1168,576527279736995928),(1169,544999333499224152),(1170,14630510638),(1171,1441222253865304111),(1172,202863586721830),(1173,3023207),(1175,11142297321521979711530),(1178,1094478076094898346),(1179,175930450911279),(1180,28723642462),(1181,3468204084480851525646),(1182,139104932503731),(1183,108205613165563492789141574),(1185,8412683683694915035271),(1186,157236270161934),(1188,837748699420827695),(1189,11142315338119512449038),(1190,8965991420966902775942),(1191,106114483200145),(1194,1657391190573965353),(1195,4722911477805164986416),(1199,9187505493130475733149),(1200,102266796662930),(1201,139104596893867),(1202,133605831155925),(1204,725165861937872960),(1205,8154325639884241059904),(1206,1139547611231568050),(1207,38689094508320955335622670),(1208,7084400972808057208860),(1209,13288718411),(1210,123708548317337),(1211,963850593868234838),(1212,3449143),(1213,3121473),(1215,4722929496601922355292),(1217,3416379),(1218,2580767),(1220,864771402066083904),(1221,14020088512500852416604),(1222,9335079445720152146073),(1223,9335079445721964413122),(1224,1139531664957218976),(1225,981904030141407378),(1226,139102919434394),(1227,139103322202272),(1228,3481903),(1232,107214867234971),(1234,14765744323),(1235,3383607),(1236,111829918476942290041921591),(1237,30226318708690562383929350),(1238,1878064824006098994),(1239,2810167),(1240,157783609884694),(1241,16980418780),(1242,3449175),(1243,2810143),(1245,9335079445720152416409),(1246,4722789847075960176654),(1247,38689426680315922522431502),(1248,120410282180750),(1249,1544761063621574670),(1250,76472970792326687528386754),(1251,9150593984536427307062),(1252,3416445),(1253,32039338462675541940060166),(1254,16980418748),(1255,133606032556210),(1256,16309330098),(1257,1139516821147631770),(1260,14430003350),(1261,136904298406033),(1262,1139547611231699122),(1264,3416411),(1267,1139547611231748312),(1268,16644571265),(1270,16644833409),(1271,76473745663672971553325268),(1274,14631485535),(1275,120960977617035),(1277,1089990963436904531),(1278,1134992872366907451),(1281,1134992875118403645),(1282,136354072559711),(1283,1612355193964904486),(1285,4722789856971900239889),(1286,4722789847626051567654),(1287,1396179110363324454),(1288,1008869545362612320),(1290,8744666513181148037259),(1291,1008926173768187931),(1292,16309330130),(1293,3468204084480583057422),(1294,70375052591118),(1296,3481969),(1297,120960977551507),(1298,1135030266030686301),(1300,94905289007684416478355482),(1301,136351657074840),(1302,8264988119618695200826),(1303,1950129011758063633),(1304,7932847631706153353351),(1305,118761685803158),(1306,563013731270271036),(1307,981884780365078567),(1310,203963098349590),(1311,103366643761203),(1312,103366642786347),(1314,12550840474),(1315,38690238458685894813352028),(1316,8301998709604642725911),(1318,2028404386284037923462673126735878),(1320,2170465435547780508135207559380998),(1321,13872528070710057959509),(1322,118207567044679),(1323,8412728714190879137937),(1324,503638508511097500995821946896978467684418),(1325,1630414672786972770),(1326,38688024574640084908064782),(1327,13651153631026661179442),(1330,9298167940976341516444),(1331,12215189671),(1332,136351925076011),(1335,12765583798204147130397),(1338,14020088509751603503133),(1343,120410080493661),(1344,1089992620221554834),(1345,1008906378531954727),(1346,16643866729),(1347,1117027414004408500),(1350,139102986403957),(1351,990912328639144083),(1352,139102986313901),(1353,1396146124410445865),(1355,3416427),(1357,262474119626695491017844785186),(1358,76473708765660331235451051),(1359,14698438810),(1360,76472675500278829288685715),(1361,139103322202328),(1363,1139544860908855483),(1364,1711436585058926652),(1365,8412728725739308417174),(1366,8412710711340798935190),(1367,118761685852310),(1369,123709488177302),(1370,1896081971361931352),(1371,7084387452663326171179),(1372,100617260548230),(1373,13557358727),(1374,1094495120404332698),(1375,819735406262214710),(1377,601707171482019217629267410998),(1378,1103514961828012178),(1379,103366643761299),(1380,972895731106144403),(1381,70125667395848190443806784),(1382,74960522106096258303393944),(1383,9298280542513307254996),(1384,1139531665762648237),(1385,1094477526070509718),(1387,1094477526070542490),(1388,869297544030929050),(1389,9335169527061367455961),(1390,990912329109119178),(1391,4929100957977402257311998371430447),(1392,1094495120471548054),(1393,123623216985055448723996682),(1394,1094498968963555482),(1395,1139544861244612796),(1396,118211594494102),(1397,819734300642893839),(1398,100065222246415),(1400,8154384215269987958920),(1401,4722803382067185033238),(1402,35063091929836597465554958),(1403,120410617782426),(1404,157236001456153),(1405,1094498968359362743),(1406,2842911),(1407,123709823656081),(1409,576514084926357592),(1410,4722789871818260496410),(1411,563003285842837578),(1412,1292566082363932698),(1414,1121520016703504534),(1415,423368604898213902),(1417,103366643826860),(1418,1630371791766306890),(1419,94909975115756512467681327),(1420,1288081174434127894),(1421,14020102025498824892508),(1423,70375052623894),(1425,27918336094),(1426,4929066279031579845472555744329754),(1428,576512435457318934),(1429,4722929486155689426973),(1432,4722929496601989464156),(1433,128107467563142),(1435,123709554892945),(1436,103366643605651),(1437,4722789853673566847002),(1439,576512433041326102),(1440,4722789869067065245721),(1441,65893393987040003142942866),(1442,118761685926023),(1443,1094477526070411402),(1448,102816283836554),(1449,130307229155533),(1450,1612355193965133894),(1451,8412701696994047139994),(1453,170430141227058),(1455,1139547611231781084),(1456,11585037213481465954351),(1457,1657391190574424112),(1458,1558296054712582203),(1459,13651153627726985224245),(1460,9298276039463033012434),(1461,1089990971088363721),(1462,986403780672577675),(1463,4722789854223926706202),(1464,70375052943420),(1465,119311374540934),(1469,869297544366366874),(1470,118211057164423),(1471,76472970792326687394119834),(1472,13651113095330943262770),(1473,9664208945),(1474,14161502355),(1475,963849490866233359),(1476,13557153863),(1478,123708816728209),(1479,123616539322239865447612450),(1480,1067478468093370536),(1481,576512433712390161),(1482,139104597278893),(1483,1396179110363324438),(1484,9335119967121279770802),(1485,9335043405927614472370),(1486,21475369007),(1487,1288079527045734425),(1488,47832447205390),(1489,1139540462862344379),(1490,1089970077414260850),(1491,1139531665762771132),(1492,1486237360156401707),(1496,1026919682631098536),(1497,1139544860908806301),(1498,1139516821147566234),(1499,139104597278924),(1500,76473745596115677668245698),(1501,837768498281513018),(1502,157240565358647),(1503,118761684885527),(1504,1558314196654506013),(1505,133055739748507),(1506,9335169527061367193780),(1507,3039579),(1508,14351864157160289263626),(1509,544757697290793403921059741836),(1510,118211594018951),(1511,864790096045736000),(1512,123158188392512),(1513,1135043461848514738),(1514,8412728726838350250144),(1515,1288081174165667865),(1516,12550840490),(1517,8929206035155875692742),(1518,1139544311555875029),(1520,76473487157030168680571050),(1522,995415378779332754),(1523,7564079388915934544008),(1524,139104596877450),(1525,15906472107),(1526,1139527816330961034),(1527,106390195055573523063570461),(1528,8929066404872709161106),(1530,9335115471767922434203),(1531,226507985788976),(1533,8929215044004330766538),(1535,123709823656093),(1537,846779546229678251),(1540,8929061901822569136274),(1541,76471679376098848704438396),(1542,9187505488733838868674),(1543,9187505488733100589209),(1544,57493593705626474551430957115814404125),(1546,1139540462862344349),(1547,1139547609687875765),(1548,8929070911221921120426),(1552,8929070911221920907410),(1553,15101263965),(1555,130306826453197),(1556,76472970675220451356410024),(1557,9298248963432396005392),(1558,1094478076094898330),(1560,73146911988722732079726738),(1562,1139547611231781052),(1564,1089992070801309901),(1565,921139219441970303187357958226),(1566,4237315833064303522959802078134545244209348674),(1567,819718361281486902),(1570,139104597016748),(1571,139100838863020),(1572,7969961829223346929810),(1573,11879669898),(1575,123709555220625),(1576,914332989407846546),(1577,1896078671618916402),(1578,990912328639144093),(1579,75264044968212307621019794),(1580,13355929156955920621615),(1581,8965959893569615552647),(1583,9150404799260976144438),(1584,73148424797396405465604246),(1588,175928370536508),(1589,68010047211522038222766144),(1590,1117015867252736089),(1592,6752183951195412414550),(1593,16309174450),(1594,8412728719690920362137),(1595,918845935957803149),(1596,819740898048262171),(1597,123709756276893),(1598,68917073748269213271957657),(1600,563016481593081944),(1601,4722789856972705759261),(1602,9298276039463032750258),(1604,120406858768467),(1605,13208386729564038815782),(1606,109417084698887048829337642),(1607,138555109113961),(1608,1116991675178483832),(1611,123153691811936),(1613,9335115474518849102011),(1614,9298276039463032807607),(1615,68917073748281861346967709),(1618,124806650757288),(1619,8412557571359201657000),(1622,8043694750228364476572),(1623,12618090910408166268953),(1624,9150548930945954291766),(1626,1693423836756607079),(1628,1099011914909573335),(1629,1094495120471548039),(1630,990912328102273181),(1632,842270998262898835),(1634,76473708765672976156090523),(1636,111064164450439),(1638,136904432951468),(1640,1094495120404078731),(1645,98967590600810),(1648,119857236893723),(1649,10552519480648845975566),(1650,1139544861982597307),(1651,117657945169943),(1652,837769589873303595),(1653,837755298705260571),(1655,117659959230487),(1656,684577383084515351),(1657,3948013091778749390865),(1658,9297978721614217019446),(1660,98967590600806),(1661,1630433370859986986),(1662,1116992771199459367),(1663,8966144560948835467414),(1664,139103322177693),(1665,28455182430),(1666,170430141227046),(1667,7932973744041330139274),(1668,14942159963120948363279),(1669,1288079524361379857),(1671,11142653108091565236238),(1672,12886352044),(1673,13356005718149585920047),(1674,7084324431411037716620),(1675,86447494243329625943932975),(1676,1099011913835569335),(1677,972895731106341011),(1679,86447125308448151752818735),(1682,174245343079428345645767602044337928880162),(1683,51681409073199),(1684,1139547607540342956),(1685,563008783870836778),(1686,282281160218219465731658104847),(1687,8966135553199758000274),(1689,7896075757243361075286),(1690,767614100285683728870908674075),(1691,123709756547229),(1692,38689869460746878073782314),(1696,123159664787542),(1697,963817602948653095),(1698,950361788171845811),(1699,7121240444704224657556),(1701,139103321694361),(1702,9150688575524651630772),(1706,1139547611231649980),(1707,38689869402176441069002778),(1708,206716307144807),(1710,563001634830377007),(1712,68916815340722098231640220),(1713,1099011914909302966),(1714,8264961052936457568282),(1716,1711489362825142332),(1717,123709823328401),(1719,15369650290),(1720,73146948904729977818603692),(1722,1135026962529263709),(1723,981870491076804751),(1724,238050374557710),(1725,1117012566838542363),(1726,6604510890821396422682),(1729,981902378725490711),(1730,238050106335270),(1731,231453036568614),(1733,4722803383716654194714),(1734,475425498677160138348350767243),(1735,235851351547918),(1736,720662261773983880),(1737,119857237680263),(1739,8707655931444491026493),(1740,837769592356388891),(1741,170436315242534),(1742,1094478076094881946),(1744,1135026959979126877),(1745,950362888019001491),(1746,13557612559),(1747,93698687838172068329078806),(1750,1026919682966642856),(1751,108203104088588605979025455),(1757,139104597057717),(1760,869297544030847121),(1769,9298275989428407902297),(1774,157240565358617),(1776,9298276039463033053394),(1778,626472924476817994559859818664),(1781,1135026965348057115),(1782,1135009369000632363),(1784,74961665925842512922214550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fc20281550c79 0x263c33481db140a 0x54403489f50216 0x25e02d80510036) (w 0x291a067c385131d 0x24a42c4410b8bf6 0x6642cc80fb04c6 0x10a408581170b42)) (q (w 0x6c25f80510bf6 0x74c502854f012e 0x25e02d856f02ba 0x255c2aa824b022d) (w 0x15bc04b851f08ae 0x28142a780510bf6 0x3ec313409780b6 0x1a345ce81170332))) (q (q (w 0x147c06a82b1134e 0x19a44c784771566 0x1b6c49281d3012e 0x54400d80510c7a) (w 0x27d4502806902ba 0x147a04bc05b080a 0x10bc317410b83c2 0x8ec0fc80fa822f)) (q (w 0x16c0ae805103a6 0x3ec0bc82b081f7 0x178c39986650cee 0x24942b785a103a6) (w 0x17ec202862f0c7a 0x11e428f815d097e 0x263c334809713ea 0x14400d815100d2)))) (q (q (q (w 0xed41ee401b80b6 0x46407f80030056 0xe145b583ff1566 0xe428f801b06de) (w 0x27d4028809708f2 0x894042401b80b6 0x2aa201cc09d0146 0x18a42cc4051862e)) (q (w 0x28a4406405b83ea 0x3552034c8210f2e 0x34204bc5b70c62 0x6c48540fb816e) (w 0xbc0158452823b 0x207406e8784805f 0x6c09b84a6829f 0x24e20a8c8ed15fa))) (q (q (w 0x6c58141558036 0x596360834c82bb 0x5e600d8d7d1649 0x26f20bdc01b16e1) (w 0x5e20d9c01b03a6 0x1f1a0bcc30f025e 0x14ec31741db8176 0x7e60c8895e83c7)) (q (w 0x235212fc18f0a3d 0x8a42f843478c0e 0x6c59f880e8697 0x32405d859e86db) (w 0x26c40bf40c988a2 0xadc02d43998036 0x1b6c21c81190b32 0x176c29d898f073a))))) (q (q (q (q (w 0x181c466405b8b6e 0x1016303889c87db 0xe62205c607118d 0x11dc4c7442981ba) (w 0x11de00d8512885f 0x147a242c01b0e69 0x6c69344d988f6 0xd1e30083468a13)) (q (w 0x1ec4412812d17ad 0x249a285c01b0f1a 0x74c3a6450d92f6 0x346c62445138ec2) (w 0x15764a68b508aab 0x1fe03a807f0419 0x147a286c50d1551 0x183c42c4561993e))) (q (q (w 0x180445645f78c02 0xa5c10845fb8c1a 0x185600d873a8423 0x31122dec01b0b79) (w 0x942312c3251456 0x2c12313c3251686 0x32946f246298036 0x18c66bc879a8c5f)) (q (w 0x18d6616806b1269 0x5fa31bc01b1205 0x6c0c1417f8036 0x10f600d843c8307) (w 0x5f20c0c01b0301 0x6c254417d8036 0x129e00d84a68953 0x1102252c01b0949)))) (q (q (q (w 0x6c22144418036 0x10fe00d843e8887 0x25ba255c01b0955 0x6c50e46398036) (w 0x18f600d8a1a8c77 0x3202326c01b161d 0x6c58c46558036 0x19b600d8b3e8cd3)) (q (w 0x243a33cc01b1681 0x6c2fe46858036 0x1a1e00d8b228bfb 0x2cea348c01b0e79) (w 0x6c58f46938036 0x7600d801c8d2b 0x247a34cc01b0dc1 0x6c32846a38036))) (q (q (w 0x1aa600d8c828ca3 0x2f5a356c01b1245 0x6c59846c18036 0x1b5e00d8ce28da7) (w 0x2dba341c01b0d05 0x6c68146e18036 0x1bbe00d8d2a8dd7 0x35722b1c01b0ac5)) (q (w 0x6c69246fb8036 0x1c0600d8d388dfb 0x26fa381c01b1419 0x6c6c547098036) (w 0x150600d85408e1b 0x282a124c01b0491 0x6c24f47158036 0x128600d84a0893f)))))) (q (q (q (q (q (w 0x1b9a38cc01b1aad 0x6c49d46e78036 0x1c8600d897e8e3f 0xcc2330c01b0cc1) (w 0x6c45d43318036 0x1de00d80768e5f 0x2482398c01b17dd 0x6c59547338036)) (q (w 0x4600d80108e6b 0x2e4a053c01b014d 0x6c237473b8036 0x171e00d85c688df) (w 0x16b239ec01b1651 0x74c31e401b8036 0xd9e1b383fa8b5b 0x38c0e989c30881))) (q (q (w 0x20a4187818487f7 0x61642c88530f36 0x1afa3a0c9b70885 0x268454f46bf8d86) (w 0x1d2e32d85168d87 0x1dbe0bf88ed19d5 0x221a3bcc3a30949 0x1fb23cac8150b5a)) (q (w 0xb4c16687c38c02 0xc941668c188f8f 0x1f5e03a81688fa3 0x157a0d5c0fd0355) (w 0x4ac0c0455f873a 0x5d60ba81828fb7 0x2c08047dd8112 0xb2c5d247e78006)))) (q (q (q (w 0x19242fe47e985a2 0x7f60fe823a8fe3 0x14723fdc11d0e51 0x8fc24247fd98fa) (w 0x20060ff86928fff 0x237200dc60b0035 0x1f8455c460b849a 0x200e01f88488fc3)) (q (w 0x35a2141c2831981 0xf1c1ee480585fa 0x20261f98628878f 0x25c23a0c74102f9) (w 0x12aa405c137025a 0x2bf4255482f87e6 0x218e164819a90bf 0x2196306860f1095))) (q (q (w 0x145c270805b17b5 0x17dc432804f13d2 0x14ec4328517019e 0x16e02785f713d2) (w 0x16c4f485c10bed 0x16c23c886480b7 0x183c42a405b93d2 0x211c1f9896a90d3)) (q (w 0x17dc2ee860f10d7 0x2f6460c48798c1a 0x222e3078bce90f7 0x145c27b88630a3d) (w 0x218e4f485f710ca 0xfac435896d10d1 0x23d44f08263094e 0x203c39c812d0c82))))) (q (q (q (q (w 0x211c424879b10c6 0x18344f4805b0bba 0x17dc28b84f7097e 0x2192431c60f10ca) (w 0x218e43185f71546 0x21ae4f4848910c9 0x57c0cd48a190c6 0x13844d981ea82bf)) (q (w 0xd8c1d689e910ca 0x355245dc5f710c6 0x12ec5fd851d02be 0x219424684e10906) (w 0x17dc431805b13d2 0x26dc21f415f9176 0x213c42283789177 0x1afc21f48dd8c1e))) (q (q (w 0xb1c40781d301c6 0x15e44f482a11116 0x219427985f30bde 0x1afe1f988510bee) (w 0x163438586bd195d 0xfcc29286bf0b42 0x214c36d89ef10d2 0x17dc22b88510fe6)) (q (w 0x211c450848311ba 0x1ddc0af884900b6 0x218c432848d0c1e 0x183c414415f93d2) (w 0x218e307879a8d7f 0x1dda445c60f1091 0x265444548a18c1e 0x237e2fb8125025a)))) (q (q (q (w 0x21a2472c60f108d 0x17dc44589ef07e6 0x6ec25a48e991ca 0x26d421f83eb11d2) (w 0x37c57c86db0c86 0x218c45088e511be 0x11e4244848311ba 0x115c0c7819513d2)) (q (w 0x26cc0af85170a3a 0xb5a241c8650bee 0x21a42db85bb1a32 0x278425383eb10f2) (w 0x17dc4728af90c82 0x228444589e9097e 0x16dc36d859685af 0xfac43c88690b77))) (q (q (w 0xb5c06f86bf02a2 0x2284096805b11ca 0x218c445886b166e 0x13cc27b89e911ba) (w 0x12fc43284e109de 0x16e0af85f70906 0x31e106806f018d 0x57e10b821305d5)) (q (w 0x26a2109c26f0565 0x217210bcc11178e 0x1bc61842d7809e 0x2f1c25344838016) (w 0x17de13181250b22 0x2fda063c0c70415 0x1afe02d8641823a 0x2032431c0890301))))))) (q (q (q (q (q (q (w 0x219668788390e12 0x15140e985251045 0x21c31d48698a92 0x21e6092869490d7) (w 0x20c2445c3b30979 0x1852397c72f0ede 0x10fa3b7c58f0e0e 0x5e2450c46101be)) (q (w 0x1af422141798996 0x237e33b85fc91bb 0x2b42472c7fb0bc9 0x16c0aa48e9865a) (w 0x23e6125864091ef 0x1a1a018c2c30061 0x21dc1f988fd935a 0x4b436048ff90ba))) (q (q (w 0x24065c381808d83 0x30d2481c709110d 0x18746d68c19044e 0x1804446888f059a) (w 0x7bc0ab88850c0e 0x243e26284769217 0x5a2470c8e102fd 0xc8c17c49138196)) (q (w 0x246e092817e922b 0x239248fc6ff0d21 0x211a472c56f0c02 0x4b434a492191f2) (w 0x23409386ca9247 0xa3a093c39308ca 0x122c59b44658186 0x24966b5898f0d97)))) (q (q (q (w 0x1fe4494c60f11f1 0x191c0c98dc0925b 0x1a540928a449263 0x370412c890b0c3a) (w 0x24c4677832506ae 0x55c2ee892d108e 0x1e8430689229217 0x242c0cc818d1102)) (q (w 0x17740ab893119de 0x1e52485c92d108e 0x1fe43ab824d170e 0x248e54e887a8f2b) (w 0xb5444686071205 0x2e1c126879519de 0x1fe440a890b0eae 0x2202481c92d108e))) (q (q (w 0x24c43ab83e91376 0x242e2ee888510ba 0x31b444089ed08ed 0x2e8c61a8199097e) (w 0x8dc11f8beb06ae 0x1b545da899503ee 0x19cc33a81251332 0x33bc3ca82b10732)) (q (w 0x205444381d31216 0x24b442383250ff2 0x19ce481887f02ae 0x240c43f8a2b018d) (w 0x211c192867310f6 0x572063c157125a 0x183431d8695024e 0x66425f87a11102))))) (q (q (q (q (w 0x2ec41ab8ba3129e 0xb4c1668dad1722 0x1df46778795018e 0x221442d87c91106) (w 0xc94339887b0ff2 0x31e0ab892d108e 0xb5416589230c8d 0xc942ee8673018e)) (q (w 0x31e0ab892d108e 0x86c1138c3510f5 0x19ce1658d32824f 0x19d60cb81931a81) (w 0x370411f8b870e11 0x221c3fc867506ae 0x31c4478601102a 0x205233ac67302ae))) (q (q (w 0xac23bec7f91a86 0x1df43caccef11be 0x223c30088150cea 0x1e5440a4675818e) (w 0x19cc063888f0c02 0x350c0ab86750642 0x180449087f9102a 0x31e3fc80c7111e)) (q (w 0x12a20abc05b0239 0x15b46724673898e 0x1df60e18d288ceb 0x1ff23cac2e11789) (w 0x16c0bd418b8316 0x12bc060841082f7 0x9ac4f647a18846 0x25223e4c05b068e)))) (q (q (q (w 0x1fe611d823d0d6e 0x2ac20c80570d35 0x1b1c386869916ca 0x55431581810032) (w 0x5741c9812b0d2a 0xee61dc83a88833 0x116622c845b0d49 0x116e1ab81ef1b59)) (q (w 0xe82339c12f0ce5 0x1b4a34dc98f0a2a 0x314425c46d38b46 0x33fc56747fd896a) (w 0x37c3a0439d873a 0x205616180108e83 0x1a52258c4b10c65 0x16c343485b80b6))) (q (q (w 0x220e48f856a9103 0x11061678d830881 0x6de0dc81b704b5 0x96e28f848b17a9) (w 0x16c2fe86410c61 0x8fc02d86411092 0x18c60438a5704ba 0x2741ee803b16e5)) (q (w 0xfd41e78631110b 0x96c28f8d6b08f6 0x21941658d608c63 0x4400e85fd0cca) (w 0x2214043848d068e 0x147c23d83f5079e 0x18c457f825904ae 0x8fc12d825d14ae)))))) (q (q (q (q (q (w 0x9bc349425b931a 0x18c6125823684bb 0x212442c60102a9 0x17605180a500ba) (w 0x2e92052c0dd0e79 0x221e1ab81ef0546 0x35da447c0890e3d 0xa6422d48df817e)) (q (w 0x2426484817e9207 0x12f2485c0890c79 0x1dba48fc4bb14ca 0x2844452476f8a4a) (w 0x574644843e9243 0x2bd2496c615136a 0xf2c63b49318112 0x27c10f820c9267))) (q (q (w 0x138427983b49273 0x215440188469277 0x23a627988e89007 0xfcc44d8b811131) (w 0x109420a49418b22 0x251e06a885a884b 0x25260b6806105f1 0x4124a8c3170e89)) (q (w 0x18da13dc27b058e 0x3540bf46378c12 0x255e6c7815492a7 0x256642087db0f65) (w 0x1f6a4adc7f10fb5 0x2364485495d8c56 0x1e6c5cf884691b3 0x29145d8490b8eee)))) (q (q (q (w 0xe8c58a496783d2 0x25be0c7895e92db 0x32424b8c5b70749 0xaec039897b8c0e) (w 0x27b41a38199057e 0x25fe40a82c312fb 0x260600e8a690c15 0x1ec24c3c9970809)) (q (w 0x198c31587db0f92 0x20fc3b389810112 0x5423e4c01d0c0e 0x1f2440a415181be) (w 0x170c6dd47c992fe 0x1f2616187c88b87 0x223a4bfc60111a5 0x33cc465488f8256))) (q (q (w 0x205416189ec9303 0x2636270814a902b 0x1e542fa8c2d09ae 0x1d0226bc2090442) (w 0x2344446808907e6 0xdec30387670f1a 0x22323a0c125078e 0x1d9c3d888d11262)) (q (w 0x1d0455385a10c0e 0x6441a3840511be 0x2e428b474184c6 0x3314555874109c2) (w 0x94449a8bb5056e 0x273400e819109ae 0x1b6c47482c1064a 0x25f415d82bf12f6))))) (q (q (q (q (w 0xd1c0188011068e 0xb0c40a87c90022 0xd40198ad28023 0xb60168c5a8063) (w 0x2e6141821d1671 0x8744b38ca5139d 0xa840f4828515ae 0x6c41b28afa843b)) (q (w 0x2e410642bb835a 0x30b2141c00b0506 0x87614282b9043a 0xa0e00282830775) (w 0x114c15fc0d71a5d 0xa0c1968c9d0bb2 0xb40188afb043a 0x1664151853f000e))) (q (q (w 0xb0614282b903d2 0xa1415fc2bf15f5 0x364a161c02d0062 0x32144a185f509f6) (w 0x6ac20485d905ba 0xb0449a8b910586 0x7a410e82830062 0xa8c29f8afb0572)) (q (w 0xeec0f4c2850b32 0x364a10ec6db0022 0x2bec018802d01ae 0x19423340d78db6) (w 0x35c0dc810100da 0x2bec64e83650592 0xcac1a182830db6 0x440e1832d050a)))) (q (q (q (w 0x5404380a281af 0x92408c811b0c72 0xd9400e81b70496 0x16c4c481b115f6) (w 0xa0c08080d50022 0x87417e828307ce 0x2384493411b850a 0x1b6c2338afa836f)) (q (w 0x87408d806d00ca 0x26240db801c8237 0x4402d81250236 0xbf410e80d50506) (w 0xb1423381008237 0x2bec2cc853f1762 0xaec033806f0db6 0x35c141811b15ae))) (q (q (w 0x35e14282a1043a 0xa1436d82bf168d 0xb401880030506 0xb610e80d701fa) (w 0x49406a801110b5 0xb610e802d185a 0x2ae2018c8ef15f1 0x4944a340d78a5a)) (q (w 0x46e34b8b9c8203 0x9c381809f11b5 0x40415c87e10396 0x86c10f82c901ae) (w 0x16c17b82f503ee 0x212206bc01d0022 0x2144423885507ae 0x16c47c410190a6)))))))) (q (q (q (q (q (q (q (w 0x7dc1d18700836f 0xfac6ee82f9097a 0x192438381010b26 0x215429285fd0c2a) (w 0x214c4288777108e 0x4402d82c9036e 0x21520dbc02d04c6 0x16c42988510ede)) (q (w 0x876270864a8373 0x2f8210fc4e91871 0x51c35042498386 0xaee22e8904850b) (w 0xafe5f582490af9 0x11da142c1450509 0x2c28d42c188ba 0xdc42008b7e8587))) (q (q (w 0xcae2748c60858b 0xd0e1c38093078d 0x43a1ddc53d1721 0x16dc2cb410f88e2) (w 0xf9e1b9850487af 0xf82233c6030e61 0x183c49343e1800a 0x135e3e3805a88e3)) (q (w 0x29a282c603121d 0xf340a6451b8c12 0x36e00280da829b 0xb1212dc19504b5) (w 0xd8412742c586ee 0xdde300850c849f 0x49a241c06d0905 0xafc2bd41278446)))) (q (q (q (w 0x14363008720857f 0x1102296c6030e69 0x14ec0df44418866 0x171e30885c6837f) (w 0x45a1b6c05b06d9 0xcb449141178a76 0xe7623e839c8c07 0x146a26bc4d7068d)) (q (w 0x181c373451b8b96 0x11be02d846e8c1f 0x180a308c5ff0da5 0x16c56f46038386) (w 0xfe630483f88c73 0x1a8616882cb000d 0x2432369c37b0885 0x1e842cd46e78a9e))) (q (q (w 0x166e19282f7154e 0x116a390c45d0c6d 0x2c22398c2cb0312 0x20fa3a0c7db0256) (w 0x1dbe30387b10256 0x30a23cac6070ecd 0x1a623e3c325139a 0x1a1c1f984bf13c2)) (q (w 0x1f2630387b08d33 0x27ea3f0c607107d 0x205647e87051282 0x216e2538afd0301) (w 0x22363bf80dd102d 0x1e04470c0dd0cd9 0x12640c048ef9032 0xa242cf49058dae))))) (q (q (q (q (w 0x37431d490d881a 0x248e06e8182921f 0x24da20cc4c70831 0x8ac5af49278d2e) (w 0xfac5e0422b9aaa 0x1e6418b88409263 0x237c1e3493793fa 0xb5c067844c9283)) (q (w 0x2a0425e49438866 0xecc26449478976 0xf741bd85488993 0x24bc0e980870b0e) (w 0x26bc22149678366 0x44063497d8566 0x2d8c412417782ee 0x24ac5aa4997903e))) (q (q (w 0x2e0c242492b96c6 0x1fee3fd8aa89337 0x31ca4cecb8d0215 0x1e52143c287081a) (w 0x89c19d440d8112 0x4b43e2433b8446 0x95c12d88f70f16 0x26043b247c5838a)) (q (w 0x226c11f88070f8a 0x13dc43b87af09c2 0x88c1138c351522 0x260635f88548f8b) (w 0x20f44c080110491 0x30d410d823f0f8a 0x26a23e2c223044e 0x1e5c071826f147a)))) (q (q (q (w 0x1dea4c0c76b0f46 0x10e443088130786 0xd542ed85a11302 0x13dc25f81c505aa) (w 0x4419d8a9109c2 0xf0e35c84428677 0x1ffa19dc33b0f89 0x85c4b544438606)) (q (w 0x17742878443101e 0x89c02d85f10b42 0x23f210bca910446 0x1e8c3cb83f304de) (w 0x2a4427084f7042e 0x88c11385f10b42 0x5443b5421780b6 0x13dc25f87a307e6))) (q (q (w 0x85c1648a9109c2 0x1a64320884882a3 0x8fc19d805b02a2 0x54654884e10f8a) (w 0x494424805b0061 0x8fc418877f05f2 0x88c54884e10436 0x20a2018c0110592)) (q (w 0x1c1c1a686d1147e 0x129c36486c50d2e 0x8fc01883f3025a 0x17c42d084bf0436) (w 0x16c11182271522 0xfcc2fb40318022 0x1e643d182f905ea 0x13dc25f821b0062)))))) (q (q (q (q (q (w 0x2a442f885a109c2 0x1e62018c223044e 0x59425342178492 0x2ba0b2c4bf025a) (w 0x95c00e85fd0c92 0x138411f81651052 0x30d410b83f3024e 0x86c54884f7044e)) (q (w 0x216a057c0310446 0x1d3c00e812d0112 0x12fc057805b04ae 0x30d410b83f3024e) (w 0x86c54884f7044e 0x20c2057c0310446 0x54401880af0492 0x89c61a821b0f8a))) (q (q (w 0xc654884e10446 0x31c00886bf108d 0x30d410c823f0062 0x13bc1118227038a) (w 0x114a018ca9109c2 0xb6407c89d9019e 0x147a057c1c5089e 0xc454880af06aa)) (q (w 0x2114427898e815f 0x5460398794819f 0x2b320b2cce10931 0x70c19b83570062) (w 0x11c02e42178022 0x16dc0fa404784b2 0x7d6315872e80bb 0x214210cc1ff0a81)))) (q (q (q (w 0x366440b42d98c1e 0x2be4164877e8677 0x23fc325435590fe 0x554315826306aa) (w 0x1094586801100b6 0x2e542d088e9038a 0xadc17c8125158e 0xcb42fa822105ea)) (q (w 0xd544d2821c86ab 0x70c6a688e9038a 0x2024086421d972a 0x176c04f86f91202) (w 0xf1c4c78b730736 0x364c0a588df001e 0x40412585890a9a 0x1a4431587071442))) (q (q (w 0x16c0e281550c2a 0x89c2f584bf0022 0x98c00e8125045a 0xcb456382f905ea) (w 0x13dc270856d0442 0x11244a0410d843a 0x7140868aad1286 0xbd4277841511d2)) (q (w 0x8841968ac705f2 0x43610e84f709c2 0x98c0dc811b0039 0x10944a180d70bfa) (w 0x87427085a101b6 0x17640e2801100b6 0x70c0868bc50be2 0x250c06b411b865a))))) (q (q (q (q (w 0x46c05c82b7084a 0x4345e285f10bb2 0x138419681c50386 0x13dc4c640b9843a) (w 0x30b414182210bea 0xcb405c89350c6a 0x4461a844e8173 0xbe4140845a81af)) (q (w 0x2244ad410d85ee 0x46e2fd83e90f4a 0x17429d82a10c5d 0x11d4228421d9aaa) (w 0x149441c422d8806 0x30fc41042839076 0x108c25784fe8543 0x24ba1aac5f30b2e))) (q (q (w 0x21c250444383fe 0x12662048bcc88eb 0x872277c6cb0cb5 0x153c6d7421d8456) (w 0x17de18f8d9c8457 0xf7228cc48b0a31 0x72c645858114b6 0x1a4437f8035123a)) (q (w 0x214c42a852500b6 0x1d2a01ac0930022 0x212401980250742 0x98c1f9884b0572) (w 0x1ddc0dc858d08be 0x213c2ed82c90b42 0x21444298525108a 0x176e22b801110aa)))) (q (q (q (w 0x188c58a87130b69 0x2f3c1ee820f0746 0xa5420e81e30ab2 0x10d432885930b42) (w 0x322c2a281cf06f6 0x172c15e85db0a9a 0x1fcc04987c1109a 0x215442888530a4a)) (q (w 0x1c1434886ff123a 0x115c008805b0d0e 0x212c59b8776839f 0x73c42b845d08c2) (w 0xb620e7c01108ae 0x49449644358022 0x1ddc06f8af91006 0x55435e862b108e))) (q (q (w 0x251a2a2c01100b6 0x404178885912da 0x329c13181b70172 0x213c60482b9058e) (w 0x214442985250fe6 0x31aa0dbc01110aa 0xf741d181bb162a 0x354019803f1006)) (q (w 0xb242a2884b036e 0xd40e7843510ae 0x1a1c35e86ff0e0a 0x214429281550d22) (w 0x213c02d885510a6 0x4442389890126 0x215c23082d8806b 0x1ddc218879b12de))))))) (q (q (q (q (q (q (w 0x20a4422884f01ea 0x4402d81550c56 0x1e6c0c78c7a81eb 0x200431c812b1092) (w 0x214c07a82b904c6 0x44414805b0fe6 0x44423884b005a 0x8a406b885881eb)) (q (w 0x15bc0c781951266 0x15a4051809f0ada 0x1a4438186ff047e 0x741d1885303fe) (w 0x3d40e580271576 0x20a4049805b1096 0x15a2013c011005a 0x2aec38183a30b0a))) (q (q (w 0x20a442981ff0396 0x16c34886ff0fe6 0x215c2d082ba81af 0x1dda07acb5f0bde) (w 0x117c42b81b78592 0x4402d84770582 0x15bc42c80f5097e 0x214c1d185690ada)) (q (w 0x2d5c3cd40f58022 0x200442481250256 0xcc15c82630c72 0x213c07a83dd1992) (w 0x20a442981ff10a2 0x47438b86cf0fe6 0x16c01686910dfe 0xb404980d70022)))) (q (q (q (w 0x211c01a80270022 0x1d42013c0111312 0x1a444cc81ff0c16 0x20a401ac01100b6) (w 0x35e00e801110a6 0x3d63a8812510c5 0x11dc37485ab12d5 0x18ec21d84370d46)) (q (w 0x4743678843109a 0x4425f83f700b6 0x80425c80890936 0x6e438083eb03f6) (w 0x251c13183a30b26 0x18ac3a880f516a2 0x16c343870511ee 0xb442a88510a4a))) (q (q (w 0x211c01380d7003a 0x5f207ac01110a6 0xe9c09480ad01ce 0xfcc32882950112) (w 0x149407a81011092 0x18ac363870510a2 0xb442a88f70d0e 0x210c02d82a9003a)) (q (w 0x1d444c480170f82 0x211c01380d705be 0x1afa013c01110a6 0x7412580270022) (w 0x249c00e40d7804e 0x312c49c40f58bfa 0x4402d80f48203 0x232418b87aa81eb))))) (q (q (q (q (w 0x1400180d682fb 0x73e40a86868397 0x1d643a1849f0eb5 0x2e0c32042b98eae) (w 0x20cc37d88ac8577 0xe261c481ca87ef 0xd341a4823f1b2d 0xf142fc80ee8863)) (q (w 0x17641d683c9000e 0xd45be82bd058e 0x7402d882902ba 0x11f422b83891096) (w 0x2442781ab181a 0x214c0018005004e 0x1d4201ac0f50022 0x4841d683e916fa))) (q (q (w 0x212c36d803503d2 0x6ac60680fd0712 0x9c0048011109e 0x26001800501ea) (w 0xcfa01ac0fd03cd 0xff2077c5f3172a 0x1b1c25584a90836 0x183438681551396)) (q (w 0xbf431a893681eb 0x4866f08b4481fb 0x1ec20f4c5810c21 0xcfe3d285110caa) (w 0x155c38d82930a4d 0x168c30385d1196a 0x1c1c2ba869d0aee 0x1e9c30a86830c22)))) (q (q (q (w 0x1434303879d0f22 0x11a408e87170b46 0x1e943d8860708c6 0x7a43db4389867e) (w 0x181c19f8389023a 0x1eb20f4c7b10b46 0x308c3d885a30a1a 0x7a43d8865508ae)) (q (w 0x252c4978d2c83d3 0x6cc294433f83fe 0x186c0da864f1a12 0x344c19f8243048e) (w 0x368c31341b583fe 0x63c4ce433f864a 0xff638488c48713 0x1e2c0fb80dd0fb9))) (q (q (w 0x22a446989bb176a 0x22e41fe860d0c02 0x224008882310ee 0x1d9405f8807049a) (w 0x64c6e087e887fb 0x1e2c23a80a2886b 0x208c5d2825903e6 0x238221bcdc10022)) (q (w 0x10dc0cc88a90c1a 0x9fc1fe84350f16 0x9fe13180111046 0xa3a1fec45d08cd) (w 0x9fe008827f0532 0x192446886070bf9 0x10ee2ff8734886f 0x201c43184350ec9)))))) (q (q (q (q (q (w 0x1cc41794437886e 0x6cc46242f38646 0x1d9404480111046 0xbec0fb88d10bfe) (w 0x274c4698807086a 0xb5413f8437024a 0x444878822886b 0x116a21bc4350f16)) (q (w 0x9343ee4475859a 0x6643b280dd08fb 0x94419281f708ea 0x180446888a911a6) (w 0x22e421b86070c1a 0x1e2c13f80111046 0x1a5221bc807086a 0x1ebc19184a991e2))) (q (q (w 0x9fc2fe86490d82 0x1e2c008882301ba 0x234a255c89b086a 0x180446888a90872) (w 0x21dc45c86070c1a 0x2a9c1a184e48a4f 0x274c0398887050a 0xa1643b88b9064a)) (q (w 0x120c4e48a7f0bd1 0x232c5a886870ade 0x21e417b82fd063e 0x149c255828511a6) (w 0x4441180dd04fe 0x201c21b80890eca 0x232a142c4350f16 0x135417b82fd0ff6)))) (q (q (q (w 0xc7e30688d310f2 0x183418f887913a5 0x6640c688a90f5e 0x22406e8765050a) (w 0x444118807086e 0x9fe21a878b04fe 0x33ca142c1991151 0x149c0cc8765049a)) (q (w 0x201c30688a91196 0xc7e44d827f107a 0xd5c17e81370431 0x1a4c155873c8687) (w 0xd0c11f8703026e 0x7fc44d80111046 0x64468f4343907a 0x17f432483430332))) (q (q (w 0x10d604489568687 0x9fc40383431195 0x19cc3d74343863e 0x1fa410c83351396) (w 0x1b1c3f1835705fa 0x110c07a433582aa 0x1ad40088823047e 0xcd443a87e30002)) (q (w 0x3943c58193118a 0x199400c808b01da 0x255c34a80a50e1a 0x4dc00888230bfa) (w 0xd0c454831f100e 0x644d827f107a 0x201c00084350ec9 0xc7c44d827f107a))))) (q (q (q (q (w 0x29644385f28003 0x3d64ba865b0a39 0x19144cc81fd111d 0x7fc30541fd8fb6) (w 0x60c32289991196 0x208c40380dd0112 0xc7e13f883d0022 0xce40c6894f0149)) (q (w 0xa1429340a589da 0xc240da42858c1a 0x4c43d780a511a6 0x266437f89830256) (w 0xa1434886870d2a 0x22dc43a87e301ba 0x232c0ff80111046 0xa162708afe814b))) (q (q (w 0xc2630688a912fe 0x201c18f80a50ec9 0x296000827f107a 0x1cc4a7802111a5) (w 0xc242fe862d0fd2 0x413f88070326 0x6ca000c0a50f16 0x231446581ff0112)) (q (w 0x20f40088823100e 0x6000876504fe 0x183445489bb12fd 0x22e4052878b0002) (w 0x23e4403400190ee 0x6000885500b6 0x6a010c19718e9 0xd140bd40a588c2)))) (q (q (q (w 0xc261d182e484ff 0x7dc25d880505f1 0x15bc58a85670746 0x322c2c18702863f) (w 0x189219ac691123a 0x115c30743438022 0x10d623c878d0f0e 0x239221bc30f0d05)) (q (w 0x2dac4c744838b46 0x1c4461d44ab89c2 0x14a638487868a4f 0x10d41818d010ed5) (w 0x10d428b45458eee 0x1dfc06a8ae08aaf 0x11c42a2878e8ab3 0x92c0ab868d0e4a))) (q (q (w 0x55e00e87750eee 0x33222a2c17b0eed 0x221401786c70ef2 0xb422680ff07d6) (w 0x1dfc1c283ff1566 0x1dec3c284e309e2 0x1e3c25f8157086a 0x1ddc2a283170ed6)) (q (w 0x138c2788b6b0f1e 0x1e3c2a283170ed6 0x1ddc21a877b0f0a 0x263c21a8b6a805f) (w 0xbc27087850ef6 0xc49d8b7c8a8b 0x42c01680ff0336 0x263c2a283ff1566))))))))) (q (q (q (q (q (q (q (q (w 0x1e1401784f309ee 0x155c0ab84350ef6 0x2241268528805f 0x443b986070217) (w 0x55e00e802f0f1a 0x14a60178435189d 0x55e29481570e85 0xb4c10b8bd90f8d)) (q (w 0xafa10bc32508ea 0x445d1809716a6 0xb341dd82f8812f 0xffc55980ff1b26) (w 0xc940088c3500ba 0x13845b583ff89c2 0x85c0c88097131e 0xbc21a877b0f0a))) (q (q (w 0x42c3b8409782ae 0x443b981990e86 0x25c3c78601005e 0x1b8204bc4350a3e) (w 0x1e3a085c601061e 0x4137810b0956 0x4ac28b80110ee6 0x1dec0fc876b086a)) (q (w 0x25c3ba802f0f0a 0x16dc36d8d628217 0x156434a41578022 0x1e3c300812b02f2) (w 0x7e43b5810b02ae 0xbc21a877b0f0a 0x72085c0970eea 0x181c2fe864910c6)))) (q (q (q (w 0x6643a1810b0f1a 0x147c0c8876b0256 0x10d404b8775005e 0x130426187ca805f) (w 0x5e60ff86fc8217 0x9bc132826d0369 0x1a440bc86650dfe 0x77400041b58bfa)) (q (w 0x1e842ca8aa683bb 0x9b63068818842f 0x19b438382a10b1d 0x183449044358c2a) (w 0xabc33787050b1e 0x98c000843504da 0x16840088cef13a6 0x8845e282d512c6))) (q (q (w 0x4419282490386 0x11d63068780886b 0x9b43068a830731 0x740088cef0d2a) (w 0x2f1416a8435024a 0x4412481c30442 0x11f43ac4435864a 0xdec1e184a688fb)) (q (w 0x364c00980490d36 0x138425f81250296 0x1a6c35e86d28787 0x4c2c880490e16) (w 0x274c6108263000a 0x33bc23e83f30786 0x6440cc84e1003a 0x2f142eb82d5086a))))) (q (q (q (q (w 0x88422d85a11746 0x9240fb820912c6 0x273400880c70002 0x160de81c3064a) (w 0x444b185b71455 0x8ec3038cfc8093 0x19143ca89990112 0x8bc11f817f0d2a)) (q (w 0x8be67785b70bd6 0x66411785bb0c49 0x10440928011003a 0x9ac0a5805f07ce) (w 0x12456c8325158e 0x49c566422f800a 0x70c192801106ae 0x446aa8a2a824f))) (q (q (w 0x49c1178249864a 0x1412484e1000a 0x52c0078020845f 0x116c27b84e1158e) (w 0x27340cb810d1322 0x23a400281c3064a 0x23d4412414b845e 0x98c2d08d650e42)) (q (w 0x49425f82f50be2 0x264422d82d5044e 0x27340638357021a 0x52c00281c3064a) (w 0x2bb40c042278022 0x92647a8649045f 0x182422e85d30e46 0x27b434a43c39aca)))) (q (q (q (w 0x12fc390881901da 0x98c17a82211746 0x52c19280c70786 0x4416a82270326) (w 0x1d6c0448ba08787 0x2e8c25f87211032 0x2ed44e9822104c6 0x52c06383c3024a)) (q (w 0x441138193003a 0xb0412486d88787 0x98c56c81251aca 0x166c4b184bf13da) (w 0x31c1e185a1154e 0x64c008814b000a 0x34120a5c2d5044e 0x60c321897919fa))) (q (q (w 0x20943b380ed0112 0x7406382d50296 0x52e11381930022 0x57440c86790f01) (w 0xb6c10b85ba844f 0xbd456c81bd0386 0xc94002814b0092 0xb4c3e340058022)) (q (w 0x2242024c005059a 0x2904326414b8c1a 0x1b9c3b0421782ea 0x1d0c3b387950a26) (w 0x85e10b82498112 0x173432181d31b0d 0x4412482170306 0x16242d08674842f)))))) (q (q (q (q (q (w 0x19144798a210b9e 0x153c303824d0c86 0x20943a6881f0306 0x33bc10b8c5f15da) (w 0x12419280c7003a 0x25e46d342178022 0x60c330864303ee 0x311c566424983a6)) (q (w 0xc9400882170332 0x23ba10bc049000a 0x16bc25f83c382ba 0x27b419284a904c6) (w 0x31b40088cef0022 0x18ea21ac2170092 0x124677821713da 0x44113445b8022))) (q (q (w 0xe3412c803c844f 0xf4461383dd0572 0x2e8c2be836f0792 0x311437a8227097e) (w 0xc9422d80870112 0x10d43e389ed18da 0x12400e8217000a 0x12a41318011018e)) (q (w 0x85c4f6832519de 0x311201ec0110092 0x1265898633053e 0x2a0c3ad80ed11b1) (w 0xfa428942179032 0x14393803c844f 0x20340ff888e800b 0x743cb874d1042)))) (q (q (q (w 0x18ec095875e807b 0xae631d831b0d2a 0xc6e00e860d0b51 0xfb21e4c60d0eb5) (w 0x2243b181990872 0x263a21ac8b510e6 0x11e460c821d07fe 0x1413582d50efa)) (q (w 0x12821ffc011064a 0x1d8c35b843503fa 0x6440cc87890f5a 0x22cc0088821032e) (w 0x233c1ff883b10e2 0x183445383ed0c02 0x16c0fb8873116a 0x18041f688cf0872))) (q (q (w 0x21cc45a860d114e 0x7f40ff87e083fb 0x7fc41688370872 0x11ec05743ed83fa) (w 0x7bc3e38127015f 0x9441ab887b0502 0x441f68325000a 0xd1a093c1f700b6)) (q (w 0xdf2140c12708f2 0x8ec1bf865f136a 0x2240e980e307f6 0x31c3b488bf1192) (w 0xedc02d8011104e 0x1e3c44f8dc103d6 0x18043e188c110fa 0x115c0fe8201034a))))) (q (q (q (q (w 0xd1c02d82d3091a 0x8ee11f81270502 0xd9c3d08a190cb5 0xd3c11d887b05f2) (w 0x1764244805b0022 0x7dc0938281068e 0xa0619084d68477 0x49c02d823b06ae)) (q (w 0x49c02d8347059a 0x1da211dc51f0a3a 0x99c528437d8c02 0xabc0e681d104e2) (w 0x180441341cd8562 0x37b20e8c05b0022 0x49e093823b0c02 0x1df41ab89711831))) (q (q (w 0xc6c2fd89ed064a 0x7dc02d8011024e 0x58436d8354824f 0x16dc61a8d55079a) (w 0xc945da877d1832 0x16c00885fb13da 0x11e416b83fe82c3 0xc9400289cd0866)) (q (w 0x180443e423b80b6 0x33bc06e809686ab 0x232412685ac812f 0xdf404b86010112) (w 0x65c008823b03a2 0x16c0fb81610332 0x924205423b824e 0x22402d8347064a)))) (q (q (q (w 0x4430388248493 0x25c124437f80b6 0x66411d879506fe 0x16c0088161032e) (w 0x211dc12703ee 0x190c4bc81cd02ae 0x37b406e80890306 0x66430087750e9e)) (q (w 0x20ac18d87e1032e 0x4411d8ce9106a 0x49c0fe81ff00b6 0x73630688a6824f) (w 0x31c0fec0dd005d 0x197c4bc8b5b055e 0x16c00880890472 0x135c12b837d0477))) (q (q (w 0xb540e8823f04c6 0xd1c2fd805b024e 0x25c4166828c8493 0x1e52166c05b0022) (w 0x6440cc87c9111e 0x223c3e4431b80b6 0x2d44bd8d4702a2 0x258414c81ef017e)) (q (w 0x4416687e10636 0x92411f812700b6 0x2b340578726817f 0x2be02d80050022) (w 0x66404b87dd0f29 0x441bf80af032e 0x1552057c23f00b6 0x25c416a847908ca))))))) (q (q (q (q (q (q (w 0x141d2829f015e 0x49c02d8011017e 0x2c62540af8492 0xe943be8c19158a) (w 0x2fe4b8805b0022 0x25c405f877d0519 0x16c00880af13da 0x180c6b840af8492)) (q (w 0xa6402d8011051a 0x31c6068450817f 0x1bcc33b82af01c6 0x30c1eb85230ace) (w 0xeec0b081db12c2 0x27341b383cd0ada 0x98c2db8d55186a 0x4413681cd0532))) (q (q (w 0x27b416a847505a6 0x176422840e380b6 0x1f443e38b3912c6 0xa341478465000a) (w 0x444f682d301c6 0x16c14c8357024e 0x2ce458640e3815e 0xa3c23280bf000a)) (q (w 0xa6402d8011051a 0xeec1ff8156817f 0xb4c2db8c3506ce 0x55e126823a82a3) (w 0x49c0a8837f0f2a 0x273402d8199032e 0xd5c14c80e3017e 0x2fe057826300b6)))) (q (q (q (w 0x6640e8815706f9 0x25ca071c05b032e 0x38c2fd415186f6 0x2fc02d80af06ae) (w 0x33ba057c12704c6 0x8a017c0dd005e 0x11a011c51f091a 0x11e02d851d09e6)) (q (w 0xdf205fc6011191 0xa0414641578112 0x58614d805b0022 0x8a0edc28100b5) (w 0x6f4114837d0332 0x7e447183410112 0x2c3450c80c701da 0x76c24880bb0186))) (q (q (w 0xd5405f81d302c2 0x16c008834703a2 0x2bc14d8263024e 0xb9c4c288628047) (w 0x5863f0876f0f2a 0x76e02d8351015d 0x76c169804702c1 0x30c1f38a19020a)) (q (w 0xcdc248828d0026 0x4401183250672 0xbf4131812700b6 0x16a011c0af0536) (w 0x8e0578023069e 0xe62023c2d300b5 0x33341eb4161825a 0xcdc248828d0186))))) (q (q (q (q (w 0x444f685fb064a 0x2bc011829b00b6 0x19f44bc8a0e8047 0x2be0e9826f05ce) (w 0x1d02061cbd30001 0x3743ba41db8112 0x8a62cf800083df 0x159a11dc3251625)) (q (w 0x74c292823d0dda 0xd5c0cb82da8493 0x223a140c05b0022 0x6643e48795049a) (w 0x2c4c4f687e104d6 0x8c09381bd05a6 0x2b22146c05b06ae 0x144e98627067e))) (q (q (w 0xf409289d28533 0x443a6824d0e3e 0xf6011812700b6 0x28ac64d85d90531) (w 0x944589822112c6 0xa6602d826b0022 0x49c0b285cd0e3d 0xa042ec85168537)) (q (w 0xabe2708ae70546 0xa6a166c60b0ec5 0x19144cc823d03a6 0x9ac093803d120a) (w 0x65c14c82af0332 0xa34011805b06ae 0x19843068a82807b 0x44136812701ba)))) (q (q (q (w 0x27b416a847500b6 0x94201ec05b007a 0x1834419428d9806 0xb9e30687a48537) (w 0x2d84095814b01e2 0xbb42c8812507d6 0x25c4000829b04de 0x440e689ed04da)) (q (w 0x1c144c183a50b42 0x49c11f82390cba 0x16c011803d051a 0xb54491876a8297) (w 0x16c00887c90f2e 0x7be16a81ee839b 0x16c00887e1101a 0x8e44ae86628537))) (q (q (w 0x60c14d8127047e 0x8e4331862b039a 0xf41468127047e 0x16c0a5826b0046) (w 0x52e2ec851e807b 0x16c0c8860112b1 0x180446741cd8bf6 0x17ec0a583468537)) (q (w 0x135c10d82f5039a 0x8e4331862b0046 0x52e01e8127047e 0x4645857f0491) (w 0x1b6c05f859903a6 0x8e432f86e50296 0x7440118127047e 0x7320a5c03d0536)))))) (q (q (q (q (q (w 0x198433180970c56 0x49c02d8011047a 0x5d204bc5fb03a2 0xdf404b82ab049a) (w 0x52c1ab819901c6 0xd1c0e885fb05aa 0xf6093805b007a 0x2fe0e881d3017d)) (q (w 0x147c23c8cef0305 0x16c00885fb068e 0x49c11e86630c56 0x147a04bc0bf012e) (w 0x17ec04b8197091a 0x1f4a04bc05b068e 0x38e16980bf8c1a 0x33e413781d30cad))) (q (q (w 0xb4c5dd849719b6 0x4436d89dd0002 0xcdc19282fd0046 0x16c01e80970666) (w 0x6640ed87948297 0x5d64f6812700b6 0x7364f6812f130d 0x266411e81d30815)) (q (w 0x5d40e682eb0cfe 0x52c1bf87e10f92 0xbf404b83250672 0xf6093805b007a) (w 0x8a204bc51d13d9 0x1b6c20583eb015e 0xbac34086c7094e 0x12fc2708405025e)))) (q (q (q (w 0x49c3f08175012e 0x9ac3e4837f0046 0x25e02d834713da 0xa340e181bd0501) (w 0x52e02d83251626 0x6f414082570819 0xbf401e805b0386 0x8c4f6814b012e)) (q (w 0xa8c4bd4175868e 0x16c12c840c839b 0xd5c0cc840c83a3 0x5d462281cd03a2) (w 0x27b40a5809705fa 0xf4011805b068e 0xdf43aa8438812f 0x11c04b414b8112))) (q (q (w 0x170c0448314808f 0xf402d819902ae 0x2ba0bac047012e 0x10e467c89cd05fa) (w 0x72465289dd0002 0x170c3e38bbb092e 0x8c093805b0022 0x135c0ba8047012e)) (q (w 0xd5c16a8382808f 0x16c0ab819904ae 0x1cc0a540af837a 0x10a2093c1c500b6) (w 0x2240b287430a26 0xabc02d801115da 0xb5413581bd0532 0x16c0938199066e))))) (q (q (q (q (w 0x25c02380af0046 0x14542fa414b807a 0x6640a583750062 0x6f40578337024e) (w 0x25c01e805b008e 0x11e04483c88063 0x16c12b8259017d 0x4940958a2c815f)) (q (w 0x11d417380dd0732 0x9b41ab8193031a 0x38a05fc05b0022 0x8c54180bf066e) (w 0xf402380af0022 0x16c04b85fb0b86 0x152a011c60d0062 0x16fc6dd403182a2))) (q (q (w 0xc1c13482e8807b 0x16e0fe8ce6808f 0x2011c0230039 0x16640004097990a) (w 0x2fe0118678815f 0x1cb4071c0230fe1 0x52e011886a824f 0x214a0a8c0230c75)) (q (w 0x20e20abc8590906 0x1024000417596aa 0x73613e80008393 0x17120e8c5970001) (w 0x253400041db8b16 0x926011834c83fb 0x105212bc58b051d 0x8c23b426b8b16)))) (q (q (q (w 0x9f62db800084db 0x1742140c0230ba9 0x100c000428d8046 0xa662038000851f) (w 0x105a14dc58b0825 0x103c00042af8b16 0xc1e2ca800085cf 0x162218dc0230bc5)) (q (w 0x8c2f243338046 0xcfe01185e6866f 0xd22144c2890001 0x2af400043418046) (w 0xd262c58a86868f 0x5721a6c02314a5 0x2b94000415d8046 0xd465b48000869f))) (q (q (w 0xa921aac0230cd9 0x162c5ed42a58b16 0xd9e5ee800086af 0x1a1208ec0230239) (w 0x8c2fe43758046 0xdfe011861486fb 0x5521c1c0230d0d 0x8c34841558046)) (q (w 0xe9601186928733 0x1a521ddc7d90001 0x8c61e43c98046 0xfb646b800087cf) (w 0x2daa1fdc58b17f5 0x162c56d43ff8b16 0x10164b280008807 0x1f92203c6b30001)))))))) (q (q (q (q (q (q (q (w 0x8c52e44098b16 0x98613080008817 0x2206c58b0dc5 0x162c0df41df83be) (w 0x103e5618000837f 0x1a8a209c58b1785 0x8c32844158046 0x10a64ee8000882f)) (q (w 0x1aa221ac58b1855 0x32ec00044398046 0x11d665c800088b7 0x21d8c3b10001) (w 0x162c5e24477986a 0x12462c5863288fb 0x1b8224bccd10001 0x33fc00044a18046))) (q (q (w 0x12a60118562894f 0x2242c0230909 0x8c2d944ab9aaa 0x13ce011870289af) (w 0x1c2228ac02315e5 0x8c38645238046 0x150601185408a53 0x1c522a2c0230d75)) (q (w 0x8c24f45558046 0x155e2c58c18893f 0xcc22acc0230e31 0x8c39943318046) (w 0x159e011873a8ac7 0x29a237c58b08dd 0x81400040a78046 0x15d6011873c840b)))) (q (q (q (w 0x3620a6c58b0299 0x178400040d98b16 0x6ce01181b28aef 0x18a2064c0c90001) (w 0x162c08b457f8046 0x15762ae8000822f 0x19022c0c58b10d1 0x8c43245898046)) (q (w 0xf5e1eb80008b1f 0x2b122cac9e70001 0x8c12e45978b16 0x1666011888284bb) (w 0x30e220cc0230831 0x8c160459b8b16 0x167e011892c8583 0x215fc58b057d))) (q (q (w 0x162c0dc402d805a 0x87e2c5821e8373 0x23a2d4c58b17e1 0x8c47e408f8b16) (w 0x16b64e880008b57 0xcaa212c58b0849 0x16e4000432b8b16 0x16ce2c589468b5f)) (q (w 0x22dbc02312cd 0x8c4cd410d821a 0x16ee01188008b73 0x23ba2dfc0231635) (w 0x8c4ab45c38046 0x17602e80008b8b 0x2143c2870001 0x3f400045cf921a))))) (q (q (q (q (w 0x17462fb800081fb 0xaea10cc0230431 0x8c0e742bb8046 0x87400041cf8b16) (w 0x8b61168000843b 0x10c22e9c023145d 0x162c23244318046 0x486090800088cb)) (q (w 0xcd224cc4990001 0x8c0bc43358046 0x6d601181b482f3 0xf0a258c58b0961) (w 0x162c02443c38046 0x8e01182b88093 0x35aa000c03d0001 0xfdc425403d89de))) (q (q (w 0x7d60fa81548573 0xdb2181c30304fd 0x12a4175436d890a 0x4be09784cb061e) (w 0x7661cc852503b1 0xfde41d84151071 0x12a64558a6f0f61 0x322a277c19700b5)) (q (w 0x36bc406458b8a9e 0x5722eac83b1072 0x36bc40745d7897e 0x16ea2edc85110a6) (w 0x57440c45e184de 0x14b441345e388f2 0x115c25f85e28bcb 0x206422b85d68bc7)))) (q (q (q (w 0x10be409881d085e 0x10bc2f3c655104d 0x178e22b85e3104a 0x17a655382a30691) (w 0x20942f5c4570ca9 0xc945cc8ba28bdf 0x94c12b8b9a8bef 0x20744098c0d182e)) (q (w 0x17e417e85088bf3 0x94c12b85f7101e 0x204c6068c17003a 0x131c0ae4253903a) (w 0x178c22b8253102e 0x17943cb84791032 0x1e5c22b84791032 0x17de22b815c8bcb))) (q (q (w 0x1794412815b0039 0xc94024415b903e 0x56c40785e711d2 0x115c409881d03c2) (w 0x10ea024c5e5104a 0x56e412879708ae 0x56e0ad85e9104d 0x203c41284570035)) (q (w 0x20640ad85ef104e 0x1262f185e50092 0x1243cb83031019 0x2bfc57687da82b7) (w 0x1e5c0aa862b0bc6 0x56c4078049101a 0xad61b782b482b7 0x7642b282030771)))))) (q (q (q (q (q (w 0xe6437f881f0542 0x204440d87cb0d56 0xee6410838f0607 0xee41bc842b176d) (w 0x133c201856d056a 0x209c25f84c709a6 0x204c40e852d02ba 0x424024880d08ae)) (q (w 0x4263cb815b1032 0x12d415083eb1875 0xf8c1b483ad0e1e 0x12fc26384cf102e) (w 0xdfc296815d0e0e 0x206422b88111036 0xedc2e5879702b6 0x20744098109181a))) (q (q (w 0xda626a84368213 0x15b441083e30605 0x9b426384cf0806 0x1b3c1b488270bc6) (w 0x12041db8825023a 0x2064084877311f6 0x2074024880d02b6 0x1263cb84571026)) (q (w 0x10ac2be85d90549 0x33bc1e44109976e 0x70c0ed8c0f0256 0x166c5db842b0212) (w 0x205c25f8813103a 0x144068797098e 0x2b741fd41098092 0xa9617e848482b7)))) (q (q (q (w 0x15942b685850bea 0xdc41fd82a10746 0x166c409881d1772 0xc0e1cc86ff1042) (w 0x203c18185c71049 0x12fc02484570212 0x17dc3cb84c7102e 0x15b412a89968213)) (q (w 0x24944c7874d0806 0x204c40e848d0916 0x42440c811d0dee 0x55435e803f19de) (w 0x12440b80c708ae 0xc0c475880e8607 0x205c0aa86bd007e 0x31c22b8813103a))) (q (q (w 0xc0e08488190092 0x2940a683f50ee5 0x204c40e88250806 0x20642708049018e) (w 0x33ba052c3030212 0x203c0528369891a 0xc0c270851d1492 0xee602481091032)) (q (w 0x203c00286691019 0x1e5c0aa80a50c56 0x56c0dd83b90092 0x42440c830309c2) (w 0xf22052c049103a 0xfac25c8109824a 0x204c0f584df087e 0x1af401f8817103a))))) (q (q (q (q (w 0x56e063845702aa 0x14b440c41bb8092 0x1e5c22b81bb0607 0xc0a0ddc0a5104e) (w 0xda4413879708ae 0x12602480a50376 0x209c02486551049 0x17b2024c457014a)) (q (w 0x205c1f58af9024a 0x18ac35e803f087e 0x33bc27a877302aa 0x11e40f5848d018e) (w 0x204c40e85eb104a 0x56a052c04908ae 0x56e23c8cef08f2 0x14740c8801b101d))) (q (q (w 0x56c41284f708ae 0x352c02480a5104e 0x6e02480a5104e 0xfe01f89b506fd) (w 0x344052c29d05ed 0x1240a1816b016e 0x33bc2cf40b78842 0xf2c606415b818e)) (q (w 0x209c07d81690bde 0x108405b832f064e 0x204c40e8cbd18aa 0x56c2eb80490286) (w 0x50c00d881908ae 0x120c41340b78092 0x5b417e832f0377 0x2d5c41283cb1042)))) (q (q (q (w 0x23ec23f848109d6 0x1240a18813103a 0x2a842f341eb816e 0x3154210829b0196) (w 0x206422b815d097e 0x2dc41280490036 0xf2c48940cb83d6 0x2bdc2758b570536)) (q (w 0x32c607848f090e 0x20740a180b703d6 0x20ba05bc0491026 0x184c09a818100ae) (w 0x3ac0ae83910216 0x1b1c315803f01ce 0x55435e844102aa 0x20443dc881b018e))) (q (q (w 0x205c00d881908ae 0x2afc08f809c8197 0x1d3404080b302e2 0x57425f872b07d2) (w 0x204c40e80cb11f6 0x6c40c804908ae 0x305c5e540eb902e 0xcbc1b982b50102)) (q (w 0x34415385f28217 0xcbc0598171085a 0x58c05240b38092 0x3546f840a5865e) (w 0x2940b581250792 0x2cc19780cd011e 0x12400d80b70926 0xcbc2f9842b0692))))))) (q (q (q (w 0x3032047c4bf0092 0x207425f808f0216 0x127c06380491026 0x206405b88170ee6) (w 0x206422b815d0036 0xf445e5408f8036 0x11cc27d85f5182e 0x20a052c32f181a)) (q (w 0x17cc1a482a70386 0x23c05282b5085e 0x124409881d065e 0x205c3b9849f018e) (w 0x33d400d8819016e 0x115c05b881701d6 0x2062041c01b1032 0x23e25f801b0bee))) (q (q (w 0x115c19c8a8d06e9 0x115c40785e7014b 0x2092059c8250092 0x47422b87170502) (w 0xc045c78588816f 0x16942d3827f0d4a 0x2dc1ca8375019b 0x2094059815d077e)) (w 0x115c40887b91036 0x20c406801b1032 0x83811e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139101174407282),(2,139102583791803),(3,1026919682631073927),(4,16711606407),(6,1026919682631073931),(8,1581239),(10,657604719695413264),(13,1013429225384730678),(14,46),(16,8412728719690920632473),(17,837755302261940246),(19,963870935370252352),(20,7342524800849396482188),(22,12550856818),(23,1013409981917487127),(24,13208508324554551681062),(26,118211594346631),(28,61661120461090940959932552),(30,8412728727937257513105),(31,517963990832963606),(35,11585073224685896048666),(36,977381185167450166),(39,14497276099),(40,14020088504802727174173),(45,123705259122711),(46,1139547609419292786),(52,777482566437148365988521435162),(57,1139516820207960209),(59,10552519497144875737110),(62,76473560966526660678877340),(63,94018781454477),(65,9150562441745373487158),(75,9298276030114096889970),(77,53199119357155448965939336),(82,9335043412525019537529),(83,136351723864161),(87,134155586650226),(88,9298023808193931911324),(92,1139534413333717165),(95,47832447205401),(97,1135043460707270770),(98,56825306493165181198278796),(99,14362787926),(100,68312278770055771986509938),(101,8043757814916462829622),(102,164716107881909672765056276547289764814882),(103,9335065932722649694272),(105,116560246309013),(107,117660026290314),(108,986405978688807027),(109,102816619348115),(112,7158178974346951868550),(113,287),(119,76473561092630749182853276),(120,1139531116342124698),(122,8412728727937257570457),(125,954879131560116373),(126,76169078846690581281251389),(128,770195260403957896),(129,117659959230615),(130,1026919683100868776),(132,1269782),(134,68915893008025859866706034),(135,1013429227600052344),(139,9298280530967361290355),(141,9298167905232011780113),(142,413),(144,76171477238713925323776114),(147,5838921754),(148,1338782651207984607975840436797446),(151,940939013525403961419945697309),(165,1171478),(166,1067473522573025395),(167,125906296438807),(168,180238),(170,428),(171,9298023770806240673852),(172,76472970648196653763477643),(173,66196584650104299781365848),(174,6510313560),(175,1414190210337841178),(176,409857805210853398),(178,119859250954267),(186,13208706492833760591930),(187,14362820694),(188,2535566149850446600698311792255010),(189,12885434428),(190,1134992874849968189),(191,19193348118),(192,19193348110),(193,19193315342),(194,777502514082242013876017578031),(197,1026944423119003801),(208,80273610948643),(213,118761685704839),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(217,463901001343385614),(218,309517352276665844811805614114),(219,1121501872612966424),(220,864754907847589938),(221,76169041795563252294844470),(223,9298280528218313785459),(228,120410953375858),(229,14362796167),(230,100617462112370),(231,981848498159411250),(232,134155586912370),(234,7416311777693990502540),(235,1117015867454570701),(236,517973337956999210),(237,1117027411990839411),(238,1017933926738837618),(239,1017933926738862194),(240,8412728726839155589314),(241,136905573990600),(243,118211594076295),(244,1116978477884399644),(246,7084252354570109820987),(247,9187347845693913358359),(250,119859250954262),(252,9187505493130476003485),(254,7158178972145177116786),(258,1017933924591100018),(259,10994736874783114616842),(261,12483657899),(262,11544125578),(264,2515308499047396165929477815418908),(265,11437499272096353927190),(267,8264961079325340917807),(268,481918149437284378),(270,1139547609688113266),(271,1139531116610953331),(275,819734303528575015),(276,124258908258418),(277,108203325485547936780050479),(278,968391028141899890),(279,1288129558650208282),(285,1139516821147631788),(292,21475369008),(295,76472970792329436978536602),(296,1139516821147631786),(297,42041886231449087727564987776247947318),(299,819754100241612915),(301,8412728714192221315217),(302,517946396431958042),(303,123709554925713),(304,68312389450507019835555954),(309,981901281160478835),(310,193520556802136),(314,986394433817034909),(315,11289920813158069854226),(316,2312442300355490579888528234397714),(317,9187505472239016763564),(318,139104933027954),(319,532540),(321,102262299713594),(322,1139534415481282705),(323,118209782112370),(324,102816350888050),(325,837769598330101906),(326,206716307144808),(327,118211795902578),(328,134704335896755),(332,120410819158130),(336,100063276458038),(338,12684107824),(343,981902380672106611),(346,1117015867454496920),(348,9298167925031744307247),(349,1179713),(351,1067465274423689331),(352,1585333595798208599),(353,1139531114798833811),(354,9335038907827223019674),(358,1360166259417014314),(359,12618090910408166268998),(363,14497112150),(364,105561237160000),(368,16980476085),(370,7505387856700126030729720984199195),(371,120410684416114),(377,68915893003517312235683993),(386,995415928333713550),(387,134704335839346),(388,7505387883296789250697935456788507),(390,9297843626821280489496),(393,20771215915288153484462613428554760226),(394,810742502202146832),(397,1711436585663037532),(399,940943845724080294949532033122),(405,626466576804567740067834151027),(408,119857236893710),(409,202317388120112),(410,34760639186070445586989094),(411,1711436585663037500),(413,981886985562406939),(414,76472675437228434505547921),(415,1711436585662906428),(416,21475369020),(417,9335169528157993132184),(419,986406529451376754),(420,1117027412326383731),(421,1139544861982433421),(422,1693419988063027285),(423,1017933926604423282),(424,9298276030116244635762),(426,3691397142),(427,8043753311868605218931),(435,1139534964968824946),(438,7084369412425353920534),(442,8121122904),(443,4612167954169413992495),(446,432),(447,420),(448,1468220762355195910),(449,416),(452,8412728725738234290321),(454,117661167575174),(460,424),(462,5111783783176637426540236437143702),(466,32438948806682),(467,1558304301049856011),(468,1486237360156401674),(469,32040223946946570214768650),(472,76472970792321186748522610),(474,119860459298954),(477,124259646742642),(481,8264961083723119001650),(482,9298140903428007329856),(483,121509323694222),(484,213014),(491,1139547610090717298),(496,118210050842771),(499,517249969341432039186687935647780430217282),(502,986407080079966322),(504,157236001693710),(507,837732757307605030),(508,2454456318477612327340726353674269),(510,12987070844371909402653),(511,981903480452620403),(514,124259378307186),(515,986407080079990898),(516,1121516168412733555),(517,2398346971951317467150),(518,6863013036624933077107),(519,559615093345517799776568885302),(520,981902380739747986),(521,121510196109427),(522,517972787932479526),(523,63779392733266),(524,30226724568579882954801181),(530,1103501769634365555),(532,1139547610090455154),(536,11806979151805337927745),(538,9297807598024261525520),(540,35738087718941),(542,1540279456911474758),(543,1540279456911474710),(545,91277847448039477437923375),(551,136352328163480),(556,123314123386405015691821122),(557,986407080079450226),(562,950359589014364275),(563,1585335794821431325),(567,864754355071877158),(568,175926223011887),(570,1099002568590942322),(571,1139547610761625714),(574,9335169523759611019379),(577,563016481593188412),(584,9335169497370795016307),(586,9150598488137263218840),(587,986406527370879090),(588,986406525491798130),(591,53332421566489),(592,32989308665882),(593,111829881506892948152139803),(594,1558296054712647754),(595,8412701704137785655410),(596,856729468851143229779579912251),(597,1139547609687883890),(600,1139547057784455283),(612,1026941124986773643),(616,15033565290),(619,113652751979878864227467316),(620,123709487841433),(621,2515266406971510306941989988876316),(626,9335079443522806939842),(627,8412710713539151020189),(631,1013416029835419671),(632,8412728729037172129949),(633,26391433527334),(636,9335079443521531822237),(640,1396172513025056793),(642,1585335794821455960),(643,1288082823701569558),(644,4362567727),(645,86447346507247450219020379),(646,68727262240860),(649,819734300173066256),(650,436899197539819542),(652,1013430875927609497),(653,100614307520609),(656,68917073743771113484451993),(657,463901001410535438),(659,1000367381956234640780901908562),(660,53332421484570),(661,194621209395299),(662,68725987016733),(669,16711983320),(672,32989308600346),(674,34760196396652087829258262),(682,35737282199569),(683,6936818044912748806259),(684,517946946456313882),(685,136355079970966),(686,7158178958401281769586),(687,128107534418070),(688,68917073748280760425775261),(689,8121024600),(691,4362461201),(698,6107389974),(699,124255217016946),(701,16913375436),(702,15906472108),(703,50583642456090),(704,886420078496357821750065020975),(708,532528),(709,13208413755560050876454),(711,11142671190110039826446),(714,1139547610493419634),(715,1103481976277581939),(716,58830449360938),(718,1026942225236975816),(719,8080367511959618904086),(724,6899902032168378056819),(725,63779392602162),(726,15369388146),(727,1121520566325100658),(728,297140974714950986839901093940),(729,8080637785666051260531),(730,13724936103172250435636),(731,108210003598713584974422058),(732,9664208956),(733,481917599077490714),(734,8120705072),(735,1711436585663029340),(736,139104932790485),(737,1008906382290452530),(738,6107389966),(740,1135043461982617780),(742,79171682705455),(743,1017931725836279922),(744,869297544567668850),(745,238048629874705),(746,108205723864023092169228335),(749,108205945224951976683896879),(751,9298023790046486437952),(752,4243233054552609906714),(759,9150562441743024676918),(770,9187505493131147100320),(773,166029410254865),(775,8121016408),(777,14351864145614343323654),(779,14499438098204019736582),(780,14647012050793696149510),(781,14315123789751604543522),(782,963869287847886934),(783,14942159955973048975366),(784,15089733908562725388294),(789,3514655),(790,3547451),(792,1360122824748253222),(795,544999333096554584),(798,216198623187353614),(799,3383583),(803,869297543963680892),(804,3547423),(806,30239925387278),(809,120960977158283),(813,8412728729038447247554),(818,3547439),(819,1837515931799576582),(820,157234122432534),(824,111063963197575),(827,3547447),(829,1486308278656393226),(833,563016481593065532),(837,80273610948709),(846,14942313105852063088706),(847,80273610948710),(848,1026926829456531591),(853,3187019),(854,66528238952536),(862,3514711),(864,1288079524898250777),(865,120409610993820),(867,3514715),(869,123708548259985),(870,80273610948714),(874,3514721),(875,1288149350664855566),(877,227),(879,138553498378336),(882,3449191),(884,2089335797133173826439968242941962),(885,3473533),(887,68726658187306),(888,105560834596928),(890,136355885244595),(895,3481963),(898,3416435),(899,3449203),(909,309521583849251543470790049826),(910,15101296729),(915,1139516821147582617),(917,57128644878783260614418486),(918,157236001693722),(919,1288149352678916118),(920,8412584595705207955609),(923,1491111),(924,1288079527045947421),(927,100065222598710),(932,68725987041368),(958,139104932561077),(969,123709555318987),(986,123157517303862),(989,819735405792378934),(991,837749804301860922),(995,9334921798841533825192),(997,14315123807345938333762),(999,981864992377716826),(1003,66496823744058005491163275),(1005,157234122432526),(1006,216198623455789073),(1011,117657945956491),(1014,1135006073687965820),(1019,7895909108658951888924),(1020,11142671169219251716110),(1022,8117553796211801292946),(1029,7084400972809869197339),(1071,1292583126337929242),(1073,157233317101585),(1079,557133773543498658208816439354),(1088,3408064),(1093,120410617364619),(1094,981884784526180375),(1104,1540297598853333017),(1117,1292581477406097430),(1133,12886081585),(1134,1932092074401251350),(1139,1117015863091576921),(1142,157236270161942),(1145,3449209),(1146,47832447205402),(1147,3506368),(1149,8412692696941886718105),(1153,8412584595705744941216),(1155,119859250511899),(1156,23689642006),(1157,86446092173686434242977856),(1160,869297544030822539),(1162,869297543829495962),(1163,3383611),(1164,9664512097),(1165,19194404886),(1166,3481959),(1167,76170591763467142023053466),(1168,123153020641376),(1170,9335079445720152088721),(1172,532527),(1173,4464598511228893577264),(1175,11142297321521979711530),(1176,1558361477936275485),(1179,1135009371148263485),(1182,139104932503731),(1183,108205613165563492789141574),(1186,157236270161934),(1188,66497856896837421186105483),(1191,106114483200145),(1192,5756032738067560767504),(1193,19194372122),(1194,1657391190573965353),(1199,9187505493130475733149),(1201,139104596893867),(1204,725165861937872960),(1205,8154325639884241059904),(1207,9187505493130475708561),(1209,13288718411),(1211,963850593868234838),(1212,3449143),(1214,26297162157928486757777430),(1217,3416379),(1220,864771402066083904),(1221,14020088512500852416604),(1223,9335079445721964413122),(1225,981904030141407378),(1226,139102919434394),(1228,3481903),(1234,14765744323),(1237,30226318708690562383929350),(1241,16980418780),(1242,3449175),(1248,120410282180750),(1250,76472970792326687528386754),(1251,9150593984536427307062),(1252,3416445),(1257,1139516821147631770),(1260,14430003350),(1261,136904298406033),(1264,3416411),(1275,120960977617035),(1281,1134992875118403645),(1283,1612355193964904486),(1287,1396179110363324454),(1290,8744666513181148037259),(1291,1008926173768187931),(1297,120960977551507),(1298,1135030266030686301),(1301,136351657074840),(1304,7932847631706153353351),(1305,118761685803158),(1306,563013731270271036),(1307,981884780365078567),(1314,12550840474),(1316,8301998709604642725911),(1318,2028404386284037923462673126735878),(1320,2170465435547780508135207559380998),(1322,118207567044679),(1323,8412728714190879137937),(1324,503638508511097500995821946896978467684418),(1327,13651153631026661179442),(1331,12215189671),(1338,14020088509751603503133),(1345,1008906378531954727),(1346,16643866729),(1351,990912328639144083),(1353,1396146124410445865),(1355,3416427),(1357,262474119626695491017844785186),(1363,1139544860908855483),(1364,1711436585058926652),(1366,8412710711340798935190),(1367,118761685852310),(1369,123709488177302),(1370,1896081971361931352),(1371,7084387452663326171179),(1372,100617260548230),(1375,819735406262214710),(1381,70125667395848190443806784),(1388,869297544030929050),(1393,123623216985055448723996682),(1396,118211594494102),(1397,819734300642893839),(1398,100065222246415),(1400,8154384215269987958920),(1403,120410617782426),(1404,157236001456153),(1407,123709823656081),(1411,563003285842837578),(1417,103366643826860),(1418,1630371791766306890),(1419,94909975115756512467681327),(1433,128107467563142),(1435,123709554892945),(1436,103366643605651),(1442,118761685926023),(1448,102816283836554),(1450,1612355193965133894),(1451,8412701696994047139994),(1453,170430141227058),(1456,11585037213481465954351),(1457,1657391190574424112),(1459,13651153627726985224245),(1462,986403780672577675),(1465,119311374540934),(1469,869297544366366874),(1470,118211057164423),(1473,9664208945),(1474,14161502355),(1476,13557153863),(1478,123708816728209),(1483,1396179110363324438),(1486,21475369007),(1487,1288079527045734425),(1489,1139540462862344379),(1491,1139531665762771132),(1492,1486237360156401707),(1496,1026919682631098536),(1497,1139544860908806301),(1498,1139516821147566234),(1499,139104597278924),(1500,76473745596115677668245698),(1501,837768498281513018),(1502,157240565358647),(1503,118761684885527),(1504,1558314196654506013),(1508,14351864157160289263626),(1511,864790096045736000),(1512,123158188392512),(1522,995415378779332754),(1523,7564079388915934544008),(1524,139104596877450),(1526,1139527816330961034),(1530,9335115471767922434203),(1535,123709823656093),(1541,76471679376098848704438396),(1542,9187505488733838868674),(1546,1139540462862344349),(1555,130306826453197),(1570,139104597016748),(1572,7969961829223346929810),(1575,123709555220625),(1577,1896078671618916402),(1578,990912328639144093),(1579,75264044968212307621019794),(1580,13355929156955920621615),(1588,175928370536508),(1590,1117015867252736089),(1592,6752183951195412414550),(1596,819740898048262171),(1606,109417084698887048829337642),(1607,138555109113961),(1611,123153691811936),(1622,8043694750228364476572),(1624,9150548930945954291766),(1630,990912328102273181),(1636,111064164450439),(1645,98967590600810),(1650,1139544861982597307),(1652,837769589873303595),(1655,117659959230487),(1656,684577383084515351),(1658,9297978721614217019446),(1660,98967590600806),(1661,1630433370859986986),(1662,1116992771199459367),(1667,7932973744041330139274),(1668,14942159963120948363279),(1669,1288079524361379857),(1672,12886352044),(1673,13356005718149585920047),(1674,7084324431411037716620),(1675,86447494243329625943932975),(1690,767614100285683728870908674075),(1691,123709756547229),(1698,950361788171845811),(1701,139103321694361),(1708,206716307144807),(1712,68916815340722098231640220),(1719,15369650290),(1722,1135026962529263709),(1725,1117012566838542363),(1729,981902378725490711),(1730,238050106335270),(1734,475425498677160138348350767243),(1736,720662261773983880),(1741,170436315242534),(1744,1135026959979126877),(1746,13557612559),(1751,108203104088588605979025455),(1757,139104597057717),(1760,869297544030847121),(1769,9298275989428407902297),(1781,1135026965348057115),(1782,1135009369000632363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11427880810a41 0x2ce1f581d0811f 0xf740438cef02a1 0xe5c1cf8d91076a) (w 0x97c28e849509c6 0x295c1c4895f171a 0x2de409881d031e 0x2dc6778aed02a1)) (q (w 0x6442b08bfe81d7 0x1d342b387ee8217 0x3ac085811f901e 0x2de05b8813103a) (w 0x922075c01b0a3d 0x63c407874d04aa 0x47434680eb0322 0x20740c580b681d7))) (q (q (w 0xc8c08640b79026 0xe620b8c18d02c7 0x4ac2ac41eb923a 0xa06044852284bf) (w 0x9e214dc4a91139 0xab415880a9052a 0x20342e28816854f 0xb2c168800c8607)) (q (w 0x336c09b85e0864f 0x117430743699776 0xa41cf844c8713 0x17746054029813a) (w 0x60e45d8182872f 0x7742bb80bb094d 0x18dc40c426184c2 0x115c60681e1104a)))) (q (q (q (w 0x207423a85a11026 0x12e425f8af70db6 0x2bdc1bc84070392 0x1b6c0e48813069e) (w 0x2fd457b434f903a 0x7841a884df184e 0x10140ee81c908f2 0x5fc55a864283c3)) (q (w 0x16841eb8825103e 0x11d41f6845701aa 0x72422a84b9024a 0x209c48484668773) (w 0x12e43cb81250772 0x72422a80d518aa 0xfb40f0881908ae 0xee6409881d04c2))) (q (q (w 0x18fc0bf80d503cd 0x116c22b826d0d9e 0xd3c0928147081e 0x12fc40e82610392) (w 0x103c22d81e11032 0x20741308813028e 0xe2c20741e1869e 0x78425c83b9028e)) (q (w 0x1b6c0e4881d04c2 0x15bc0ec881e83c3 0x209c3f7882119d2 0xeb402484eb197a) (w 0x159410183a8869f 0x203440f82a103b2 0x1241bc842118aa 0x204c410856f0936))))) (q (q (q (q (w 0xe0c54b84bf103a 0x13341f187cb0d56 0x206422b815d077e 0x80e408881b0036) (w 0xa840ec8ba90ac9 0x1aac2b78821103e 0x204440d838f0f96 0x2a5c1df82031042)) (q (w 0x205c0ae84cd0706 0x115c00d88190e92 0xfbc20f84168407 0x1a741f98526871f) (w 0xf8c150838f09b6 0x1240a988111036 0x206422b815d077e 0x172c1bf87070036))) (q (q (w 0x20744098c0d018e 0x29402442038406 0x80c412815d097e 0x6c40c8749104e) (w 0x842052c457102e 0x79410a8395019a 0x924634856306ea 0x1a3441280a5101e)) (q (w 0x47410187490986 0x206c22b881702ba 0x1240a988110f72 0x136a052c01b1032) (w 0x17bc1a68563072a 0x1240a988111036 0x5741df837f11e6 0x209422b801b1032)))) (q (q (q (w 0x29610180a50936 0xcbc2fa814d0195 0x32e052804909f6 0x164425082970b69) (w 0x2512066c2730272 0x1c4406686130116 0x7c1c8869d0f96 0xfc1f982cf0982)) (q (w 0xdfc38389b502ba 0x205a00fc1550c56 0x32c406801f043e 0x115c06381d70b96) (w 0x206440887b91036 0x209c3f783b70036 0xa842c6401f814a 0x206c26d841f0836))) (q (q (w 0x1241db81531022 0x20640ae849b014a 0xdfc38384570036 0xfe00d881907c6) (w 0xad402481870105 0x20e39f80a50036 0x2962065c01b1032 0xf942608707093a)) (q (w 0xa840ae837f0b32 0x33a441088111036 0x3362e583b70fde 0x208467482a10b31) (w 0x76209cc7ef0746 0x207c2b6882119d2 0x1d34040813907a6 0x205c0658457019a)))))) (q (q (q (q (q (w 0x209c02484fb007e 0x6c40c80a50fde 0x105c24e8564807f 0x205c0ae8383152e) (w 0x20842b685a104a6 0x6c40c8bb30542 0xcbc2fa801f08ae 0x209c02484fb007e)) (q (w 0x6c40c8083014a 0x17741a780a4803f 0x115c00f8749102e 0x1eea00fc01b1032) (w 0xd2201fc13d0282 0x2d412b40498bb2 0x20e17b816b053a 0xdfa052ccf51031))) (q (q (w 0x23740aa40b58e0e 0x3360ab88568197 0x4e649b81ed10b1 0x4f655489c90705) (w 0x97a0a6c4e11365 0x17c419c87a905fa 0x7620abc53d0a7e 0x24a400e416b8ade)) (q (w 0x7040e38bcf03af 0x35146b741ed838a 0x55c101c1c70b5a 0x443e38837103a) (w 0x7040e381c503da 0x2d8c12182a682af 0x15bc4c5895503a6 0x22c445a801d0a1a)))) (q (q (q (w 0x57422b853b117a 0x4440e87d50a5e 0x7140e081570fda 0x1bdc0f682df038e) (w 0xdf433b811d0e52 0x55c3f684c50423 0x87e0e381c50382 0x20c23a8b5b0c39)) (q (w 0x207429f85390312 0x9d413181430022 0x7140e081ed0646 0x53c1aa4083838e) (w 0x1ea413a82630106 0x225410884bf09aa 0x20741be8677043e 0x55c3f681ed0022))) (q (q (w 0x20e0e381c50382 0x22c42928d130039 0x1fb437586ff0406 0x7140418157106e) (w 0x7040e381ed0022 0x1c5c1464083916a 0xa020a7c11d0a9e 0x366c5894157849a)) (q (w 0x2bfc25f813d05fa 0x19dc41b8157062a 0x33e40e9837d036a 0x14bc0e281c1038e) (w 0x4440e88670faa 0x20c45181ed116a 0x441014211803a 0x7040e381c50f8e))))) (q (q (q (q (w 0xda400e420383da 0x1f1c0a688950406 0x7040e382111182 0x7b4008881d038a) (w 0xaba041c0831146 0xf720a6c02d01b2 0x52c1ee41c18122 0x155400a41c581aa)) (q (w 0x54200ac0111312 0x443a881c78112 0x80e09b885e83db 0x8463ac874f00ee) (w 0x71c10882a505f1 0xecc037806d03da 0xfac00e88db002a 0x23b200ac3a30022))) (q (q (w 0x35400a41ed8406 0x71422381ab017a 0x2f40eb8988802b 0x80e22381ab0022) (w 0xcdc64b856f1b41 0x13f40b782fd146a 0x5fc3978deb12de 0x1a34347863f1392)) (q (w 0x3ec2bd85a10862 0xd941478429015e 0x10940f140af8106 0xb1c00680af07fe) (w 0x20c36d82fb057a 0xb841ff80c2815f 0x27c0f982dd0096 0x30e227857d1a22)))) (q (q (q (w 0x2bc42481ed1051 0x30c17d801107d6 0xe8c0d580110db6 0x18c1d983af0122) (w 0x24a441440af80da 0x2f406a80ae8187 0x5415b80f9088e 0x80c03781c50406)) (q (w 0xc1428b4015838a 0x5405e80d6815f 0x3e6071807681af 0x4240b440fb803a) (w 0x7d407d818700ea 0x1044213814d0213 0x35c3f380d517ca 0x720b4c0bd002a))) (q (q (w 0x7ce1d981c10046 0xc00880a70571 0x138c27682c9003a 0x3540f981410976) (w 0x5405e814d0fce 0x5606b81690766 0x5dc1bd83eb0195 0x2f406a814d01af)) (q (w 0x1f5a0a6c0150896 0x32c4bb4169830e 0xcc0a6837b07d6 0x2f406a80150896) (w 0x8340e18256802b 0x20a2019c5a916a2 0x58a09cc139126e 0x1a84688414d8106))))))) (q (q (q (q (q (q (w 0x27405182250106 0x41c01580250206 0x40c08c8015017a 0x144c1584103802a) (w 0x54433b8aed0112 0x40c0b1c01d06fa 0x712081c01501aa 0x4a20e2c1030896)) (q (w 0xb940298295015a 0x5441e484170b26 0x1eec41082a1002e 0xdfc38387b91022) (w 0x178200bc383152e 0x1a7c3df852505ca 0x2e5c2ea40538d9a 0x14c01283a10a9a))) (q (q (w 0x1c1c54b8033003a 0xe0c00b86770dca 0xfac06a837d06fe 0xe8c2258447017a) (w 0x10041d683790966 0x540e283b306ca 0x5e04181030392 0x14e40b81ed1019)) (q (w 0x2b603b81690e5d 0x354001810901fd 0xd5c2118427017a 0x40c00b84470896) (w 0x9bc6294109802a 0x1a7c3df852506fe 0xed433887bb0d9a 0xdcc05e83eb0212)))) (q (q (q (w 0x5c223844b06ae 0x16a2084c0150206 0xca094c3c9024a 0x2f406a83c9024a) (w 0x4a2019c109002a 0x54404383dd00de 0x2f406a81090066 0xce081844b002a)) (q (w 0x35409f816902c5 0x2f400a800301fe 0xc1c5db80b08213 0x2c403682fa8163) (w 0x11404e809f0326 0x1bc0318379195a 0xd9404881c1075e 0x424022c1630106))) (q (q (w 0xcc147801701aa 0xc07f81030896 0x112031c0bd002a 0x16e45e84045851e) (w 0x2c617e832300db 0x1146c8813f1292 0x35403181110226 0x40c01980170896)) (q (w 0x2f400a800301fe 0x61c0ea859c808b 0x20c04881c100ea 0x2c605882f880c7) (w 0x52c09f83dd00de 0x7040b1406f80c6 0x11403784ff075e 0xcc147801701aa))))) (q (q (q (q (w 0xc07f81030896 0x3ea022c0bd002a 0x18e1e4816500c6 0x1dc08881131b21) (w 0x4940b2801d015a 0x3540aa83c90c56 0x5c06a804500c6 0xc07f81030896)) (q (w 0x1da2022c0bd002a 0x1d743a38763036a 0xac2031c74f0ea6 0x3540b1406f83a6) (w 0x1cac17c4077802a 0x205c40c8053094a 0x1b1c33b812500de 0xfac0aa837d0792))) (q (q (w 0xbf41a9836c80a7 0x8fc17d82f904c6 0x49442f817e815b 0x225c0f68839015a) (w 0xf2c5f3809f00a6 0x4041d183b5003a 0x354012802b16fa 0x11400b801507d6)) (q (w 0x1efa012c10300ee 0xf242ba81250aba 0x2f406a80250f9e 0xcc1b28045002e) (w 0xf743c983b4802f 0x2cdc04a4025815e 0x2f4012802b01fe 0x40c2258447002a)))) (q (q (q (w 0x6540b14025802e 0xc07f80d50a3e 0x5c05e8015004a 0x20fa00bc103088e) (w 0x2e2406540258536 0x5c46c680708057 0x20c09f8075030e 0x13cc3ee85128067)) (q (w 0x4fc06a807103ee 0x11403080b0808b 0x4fc00e814d11b6 0x7f462480330232) (w 0x3245a2804f0452 0xfa454140338db6 0x13e27980458a26 0x11341ed83d50065))) (q (q (w 0x7dc0274033802e 0x236c019813f0b52 0x74c20a404f803a 0x14e3dd869f0d9a) (w 0xfdc11b821319d1 0x35446d804f008a 0xdf4332837f12f2 0x11341bd803300a6)) (q (w 0x13e00b8b45003a 0x20c4a782cb0019 0x88c48d80c480c3 0x44c02180611a2a) (w 0x31240c38d910142 0x18ac1ed80d500ea 0xdec019805302aa 0x5c5a2801d089a)))))) (q (q (q (q (q (w 0xbca027c04f0087 0xb2c12b80f9027e 0x14c021804f1892 0x2d1400e837b0066) (w 0x20c00b80d5089a 0xecc0a084bc8067 0x10c00880328087 0x20c007810b002e)) (q (w 0xce0088003020e 0x6240b3832301f1 0x13e03d8043003a 0x704027813f01f1) (w 0x112408a88fb075e 0x5c00e80430066 0x3fc083800f01aa 0xce04180110006))) (q (q (w 0xde2021c2310c15 0x20c4c7404f8106 0x18604188fa80a7 0x3203bc08309c9) (w 0x20c003400d8106 0x1ee0418c0c800f 0x139a04ac0831771 0x20c27c40ad8106)) (q (w 0x2c60418104815f 0x315a05ec0831389 0x20c1d840c58106 0x3ee0418aac81f3) (w 0x295a07fc083094d 0x20c6b041018106 0x4160418bb08207 0x562083c08316ad)))) (q (q (q (w 0x20c12741098106 0x44e041865a8223 0x96a08ac0830315 0x20c49241198106) (w 0x52e041839c8253 0x25ba0acc08304f5 0x20c39841638106 0x5a6041832a82cf)) (q (w 0x4320bfc0830d41 0x20c264410d8106 0x3d604180f48317 0xf20cac0831205) (w 0x20c302403d8106 0x860418020838b 0x42a047c083011d 0x20c0fc410b8106))) (q (q (w 0x5c6041817083ab 0x9820f6c083064d 0x11145b940838106 0x740ff859883e7) (w 0x7d6415835f06b6 0xd640e981eb0a95 0x7ae3fa886d06be 0x204205ac0b50b25)) (q (w 0x21c20fcc1eb005a 0x2d20fac1f903ea 0x2d60fa835d06be 0xdfc13186e5127d) (w 0x162442140b5816a 0x7d60f588110022 0x152c0fa82330fe9 0xd641bf81510dca))))) (q (q (q (q (w 0x2d406a886d06be 0x20441af835910da 0x1bc42cc40b583d6 0x7d612a858883d7) (w 0x52625d8a230291 0x5720fcc39f0071 0x8cc6c242039aea 0x3b40a8837d0b12)) (q (w 0x28c04780a08423 0x11ec28b408f8232 0x46605a8a508147 0x187a109c0b50c31) (w 0x2d4310421f816a 0x89605a8ae28447 0x1f2a118c0b50d39 0x2d430b4233816a))) (q (q (w 0x92605a83e6846f 0x1c6a126c0b50b61 0x2d4374424f816a 0x95605a8d0884a7) (w 0x293212dc0b51791 0x2d41fc425f816a 0x9ee05a845884c3 0x6d2140c0b50831)) (q (w 0x2d418941b5816a 0x2d605a8178851f 0x1220bcc0f703cd 0x2c01940498546) (w 0x79e0088a488067 0x142214ac0111455 0x73407781850272 0x260c55c82630522)))) (q (q (q (w 0x5401680030706 0x740088141095e 0x38e07187da81df 0x1d120c2c8290f36) (w 0x159c3a742978ace 0x740c2829701c6 0x64073822281c7 0x1d4411281c101ae)) (q (w 0x18ac1ef83e904f6 0x12f4026815502ba 0xd1c0bb84bb097e 0x21343e0802d0766) (w 0x35e008884b0022 0x25ac09c813d10a5 0x126c28784e309c2 0xb41d984bb097e))) (q (q (w 0x82a06bc0d70022 0xe6c038809f0436 0xecc04881c100ea 0x61415d80d6830b) (w 0x21c0714185805a 0x1c2071c02d0022 0x1f44b18a150696 0xc55c8291039a)) (q (w 0x12f400a802d0022 0x24407140158766 0xdbc0c28503002a 0xecc25d84bd0532) (w 0x37b41bb84d0802b 0x21c0488b830816 0x741d984bb097e 0x1f41c683dc80fb)))))))) (q (q (q (q (q (q (q (w 0x5407c818b0272 0x35c1a3802d0006 0x9fa00ac0110766 0x138406b84e301fa) (w 0x561d984bb002a 0xb24250886f0335 0xf1c1a88139038a 0x494008800f09c2)) (q (w 0xb400581410ffa 0x8a4131837106de 0x5407780650db6 0x229c2dd883280fb) (w 0x1f428183d7014e 0x1b6c00e822904c6 0x494001836f06e2 0x3bc00581410ffa))) (q (q (w 0x20ea03ec02d002a 0x35e414884106ee 0x1ca419f847110b1 0x35c17489170d1a) (w 0x74411485a104c6 0x12fc09286db003a 0x2f409c800b0ffa 0x3c07783b300fa)) (q (w 0x540a0802d0022 0x4409c827e802b 0x4410c885280fb 0x4e400e807d1052) (w 0x103203ec1250022 0x2c00184bd002e 0x1f406bc0150766 0x38e0a080d680fb)))) (q (q (q (w 0x3be04380910ff1 0x1d6a03ec0e300f9 0x38e053884b03ea 0xbf417c820902b2) (w 0x1b6008800300da 0x2484452824b1255 0x29c42586df1156 0xdec1c281f3022e)) (q (w 0x74008806d0382 0x1b600b80031572 0x1b407ccab30225 0xecc25d8b6d002e) (w 0x5403e80d9028e 0x1ec071406d801e 0x44427081c108a6 0x265416284bb002e))) (q (q (w 0xc06c814716da 0x5400883b3001e 0x1f606b806d80da 0x35e03b8385078d) (w 0x554206862b12a5 0x2c001807d024a 0x209a00ac06d002a 0x2084407879700a2)) (q (w 0x474065872901da 0x138427180f9018e 0x12ec1f58017097e 0xecc1ee837b097a) (w 0x2f42028c00f002a 0x14602888db0b12 0x12f4211811107b9 0xa0c0ba406d8976))))) (q (q (q (q (w 0x45c58b80630236 0xe140f981110316 0x7400183dd06f6 0x18b400585b30846) (w 0x1ed41bf86e506fa 0x541d984bb097a 0x246429282cc80c7 0x1d9a03ec01d1242)) (q (w 0xf72071c60b086a 0x38c0a581bf088a 0x5c25d8423003a 0xdf4332800b0b66) (w 0x98c4e983b3097a 0x7dc03e84170b26 0x199438380630b52 0x144005837d06fe))) (q (q (w 0xecc25e801507d6 0x1f65b983dc80c7 0xaa071c2170039 0x72406387b501da) (w 0x12f400a83eb00c6 0x55c452402b8766 0x3f667780ca80c7 0xf7401080c706f6)) (q (w 0x5c01584df01f2 0xecc25e84bb07d6 0x86028800f002a 0x64c09c817b0199) (w 0x86c0508af10096 0xf3c038820b037a 0x247c0e081f3022e 0xc32980ad00ee)))) (q (q (q (w 0x222c00780210766 0x3c08984ba8057 0x2b2c28640518766 0x1602038c85910a6) (w 0x18c40be8cfd0a9e 0x2322056c5091406 0x2332066c8270b6e 0x1994066813d0d06)) (q (w 0x3361bf86e506fa 0xf0c15085b711cd 0xbf417b82630b26 0x2b403881ed019a) (w 0x2c2d4820903ee 0x1b941be8665097e 0xdec2ad837f0e0e 0x1dc1ee81f3022e))) (q (q (w 0xac06c84bb0316 0x222c1f5801700a2 0x7400a83b30006 0xe142d9402b801e) (w 0xecc005802b0382 0x364448f402b8042 0xe6c1b7807d0a3e 0x7041a38003071a)) (q (w 0x1461d980210056 0x1c6063818701f9 0x1c428186cb01f9 0x5406383eb00a2) (w 0xe341b7837b0976 0xa640e083470006 0xecc010802b097a 0x1af44e3843c80a3)))))) (q (q (q (q (q (w 0xfac065815501da 0xd1c25e837b018e 0x1442ca84bb09c2 0xd1c03e81c11666) (w 0xecc00180210056 0x18c3ad4021802a 0x122c67781828057 0x1461f580c708ae)) (q (w 0x5440f380ed023d 0x14428f8091018e 0x44c00a8021010e 0xecc25e800f0ca6) (w 0x12f400b80f880a3 0xecc007865300a2 0x3bc0ae8a8280a3 0xf6c22985a908ae))) (q (q (w 0xdf433280670016 0x7400a84bb097e 0xecc1a380510042 0x10c2894063802e) (w 0x12f2021c09101de 0x163a031c3b300c6 0x741be86650086 0x10e00a8021010e)) (q (w 0x21c07682270c79 0x14071873f11b6 0x1440108091003a 0x10c0318015018e) (w 0x209c09e882080a3 0x54417c80ed05fa 0x31c0108067010e 0x10c25d84bf00c6)))) (q (q (q (w 0x8600a83b300a2 0x2bb43b185e10e9d 0x554315818110c6 0x3b41174043803a) (w 0x31c0aa80230c56 0x49400a80430106 0x1b6c01081470282 0x10e44074043803a)) (q (w 0x64c3cb880d047e 0x33bc076809f013a 0x7041e4838d0736 0xecc0018083018e) (w 0x17c0328141024a 0x840a386db0086 0x15c41d44003802a 0x88c62c85990d62))) (q (q (w 0xa844108ce9101a 0x2a5c07680e70f72 0x35c2fa40438706 0xbac413856d05fa) (w 0x33a4034880d18b2 0x49400782a11042 0xdf431680650282 0x840a38383152e)) (q (w 0x1052028c01d002a 0x74c11185510cce 0x178441c87bd0baa 0x20ec0e98a0e80bf) (w 0x144072805f1186 0x60400c8043018e 0xf2431586770dca 0xc0aa837d06fe))))) (q (q (q (q (w 0x74092804d0936 0xe00a8021028e 0x2034413830f0a81 0x5600e8ce90f2e) (w 0x20a010c1c90971 0x295450340438b9e 0x150c199404d8c1e 0x14608e84f30dee)) (q (w 0x2ca02fc5751139 0x1742af40638b42 0x2adc429405d8b2a 0x19e19a81d880cb) (w 0x1a64d284ed0d85 0x1c642481371051 0x172c34184cb03d1 0x10cc08782d680fb))) (q (q (w 0x8dc353409186d6 0x2b60f487b2813f 0xac2059c3190d05 0x1360e9804d01aa) (w 0x32e0d881af012d 0x27405081f10095 0x2764574804e8097 0x306060826a813b)) (q (w 0x12a066c0170899 0x2efc2bf40298052 0xcc366404b8792 0xce2288b4501e6) (w 0x186c32c8a93040d 0x154185825b043e 0x39412e8559008e 0x141c3ed812b01d2)))) (q (q (q (w 0x13454d404784de 0x169c107801d1526 0xb2c2d5859319b6 0x1eb401983eb05a2) (w 0x1f7c41d826f008e 0x192400888211166 0x23341be862d0cee 0x1b941c1870505aa)) (q (w 0x104c56c404786fe 0x168455381670c8e 0x1c1452f85ab119e 0x1561f583230706) (w 0x35e191816704a1 0x118c1e080590755 0xc6c583804b08d2 0x233c6d085a30e92))) (q (q (w 0x98c13a889901ae 0x22cc01983eb00aa 0x47439482d5119a 0x93c1464033808e) (w 0x168c2968a7508c6 0x47439487170fbe 0x2fb416581da80ab 0x9444e9806b17d2)) (q (w 0x99c02a88cf064a 0x2334008882104c6 0xcc3d6804705aa 0x11441f585aa80b3) (w 0x1ac5f48d070b42 0x1142035c25113a6 0x35e37a85971672 0x339455383cd057d))))))) (q (q (q (q (q (q (w 0x44192806b01ae 0x1354059805480d7 0x1eb402c806b119e 0x233443980470066) (w 0x183c461403385aa 0xcc22b82d5119a 0x20c0a180208067 0x14b425f8da10f5a)) (q (w 0x8c2010c8cf02ba 0x841ef846908c6 0x64c29583970dba 0x55c37287630a8e) (w 0x208445981d306fe 0x1b6c01988cd0022 0x7416a8a851186 0x115c288804a8043))) (q (q (w 0x20c44c81370c1e 0x1b6c46180211076 0xcc16a88cd0022 0x1cb4092814c8043) (w 0x233c28286d90c92 0x14543d68189000a 0x8444480ed1132 0x20ea019c0111042)) (q (w 0xb5446640478aea 0x2224019805588ba 0x222407680470042 0x226400888210042) (w 0x368402a85448067 0x4441080ed000a 0x8444488990066 0x9bc09b88f4808f)))) (q (q (q (w 0x226401980471076 0x4441080211112 0x8409388888067 0x167a023c0111042) (w 0x3b40238059824a 0x222401980111042 0x15444440338042 0x230a010c0330042)) (q (w 0xdf433b88210a02 0x7401087890022 0x118406f805e8043 0x11e14c85ae8067) (w 0x1e5a010c021114d 0xb445dd4055816e 0x1e5c140881680bf 0x206440d87b9101a))) (q (q (w 0x14e029851680d7 0x2ce13b82550cd5 0xf2206bc2930152 0x68c318405980b2) (w 0x39e1f5830881b3 0x5da077c71d0c1d 0x12ec03840f388f6 0x13b407880e7024a)) (q (w 0x494038812b0f36 0x2a5c1bf87071052 0x94c3f940e79102 0xe9402b827304d2) (w 0x15e428884d03d6 0x1fca078cc590039 0x3c42b9805703fe 0x55431580e70302))))) (q (q (q (q (w 0xdfc372854f0a8e 0x21444408a970de2 0x215c42c88531052 0x6ac28d405783ae) (w 0x168c0a7885081e3 0x15e0eb885700ae 0x77207cc519009d 0xc0e48035035e)) (q (w 0x115c0254035840a 0xcda07ec4c50e92 0x13a087c5370a6a 0x96a088c061155e) (w 0x8cc40783eb074e 0x11a423180f10192 0xe24307817708ae 0x21343e080570a52))) (q (q (w 0x1b6c038885110ae 0x20a4424857510a6 0x3260eb81550d8e 0x35455980cf01dd) (w 0x740448750819f 0x5dc06f87770252 0x31c2067c845019e 0xed40bb828716fa)) (q (w 0x20403a8af9101e 0x23c050877700b6 0x8fc04c8751031e 0x4bc2b7879b16c6) (w 0x32442580cf10b2 0x1ca431586c70c5a 0xdf406a80870dee 0x15d42e2811d02aa)))) (q (q (q (w 0x15c424807110a6 0x214442b8829108a 0xd4041407583ae 0x203c1028026806b) (w 0x117402c80ed0103 0x2114001803502ee 0x1b6c02b807510ae 0x138c3cd408f83ae)) (q (w 0x266092812b0972 0x1ddc1d6896901f1 0xa6427188a10976 0x4ac04c879b07d6) (w 0x2664258845024a 0x5dc04c872d0101 0x1af40478003006a 0x1d436d81550c56))) (q (q (w 0x75c422882910ae 0x4c4129403580ae 0x1bbc3f540578266 0x1d60d281a90fbe) (w 0x3d2040c4ef0a3d 0x11ec02d408f832e 0x122408940818102 0x5fa04ccc4f15fe)) (q (w 0x209a04dc03b0136 0xa844108ce90dde 0x22bc05a88c88193 0x178469a81a303a6) (w 0x25e40ff80c904de 0x2d61be866506fe 0xf72064c4ed1829 0x13a404380390736)))))) (q (q (q (q (q (w 0x1e5c0a487db00ee 0x15b41d1874d0192 0xa840ec856b0c16 0x55431581ff103e) (w 0xe0c54b837d0cca 0xc00880b500d2 0x1d8419e857c8073 0x1eac30584ed0192)) (q (w 0x49409581d3132a 0xe413785e11a6a 0x19941bf897903fe 0xe600880b506fa) (w 0x33bc043816900d9 0x52428387db01aa 0x1d3406481930f2e 0x15ac305856d0746))) (q (q (w 0x207c150881903b2 0x19940aa862b03fe 0x2d41c18a9706fa 0x8401c80030022) (w 0x182c0c6876080d3 0x34d409581d30f56 0xe4034826f0bc2 0xdfc4bc802103fe)) (q (w 0x1a2201cc37d0cca 0x2a4134831d043e 0x8640af808d0116 0x7640a9857516c2) (w 0x1ac40b833b0606 0x7fc1a2881f0f72 0x1a6008837d0c5a 0x17845b08a371a69)))) (q (q (q (w 0x177401c806904de 0x25e4332862d016a 0x7fc008837f06fa 0x2afc66440398042) (w 0x12f408382e70f76 0x26c67740698006 0x49401f83c90126 0xfe008818d00d2)) (q (w 0x8fc01f8c790029 0x344c2b480510746 0xe404188270ade 0x1d3440f8383152e) (w 0x7401081ff0c16 0x4436d837d0cca 0x10a4173828a807f 0x41c4882507ae))) (q (q (w 0x5dc40f8819007e 0x7401c80110106 0x6d4464403f8db6 0x43c45f4051915e) (w 0x90c15982e304be 0x14422181d3048e 0x1ca4010813300ea 0x19941bf8979023a)) (q (w 0x23439680ed06fa 0x740aa862b07e2 0x32467d84ba80d3 0x90c12f406b89da) (w 0x74c159806d848e 0x1ac3d587a70886 0x494099808d00d2 0x3b439683f10cd2))))) (q (q (q (q (w 0x5dc01081ff007e 0x18ac00e80390106 0x19941bf897902aa 0x1b6c1c18a9706fa) (w 0x35c10c403f8022 0x1ee418185750b76 0x84008833b102e 0x1a601f801d0072)) (q (w 0x37ac3e688930369 0x14c42a3406b826e 0x1b94028806d0a66 0x7fc27981a706fe) (w 0x60407482ab0116 0x18ac03583c90b76 0x234036405182aa 0x74c0d988931a6a))) (q (q (w 0x241c09b81330886 0x19941bf897903fe 0x79412f406b86fa 0x54c01284d70a66) (w 0x1c441f58215063a 0x10a411484f30d12 0x994155808b04aa 0x39407481a704c6)) (q (w 0xf242dd82190302 0x1b1c02885dd00d6 0x4740aa87170c56 0x7fc36d834500d2) (w 0xfc00e80390042 0xe61ef8248804b 0xfe44b80fd1191 0x2a414980b30301)))) (q (q (q (w 0x16ec10c83c90c56 0x27c1c0405182aa 0x1a607680e901ca 0x23413882670231) (w 0xdfc4bc81510566 0x20fc03381ef00d7 0x20d42ea858b0aa6 0x74c1bf86e51076)) (q (w 0x1b641c8011101a 0xf8c2c380690a91 0x1ef40b981350a46 0x74c1bf86e51066) (w 0x5dc04188311072 0x1b6c008880d01da 0x17a03ac02500da 0x3f4420800100e6))) (q (q (w 0x20c0c9883100ea 0x3b406e81770eea 0x55c3a786db1066 0x1b4008880d1072) (w 0x74c1588025003a 0x25e44068839003a 0x6012801106fe 0x442012c069140d)) (q (w 0x13c1c28061019a 0x18633b806e80bf 0x16c27784d902ed 0x2034036c00101da) (w 0x313c576406f8022 0x4400d80eb0662 0x1ce03683c88037 0x35ec3bf80330c1d))))))))) (q (q (q (q (q (q (q (q (w 0xce1e48575120e 0x44a03acd370001 0x147c57f84df03f2 0x54401180870332) (w 0x8e03a80030002 0x4ac3a682850029 0x1b467487970c16 0x199403a802300de)) (q (w 0x74008800106fa 0x20e4307883e802b 0x16c22b81770066 0x75408a851f0216) (w 0x400880b70322 0x3b40794023802a 0x6c028403380b6 0x7401987b91042))) (q (q (w 0x4428f83c900de 0x2bb200dc1650002 0x18ac03786d700e6 0x59400881550792) (w 0x8c00a801a80b7 0x40cc805a8037 0x5600a80230036 0x21843cf84e3096d)) (q (w 0xd9409281370256 0x28cc0bb401b86c6 0xf2439680d50066 0x20b400d81550c56) (w 0x4400080151026 0x10a46a283d68003 0x6e18c824c802b 0x281a011c0010069)))) (q (q (q (w 0x8b402f403386f6 0x1ec2e0804e806b 0x92c199404f8812 0x7400080c280b7) (w 0x110c2c18c5880db 0x214442986f10bb6 0x403689290552 0xdfc372837d0cca)) (q (w 0x1be00e8383152e 0x1ce03b89950129 0xaa4214893d0029 0x5601186db00de) (w 0x1b442687c10369 0x400a885910a6 0x5600e8929003a 0x1b60fd8241125d))) (q (q (w 0x214c42c86f11629 0x1d600b805c80df 0x14a041c3e30071 0x172c04884790812) (w 0x196000806480a7 0x4046c929101d 0x2ae2048c015003a 0xbb41e4826301aa)) (q (w 0x220442c898301ce 0x214c03286f102d6 0x74000882910a2 0x75c04880230012) (w 0xbfc180805680cb 0x14240ff805109e6 0x1a7c0d0868b0496 0x81436689890f7e))))) (q (q (q (q (w 0x2400a80010006 0x8e36d801d0046 0x1f04429807100a1 0x7400a80011052) (w 0x9b2000c02303ae 0x1b3c39483df0492 0x1940008090802b 0x264c5f2821c8003)) (q (w 0x146246821c8047 0x2011c02307ad 0x5ac46a405785be 0x1b7c0ec4065918e) (w 0x2038c8a7114a 0x7f400040918652 0x2560a380008127 0x204dc1450001))) (q (q (w 0xbc4000409f8286 0x2d609f80008167 0x2061c3230001 0xbd400040c98276) (w 0x33e17c8000819b 0x206bc2f70001 0xbec00040df865e 0x3ae192800081cf)) (q (w 0x2077c3210001 0xbbc00040f18512 0x3d6196800081e7 0x207cc7270001) (w 0x2b640004107948a 0x43e5c280008217 0x2088ca8f0001 0x2ed400041139746)))) (q (q (q (w 0x46e2078000822f 0x208fcc550001 0xf8400041279b82 0x42608480008257) (w 0x206dc0db0001 0x2d44000412f8686 0x4ce2ae80008263 0x2081c1030001)) (q (w 0x245400041378aae 0x4ee5bd80008273 0x2016c02d0001 0x15c13c413f8b52) (w 0x506161800080af 0x205cc0b90001 0x173c000410d821a 0x5162e880008287))) (q (q (w 0x20a3c9d30001 0xc7c0004005800a 0x52e11d80008293 0x20a6c1710001) (w 0x384000414f872e 0x6488800081c3 0x2a405582a10b25 0xff43cb40a981ca)) (q (w 0x32a055c825104e 0x72402181df0242 0x1dc5d380bc8087 0x12aa03bcae9013a) (w 0x27da04ec0b3095e 0x72402185c90776 0x209a059c1df08ea 0x30205ec81f02d6)))))) (q (q (q (q (q (w 0x922060c4510b82 0x206c41083df0ade 0x2be057816e8197 0x48626e82990971) (w 0x225c44f816b1131 0x56617e80ce82a7 0xfc46c1812d00a9 0x18ac06381510302)) (q (w 0x2041aa405582aa 0x2f605e882082bf 0x5963b1816b0ec1 0x59e41281bb1041) (w 0x276214809d07ad 0x5a63d985bf0f59 0x18ac0c080190791 0x25434f401982aa))) (q (q (w 0x3234429416f8136 0x115c096804a82e3 0x5d6305851282e7 0x2c228804917d1) (w 0x1412b84650176 0x142c44e4049828e 0x51c03e878e828f 0x340a986c105a2)) (q (w 0xbf407780ad0006 0x2f406b813b0262 0x144a006c1550c56 0x6f416d82ad0326) (w 0x654005860b041a 0x3413180f304ae 0xe641bf899912f2 0x1240fb801d017a)))) (q (q (q (w 0x2b61698104801b 0x78c09685a102d1 0x47439484090096 0x31c39c87f68097) (w 0x28940ae84570096 0x6640c9818d00e2 0x54c0aa862b017a 0x17340b587688097)) (q (w 0x11411e84f30112 0x1c61cc89990042 0x44457b80fb018d 0x95c23280bb16b6) (w 0x35e001813104c6 0x7dc02581270159 0x1c6038801c8097 0x8e2056c08902c9))) (q (q (w 0x345c05681b30b9a 0x35c025807103aa 0x1240fb80bd001a 0xe644cc81550c56) (w 0x3600e837f12f2 0x170c5548dd302b9 0x289408e87290042 0x33f41608a828093)) (q (w 0x33bc05082b30332 0x3ec04283d9018e 0x44457b84bd097e 0x57c024400b8016) (w 0x73c05f830c8093 0x2c0a38049018e 0x1b54315825905a2 0x2c409c897902aa))))) (q (q (q (q (w 0x4fc05d810f0216 0x98c09b82fd02ce 0xdfc006811701ce 0x1f444c400b803a) (w 0x55c3b340498906 0x323c6d7404b918e 0x442038c8c9119e 0x1c40248683097e)) (q (w 0x43c0b3800b0096 0x4e409b813f05fa 0xe6448e800d022e 0x1c4413400b803a) (w 0x39c16980b08093 0x2e006800b0216 0x25e41568cf106a9 0x4a43bb400d86fe))) (q (q (w 0x1e6c13086c11096 0x203c3e0884d1092 0xbf406f817b10ae 0x1c600e88f70c56) (w 0x1f607a80030419 0x21623e82210921 0x1c4042407d80fa 0x5d2038c00b00fa)) (q (w 0x236c1cc84f31332 0x7dc0058071003a 0x21642d18d5880e3 0x47438b885110ae) (w 0x1c4005801d1252 0x1f60ac817a80e3 0x215c407822b10a5 0xe6448e807d10a2)))) (q (q (q (w 0x1c6038800b003a 0x1ddc063848108a5 0x1ac06a80dd01da 0x11bc2a9837b00ce) (w 0x21340e988530bb6 0x1c40058851101e 0x24a400e8399123a 0x1a4035400b803a)) (q (w 0x10542a885530402 0x214c2ed81d302d6 0x21443e0884d10b2 0x1ae4948399123a) (w 0x2142005c1070015 0xa7c6dd4071973a 0x1e3203ec1c30296 0x25cc2cc40a18b16))) (q (q (w 0x162c5aa823506f6 0x2b60438399123a 0x28c205dc193029d 0xee01d82d114ce) (w 0x5bc01f84d91149 0x1d843c381930076 0xf2406e80d510c6 0x1cb40638181010e)) (q (w 0x49400e81550c56 0x10542a880688077 0x1d8c3a3803f9b5e 0x12043b640bf83a6) (w 0x15441bd806908a6 0x2040108daf082a 0x1a60e980dd01aa 0x1362040c0a10f11))))))) (q (q (q (q (q (q (w 0x154c08c40a18326 0x162c0328b670a66 0x28401085251b5e 0x2fc03480490102) (w 0x218c00c8399123a 0x3741bf87070152 0x31c0c0808b0792 0x4940aa862b0e5a)) (q (w 0x74005803b03a6 0x1c2024c01d00d6 0x743b087870176 0x7dc033878880cb) (w 0x1f405f81370176 0x3741cc891d01d6 0x1f02033c1d30116 0xfa034c1a501b2))) (q (q (w 0x2e74429403f83a6 0x1940338069007e 0x218c0c080dd0116 0x47434681250792) (w 0x1b941be86490cca 0x2c024801d06fe 0x126046801c807f 0xef433d4065807e)) (q (w 0x2142cc81d90182 0x3ac03e813703ee 0x7c1508065000a 0x1abc06a8821103e) (w 0x1c1c1e480a90426 0x19240c0808b06fe 0xfc00c87b906fa 0x660058125003a)))) (q (q (q (w 0x2f458a82350061 0xe0c54b837f0dca 0x21c410881f0542 0xfc0c08019104e) (w 0x2c092837d0c92 0x1fc067400b803a 0xc441a0401982da 0xc6048877c803f)) (q (w 0x6f42d0880b1889 0xc08481b91092 0x36c55c898904c6 0x5440c080d5024a) (w 0x55431580090022 0x5044c4403f8bba 0x2ba032c0110006 0xa40ce80df016a))) (q (q (w 0x2624068826b00f2 0x13c095840906e6 0x2c00480110592 0x211c24f81b68053) (w 0x21c018884b0052 0x212401f80890ea2 0x4400e800900ca 0x58c48540298016)) (q (w 0x212401480530252 0xfc044875100ca 0x18ac0048011003a 0x74494800b02aa) (w 0x38404d81308053 0xc600880031312 0x52413184a31091 0x60406a81251572))))) (q (q (q (q (w 0x554315801102a2 0xdfc383811d0e52 0x11ba01fc383152e 0xfc04382351712) (w 0x214437883a302d6 0x2a5c004801d00de 0x4442988590706 0x260eb80290016)) (q (w 0x12c2014c1d70061 0x18ac00881811016 0x2e405685dd02aa 0xc6008885310ae) (w 0x1bc0b88235007d 0x212c2c5803110b2 0x214c42888490de2 0xdfc372801110ae))) (q (q (w 0x24a40538383152e 0x2c0048029003a 0x4416c88568053 0x72c0d584571252) (w 0x24005801d0052 0x135418b83768013 0x9fc4a887688017 0x2401640298ace)) (q (w 0xfe030837c8063 0x1ddc407885101ba 0x13e004802d003a 0x2702029c2110039) (w 0x24c03d838b0932 0x7240a181dd1892 0xb60018009005a 0x20a027c1d7009d)))) (q (q (q (w 0x213400483c5098a 0x15bc424811d0e52 0x56a032c85910a6 0x205c3cb81e1013e) (w 0x206441380a50a5a 0x5c062805c80cf 0x11dc01683d7079a 0x1b6c0a180eb0956)) (q (w 0x176004804f000a 0x1a602782950295 0x1a4131800d0039 0x1ab4412406b80ba) (w 0x312422b806b103e 0x4bc2d08069060e 0x1436d814300ba 0x17602780110012))) (q (q (w 0x12b41ee80870c99 0x11ac01c406984c6 0x15bc3d584d508ce 0x23244528761029a) (w 0x1840448125115e 0x7406e81510792 0x1ca4367837d0012 0xe43a4406b823a)) (q (w 0x33bc016877f098a 0x1e042b7806107c6 0x1ac3c1878f0f0e 0x172c02e8011003a) (w 0x1ca41be80210db6 0x86004804f023a 0x1d840968099112d 0xf2403080890f56)))))) (q (q (q (q (q (w 0x4400e802f02a2 0x840ea804f06fa 0x13140654021809e 0x11ac063802d102e) (w 0x172c033881908be 0x1ca441387730db6 0x1740088021023a 0x205a01cc009009e)) (q (w 0xb423c8c491262 0x2dc3cb80090286 0x2baa016c04f0022 0x2e7c0a888170132) (w 0x1e5c01680c719de 0x27843158039016e 0x1b6c00e838302aa 0x4401088270ee6))) (q (q (w 0x225a010c05d009e 0x232447388a50e92 0x18402c88a4805b 0x2cc0638cef18da) (w 0xdf436d805d0012 0x13c0088021003a 0x4d423480248073 0x1e343c080fd0e92)) (q (w 0x374446876d0f1e 0xb40e9806119de 0xdfc1be86e50072 0x44010805d003a) (w 0xfc00e4025809e 0x5141318096805b 0xb436d803b001a 0x2400e8025005e)))) (q (q (q (w 0x13c008802100ba 0xfac45080c6801b 0x1e5c40b811f03c2 0x5742968749097e) (w 0x961bf89b508da 0x132c5e080630a19 0xbe00881e1102e 0x49440b812106a1)) (q (w 0x10fc57c8b9f07d6 0xbc0638cef1962 0x2dc3cb86db1042 0x278431580251032) (w 0xdfc1c18155136a 0x343b98825104e 0x44004805d0042 0x174c3a6400d809e))) (q (q (w 0x2144076802c8043 0x5843a24025901e 0x1a2017c7590a26 0x26544be8bb706f6) (w 0x98c1f580c701da 0x10a41eb809d08ea 0x74c36d800904fa 0x6a01cc01d10a2)) (q (w 0x4f41c983df083a 0x21642ef852d0a1a 0x214c2e580090072 0x3fc063401b8f36) (w 0x27c01680d501da 0x2442588510036 0x2afc0cf401b83ae 0x10439b8123006e))))) (q (q (q (q (w 0x5c08d848f070e 0x3c4069800300e6 0x209c21483d7013a 0x3400e87970016) (w 0x11c4108819101e 0x12aa005c0090db6 0xa3a00bc0df09da 0xf8c02d80150aa6)) (q (w 0x15bc13f811d0dee 0x172c0058017104e 0x2064407881b0f72 0x2440f801d1042) (w 0x120403a400b8036 0x10a41eb80f10046 0x212a00ac00d0012 0x1b6c00a81d700ca))) (q (q (w 0x24a005c00b0b96 0x7240ee800302f2 0x5e36d800d0012 0xf8c50384631355) (w 0x31c01a83b70c1e 0x1b9406a80ed01d2 0x21440e9837f005a 0x24426884b10ae)) (q (w 0x75c005801d001a 0x32005c0310092 0x3200dc4e10146 0x2402840239a96) (w 0x3b40e34035801a 0xde063880f0ea2 0xd601a84e10029 0x31c01b80530041)))) (q (q (q (w 0x212201bc37d003a 0xe63a8879b1a16 0x394156824500ad 0x1d142de801f00da) (w 0x144c3a3875d0ec6 0x243b38761005e 0xdfc4bc811d0d1a 0x18ac01c83991332)) (q (w 0xe42b3801d11ee 0x8400e88f70c56 0x18ac01b801b0072 0x1b6c01a88f706fa) (w 0x8c0068129003a 0x276c006401b8016 0xf4006401f8016 0x1d42010c0370016))) (q (q (w 0x74407885102ae 0x4540144023803e 0x6c005800d003a 0x8200fc023003e) (w 0x1b6c00d80090166 0x4543cd401f803e 0x11ec22883eb1782 0x212401680c701aa)) (q (w 0x203c4288859004a 0x278400f81d7001a 0xc4005801b1102 0x25424b81168017) (w 0x6e00580050012 0x77403b80f70125 0x3ac00681c90036 0x2c002800906ce)))))))) (q (q (q (q (q (w 0x13443187608037 0x43409287b50096 0x1400e80eb0176 0xdfc3728979001a) (w 0x4400a837d0c92 0x2c00486db0036 0x17c2bc80f8802b 0x2436d800506ce)) (q (w 0x57200fc00d0016 0x1d6c3ac874502e6 0xfa450b88628043 0x7c08984bf0042) (w 0x2ec00e80150312 0xdf43248005001a 0x1600586db0036 0xb4409382cb0205))) (q (q (w 0x56006800b0326 0x30c00681930031 0xb2c00640198016 0xb54006401b8016) (w 0x1b6c021401f8016 0x2c0088009003e 0x4ca010c003000a 0x1a011c009177a)) (q (w 0x64c16881270036 0x8c003c00d0016 0x55431580c70006 0xe010800b0022) (w 0xb0404f84bf0031 0x1b5400188250156 0x7c063800502aa 0x66010800b0022)))) (q (q (q (w 0x4400c80031031 0x4ea001c0150016 0x2d400081450162 0x6b2000c00b0012) (w 0x24c09d80cd0192 0x1c00580c30012 0x2c00182d10002 0xb448c4001801a)) (q (w 0x407187b501da 0x2c0088017018e 0x114c019804a8007 0xb406a80ed018e) (w 0x115c3da8919008a 0xdfc37280030406 0x2c008800d05aa 0xe0028001003a))) (q (q (w 0x74001802b1031 0x6000800b0022 0x2c000808f0019 0x3408080148007) (w 0x3612002c0030002 0x1540448aeb0a26 0x74001837d018e 0x440cb800509b2)) (q (w 0x60058001001a 0xd84000400386ca 0x1e0078000800b 0x2004c0130001) (w 0x35422a400b86c6 0x14001885d02a2 0x9c40940038002 0x18ac21983f11252))))) (q (w 0x1c004800302aa 0x2c0028da50002 0x3a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  intro h15 h16 h31 h40 h55 h56 h59 h61 h79 h92 h95 h103 h111 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4027 u87 87),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1039,Z2091,(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨Z288,Z4115,Z288,Z288⟩,Z1268,Z2259,Z3595⟩,⟨(R Z560 u79 79),Z1502,Z2380,Z3832⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R Z1768 u39 39),(R u56 (R u40 Z2871 40) 56),Z3931⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4045 u117 117),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),(R u98 Z2145 98),Z3327⟩,⟨⟨(R Z403 u104 104),Z4133,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u92 (R u82 Z1325 82) 92),Z2285,Z3637⟩,⟨(R u92 Z610 92),Z1528,(R (R Z2487 u104 104) u128 128),Z3863⟩,⟨Z830,(R Z1850 u104 104),Z2965,Z3950⟩⟩,⟨⟨⟨Z176,Z4064,Z176,Z176⟩,Z1184,(R Z2195 u59 59),Z3462⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1426 92),Z2330,Z3733⟩,⟨Z653,Z1551,Z2597,Z3886⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1917 34) 40),Z3003,Z3987⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4084,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1233 u87 87) u120 120),Z2233,Z3540⟩,⟨Z521,Z1452,Z2358,Z3784⟩,⟨Z701,(R u98 (R u65 Z1689 65) 98),Z2707,(R Z3912 u115 115)⟩,⟨(R (R Z969 u87 87) u115 115),(R u56 (R u40 Z2027 40) 56),Z3197,(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4032 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,Z2102,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z308 15),(R Z4119 u117 117),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1280,Z2266,Z3603⟩,⟨Z565,Z1507,(R u63 Z2394 63),Z3839⟩,⟨Z815,Z1781,(R u56 (R Z2881 u55 55) 56),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4050,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1119 82),(R u98 Z2154 98),Z3335⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1341,(R Z2300 u61 61),Z3651⟩,⟨(R u15 Z620 15),Z1533,Z2512,Z3873⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1874 u39 39),Z2971,Z3954⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4069,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1190,Z2205,Z3467⟩,⟨⟨Z478,(R Z4157 u115 115),Z478,Z478⟩,(R u92 Z1430 92),Z2338,Z3741⟩,⟨(R Z665 u79 79),(R (R (R Z1629 u16 16) u28 28) u31 31),(R (R Z2619 u55 55) u59 59),Z3899⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),Z3017,Z3995⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4089,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1242,Z2240,Z3559⟩,⟨(R u15 Z529 15),(R (R Z1470 u31 31) u61 61),Z2363,Z3792⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨(R u92 (R u82 Z998 82) 92),(R u56 (R u40 Z2031 40) 56),(R Z3201 u61 61),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1081 18),Z2112,(R u63 Z3274 63)⟩,⟨⟨(R u103 Z330 103),Z4124,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1286,Z2270,Z3616⟩,⟨Z592,Z1512,(R u40 Z2446 40),Z3848⟩,⟨Z819,(R u40 (R u34 Z1800 34) 40),(R (R Z2935 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,(R u98 Z2161 98),Z3375⟩,⟨⟨Z429,(R Z4142 u115 115),Z429,Z429⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2311,Z3670⟩,⟨(R u15 Z630 15),Z1538,(R u34 (R u18 Z2551 18) 34),Z3877⟩,⟨(R u82 (R u65 Z866 65) 82),Z1887,Z2989,Z3959⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4073 u115 115),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u56 Z1200 56),(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨⟨(R Z509 u66 66),Z4165,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u92 Z1437 92),Z2343,Z3759⟩,⟨(R Z670 u79 79),(R u92 Z1644 92),(R u56 Z2653 56),Z3903⟩,⟨Z934,(R u98 Z1950 98),(R (R Z3093 u28 28) u59 59),Z3999⟩⟩,⟨⟨⟨Z244,(R Z4093 u117 117),Z244,Z244⟩,Z1251,Z2250,Z3575⟩,⟨Z541,Z1479,Z2368,Z3806⟩,⟨Z723,(R u98 Z1736 98),(R u56 Z2756 56),(R Z3922 u87 87)⟩,⟨(R u82 Z1008 82),Z2070,(R (R Z3225 u125 125) u128 128),(R Z4018 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4041,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1095 18),(R u34 Z2119 34),Z3321⟩,⟨⟨(R u40 Z363 40),(R Z4128 u117 117),(R u40 Z363 40),(R u40 Z363 40)⟩,(R u92 (R u82 Z1316 82) 92),Z2275,Z3620⟩,⟨(R u92 Z597 92),Z1519,(R (R Z2483 u104 104) u111 111),Z3859⟩,⟨Z823,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨Z141,(R Z4059 u115 115),Z141,Z141⟩,(R (R Z1153 u31 31) u55 55),Z2179,Z3437⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨Z637,Z1542,(R u98 (R u82 Z2577 82) 98),Z3882⟩,⟨(R u82 Z902 82),(R u40 (R u34 Z1906 34) 40),Z2994,Z3983⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4078,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1225,Z2224,Z3524⟩,⟨Z516,(R u92 Z1442 92),Z2349,Z3764⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1663 1) 34),Z2693,Z3908⟩,⟨Z941,(R u119 (R u103 Z2000 103) 119),(R u92 Z3113 92),Z4004⟩⟩,⟨⟨⟨Z277,Z4099,Z277,Z277⟩,Z1260,Z2255,Z3589⟩,⟨Z548,(R (R Z1497 u95 95) u125 125),Z2374,Z3827⟩,⟨(R u15 Z742 15),(R u98 (R Z1745 u66 66) 98),Z2799,Z3926⟩,⟨Z1025,Z2083,(R Z3229 u128 128),(R Z4023 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4028 u87 87) u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,Z2093,(R u63 Z3267 63)⟩,⟨⟨(R Z296 u66 66),Z4116,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1273,Z2261,Z3596⟩,⟨(R Z561 u79 79),Z1503,Z2381,Z3833⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R Z1769 u39 39),(R u56 Z2872 56),Z3932⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4047,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1113 82),(R u98 Z2148 98),Z3328⟩,⟨⟨(R Z404 u104 104),Z4134,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u92 (R u82 Z1329 82) 92),Z2294,Z3639⟩,⟨Z613,Z1529,Z2488,Z3864⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2966,Z3951⟩⟩,⟨⟨⟨Z184,Z4065,Z184,Z184⟩,(R u56 Z1186 56),(R Z2196 u59 59),Z3463⟩,⟨⟨(R u65 Z452 65),(R (R Z4153 u115 115) u117 117),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u92 Z1427 92),Z2331,Z3735⟩,⟨Z654,Z1552,Z2598,Z3895⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z3004,Z3988⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4085,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,Z2235,Z3542⟩,⟨Z522,Z1453,Z2359,Z3786⟩,⟨Z702,(R u98 (R u65 Z1692 65) 98),Z2710,(R Z3913 u117 117)⟩,⟨(R u18 Z971 18),(R u56 (R u40 Z2028 40) 56),(R Z3198 u61 61),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4033 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1071 u87 87) u117 117),Z2103,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z314 15),Z4121,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1282,Z2267,Z3613⟩,⟨Z569,Z1508,(R u63 (R u15 Z2398 15) 63),Z3840⟩,⟨Z816,(R u103 Z1790 103),Z2912,Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),(R u98 Z2157 98),Z3337⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1355,(R Z2302 u61 61),Z3661⟩,⟨(R u15 Z621 15),Z1534,Z2513,Z3874⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1875 u39 39),Z2972,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4070,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u56 Z1191 56),Z2211,Z3488⟩,⟨⟨Z486,(R Z4159 u117 117),Z486,Z486⟩,(R u92 Z1432 92),Z2339,Z3745⟩,⟨(R Z666 u79 79),(R (R Z1630 u16 16) u31 31),(R (R Z2620 u55 55) u59 59),(R Z3900 u87 87)⟩,⟨Z917,(R u98 Z1938 98),Z3071,Z3996⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4090,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1245,Z2241,Z3560⟩,⟨(R u15 Z530 15),(R (R Z1471 u31 31) u61 61),Z2364,Z3801⟩,⟨Z720,(R u98 Z1731 98),(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨(R u82 Z999 82),Z2064,Z3220,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1083 18),Z2114,Z3317⟩,⟨⟨(R u103 Z333 103),Z4125,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u18 Z1293 18),Z2272,Z3617⟩,⟨Z593,Z1513,(R Z2458 u16 16),Z3849⟩,⟨Z820,(R u40 (R u34 Z1810 34) 40),(R (R Z2938 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1135,Z2170,Z3390⟩,⟨⟨(R u65 Z437 65),(R Z4143 u117 117),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1367 u31 31) u59 59),Z2320,Z3697⟩,⟨(R u15 Z632 15),Z1539,(R u34 (R u18 Z2557 18) 34),Z3879⟩,⟨(R u18 Z890 18),(R u103 Z1893 103),Z2990,Z3960⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4074 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 Z1201 56),(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨⟨(R Z510 u66 66),Z4166,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u92 Z1438 92),Z2344,Z3760⟩,⟨Z671,Z1646,(R u56 Z2654 56),Z3904⟩,⟨Z935,(R Z1955 u104 104),(R (R Z3094 u28 28) u59 59),Z4000⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4094 u117 117),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1254,Z2252,Z3577⟩,⟨Z542,(R Z1494 u95 95),Z2369,Z3809⟩,⟨(R u15 Z735 15),(R u98 Z1739 98),(R u56 Z2757 56),Z3923⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2076,(R (R Z3226 u125 125) u128 128),(R Z4019 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R u34 Z2122 34),Z3323⟩,⟨⟨Z400,Z4130,Z400,Z400⟩,(R u82 Z1319 82),Z2276,Z3632⟩,⟨(R u92 Z599 92),Z1525,(R (R Z2484 u111 111) u128 128),Z3860⟩,⟨(R Z824 u79 79),(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z3946⟩⟩,⟨⟨⟨Z172,(R Z4060 u117 117),Z172,Z172⟩,(R (R Z1154 u31 31) u55 55),Z2185,Z3452⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1421 92),(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨Z650,Z1545,(R u98 (R u82 Z2583 82) 98),Z3883⟩,⟨(R u82 Z903 82),(R u34 Z1910 34),Z2995,Z3984⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4081,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1230 u87 87) u120 120),Z2228,Z3536⟩,⟨(R u15 Z517 15),(R u92 Z1444 92),Z2354,Z3765⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1666 1) 34),(R (R Z2694 u115 115) u120 120),Z3909⟩,⟨Z951,(R u119 (R u103 Z2003 103) 119),(R (R Z3118 u123 123) u128 128),(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z282,Z4100,Z282,Z282⟩,Z1262,Z2256,Z3591⟩,⟨Z554,(R (R Z1499 u95 95) u125 125),Z2375,Z3828⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1746,(R (R Z2800 u117 117) u120 120),Z3927⟩,⟨Z1027,Z2086,(R u63 Z3235 63),(R Z4024 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4029 u87 87) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1044,Z2094,(R u63 Z3268 63)⟩,⟨⟨(R Z298 u66 66),Z4117,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1274,Z2262,Z3601⟩,⟨(R Z563 u79 79),Z1504,(R u63 Z2385 63),Z3835⟩,⟨(R (R u15 Z750 15) u31 31),(R u103 Z1777 103),(R u56 (R u40 Z2875 40) 56),Z3933⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1114 82),(R u98 Z2151 98),Z3331⟩,⟨⟨(R Z405 u104 104),(R Z4135 u115 115),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3641⟩,⟨Z618,Z1530,Z2499,Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),Z1860,Z2968,Z3952⟩⟩,⟨⟨⟨Z185,Z4066,Z185,Z185⟩,Z1187,Z2198,Z3464⟩,⟨⟨Z459,(R Z4155 u115 115),Z459,Z459⟩,(R u92 Z1428 92),Z2332,Z3737⟩,⟨Z663,Z1606,(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨(R u82 Z912 82),(R u34 Z1924 34),Z3015,Z3990⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4086,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1236,Z2236,Z3543⟩,⟨(R u15 Z524 15),Z1464,Z2361,Z3787⟩,⟨Z713,(R u98 (R u65 Z1694 65) 98),(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨(R u18 Z983 18),(R u40 Z2029 40),(R Z3199 u61 61),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4034,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1072 u87 87) u117 117),Z2106,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨(R u15 Z317 15),Z4122,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1283,Z2268,Z3614⟩,⟨(R (R Z588 u16 16) u28 28),Z1509,(R u63 (R u15 Z2401 15) 63),Z3841⟩,⟨Z817,(R Z1796 u115 115),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4052,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),(R u98 Z2158 98),Z3339⟩,⟨⟨(R u1 Z423 1),Z4140,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2307,Z3663⟩,⟨(R u15 Z622 15),Z1535,(R (R Z2537 u115 115) u117 117),Z3875⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1880 103),Z2977,(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z194,Z4071,Z194,Z194⟩,(R u56 Z1192 56),(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨⟨Z491,(R Z4160 u117 117),Z491,Z491⟩,(R u92 Z1433 92),Z2341,Z3756⟩,⟨(R Z667 u79 79),(R (R (R Z1631 u16 16) u28 28) u31 31),Z2647,Z3901⟩,⟨Z922,(R u98 Z1948 98),Z3085,Z3997⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4091 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1247,Z2242,Z3572⟩,⟨(R u15 Z531 15),(R (R Z1473 u31 31) u61 61),Z2365,Z3803⟩,⟨Z721,(R u98 Z1732 98),Z2753,Z3920⟩,⟨(R u82 Z1000 82),Z2065,Z3222,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4039,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1087 18),Z2115,Z3318⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4126,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R u18 Z1297 18),Z2273,Z3618⟩,⟨Z595,Z1515,Z2474,Z3854⟩,⟨Z821,(R u40 (R u34 Z1811 34) 40),Z2948,(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1141,Z2172,Z3408⟩,⟨⟨(R u65 Z440 65),(R Z4144 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1369 92),(R (R Z2323 u111 111) u125 125),Z3703⟩,⟨(R u15 Z633 15),Z1540,(R u34 (R u18 Z2560 18) 34),Z3880⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1903 u117 117),Z2991,(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4076,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u56 Z1202 56),(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,(R u92 Z1439 92),Z2345,Z3762⟩,⟨Z681,(R u92 Z1649 92),(R u56 Z2664 56),Z3905⟩,⟨Z936,(R u119 (R u103 Z1996 103) 119),(R (R Z3096 u28 28) u59 59),Z4002⟩⟩,⟨⟨⟨Z275,Z4097,Z275,Z275⟩,Z1256,Z2253,Z3578⟩,⟨Z546,(R (R Z1495 u95 95) u125 125),Z2370,Z3823⟩,⟨(R u15 Z737 15),(R u98 Z1740 98),(R u56 Z2767 56),Z3924⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2077,(R (R Z3227 u125 125) u128 128),(R Z4020 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4043,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),(R u34 Z2131 34),Z3324⟩,⟨⟨(R Z401 u104 104),Z4131,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1322 82),Z2281,Z3633⟩,⟨(R u92 Z601 92),Z1526,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3861⟩,⟨(R Z826 u79 79),(R u98 Z1839 98),(R Z2962 u123 123),Z3947⟩⟩,⟨⟨⟨Z173,Z4062,Z173,Z173⟩,(R (R Z1155 u31 31) u55 55),(R Z2191 u59 59),Z3458⟩,⟨⟨(R u65 Z447 65),Z4150,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1424 92),(R (R Z2328 u111 111) u125 125),Z3722⟩,⟨Z651,Z1546,(R u98 (R u82 Z2586 82) 98),Z3884⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),Z2997,Z3985⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4082,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1231 u87 87) u120 120),Z2229,Z3538⟩,⟨(R u15 Z518 15),(R u92 Z1446 92),Z2356,Z3773⟩,⟨Z699,(R u34 (R u1 Z1668 1) 34),(R (R Z2695 u115 115) u120 120),Z3910⟩,⟨(R (R Z965 u87 87) u115 115),(R (R (R u103 Z2006 103) u104 104) u111 111),Z3177,(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z283,Z4102,Z283,Z283⟩,Z1265,Z2257,Z3593⟩,⟨Z558,Z1500,Z2376,Z3829⟩,⟨(R (R u15 Z746 15) u16 16),Z1754,(R (R Z2802 u117 117) u120 120),Z3929⟩,⟨Z1037,Z2088,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4025 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4031 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1046,Z2096,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z300,(R Z4118 u115 115),Z300,Z300⟩,Z1277,Z2265,Z3602⟩,⟨(R Z564 u79 79),Z1506,(R u63 (R u15 Z2392 15) 63),Z3837⟩,⟨Z814,(R u103 Z1779 103),(R u56 (R u40 Z2878 40) 56),(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),(R u98 Z2152 98),Z3333⟩,⟨⟨Z406,(R Z4136 u117 117),Z406,Z406⟩,(R u82 Z1334 82),(R Z2299 u61 61),Z3644⟩,⟨(R u15 Z619 15),Z1532,Z2511,Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z1872,Z2969,Z3953⟩⟩,⟨⟨⟨Z186,Z4068,Z186,Z186⟩,(R u56 Z1189 56),Z2200,Z3465⟩,⟨⟨Z472,(R Z4156 u115 115),Z472,Z472⟩,(R u92 Z1429 92),Z2333,Z3739⟩,⟨Z664,(R (R Z1628 u28 28) u31 31),(R (R Z2616 u55 55) u59 59),Z3898⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),Z3016,Z3992⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4088,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1239,Z2239,Z3553⟩,⟨(R u15 Z525 15),(R (R Z1469 u31 31) u61 61),Z2362,Z3789⟩,⟨Z718,(R u98 (R u65 Z1695 65) 98),(R (R Z2722 u55 55) u61 61),Z3916⟩,⟨(R u82 Z997 82),(R u56 (R u40 Z2030 40) 56),(R Z3200 u61 61),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4035,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1076,Z2109,(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨(R Z323 u39 39),Z4123,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1285,Z2269,Z3615⟩,⟨(R (R Z590 u16 16) u28 28),Z1510,Z2435,Z3847⟩,⟨Z818,Z1799,(R (R Z2934 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1126,(R u98 Z2160 98),Z3341⟩,⟨⟨(R u1 Z426 1),(R Z4141 u115 115),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2309,Z3665⟩,⟨Z628,Z1536,Z2541,Z3876⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1882 103),Z2978,Z3958⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4072,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u56 Z1197 56),(R Z2218 u111 111),Z3493⟩,⟨⟨(R Z507 u66 66),(R Z4161 u117 117),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u92 Z1436 92),Z2342,Z3758⟩,⟨(R Z668 u79 79),(R u92 Z1643 92),(R u56 Z2652 56),Z3902⟩,⟨Z924,(R u98 Z1949 98),(R Z3092 u59 59),Z3998⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4092 u115 115),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1248,Z2243,Z3574⟩,⟨Z536,Z1478,Z2367,Z3805⟩,⟨Z722,(R u98 Z1735 98),(R u56 Z2755 56),Z3921⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2067,(R (R Z3224 u125 125) u128 128),(R Z4017 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u18 Z1094 18),Z2116,Z3319⟩,⟨⟨(R u40 Z360 40),(R Z4127 u115 115),(R u40 Z360 40),(R u40 Z360 40)⟩,(R u18 Z1306 18),Z2274,Z3619⟩,⟨Z596,Z1516,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3858⟩,⟨Z822,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨Z139,Z4058,Z139,Z139⟩,(R (R Z1151 u31 31) u55 55),Z2174,Z3427⟩,⟨⟨(R u65 Z441 65),Z4147,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1370 92),(R Z2324 u111 111),Z3706⟩,⟨(R u15 Z634 15),Z1541,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R u82 Z901 82),Z1905,Z2992,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4077,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1222,Z2223,Z3517⟩,⟨(R u15 Z513 15),(R u92 Z1441 92),Z2348,Z3763⟩,⟨(R Z693 u16 16),(R (R Z1656 u95 95) u128 128),(R u56 Z2665 56),Z3907⟩,⟨Z937,(R u103 Z1997 103),(R u92 Z3112 92),Z4003⟩⟩,⟨⟨⟨Z276,Z4098,Z276,Z276⟩,Z1259,Z2254,Z3579⟩,⟨Z547,(R (R Z1496 u95 95) u125 125),Z2371,Z3826⟩,⟨(R u15 Z739 15),(R u98 Z1742 98),(R u56 Z2768 56),Z3925⟩,⟨Z1023,Z2080,(R Z3228 u125 125),(R Z4021 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4044 u115 115),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1108 82),(R u34 Z2134 34),Z3325⟩,⟨⟨(R Z402 u104 104),Z4132,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1323 82),Z2283,Z3635⟩,⟨Z606,Z1527,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3862⟩,⟨(R Z827 u79 79),(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125),Z3948⟩⟩,⟨⟨⟨Z174,Z4063,Z174,Z174⟩,Z1182,(R Z2193 u59 59),Z3460⟩,⟨⟨(R u65 Z449 65),Z4151,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1425 92),Z2329,Z3724⟩,⟨Z652,Z1547,(R u98 (R u82 Z2587 82) 98),Z3885⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1916 34) 40),Z2998,Z3986⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4083,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1232 u87 87) u120 120),Z2230,Z3539⟩,⟨(R u15 Z519 15),Z1447,Z2357,Z3774⟩,⟨Z700,(R u34 (R u1 Z1669 1) 34),(R (R Z2696 u115 115) u120 120),Z3911⟩,⟨(R (R Z966 u87 87) u115 115),(R u56 (R u40 Z2025 40) 56),Z3196,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,Z1267,Z2258,Z3594⟩,⟨(R Z559 u79 79),Z1501,Z2377,Z3830⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1766,(R u56 Z2870 56),Z3930⟩,⟨Z1038,Z2089,(R u63 Z3265 63),(R Z4026 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
