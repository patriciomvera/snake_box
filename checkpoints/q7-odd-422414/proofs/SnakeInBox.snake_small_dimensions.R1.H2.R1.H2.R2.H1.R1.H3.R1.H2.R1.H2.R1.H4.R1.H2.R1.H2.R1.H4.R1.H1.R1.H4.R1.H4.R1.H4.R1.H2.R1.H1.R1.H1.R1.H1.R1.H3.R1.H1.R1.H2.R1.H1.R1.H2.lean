import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2531260 : Store4 := (node (node (node (node (node (lf 90119) (lf 66524279136309) (lf 9298167940976811278492) (lf 3424599)) (node (lf 14429905047) (lf 1876181) (lf 8855486620552901755048) (lf 3539325)) (node (lf 88858040197222780681601030) (lf 13893189774) (lf 139104933028083) (lf 13825064995)) (node (lf 96218677297294) (lf 66526426882073) (lf 1056865) (lf 15369617486))) (node (node (lf 5033517067) (lf 136901614280857) (lf 15101296856) (lf 3490145)) (node (lf 14698127515) (lf 127008023060679) (lf 62129722712141) (lf 119856431841296)) (node (lf 12416524455) (lf 1728595) (lf 13872528070710125199416) (lf 126455514972206)) (node (lf 132503030849681) (lf 136903762043033) (lf 3244315) (lf 138552827412566))) (node (node (lf 2214731791) (lf 8389107741) (lf 1941733) (lf 3441003)) (node (lf 10335993998) (lf 14564270217) (lf 1974385) (lf 113259898847256)) (node (lf 128654538801323) (lf 7852466261) (lf 1990875) (lf 131953610063926)) (node (lf 4094107701) (lf 12765570287955625000986) (lf 3522863) (lf 136354475212896))) (node (node (lf 945853788618670228) (lf 11806492702015303909424) (lf 66528037642343) (lf 3539315)) (node (lf 352291) (lf 761933) (lf 1666395641519685682) (lf 10469531676)) (node (lf 15906250925) (lf 12617996333166656897046) (lf 16980484317) (lf 16912957564)) (node (lf 34638441930803) (lf 53332555702301) (lf 3178821) (lf 138553901154406)))) (node (node (node (lf 1543626759) (lf 66524279136297) (lf 6376087639) (lf 3211609)) (node (lf 48932092846103) (lf 56630151028807) (lf 59930565173323) (lf 3441023)) (node (lf 127005875364007) (lf 6510207049) (lf 139104933028021) (lf 15704342563)) (node (lf 62125695688745) (lf 53332287234073) (lf 3227907) (lf 133054732320846))) (node (node (lf 112161729937549) (lf 1116994424628641944) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 33537319477275) (lf 126458200129735) (lf 68727060930637) (lf 126453501706256)) (node (lf 15637815465) (lf 63228026216531) (lf 136905641238713) (lf 136351119769646)) (node (lf 1466419) (lf 136904298930377) (lf 3195173) (lf 126458467762266))) (node (node (lf 96766755192968) (lf 103916399665309) (lf 1612345848116297766) (lf 3309933)) (node (lf 10335993998) (lf 58829979623499) (lf 13577380161132188991536) (lf 10201374744)) (node (lf 4094009387) (lf 14564368595) (lf 1794235) (lf 1523779)) (node (lf 7852171285) (lf 121510733373595) (lf 3359031) (lf 16107044965))) (node (node (lf 1237015) (lf 11806492700915523780640) (lf 66528037642313) (lf 3252619)) (node (lf 1417385) (lf 14832738507) (lf 1099011914909499570) (lf 123155772080156)) (node (lf 25841409253391) (lf 119311441649815) (lf 1056863) (lf 15033172035)) (node (lf 11437260579666835947558) (lf 123709890977997) (lf 3342661) (lf 138554169589866)))) (node (node (node (lf 4765048839) (lf 3825541145) (lf 6510321753) (lf 3473755)) (node (lf 828746454143238280) (lf 47834057990151) (lf 1630362445917274154) (lf 83572547584016)) (node (lf 126456052433063) (lf 6510206993) (lf 9298262528114529304756) (lf 12483674158)) (node (lf 3288702993) (lf 123709622509781) (lf 3449251) (lf 123159664394326))) (node (node (lf 43433863536647) (lf 12550824107) (lf 133056343867619) (lf 3424615)) (node (lf 121506572230805) (lf 7047028807) (lf 139104396091627) (lf 136349106503696)) (node (lf 58827026571307) (lf 14430150867) (lf 136905574121656) (lf 113261912113206)) (node (lf 12282405043) (lf 9150593986187843240136) (lf 3211559) (lf 136354072559706))) (node (node (lf 1466517) (lf 516151) (lf 128108608413863) (lf 3457393)) (node (lf 2214830097) (lf 99740291179273090748661770) (lf 16175169712) (lf 131951596797976)) (node (lf 7315267629) (lf 16443482325) (lf 68727329366077) (lf 15033909344)) (node (lf 12685090997) (lf 68725987057755) (lf 3277117) (lf 16643981413))) (node (node (lf 1253527) (lf 811075) (lf 108807751488355205353373736) (lf 3449251)) (node (lf 1876141) (lf 14832738445) (lf 66528306159669) (lf 128653330300956)) (node (lf 11142112669538808283150) (lf 118211594469526) (lf 8658067577) (lf 16107044931)) (node (lf 101717107859607) (lf 123709890928797) (lf 3408207) (lf 136355683172466)))) (node (node (node (lf 2885804043) (lf 136901614297269) (lf 15101296856) (lf 3318163)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 15772442795) (lf 12483428368)) (node (lf 3825606697) (lf 7583932433) (lf 66528306077753) (lf 119858445107246)) (node (lf 7583703057) (lf 136904298930391) (lf 3383707) (lf 128657222615126))) (node (node (lf 113811198713999) (lf 4094074909) (lf 893029) (lf 3211625)) (node (lf 990895282651873420) (lf 14564270279) (lf 139104396091565) (lf 95667712540696)) (node (lf 102816082665643) (lf 1744981) (lf 2072811) (lf 12214640694)) (node (lf 16308953267) (lf 9150593986187843141784) (lf 3244331) (lf 126458870415456))) (node (node (lf 1728663) (lf 4094107697) (lf 1044962122311188646) (lf 3391859)) (node (lf 53328528744465) (lf 128657491853515) (lf 64329148555347) (lf 10469269532)) (node (lf 12684992683) (lf 48934106587207) (lf 14020102025498824769596) (lf 15704997994)) (node (lf 16443220149) (lf 68725718605853) (lf 3440961) (lf 128658296356966))) (node (node (lf 14429659287) (lf 1745097) (lf 136904835915977) (lf 3375485)) (node (lf 30239724216359) (lf 12322848423038629232654) (lf 68727597867061) (lf 138548935098396)) (node (lf 96218744414351) (lf 53332287348809) (lf 8658034801) (lf 117661569302606)) (node (lf 101167352037526) (lf 139103053717661) (lf 3162451) (lf 101167352037526))))) (node (node (node (node (lf 548871) (lf 3825655849) (lf 9298154428528259072156) (lf 3473751)) (node (lf 14429905047) (lf 125358554317000) (lf 9150634525732254580904) (lf 3359103)) (node (lf 100617059377319) (lf 13893157006) (lf 136905641320661) (lf 14362001443)) (node (lf 1450033) (lf 66526963769429) (lf 3162371) (lf 126457662455886))) (node (node (lf 95118293082253) (lf 136901614182553) (lf 1859683) (lf 3514795)) (node (lf 1532059) (lf 127008023109831) (lf 62129722712109) (lf 123154966773776)) (node (lf 15637749927) (lf 50033618231379) (lf 13872528070710125068344) (lf 128654538260526)) (node (lf 132503030833297) (lf 136904298930389) (lf 3490077) (lf 123159932829786))) (node (node (lf 3288473615) (lf 68723570810909) (lf 2007269) (lf 3457387)) (node (lf 1261718) (lf 15638012041) (lf 7584194665) (lf 117657945423896)) (node (lf 128655344107691) (lf 5973385237) (lf 1990843) (lf 133053121708086)) (node (lf 3825639445) (lf 12765570287955624935450) (lf 3162419) (lf 138553498501216))) (node (node (lf 1243039680132513813) (lf 11806492702015303909408) (lf 62129454243881) (lf 3277173)) (node (lf 417827) (lf 893005) (lf 1666395090623021106) (lf 113260167282716)) (node (lf 15906349229) (lf 12617996333166656798742) (lf 139104664527069) (lf 13825065027)) (node (lf 31339772796967) (lf 68725987057693) (lf 3195205) (lf 131957099724906)))) (node (node (node (lf 2617368583) (lf 66524279136281) (lf 6376087631) (lf 3359067)) (node (lf 84628054252200188107194376) (lf 43435608825863) (lf 58830516477995) (lf 3473791)) (node (lf 100067236446375) (lf 7583948873) (lf 136905641074869) (lf 16107044899)) (node (lf 3288719377) (lf 66526963769369) (lf 3285391) (lf 136353267253326))) (node (node (lf 112161730035853) (lf 1116994424494424216) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 51129505521691) (lf 1646665) (lf 68727060930605) (lf 128652524994576)) (node (lf 15637881001) (lf 12470512451469814947906) (lf 136905641107641) (lf 138550143057966)) (node (lf 63225610018867) (lf 123709622395033) (lf 3260709) (lf 128657491050586))) (node (node (lf 96766755176584) (lf 103916399599773) (lf 1612345848116068390) (lf 3285391)) (node (lf 18143888220177) (lf 58829979639883) (lf 132507057856689) (lf 15369175064)) (node (lf 7315234859) (lf 14832836821) (lf 1135040162709586106) (lf 13825949774)) (node (lf 12416622771) (lf 1810525) (lf 3424567) (lf 16108003440))) (node (node (lf 47830433718279) (lf 581699) (lf 66528037642281) (lf 3375481)) (node (lf 1482921) (lf 15906480331) (lf 2007157) (lf 10469810204)) (node (lf 11142112670088899674150) (lf 118761685926086) (lf 1056831) (lf 827459)) (node (lf 11437260579666835947542) (lf 139103322218715) (lf 3162439) (lf 133057014022256)))) (node (node (node (lf 109962438246537) (lf 8120639529) (lf 6510321697) (lf 3490139)) (node (lf 972861642219094152) (lf 56630151012359) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 1384489) (lf 7583948817) (lf 9298276040562678857908) (lf 11677491246)) (node (lf 7583703085) (lf 136903762043093) (lf 3482023) (lf 14362124374))) (node (node (lf 9961593089371192508422) (lf 12550758555) (lf 133056612303075) (lf 3457383)) (node (lf 846763051944411276) (lf 729161) (lf 132507057873101) (lf 138548129792016)) (node (lf 58827026554891) (lf 14698602707) (lf 136905573990584) (lf 117659958689846)) (node (lf 133602945179827) (lf 8265118743802991411352) (lf 3260711) (lf 138553095848026))) (node (node (lf 1728661) (lf 516143) (lf 127008828350631) (lf 3482023)) (node (lf 53328528777233) (lf 120410416455883) (lf 16175136944) (lf 133051108442136)) (node (lf 7315365933) (lf 16443416725) (lf 68727329235005) (lf 1523813)) (node (lf 12416622741) (lf 53332555816989) (lf 3350935) (lf 16644874360))) (node (node (lf 12282175639) (lf 598083) (lf 136905372803303) (lf 3539321)) (node (lf 1876149) (lf 1062970472097464460) (lf 68727329415253) (lf 131951865233436)) (node (lf 97318524510375) (lf 1777753) (lf 8658067569) (lf 16241279043)) (node (lf 828762948696850582) (lf 139103322218701) (lf 3440975) (lf 138554706460786)))) (node (node (node (lf 5033287691) (lf 101717107875993) (lf 15101296856) (lf 3375457)) (node (lf 155033018785802) (lf 98531217821732469624815622) (lf 1062978719843958954) (lf 9664225296)) (node (lf 7046832169) (lf 7584096329) (lf 66528305946681) (lf 123156980039726)) (node (lf 97318524526737) (lf 123709622509721) (lf 3211535) (lf 131955757547606))) (node (node (lf 13892968591) (lf 8389107765) (lf 958565) (lf 3228009)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 132507057627309) (lf 100065759117336)) (node (lf 129204361732267) (lf 6241820755) (lf 2072795) (lf 15369420854)) (node (lf 1482805) (lf 9150593986187708924056) (lf 3309867) (lf 128657893703776))) (node (node (lf 1466523) (lf 4094107681) (lf 127558852591782) (lf 3424627)) (node (lf 6509830169) (lf 1679437) (lf 64329148424243) (lf 95667980976156)) (node (lf 15906218155) (lf 48934106488855) (lf 14020102025498287898684) (lf 16107651184)) (node (lf 16443154581) (lf 68725987057749) (lf 3473729) (lf 131956831289446))) (node (node (lf 118209782161559) (lf 1876169) (lf 136904835915945) (lf 3391869)) (node (lf 56628540153895) (lf 113813078204559) (lf 112434528969722038816768052) (lf 11677319203)) (node (lf 96768768688294) (lf 66526963769431) (lf 8658034785) (lf 119860592590926)) (node (lf 100617260679318) (lf 139103053652125) (lf 3293523) (lf 100617260679318))))) (node (node (node (node (lf 548875) (lf 3825655833) (lf 6510338139) (lf 3490135)) (node (lf 48929945346069) (lf 1630279) (lf 9150666052578913616040) (lf 3383707)) (node (lf 127005338443943) (lf 6510207053) (lf 136905641320629) (lf 14630469667)) (node (lf 3288719405) (lf 53332287332377) (lf 3187075) (lf 128656685744206))) (node (node (lf 112710479126669) (lf 833265998702641304) (lf 63229100089443) (lf 3539297)) (node (lf 1794203) (lf 117661570236615) (lf 68726792478797) (lf 9664503824)) (node (lf 12416589993) (lf 63227757764691) (lf 13872528070709319761976) (lf 131953073193006)) (node (lf 132503030800529) (lf 123709622493337) (lf 3522845) (lf 14630559834))) (node (node (lf 79724123619464) (lf 68723570745373) (lf 1892455) (lf 3178861)) (node (lf 1261710) (lf 1663051) (lf 62129722695729) (lf 119856968712216)) (node (lf 128655344124075) (lf 7852499029) (lf 1925339) (lf 136351656640566)) (node (lf 7852204085) (lf 12765570287405265141786) (lf 3195187) (lf 15436914790))) (node (node (lf 10537345173) (lf 11806492702015303843872) (lf 66527500755017) (lf 3309941)) (node (lf 811043) (lf 630797) (lf 16443662563) (lf 117658213859356)) (node (lf 8707709976289488486540) (lf 12617996332616565440534) (lf 139104664395965) (lf 14362001475)) (node (lf 31339772796951) (lf 105181121517887267174711324) (lf 3227973) (lf 133056611369066)))) (node (node (node (lf 4764852231) (lf 3825639449) (lf 6376054863) (lf 3391835)) (node (lf 119307280507017) (lf 56630687899719) (lf 1630362445917470794) (lf 3506559)) (node (lf 126455515512999) (lf 5302198289) (lf 9298276040563618513108) (lf 16241279011)) (node (lf 7583703087) (lf 103972048106303450790821912) (lf 3293443) (lf 138552290541646))) (node (node (lf 1171471) (lf 12685107379) (lf 133606435250403) (lf 3359079)) (node (lf 85837127663781805736280084) (lf 598087) (lf 110016382146554406048989228) (lf 131951059927056)) (node (lf 15637749897) (lf 12470512453668838203458) (lf 136904835801273) (lf 12483739702)) (node (lf 1378131176279400482) (lf 136904298930329) (lf 3309861) (lf 131956025983066))) (node (node (lf 1237141) (lf 139100905906333) (lf 1612345298024710182) (lf 3375473)) (node (lf 2214830105) (lf 50033081278475) (lf 16175169768) (lf 126454038577176)) (node (lf 4094042157) (lf 16443449557) (lf 2072701) (lf 14362820694)) (node (lf 12685058227) (lf 53332555817045) (lf 3506487) (lf 16241279077))) (node (node (lf 47832447000599) (lf 614467) (lf 108807456308923179341512744) (lf 3408249)) (node (lf 1876137) (lf 13758980237) (lf 68727597867123) (lf 15369207836)) (node (lf 11142112670088899674126) (lf 118761685926038) (lf 778303) (lf 15435874371)) (node (lf 11437260579666835849238) (lf 123709890977949) (lf 3211591) (lf 136355548954736)))) (node (node (node (lf 109962438312073) (lf 8120639513) (lf 6510288929) (lf 3539291)) (node (lf 972878684850667668) (lf 56630687883271) (lf 15906726115) (lf 95667175669776)) (node (lf 3288670247) (lf 7584096333) (lf 2039929) (lf 113261375242286)) (node (lf 3288670225) (lf 119311441764505) (lf 3514795) (lf 15369683030))) (node (node (lf 11745239183) (lf 846779546229620890) (lf 827491) (lf 3506535)) (node (lf 990878240020267148) (lf 860233) (lf 132507057873069) (lf 85772107743256)) (node (lf 10994466657705893576714) (lf 16309215443) (lf 136904768684216) (lf 119858981978166)) (node (lf 12550840499) (lf 9150593986187843240088) (lf 3326247) (lf 15033213024))) (node (node (lf 1269911) (lf 4228309039) (lf 127558852821190) (lf 3539313)) (node (lf 6509830173) (lf 129206509478091) (lf 132506990739632) (lf 136349643374616)) (node (lf 7315234829) (lf 9003002018649834406036) (lf 14020102025498824900700) (lf 1876154)) (node (lf 16443187381) (lf 68725718605909) (lf 3375425) (lf 16912449637))) (node (node (lf 14429659287) (lf 11953940565911115726914) (lf 132506789404873) (lf 3187075)) (node (lf 125356406571176) (lf 1695823) (lf 68727329415221) (lf 133051376877596)) (node (lf 97318524510351) (lf 53332287348821) (lf 8658067553) (lf 16643981379)) (node (lf 101167352135846) (lf 123709890863261) (lf 3457359) (lf 138555109113976)))) (node (node (node (lf 2885902347) (lf 136901614297257) (lf 1843420) (lf 3408225)) (node (lf 1286299) (lf 118211393167559) (lf 1941613) (lf 113259361976336)) (node (lf 7046897705) (lf 6510157841) (lf 66527500640313) (lf 11677769774)) (node (lf 132503030849709) (lf 136903762043081) (lf 3277077) (lf 133055269191766))) (node (node (lf 113261375783055) (lf 4094009373) (lf 1876195) (lf 3342697)) (node (lf 990895282651824268) (lf 13490512009) (lf 9298240007368016167084) (lf 12483493912)) (node (lf 129205167055019) (lf 7852433491) (lf 2072763) (lf 126456051843126)) (node (lf 4094074931) (lf 1794139) (lf 3359023) (lf 131956428636256))) (node (node (lf 1728667) (lf 4094042145) (lf 127008761233574) (lf 3473779)) (node (lf 6509830161) (lf 630859) (lf 1666395641519816786) (lf 100066027552796)) (node (lf 12685025453) (lf 47834326425623) (lf 16980549869) (lf 16241868914)) (node (lf 9002857885867424759956) (lf 53332555767837) (lf 3522881) (lf 133056342933606))) (node (node (lf 1499287) (lf 1745101) (lf 136905372803273) (lf 3416479)) (node (lf 30239724199943) (lf 13893189830) (lf 112434676543674628493180980) (lf 1523747)) (node (lf 96768768688270) (lf 53332287348761) (lf 1056889) (lf 123159127523406)) (node (lf 1515577) (lf 9298167940976811344076) (lf 3359063) (lf 1515577))))) (node (node (node (node (lf 1161964990027087878) (lf 8120639543) (lf 6510338135) (lf 3178841)) (node (lf 48930482233367) (lf 47834058006599) (lf 1925227) (lf 3408255)) (node (lf 127005875314855) (lf 7583948877) (lf 139104933028053) (lf 15033172003)) (node (lf 3288719401) (lf 66526963769417) (lf 3195139) (lf 131955220676686))) (node (node (lf 112711552966797) (lf 1116994424628740248) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 1286173) (lf 126457663258823) (lf 68726792478765) (lf 15369109520)) (node (lf 11879653513) (lf 63228026200147) (lf 136905641238745) (lf 133052584837166)) (node (lf 797232803100295312) (lf 136903762026649) (lf 3178789) (lf 15369715802))) (node (node (lf 96766755192972) (lf 11658900734476825231388) (lf 1612345848116297798) (lf 3244397)) (node (lf 1228942) (lf 50033081294923) (lf 7584194609) (lf 123155503644696)) (node (lf 1417261) (lf 7852433429) (lf 1925307) (lf 138550679928886)) (node (lf 7852236853) (lf 14832853195) (lf 3277107) (lf 15705350250))) (node (node (lf 954862087519273109) (lf 11806492702015035408416) (lf 66527500754985) (lf 3342709)) (node (lf 10773348927599370633250) (lf 7315496973) (lf 16309182643) (lf 119857237147676)) (node (lf 1433647) (lf 119311441748167) (lf 1139544861982818492) (lf 14630469699)) (node (lf 30239992635415) (lf 123709890978005) (lf 3293509) (lf 136355146301546)))) (node (node (node (lf 4764917767) (lf 8120639541) (lf 1843297) (lf 3440987)) (node (lf 119309428007049) (lf 56630687948871) (lf 1630362445917470762) (lf 3539327)) (node (lf 126456052383911) (lf 7584096335) (lf 9150688575524852891828) (lf 100067235512366)) (node (lf 62125695688721) (lf 103972048137830297449857048) (lf 3350935) (lf 119861129461846))) (node (node (lf 43433863536651) (lf 12685107371) (lf 128658297356515) (lf 3408231)) (node (lf 85837127663781805736280076) (lf 5973286983) (lf 110016824881924623227781164) (lf 133050571571216)) (node (lf 1400875) (lf 120410953392339) (lf 136905574121688) (lf 12214362166)) (node (lf 1378164161628233762) (lf 136903761928345) (lf 3326245) (lf 133055537627226))) (node (node (lf 1269909) (lf 851282596235411612) (lf 128108608643271) (lf 3441009)) (node (lf 53328528777241) (lf 58829174300683) (lf 132506990739632) (lf 128653061865496)) (node (lf 3288702989) (lf 14564368533) (lf 68727329366109) (lf 14631256154)) (node (lf 16443154611) (lf 53332555817037) (lf 3522871) (lf 16242221170))) (node (node (lf 47832446984199) (lf 680003) (lf 108807751456828358694338600) (lf 3424633)) (node (lf 1482925) (lf 15906611405) (lf 66528306159701) (lf 126454307012636)) (node (lf 11142112670088899641358) (lf 118761685827734) (lf 210015311609918) (lf 15704342595)) (node (lf 11437260579116744491030) (lf 139103322218709) (lf 3162443) (lf 138554572243056)))) (node (node (node (lf 1812062219) (lf 101717107974297) (lf 106390194929471084095537184) (lf 3244381)) (node (lf 7969822186296669536392) (lf 98530627489893313900199942) (lf 15906726059) (lf 100065222246416)) (node (lf 7046766631) (lf 6510190609) (lf 66528306077785) (lf 117659421818926)) (node (lf 7583703081) (lf 123709622509769) (lf 3547567) (lf 126458199326806))) (node (node (lf 13892722831) (lf 1548349) (lf 860261) (lf 3539303)) (node (lf 990895282651873428) (lf 7047028745) (lf 139104396091597) (lf 10200834072)) (node (lf 10994736873683535806474) (lf 1089990970954121427) (lf 2072819) (lf 123157516910646)) (node (lf 12550856883) (lf 9150562459341049888920) (lf 3162411) (lf 15369764960))) (node (node (lf 1466519) (lf 4228358201) (lf 127558852821158) (lf 3359091)) (node (lf 2214797329) (lf 129207314800843) (lf 1990771) (lf 138548666662936)) (node (lf 11879686315) (lf 1761367) (lf 14020102025498824900668) (lf 15436562534)) (node (lf 12685058197) (lf 68725718605901) (lf 3408193) (lf 16913309820))) (node (node (lf 12282175639) (lf 1679561) (lf 132506789404841) (lf 3219847)) (node (lf 1368103) (lf 5302214727) (lf 68727597867093) (lf 136349911810076)) (node (lf 97318524477583) (lf 66526426882133) (lf 1056893) (lf 16912449603)) (node (lf 101167352135830) (lf 139103322218653) (lf 3490127) (lf 101167352135830)))) (node (node (node (lf 5033385995) (lf 136901614297241) (lf 1843416) (lf 3440993)) (node (lf 12550643867) (lf 127007486189767) (lf 68727060930667) (lf 117657408552976)) (node (lf 11879653543) (lf 7584096273) (lf 13872528070710125199448) (lf 15369355310)) (node (lf 132503030849705) (lf 119311441666201) (lf 3522841) (lf 136353804124246))) (node (node (lf 1187857) (lf 8389107757) (lf 1908965) (lf 3391851)) (node (lf 10403111055) (lf 15638143177) (lf 9298226494919463764140) (lf 10201096216)) (node (lf 102266259734699) (lf 6241853525) (lf 1990891) (lf 128655075131446)) (node (lf 7852171315) (lf 12765570287955625001034) (lf 3457327) (lf 133055940280416))) (node (node (lf 1728691) (lf 3825606689) (lf 1908841) (lf 3506547)) (node (lf 319523) (lf 7315497035) (lf 1666395641519816754) (lf 12483526684)) (node (lf 11879686285) (lf 12617996333166656897094) (lf 16980549853) (lf 16644522104)) (node (lf 1499191) (lf 68725987057741) (lf 3547567) (lf 136354877866086))) (node (node (lf 1761431) (lf 1876173) (lf 136905372803241) (lf 3441021)) (node (lf 56628540203047) (lf 113813011087502) (lf 112434676557187076642734132) (lf 548899)) (node (lf 96768768655502) (lf 66526426882121) (lf 1056881) (lf 13825253454)) (node (lf 3825655861) (lf 9298167940976811344028) (lf 3408215) (lf 3825655861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fde0cc818d0d29 0x1fe61358271088d 0x1fee06f80e50891 0x1b32316c6850c59) (w 0x1a142ea47fd8716 0x1ef41c586d08fff 0xe418048018fda 0x17762cb85dc9007)) (q (w 0x1ff63ef87fd0f71 0x1764402c6710cdd 0x19bc338864e900f 0x20260cc82668c9f) (w 0x16f21cfc39f0505 0x94438745bd8d0a 0x187a406c2531017 0x19be337880f8ce2))) (q (q (w 0x15ba408c4610a3d 0x1a0a409c5990d06 0x15bc30d88158d0a 0x18b6316866a902f) (w 0x39c2f386190b59 0x18ca40dc2751033 0x207e226881d8b26 0x19aa410c12103ed)) (q (w 0x208e2b78815902a 0x19ac29048259022 0x20a60fe81f6904f 0x1212415c2a305f9) (w 0x3fc0b5482d8246 0x20c60c68266905f 0x20ce3d683d30de5 0x7ea41ac68d0add)))) (q (q (q (w 0xec0bf483781ee 0x20ee128872c9073 0x20f620284070f1d 0x20f43c884090f45) (w 0x20fe1298710907b 0x3222e1c6750b85 0x81c0f448418106 0xaec22884829087)) (q (w 0x144e0ea8512908b 0x6260c4846b0991 0x1184292864f0991 0x1332327c571093e) (w 0xfac20e48478962 0x212e08484569093 0x1872426c3ab083d 0x107a427c67b0cfa))) (q (q (w 0x1e40614851875a 0x1cca42ac71710a7 0x215e061807700f2 0x31242cc03b0ef1) (w 0xec398485b8076 0x188c310485d8e1e 0x17d632985f48c43 0x172a2fbc6230bed)) (q (w 0x19f42eb45cb8b22 0x2186132885f8cf6 0x186c431c6850c15 0x219e2c0875090cb) (w 0x1e82434c5770f85 0x15ba435c7b30812 0xfcc20e46898d12 0xeac1d2828310db))))) (q (q (q (q (w 0xfbc141486f883e 0xe541cf43ef87e6 0xe7e3d3886e872b 0x21c638c803b0ef5) (w 0x21ce205840d0f1d 0x5bc43ac5930b7d 0x102439a45db8bb6 0x10243d348778e66)) (q (w 0x1a142e448798f2a 0x21ee40385228b93 0x7b42e4c5c90ba9 0x16562ca85cc90fb) (w 0x17f22e6c6710c01 0x1a2a2fec66b0d0a 0x15bc2df887f8ca6 0x1702440c16f0b7f))) (q (q (w 0x17060b785978b2e 0x220e39982070f3d 0x19ea442c10903f5 0x81c3e048878cfa) (w 0xec06448898e6e 0xe7e1f5839e9117 0x171a446c03b02f9 0x6be2d581af0b16)) (q (w 0x9d22c5c79501e9 0x1f5c07a488f8bc2 0x39c2c785ae9123 0x9d40e188188b1f) (w 0x16be03880c28387 0x101c3a648198146 0x94442e48938ea2 0x94439b489584a6)))) (q (q (q (w 0x226605280c2912f 0x17fc306c67d0c19 0x106244ec3c11137 0xa8c181489f87de) (w 0x228e318844a9143 0x14ba452c57d0f3d 0xfbc20e48a78a02 0x16462c888a29153)) (q (w 0x228e3cd84730f2d 0x1f02455c4b709a1 0x180a456c5810afa 0xba420e48af903a) (w 0x22ce01d83011163 0x107417e82e90505 0x22de0848180916b 0x1f7445cc3290f51))) (q (q (w 0x9943ff86829177 0x1ffe12086838ade 0x22f636d82410e55 0x22fe37882410fd1) (w 0x1eea460c4610895 0x93405d48c3884a 0xcc41b640bb87f6 0x1a36311868c918b)) (q (w 0x231e21f84430a61 0x1cc464c1b703ed 0x233615f84d29197 0x1ca22c9c5930ca1) (w 0x1e8a328c71706f6 0x233e37487c307b2 0x89a468c45f09a5 0x99a113c22901d6)))))) (q (q (q (q (q (w 0x176c13342298316 0x176e2b685690316 0x195a32dc6710cb5 0x127426846578d0a) (w 0x234e09281a68d0b 0x23562ac885f04c5 0x235e39a80ff0f51 0x30a46cc0ff0bb5)) (q (w 0x19ac29248db813a 0x237e26887ea91bb 0x19b2470c441097d 0x14842aa88e3910e) (w 0x239e33a858291cb 0x23a607380070b4e 0x1a62475c1310266 0x1962476c74b006e))) (q (q (w 0x195c33548ef8cfa 0x23ce24e84cc91e3 0x196632c867d0c5d 0x1a47ac2c10025) (w 0x3122c1c5850b06 0x55c0a145858142 0x81410386d491ef 0x23ee276855891f3)) (q (w 0xc0247ec0690191 0x3fc22648ff8076 0x10c621e84309203 0x1492481c2d70601) (w 0xc7c3c349058cde 0x237623088dc920f 0x143a484c4610a49 0x194c321490b869a)))) (q (q (q (w 0x5640ae817c8c87 0x194e08f817c82b3 0x133231fc67d0c7d 0x10143a8490d88ea) (w 0x243e05280a30e9e 0x17e2488c18309a5 0x111a2fcc5e10cea 0x19d42f7491388be)) (q (w 0x2456276878c8bdf 0x202248bc2c10095 0x1ab2404c56d0ad2 0x63448cc7250316) (w 0x1fdc48c491b82ce 0x24262b489089233 0x30a48ec49f0ab5 0xe44141491f80fa))) (q (q (w 0x24861b8836d053a 0x248e1cb829d06dd 0x432318c6710c61 0xfa414146719042) (w 0x24961a582829043 0x133426881290905 0xe441cb8282924f 0x93e0ae824e9253)) (q (w 0x7ea495c3a90505 0x3a4115492d8352 0x24c64588928925f 0x1442499c62d0891) (w 0x24d6297853503aa 0x30a49bc3e71041 0x16c061493980ba 0x148a49ec1fb1277))))) (q (q (q (q (w 0x2506276893f8702 0xfa44a1c929083d 0x14cc0958480928b 0x190c24849478a5e) (w 0x252e01b82fe9293 0x7ea4a6c1210219 0x30c02d894f8ce2 0xe6420f495180fa)) (q (w 0x1e0420587a692a7 0x166433c855a92ab 0x1c47385e08b33 0x102c3d848e784ea) (w 0x110c49a49578f16 0x102c39849598a5e 0x102c362495b8e6a 0xedc20f495d8d82))) (q (q (w 0x1de24afc27704fa 0x2586439877b0812 0x1e024b1c055018d 0x107a4b2c795081a) (w 0x24dc20e49678752 0x1e14206879892d3 0x1e6c206878692d7 0x1d34204874e92db)) (q (w 0x1e5c20487a892df 0x1c5c204871892e3 0x1b0c20486c492e7 0x127c1ec855a92eb) (w 0x10243d649778ad2 0x10f421749798f36 0x25ee15c82a4885f 0xffe1ff827d0801)))) (q (q (q (w 0x99a200c2d705f9 0x39a2e4c1eb0b92 0x114c21841af835e 0x25fe0d881f692fb) (w 0x20562b788150a45 0x205c20b498189da 0x260e3068686902f 0xf444c2c56f077e)) (q (w 0x239a4c3c4050aea 0xdb2163c2c7059a 0x90413149898732 0x21ec131498b8aee) (w 0xbbc25f487b8afa 0xefc2cc860a897f 0x182e24f848c8b33 0x134a15ec2bd0029))) (q (q (w 0xc8c473498d88e6 0xeac1d28282931f 0x14940c188d0874b 0x24aa4c8c21504ce) (w 0x58425f492b8746 0x12a4c9c4d3099a 0xa8c1b84995802a 0x26661e883c2932f)) (q (w 0x105a329c6530301 0x197a4cdc3c110ca 0x197e30984dd0c46 0x18124cec037018d) (w 0x203c20b45958b2a 0xc3c39246018c02 0x41c23b8456901f 0x17a41848274933f))))))) (q (q (q (q (q (q (w 0x268e08f810c9343 0x1a362b7868d0c09 0x205a4d2c6870add 0x19f44d249a787c6) (w 0x26ae2aa89a98cf6 0x1a1a4d6c3d1102d 0x9d233dc67b0cfa 0x21fc31945e98bd2)) (q (w 0x1c9423084470ade 0x19f642f855a8c67 0x156a343c6230c09 0x262a33dc56f0cf6) (w 0x177c2e7485f8bba 0x15bc0f5868f0b9f 0x26be06d881690ff 0xdaa4d8c3730831))) (q (q (w 0xdc34a49b3854e 0x26de15482fc936b 0x1c6a4dcc3990831 0x4340fa49bb883a) (w 0x26fe1778418937b 0x17824e0c2ef0839 0x178613a86270cea 0x7da4e1c461088d)) (q (w 0x48429a49c580b2 0x115a4e3c47b08ae 0x272e23d89c9820e 0xc022f2c5e504e9) (w 0xa9422a49cd806e 0x1154416845c939f 0x2746239852e905b 0x26da4e9c5370e55)))) (q (q (q (w 0xdcc20f49d585aa 0x27661e5841c93af 0xeea4edc3cb0841 0x27761b5837100f6) (w 0x15ba2f3c5e704e9 0x45c238468b8d16 0x26d24efc447089a 0x27436d49b581ba)) (q (w 0x21561ab80d510aa 0x14ca2fcc5f904e9 0x188c30949e1874e 0x133431a89128c27) (w 0x1c92302c6050c46 0x18cc3904913904a 0x244e48987208c67 0xf024f1c0831019))) (q (q (w 0x107a4c1c56f1306 0xdaa4f2c41d0696 0x11cc26649e78546 0x27ae04c80c293d3) (w 0x99a4f6c60d077d 0x110c28649ef840a 0x143e221850e8a1b 0x2112288c4430a21)) (q (w 0x110c2894845887e 0x120621f84808a27 0x12f2242c43f0909 0x10fc24144bd8882) (w 0x242e221890a8907 0x11b2408c5791021 0x10ec27e446d886e 0xa6e135829a89fb))))) (q (q (q (q (w 0x4da168c26d05a1 0x10dc237413781c2 0x11c621b847088df 0x13ea27fc43b09fd) (w 0x38c0d644fb8876 0x40606f8100835b 0x12b2257c439095d 0x9bc19644ad8872)) (q (w 0xcae137832a865b 0xa6209ac0e10269 0x9ac14b429984d6 0x10a60728428852f) (w 0x10aa213c0e5084d 0x9c05d442b81ca 0x2ee2028998804f 0x210a0c4c5790311))) (q (q (w 0x384475484384a2 0xb1e13682c691d7 0x263a4ccc4051359 0x10144cd498f84de) (w 0x26b613b88b49337 0x1a3ffc5770ffd 0x161c003458d8b1a 0x1e2c480068b0f)) (q (w 0x39a2c4c5a701cd 0x16ac07345a78b52 0x39e2d680e68b53 0x15ba13ac5e304e9) (w 0x188c2d1456f8d1e 0x167e2ef859e8b47 0x189a2d2c5df0b49 0x19d42f545ab8cea)))) (q (q (q (w 0x16de33a85b68b5b 0x161a2e2c6770b89 0x19dc2d345878cee 0x9d633b82748b4f) (w 0x1a2efc6690c75 0x19a42f240078cd2 0x16ce32585b28bc7 0x17ea2d4c64b0b51)) (q (w 0x18642c645e58c32 0x179e30c85e68b1b 0x10a22dac5d30b69 0x9c4213442984e2) (w 0x10ae138842a884f 0x109a214c4350851 0x10d42154427886a 0x10ce21e84328857))) (q (q (w 0x26622e9c1231089 0x9fc4d645eb8aea 0x186645784468bf7 0x188e1bf83770bcd) (w 0x134a313c60d0be1 0x23840b080e90906 0xa0a31dc9270907 0x1482325c71f13ca)) (q (w 0x19ac264855704b2 0x26944098593110e 0x150c38845938d16 0x19d61fa841c8cd3) (w 0x261233bc86d0e55 0xacc40d468f8596 0x1194233881a908b 0x261602c894e915f)))))) (q (q (q (q (q (w 0x10724ccc8130ba9 0x17f41b049ad87d2 0x12dc49345fd8a46 0x27ce16c82fc93e3) (w 0x1334269816111c1 0x182c321868a93eb 0x163a4fbc7230e4a 0xa1c47349f9847e)) (q (w 0x19f413249fb8522 0x26664cc82668cfb 0x1c524fec0cd1315 0x27fe16282cb1056) (w 0x201e13388070a49 0x1344266818308be 0x117c07b845a9403 0x21b43254a03850a))) (q (q (w 0x150c41f4a058e56 0x1c9424f867a940f 0x1f40fb467b8e46 0x11cc4c94a098372) (w 0x12740c1867c9417 0x19f623984cd09a6 0x1c92506c49f0e49 0x221c2ac4a0f899a)) (q (w 0x189e31383be9423 0x17f2509c5dd04c5 0xb2c2cc45fd80da 0x151c3884599893e) (w 0x269250bc723142b 0x127c50b4a119422 0x155250dc5551433 0x221c1df84dd0912)))) (q (q (q (w 0x19b443186570913 0xbe250ec4ed0cd6 0x17741344a1f8bea 0xaa41814a218d02) (w 0x289616c89b69447 0x1562513c4b509a1 0x13b41ec824110c2 0x28ae4e787209453)) (q (w 0x28aa516c06d06c1 0x82c2fe4a2b88be 0x169c31c846c8bfb 0x123432186028b4f) (w 0xb2c147842506be 0x1a40634a2f8652 0x12ac254881a9463 0x28d603480c29467))) (q (q (w 0x21844bb4a378132 0x2612430c56d0482 0x22f42ac497780be 0x197e32f83be930b) (w 0xf0c04c89e30185 0x147c2128a2a9473 0x10cc1658a1d0cbe 0xca438885470e46)) (q (w 0x1c9c27687150e2e 0x117c4c987248cbf 0x201433c851f1436 0x153438f860f10c6) (w 0x1c8c1658a390796 0x1c541e5865f142a 0x13b420f83730e32 0x107439486690e4e))))) (q (q (q (q (w 0x260233bc64b0cee 0x286e1cd86b9042a 0xdcc20e83cb0cbd 0x1c9c3948a1b0cd2) (w 0x19dc50283730cd2 0xa6a32fc41f0e32 0x12ba14dc2750bda 0x19de249848d0296)) (q (w 0xcaa502c71f01e9 0xbdc1df432b8bf2 0x26942e6860d06be 0x47423645f98d12) (w 0x109426c88150a3e 0x191c33b8689100a 0xc9c13a85e30c72 0x269431f82cb0d1e))) (q (q (w 0x19de19485f88c73 0xa0a50dc07906d9 0x286a1fcc3f907f6 0x28763478a1b8642) (w 0xd82515c53d0e21 0x18e251cc3c5146e 0x1caa31cc309060a 0x127c2aa4a3b9456)) (q (w 0x215642a86b8947b 0x28fe1b7805906d5 0x54c2564a418542 0x13b4256c5550ab2) (w 0x178c32385390e56 0x221c389871d060a 0x1ca41c18387134a 0xe2c35c8a1d0e46)))) (q (q (q (w 0x1ca418783730ca2 0x291629c872a9487 0x1554479c45f11e5 0x201452284ed0a3e) (w 0x291e4d288870d12 0x70408e84a701cd 0x179c28f85550ab2 0x18e419384ed1302)) (q (w 0xc1452387230d1e 0x20144438a430612 0x1c4c38e8689134a 0xc3c39287290df6) (w 0x215606d88548c73 0x18e631c83d11475 0x1c8a521c2a108a9 0xe2c35c8a1d0a7e))) (q (q (w 0x133250ec72706e6 0x14fc3934a478576 0x18e450e86509493 0x215440b4a1d8e52) (w 0x2417c4855943a 0x10a2525c29106c6 0x7417c8493051e 0x18a45258583002e)) (q (w 0xc2418285e7111e 0x183431f85f70786 0x1a244d288350b9a 0xc8c52487230596) (w 0x1c7442a87170bf2 0x287431c86fb0e26 0x14940e284fc8bf3 0xf444e944fd8a3e)))))))) (q (q (q (q (q (q (q (w 0x17e631c87270bf2 0xd7a31cc53b0e31 0x185c1f2432d865a 0x177c32343e58bc6) (w 0x185e2c7863c8bbf 0x1c42323c84f082d 0x215638c884f8a92 0x12b62f386490959)) (q (w 0x28f22fcc5f910a9 0xaec22b49d389da 0xafc4234a1d88ba 0x29362ea82669497) (w 0x26ea527c05b03ed 0xafc4fa49bb8bf2 0xf2c1f6898494a3 0x1ca439384ed1376))) (q (q (w 0x221c39585f90e36 0x27643474985934a 0x1c8c4c287190652 0x1c5c2fc871b142a) (w 0xa3c1af49858e4e 0x2616334898494a7 0x107a52ac5470e45 0x197e32f8a57872e)) (q (w 0x27d252cc3970831 0x197a52dc27708ea 0xbd432589bb07d2 0x295c2fc871b130a) (w 0x197e2fc871b130a 0xd941bb8291058d 0x264061806906c2 0x173430683c1077e)))) (q (q (q (w 0x1c741948689134a 0xa4615587290df6 0x1c641488a570e2d 0x10741e583ef07d6) (w 0x17e438d865f0e3e 0xa4632f85370e4e 0x1c5c2fcc07f0185 0x261625889e88cbf)) (q (w 0x115a4ddc5450e31 0x7f41334a5d8216 0x298625984cc94bf 0xa0a531c47d0505) (w 0x13721c9c39d0726 0x11e422a435986b2 0x290e23c8a4294cb 0x299e22a82b9139d))) (q (q (w 0x29a61d783a70505 0x2744535c3511269 0x11f449a4a6d88e6 0xccc1b54a6f84f2) (w 0x142410c85308667 0x16242db813494e3 0x1a2432d84dc94e7 0x24aa53bc42514eb)) (q (w 0x4942694a79935a 0x29f60db81fa94f7 0x144253fc45f0895 0x271c5024a8183b2) (w 0x142c2668495096a 0x1c7c23989d1126a 0x281638d8291101e 0xa3c1e08a3706c9))))) (q (q (q (q (w 0x20d430986870652 0x197a541c72710aa 0x26cc19083c10132 0x1c7c187872514de) (w 0x20d4309829105ea 0xf443908a830e2e 0x1c6c50288550e56 0x2a0e10e8534940b)) (q (w 0x11fc26781250a69 0x117c4234a858962 0x281629c8a04950f 0x192a544c157034d) (w 0x2812545c27904fa 0x3ac2884a05883e 0xfbc4dc44818902 0x7425288e69373))) (q (q (w 0x124c24682930512 0x11cc3908425088e 0x18c431f80bb101e 0x1a244d283270c26) (w 0x1c4c38e868f106a 0xb2c39382910df6 0x117c42a83d10e46 0x127424f8a0e8513)) (q (w 0x19e429784eb0aaa 0xf4439182911026 0x1c6c395828910aa 0x1552144ca2b140a) (w 0x19e44ed868f09b2 0xb2c393881313ee 0x1c9424f828910aa 0x24d42398a050e46)))) (q (q (q (w 0xa2454582910e3e 0x28fc38b480f8e56 0x2562507c285051e 0x18c4507844708be) (w 0x203c39084250d12 0xa4450287230e4e 0x1a3a407c2891516 0xa24393832913b6)) (q (w 0x2a36502872310aa 0x2a3438b8a411371 0xa44144880f0e3e 0x277c2ef84ae8513) (w 0xad417184c30296 0x18fc223848d0926 0x283c34489a50c62 0x15341448721084a))) (q (q (w 0x281439182cb101e 0x215414885150e3a 0xc9c16342898e4e 0x137427982c68bbf) (w 0x36c2f545df8bbe 0x19dc38b83a10d72 0xa241b9829107a2 0x19de39388550e36)) (q (w 0x294a407c0db082d 0x203c38d49b98652 0xe8435c88130c36 0x19de33b8a3a901f) (w 0x138421384f30bc1 0x1c3c0fb81a909c6 0xd7c034806d050e 0x1a1c32d89b906c2)))))) (q (q (q (q (q (w 0x1c7429688350d12 0x24ac16d83730e26 0xca41d686b90e3e 0xa4433b83990e2e) (w 0x13ce42a87270512 0xefc03582870bbd 0x184c32d836106be 0xca441a86890d0e)) (q (w 0xb1c4f583c48bbf 0xd7c034806b050e 0x1a1c30983d506c2 0x299c21188350bbe) (w 0xdcc17a86fb0e3a 0x1c5c19483ad0d72 0xa2414886770732 0x121c27988550e4e))) (q (q (w 0xa1e34689b880d7 0xa1c390806b1489 0xdcc33b83990e2e 0xa4439388550512) (w 0x1a1c3098a3880d7 0x1ac39182cb106a 0x19dc1cc87170652 0x1c9c42a828906e6)) (q (w 0x271c52e406b8522 0xa460d184d48513 0xbf2035c66900d5 0xdc06244d585aa) (w 0xd8451b83c089e7 0xca441a86870c26 0xc022f0c7170bbf 0xa0c1698677936a)))) (q (q (q (w 0x97426443a7874e 0x976392867b093e 0x31a4efc2a308a9 0x36434a803700fe) (w 0xdcc1d086b90bd6 0xdcc03587150bc2 0x283e05084f2940b 0x33c06c86db0d2a)) (q (w 0x1ae41d783a6946f 0x1ac38a871f146e 0x1cac5028719102e 0xe9e38d83730e4e) (w 0xebe17e82b9136d 0x1c9c2f08373101d 0xe9e1d3863906e6 0xa143908425088d))) (q (q (w 0x18e617e882b0bc3 0xc844f385e106d5 0x18e416289870bc3 0x281603f88da901f) (w 0x1ac38a880f142d 0x1c9c344863108be 0x2864392480f8e56 0x19e42aa849d099a)) (q (w 0x203c29784eb1026 0x17841df480f8e56 0x203a2f0c639058a 0x203e1d3871b1456) (w 0xb4644785ef05a1 0x1c4c38e848705ba 0x11cc08645ef803e 0x14d40fc8a1788fe))))) (q (q (q (q (w 0x1c3c18f821f0e4a 0x160c01b806f0d2a 0xc04142836500d2 0x1c5437d871305fa) (w 0x1c8c164888f00d6 0x1ac389871d0bde 0x1ae4343837506f2 0x7c16285df06fa)) (q (w 0x20d430983bf0782 0x2ca164c7270652 0xb2438b45ef8046 0xb261d3871b101e) (w 0x1a5603584010e29 0x117c31882d30c71 0x290c4ef86890506 0xcbc34a87230866))) (q (q (w 0x1c7c38b89e70546 0x18e603587150e4e 0x26ea34ac37d1459 0x87c144480f8592) (w 0x65c2c742898a6a 0x17a40a684f51377 0x127c18a84c90aaa 0x117c23987250cf6)) (q (w 0xdd41be86b90512 0x1bec389871d06f2 0x1c8c409864d0cf2 0x117c239825c8cf7) (w 0x205c51b86b90512 0x193403587150cf6 0x14ec39587231026 0x1c6c31c880f0866)))) (q (q (q (w 0xb2438c83a70e4e 0x15544fa8a0c84bb 0x14bc49a84eb04fa 0xa2639587230e3e) (w 0x109422382850665 0x117c29d82888667 0x18c439387230666 0x151440986890cf2)) (q (w 0xd62199c7190e2e 0x26d413288170aa2 0x123424e84d10306 0xbf418182c513ee) (w 0xa2422f8447050a 0x109403587150e56 0x18c440986790baa 0x269431f86890cb6))) (q (q (w 0x151429d87270e46 0x97438c87210666 0x9761d3871b0592 0xd841af800f0531) (w 0xa8c02c836e8513 0xb8c256429993ce 0xa7451f42c98aaa 0x201441485248667)) (q (w 0xc8402f83bf0c1e 0x42c13e808113ba 0x27fc1b982bf05b2 0x97439482991056) (w 0x1174091845f0e46 0x285421989df0546 0xd6638c806b0e2a 0x42c1978081132d))))))) (q (q (q (q (q (q (w 0x20ac15f82d30506 0xd64091871f0532 0x10cc15189df08ba 0xcbe0358715142a) (w 0xd6642785df0e31 0xcbc32887270e2e 0x105a197c25d0e36 0x17b414b43a78cde)) (q (w 0x13bc22482750022 0x244c230831b062a 0x1c4c38e87250c66 0x1a24318872100d6) (w 0x1fc1908370895b 0x177e17e82c5077e 0x127424682c50ced 0x1c7c2ef829d124e))) (q (q (w 0x1ac38a8817095a 0x18fc41a8613084a 0xd5c3948721134a 0x145c50d84dc895b) (w 0xdcc1c586b90bc2 0x1ac38a8719095a 0x18c441a8613084a 0x1ca439086890cb6)) (q (w 0x29432f44ad8e4e 0xd62256c4ad06ae 0x1c8c25687170ca2 0x9d42f643598e4e) (w 0x28541978358895b 0x26ea12ec25d0e36 0x3ec224432f8326 0xa14223435988ce)))) (q (q (q (w 0x199427d45df8986 0xba449245e18bce 0x976334825c8bdb 0xd060e383410bc1) (w 0xcd4319c08106d9 0x156c1a085548c73 0x194617584cc8683 0xdb232fc4731056)) (q (w 0x9dc4ea466f866a 0x19ee16c882a8cef 0xec613b827d0761 0x27d2241c2eb0905) (w 0x120c49346518ca2 0x1bee03b81f68907 0x14fc4f982bb13e9 0x134238ec2770a82))) (q (q (w 0x208c29244b18962 0x19962f38664901f 0x111a411c47313bd 0xf4442a4829856a) (w 0x97638d872b04ba 0x972427c0370605 0xafc416425d9456 0x19ac28f485588aa)) (q (w 0x213e142884e936b 0x26ee23d82230a69 0x42a4eac29f14c9 0xca41b049dd823e) (w 0x30604e80c093cf 0x12324fbc32906bd 0x244a479c44711e6 0x13b443d491389da))))) (q (q (q (q (w 0x283620e825c93ff 0x285627683290bf9 0x292246ec81311b9 0x27448f870f142a) (w 0x1ca41b9872b0e32 0x24a438b83a50d72 0xae41f689f31256 0x28341fa864b083e)) (q (w 0x1c7c035871504ba 0xefc44d8364941b 0x1a3634689f69137 0xa8c39489271225) (w 0x1ac38a825d0732 0x1c5a489c3730e3e 0xbbc14289130d1a 0xdcc20182770bf6))) (q (q (w 0x974545841f083a 0x1cac38c806b0e2a 0xf1c17e45fb941a 0xfa432582b9078f) (w 0x17ec035871504ba 0x97420f825d083a 0x17ec33487268bf7 0x192e1d488a88bf7)) (q (w 0x17ea334c5390bf5 0x1a3612e871f1152 0x9dc489c2b913e5 0x1ac38a86690d1a) (w 0xae452589f280d7 0x158c297466984ee 0x974035841e8ac7 0x1ae12e85fb1092)))) (q (q (q (w 0x1c6a12ec3510505 0x15dc03545fb8b02 0x192c20f468d8e56 0x17ee2fd871f0c97) (w 0x17ec035857d0e51 0x1332035c68d00d6 0x14422fdc28305de 0x7642984511869a)) (q (w 0x1c5603e81f88d1b 0x6b238dc077018d 0x170c21384df03c2 0x7862c785890c56) (w 0x283615f81290909 0x285627c84f71465 0x914121846b03c1 0x274c291851f1022))) (q (q (w 0x195c2b584ed0ab2 0x201430e88870c36 0x16dc09b41e18c3e 0xc3c39842438b12) (w 0xb941a181c2848b 0x2bc0568119029e 0x70e1898696829f 0xc4434b42e58e62)) (q (w 0xd0e387885d006a 0x1d0250cc2150e89 0x11ac5194245848a 0x8ec1314a1b88d2) (w 0x7142ac4a2b841e 0xa0a516c23b04c6 0x12ba51bc3f507e2 0x61c0734a3985c6)))))) (q (q (q (q (q (w 0x1cec07a4a3b830a 0x291627684dc9487 0x266a4eec17713b9 0x6740be499b87a6) (w 0x194c08781809493 0x292e20e87368ca7 0x22764fb83291139 0x602410c34b1041)) (q (w 0x24aa47bc17f11ee 0x41422b4a5394c2 0x2a2e24b84d094cb 0xc0a546c09f0189) (w 0x21941df4a8f8076 0x9e41dc4865882e 0x199427e43b5876a 0x11c09382bc8773))) (q (q (w 0x118440344fd808a 0x18b42254665831a 0x18b610a84610a4a 0x5ea403c123021d) (w 0xbbc4934a91820a 0x2a562ba88169527 0xd2c52d8a0b076d 0xd40e18740952f)) (q (w 0x1cf420f841d152e 0x1c417c8733051e 0x2174165840b00fe 0x1cfc387873b005a) (w 0x2176535852e8387 0x120649a8481128d 0x134232cc65909b9 0x1fc44c4935833a)))) (q (q (q (w 0x172610285c8928f 0x50a43ec87d04cd 0x23dc329810f01d2 0x2a5e02a80c494d7) (w 0xdc41b682b9054d 0x2a6e18986a29533 0x1722474c14911d1 0x7e22e4c56d0ad2)) (q (w 0x81443e4a9d8212 0x1174091810a90fb 0xbac1804a9f88aa 0x2a8e1b4899c9543) (w 0x20f403f890f0185 0x202606b8808907b 0x1722487c2bf08b5 0xa8c22e45c98316))) (q (q (w 0x20f42a48892954b 0x2a9e1518a9e9127 0x20f641e89471125 0xa5a449c18f0d31) (w 0x138214bc26b095a 0x165c0b544ad91de 0x10fc4ef87c49553 0x6344f74aab887a)) (q (w 0x110426687ca93df 0x15945404aad887e 0x2abe27685208acb 0x7d2558c07d0191) (w 0x3fc3dc4ab380ae 0x27d415d8302956b 0x2ae62398456956f 0x15b42b4806d10f9))))) (q (q (q (q (w 0x107c41e487d81ae 0x2af633a83a49577 0x31a55fc83d1576 0x16f40b78ac1805a) (w 0x34412082650baa 0x1ecc0388abf0dce 0x15a443e86c510de 0x102443c883d0ada)) (q (w 0xdc03880c6957f 0xdc54b899c9587 0x10244b08abf0d42 0xc0c09682bc957f) (w 0xdc56184d30092 0x62c0c686a112f2 0x10244b08abf0306 0xeb410387b0857b))) (q (q (w 0x13c0614abf907a 0x1c455f8095158b 0x107255fc2050d8a 0xa7c20f8ac78bda) (w 0x2b2641e83010606 0x1952565c81912dd 0x115c22f84c910be 0x150c3d58433093e)) (q (w 0x25e40c7896f0a8e 0x25d41db80cb13d2 0xfd417786e71596 0x15a41f782830f66) (w 0x1a8407b8abf0ada 0x3fc4b88ac9006e 0x10244b08879057a 0x217e41e841d0696)))) (q (q (q (w 0x3dc42f829f121d 0x258415e80ff12e2 0x1eba15ec83d083e 0x217e0d5896f0a86) (w 0x243e03e893b03ed 0xaf620482bd0e6a 0x1eca49dc64b1079 0x25ba4b8c7af09da)) (q (w 0x1f455fc0c30146 0x25be2a3896e9593 0x2b2e3b387a511d5 0x2b2c0b6802d152d) (w 0x16f442f896f0f56 0x3e413385c90baa 0x25d443e80d701fa 0x62c55f806900e2))) (q (q (w 0x7f4204856d0ad2 0x16f65648877057a 0xba417884fd05fd 0x107c20e82271256) (w 0x16f435080371586 0x10244b08879107a 0x20f215ecac9057a 0x3dc49642ff883a)) (q (w 0x172615d82a88b7b 0x31a42fc2b90551 0x21cc2048871152e 0x11f426642bd857a) (w 0x21ce189869890e3 0x16fc0b848778e96 0x21f607f88808b7f 0x1ba2440cab50e6d))))))))) (q (q (q (q (q (q (q (q (w 0x24b618787c30482 0x30a55ac30f0f01 0x15fc3f74abf813e 0x4d42c685ba9587) (w 0x2b3605285ae9597 0x1a62567c3130eb5 0x2472568c74b0622 0x90406883d91442)) (q (w 0x2b4e05180c89443 0x1dc0614ad580e2 0x2b661d3852295af 0x225256dc03b0219) (w 0x28741524add8622 0x2b8602d891e95bf 0x27b62f8832913d9 0x1cb2571c4b91269))) (q (q (w 0x16bc1288ae58146 0x241e188890695cf 0x2ba61e883d30df1 0x1d6c34c831f0ea1) (w 0x2bb618f869895d7 0x1c6c5734aef8eb6 0x5dc5138ace95e3 0x1d6a513c74b03f6)) (q (w 0x11843b08acf95c6 0x18c41e1844b07b2 0xbe42f885f30c1a 0x1d5c54c874d051e) (w 0x2642b680f70212 0x1d7c2d7802d00ee 0xec3a58ae7043e 0x289c3ac82cb03f6)))) (q (q (q (w 0x1a643a586df0e9e 0x27402d80a500ba 0x1dc01d80350146 0x17c62d78af115ce) (w 0x17ce2d780a3107d 0x1d5407a45f18be2 0x16bc2f880a3144f 0x17c6573821b042e)) (q (w 0xf2571c083018d 0x2b6a573ca990212 0x42441f4adb932e 0x4845718adb1532) (w 0x20c02d805d03f6 0x266e2b5899a8243 0x2b6e3bd830f0f59 0x48604181210185))) (q (q (w 0x2b8e3a883d30dbd 0x2bc620f83971151 0x20ea4a1c6751285 0x28c2fc41218242) (w 0x2bce18786ac8bf3 0x184257ac2510e7d 0x17e40904a1f943e 0x2bde18888968243)) (q (w 0xbe257cc3310505 0x1a82313c56d0c4e 0x1eca57dc77b0622 0x2ba657486e707c6) (w 0x1f9248ac9150f11 0x13b43574afd89da 0x15ac56c4aff8d66 0x151c0a04b018ada))))) (q (q (q (q (w 0x1ccc12a87169607 0x2c1e02b8234960b 0x1cf2300c60113cd 0x287c1e14b09884a) (w 0xc7c3484a1f8ada 0x2c3605180c49617 0x1ef2587c2510d75 0x1a7254dc77d1536)) (q (w 0x2a6c483c90715e6 0x2bce12887349537 0x1a5a588c2510e8d 0x27b40e14b1384a2) (w 0x1ccc39a87430596 0x15b456e889704a2 0x2c4c44a85f902ce 0x15344068b0d006a))) (q (q (w 0x151c2a18af50a92 0x2bda0e1c0a30186 0x22540e183cb083a 0x203458680351626) (w 0x70c29e8b108387 0x9dc13c84028387 0x225e57488ce912b 0x26c2467c8950839)) (q (w 0x10cc22b49b18796 0x2b762a3854313db 0x2ba624d853f0861 0x4640e082e11089) (w 0x13242ab8555029a 0x118426441198ae6 0x133a57ac18d108b 0x11fc2694af788e6)))) (q (q (q (w 0x2c560cf84d29627 0x14242b381d10a61 0x2c6616583c2962f 0x28fa32cc659088d) (w 0xafc24242a7854e 0x2c7623d84569637 0x16222fec3810bf9 0xba44f945c38b86)) (q (w 0x21a258fc9b70552 0x9342b348698b02 0x8144cc4b2187f2 0x1a2a591c0db0b02) (w 0x226a40fc425103e 0x17c404a4b258652 0x1d7c1c086bc964f 0x1d141c086ba9653))) (q (q (w 0xdec1c086c69657 0x1b541be87c0965b 0xe2c3614b2d965a 0x1f449e4b2f8f22) (w 0x2cce16288fe9663 0x2cb65968b2f0f3d 0x2cbe360837d0ef1 0x1b3a59ac1cf03e9)) (q (w 0x1efa59bc7bb06fa 0x107a59cc6d306fa 0x9dc55b4b3b874a 0x9dc16c8300956f) (w 0x232603e88c8967b 0x1cca59fc2510e61 0xfb420e4b4184a2 0x1ccc1cb88209687)))))) (q (q (q (q (q (w 0x1cec17a840d12b6 0xd5c15e4b45907a 0xd461a88564857b 0x23ea25fc441097d) (w 0x15cc48e45658ae2 0x247620489e691f7 0x29ba4dcc40b1371 0x15c451549e784f6)) (q (w 0x29be2bc8af49457 0x1782195c26f0655 0x9b416845e18876 0xa1e205828685a3) (w 0x27ba565c0e11595 0x3c459049ef84a2 0x20962bc882495eb 0x28a24c0c5711301))) (q (q (w 0x15cc4304a298ae2 0x23562bb88d490c3 0x226a519c4391465 0x10dc50d489b8812) (w 0x28b62bb8a2c9437 0x22ba50ac4391429 0x15f431648af886e 0x28862bf8a208c5b)) (q (w 0x1992590c2511645 0x16044d7466584a6 0x164e2b88592935f 0x2642500c57d1401) (w 0x101c34a49918afa 0x1a5620489f6880f 0x274a4fbc39d0665 0x15fc4f749d38af2)))) (q (q (q (w 0x1a3e205868e93df 0x288244ec4091139 0x10245924a218332 0x28be2068a2e8813) (w 0x19f2332c57f0cc9 0x90446a467d8b02 0x266a592c7611647 0xb447e499b8652)) (q (w 0x206e0a9881a91fb 0x201a5a3c4250891 0xc44359445188a2 0xc4437148078f1a) (w 0x56c0a14b498d26 0x107a5a6c17b1697 0xa3c2254b4f9256 0x2d4e03e897e96a3))) (q (q (w 0x133a5aac05d0191 0x1f825abc43f0882 0x7da5acc78d051e 0x27448f4b5b839a) (w 0x1f40dc81fa96bb 0x2cf659e82a896bf 0x12642194b61951e 0x115c50e84848933)) (q (w 0x2d4e5a980f4890b 0x2d8e3f084610fe9 0x11ba5b2c035018d 0x11cc298446f8c2e) (w 0x1f7423087f096cf 0x2dae3e980f496d3 0x293a56fcadf08b9 0x24743c84a4f80fa))))) (q (q (q (q (w 0x13b43d04b6d8f46 0xb2c2494b6f8f3a 0x9e413e863a96e3 0x2dce09081f684f3) (w 0x13421d3c3a70a49 0x4ec0bd4b758972 0x154581823496ef 0x2de603d81f69607)) (q (w 0x24a25bdc32909b9 0x13b43eb4b7d87ea 0x3d45bfc7d30f9e 0x1abc18987889703) (w 0x2e1621e80f49707 0x2e1e3f784ed0fd5 0x2e2637b83d90f61 0x2e2e37a83d90f5d))) (q (q (w 0x845c6c14914e5 0x16a42e84b8f81c2 0x2e4627687448ba3 0xc02595cb2b0e65) (w 0x11842904b9382ea 0x2e5e0d0817c972b 0x28520f0c1e1082d 0xcbc2f44a158636)) (q (w 0x2e6e18385e89733 0x6dc11a805503ed 0x2e7e0b984d2973b 0x7d25d0c08103ed) (w 0x26a42b24ba38212 0x11dc26949a98ae2 0x14c42888534974b 0x2e9e0418a9c8a23)))) (q (q (q (w 0x2e125d4c03b11ed 0xbe25d5c219043a 0x1af25d6c8350bee 0x17025d7c9750bf2) (w 0x132435d865501fe 0x118424f891f031e 0xdc35c86d10d22 0x2a3c4c983c9005a)) (q (w 0x1b2c36683af0606 0x1b3c2b685710a9a 0x1b0c20686c10802 0xba449482988793) (w 0x170641e86cb1056 0xfa4141829f078d 0x1b2c2e0897507ce 0xf2436a429f907a))) (q (q (w 0x2aec49582b9057e 0x1b2c1f38283053e 0x20f41f586d707d2 0xa7c4a2883c853f) (w 0x2aea14fcbaf0d96 0x1b2c4ae83e91252 0x1b0420686c3107a 0x1e0407a429f853e)) (q (w 0xf260d881f4878f 0x13321f3c83f00d5 0x14c22e0c43f0882 0x10943d445018a02) (w 0x1df416587a28cab 0x25d62398a5c928b 0x2ebe2bd838b102d 0x2ec641e87510d7a))))))) (q (q (q (q (q (q (w 0x20f43df8baf0da5 0x34c0678690975f 0x2ece3db80f481a7 0x15ba5dac7c501e9) (w 0xb844734aa99552 0x5ac00c88e891cf 0xd3428948e982de 0x2ee60c68264976f)) (q (w 0x2eee43485091159 0x2ef6221843f0a5d 0x2efe2bf857d0fd9 0x2e5a4ccc2071331) (w 0x3bc4974bc1806a 0x2f0e1ed85e6925f 0x4da4fcc23b13f1 0xf6c2f44bc58032))) (q (q (w 0x27e42ab4bc787be 0x5ac5e2816e9793 0xf7e1ef8bc2978b 0x163a5e1c0351519) (w 0x13ca100c2090402 0x14642ab4bcb813e 0x2742d745198992 0x170e2e181ac979b)) (q (w 0x3125d5c13b1755 0x190c2474bcf806a 0x1bee2f886fa97a3 0x2c725e9c3ad0a65) (w 0x1a142474b1d820a 0x6742c54bd58c86 0x19d459d4bd7833e 0x13ee33384fa97b3)))) (q (q (q (w 0x240a333cb330175 0x1c40604b338076 0x28c651881ec8183 0x107223ac47509a5) (w 0xcf427f4bdb87ee 0x2f76016817c89ff 0x2f25efc62b084d 0xac4238434f869e)) (q (w 0x27a25f0c449089a 0xbbc1414be38966 0x15625f2c4d1119a 0xfa45a74be787a2) (w 0xfd45a74be9883a 0x1b945f6c41d17d7 0x16ae2d5842697df 0x138a5f8c9d90ac9))) (q (q (w 0x137a27fc4df09fe 0x18a4073842709e2 0x2f961a58be497e7 0x9d613a86090719) (w 0x134426984bb14c5 0x4245598a9c871b 0x182621284e28977 0x2722531c14302f5)) (q (w 0x18fc249412b8256 0x2f824e4c425134a 0x7d2559c58f0c7a 0x2d925fac1cd03a2) (w 0x40c38a4bf780ee 0x1bd427686f897f3 0x2ff62f5873497f7 0x2ffe3fa83d10f61))))) (q (q (q (q (w 0x1fb2600c01f05a1 0x9bc1b24c038d0a 0x6541334c0584d6 0x91e2e88246980f) (w 0x24022e8c2410dc5 0x6945894c09851e 0x2d241f188069817 0xb0e1618012900f)) (q (w 0x30363c483110d5d 0x14ca607c47b08b5 0x1754114435186a2 0x8143484c119026) (w 0xf445084c138d2e 0x4e40cd817c9423 0x23e450c86ba982b 0x2ff65fe87469433))) (q (q (w 0x1a0a60bc2530d71 0x8842994c19831a 0x47c52e4c1b8a12 0x307e1428694983b) (w 0x308607f828f103d 0x1332611c7cf01e9 0x81c34b4c2588fe 0x98c0c58c278d62)) (q (w 0xb2c05d4c2984ca 0x1acc1e886a09857 0x1bcc12087ee985b 0xf841ee85e8985f) (w 0x1d9c347876e87c3 0x41c38a4c3184de 0x10ec21b851e9867 0x3dc0fe81f8986b)))) (q (q (q (w 0x14d261bc16f04ce 0x8c05c4c3988e6 0x98c4188c2e8173 0x30f64fc8bc69877) (w 0x2d9a05cc24d0171 0xb746004c3f8a12 0x31061848bc69803 0x310e2be818d1331)) (q (w 0x155a622c1a51749 0x15fc60c41c5838a 0x1c2d0809a9833 0x35406e8692800f) (w 0x1686187875a8137 0x311e11085050a65 0x1492624c0ff16a1 0x312e2c0820706f6))) (q (q (w 0x3136521820716d5 0x1eaa627c5a10e95 0x2dd2628c7e907a2 0x14145b34c5382ba) (w 0x315e25b89e898ab 0x307a62cc285153d 0x55c07a4c5b86e6 0x317e07f8b4698bb)) (q (w 0x1f643f18b950fcd 0x1d6c5ca875e98c3 0x11846244c638eae 0x224e449875a9893) (w 0x3d2632c0db0da1 0xe2c3af4c678f96 0x1ad406c869298d3 0xe2c3fa40d381a6)))))) (q (q (q (q (q (w 0x225c40b40d98dae 0x31a435e4c6b881e 0x1b5c1be87a098d3 0x31be18f8c2c98db) (w 0xb8440283450771 0x1a2423088250636 0x26043f543b9902e 0x29044164c718fde)) (q (w 0x11141518aab10aa 0xc6c1c285e8905b 0x25dc1b64855862a 0x31c663887ec98e7) (w 0x1d3a63ac2a306dd 0xda44bd4ae395c6 0x31e618f86a698ef 0xdb24bfc07312fd))) (q (q (w 0x31ee03d8b7909ce 0x26aa57ec49f15f9 0xdf43cd4c7d893e 0x2cdc3cc4c7f8da2) (w 0x1af41be874c966f 0x320e27688249903 0x1c72642c0a5123d 0x20c5b9471d8a6e)) (q (w 0x2c0e02b8b0296e7 0x2112418c57f1061 0x94c11448458af2 0x2d6e0e88b5a8453) (w 0x29ca237c43708dd 0x3845c64a7381c2 0x21f612a887c971b 0x2662621c2551885)))) (q (q (q (w 0x3c41c6499984a2 0x28462ba8a10871b 0x3082300c4050c01 0x102c5d64c21881a) (w 0x20c61298830975b 0x2c625f3c57517cd 0x15f44cc4b198816 0x2d5e5ab8be49333)) (q (w 0x28425f2c1a30719 0x9546104405880a 0x30860ad80f49423 0x1eea643c1570281) (w 0x23bc2444c89893e 0x11cc48844898c1a 0x107c4f283b69223 0x3236594874c9917))) (q (q (w 0x323e3a783d90dbd 0x2d8e407898116c5 0xd3e1f8834f0835 0xfc620e83e91675) (w 0xd8c48e828f0f51 0x107c4898c8a9677 0x30143b2491392be 0x107c48b899492bf)) (q (w 0x26560848484922f 0x30163a6837b0ea1 0x2d8e4078b6316d1 0x31c2648c4ed0dad) (w 0xdec3d04b6396c6 0xee43f04c938f86 0x48e0918a62992b 0xe9e3af83a70ea1))))) (q (q (q (q (w 0xa5e2248011052d 0x2ed25b9c1b716e5 0x319c5c0852108c2 0x2e4e5c98ae8992f) (w 0x152a519ca330231 0x326604180c3014a 0xdc42298bb709d1 0xcd459886390372)) (q (w 0x1ef2229c90f0106 0x326e3f6879b06f6 0x230264ecc050ebd 0x113264fc28501ee) (w 0xc8414284e30b7a 0x7822dec36d06de 0x48448741e187c6 0x328e09c80f49943))) (q (q (w 0x1d722dec4250b79 0x1d843ad87571906 0x329e0dc8ba0994b 0x19ac3698461155d) (w 0xe2c3fe80d91002 0x1992557cb631026 0x28c48f4ca9842a 0x1b3464186d29957)) (q (w 0x2d8c10a86d10dae 0x1f453e4c83907e 0x2cb464188c9129a 0xd4483494d881e) (w 0x28c483c0c91116 0x20424a6c94d00fa 0x1b5c36686d309da 0x1b7a408c66b0da2)))) (q (q (q (w 0x1d740f08c8396ba 0x1d843ad87530dfa 0x7864a6840f165a 0x2abc40982151021) (w 0x7842078b2d1023 0x32b606d86bc83c3 0x150c0f0c94d03c2 0x32be2a0874e929b)) (q (w 0x85423083a707a2 0x1d843ad87570d7a 0x2cf41814cb1881e 0x7844a68cb0967b) (w 0x32b24a6c40f165a 0x7844a68cb38a86 0x20424a6cb7303c3 0x2044a74811881e))) (q (q (w 0x127c08c4cb5836e 0x1fe43fd86c90d9e 0xe0c3fe80d91002 0x18c428e851b0716) (w 0x2abc408864d0cf2 0x151c20788130d12 0x204206cc543129a 0x32c208ccca118d2)) (q (w 0x78408c8c69195a 0x17c446440d981b2 0x2d8a0f0c0d90233 0x3640f088cb03fa) (w 0x1f745cc88448a37 0x2bf418a870d0ee6 0xe1c1c1843b09da 0x164e24f85928ffb)))))))) (q (q (q (q (q (q (q (w 0x20063cb879908c2 0x164e5b485930fc9 0x31841978bc713a5 0x6a45bc81fd04ce) (w 0x13840728271086a 0xdb4190859309ba 0x28ac3fe880100f6 0x17541c3837b06e6)) (q (w 0x204c33c866b0c9a 0x16f2270c9a511de 0x1fcc64987e900f6 0x103c2a384e10fc2) (w 0x18c44d288ef06e6 0x29da270c4150d12 0x1ec1b687e30642 0x2e1c3f58c9b0a8e))) (q (q (w 0x146c1b984e10fb6 0x150c06c840f03c2 0x78441f8ca483c3 0x1d3403d8c7289c3) (w 0x364270837306f6 0x2d9457644e183c2 0x2f9a28dc75b00ee 0x13822c9c3d10c8e)) (q (w 0x138606c81e10a36 0x2baa2dec05f03f5 0x20fc323c07716ca 0x285442247db881e) (w 0x11843fc87fb104a 0x1a2431888130c9a 0x1acc01b871a8fc7 0x84c18787e30f1a)))) (q (q (q (w 0x17ac65747e391ba 0x237412f87e28ffb 0x2fdc354425f81ba 0x325212fc0dd04be) (w 0x97c3fe87770faa 0x13843ed84d712a2 0x1eb212fc0d903c2 0x1ab23eac5eb0a82)) (q (w 0x1f54356c0dd17ee 0x1f6c12f87ef12a2 0x97e27081e101b2 0x297a3eac5f118f5) (w 0x3dc2f481f9065e 0x111c4608315086a 0x28ac23087f90ff6 0x17543188757082a))) (q (q (w 0xe1c1c188130d12 0x1ec1b9836f050a 0x7ea3edc37b0e9a 0x18c446080f709ce) (w 0xa143ed87e10d12 0x1f5403d836d06de 0x97c1b9837b0e9a 0x1d6c06c81e109c2)) (q (w 0x19c453e40d983c2 0x14f406c41e1836e 0x240c04e8ae284bf 0x66c03e81431116) (w 0x18b407b817f0302 0xc3c3a58a8f050a 0x85457783a7006a 0x1d5c230840f0d7a))))) (q (q (q (q (w 0x97c41f840f0c8e 0x138628d8c68874f 0x35456b809d0dbd 0x20fc27083a7195a) (w 0x32ac3ad43a784be 0x10e440d43a7874e 0x1fe43fd8213041e 0x18c44188a6f062a)) (q (w 0x1a2460c85d50c9a 0x2092270c4611026 0x10e41c183b909de 0xc6c53787f909c2) (w 0x204c344864d0c62 0xdb43a643b988c2 0x1d5a270c37306f6 0x97c035854d0772))) (q (q (w 0x23b21dcc0d9074e 0x15406380dd061e 0xee612f891f0772 0x97e1dc825f0eb5) (w 0x205c052809d1065 0x54c42243b989c2 0x17a4197858f0d06 0x2094109820f068a)) (q (w 0x11843fc87fb11ba 0x30d434486310c9a 0xc5418d88130cd6 0x327c2de4153902e) (w 0x1d3404084e106de 0x18c40a9837306f6 0x36429e87570d12 0x23d404840d9874e)))) (q (q (q (w 0x40c01a80d3012a 0x13c5ae81f3018e 0x23740fe805b00aa 0x97c06c891f06f6) (w 0xec54c40d3874e 0x1d3403e80c700ba 0x3545ae86ee82a7 0x247c655815301a6)) (q (w 0x241a069c25f01b2 0xee206cc25f00fa 0x36402a805d0146 0x319206cc0d3074e) (w 0x97c06980d90d5a 0x3660e2826281a7 0x7162748537176d 0x34e0698cab0ebd))) (q (q (w 0x138a0f9c2531821 0x1822071c0e301ca 0x84c603425f8652 0xee64f88282874f) (w 0xf442c982571601 0x95e3ae876109da 0x9dc13f82eb124d 0x24fa273c9f305fa)) (q (w 0x12d449a451b842a 0x164e02f89c4896b 0x152a12bc2570e9d 0x27463545bd9956) (w 0x2942de425784ae 0x18262a385bd923e 0x138212bc91f04ae 0x247c12b805500ba)))))) (q (q (q (q (q (w 0x95e2de85450c12 0x1d743a7899b0dbd 0x16f457188168b7b 0x253a2dec40f0e9a) (w 0x15402d835702a6 0x138404c809d0b7a 0x32ac48f805500ba 0x144a0a9c2570a76)) (q (w 0x13a40fb844304f2 0x14dc02d805500ba 0x10bc0a9891f01a6 0x7160e28ba081a7) (w 0x34e0a9853f01a5 0x54e06e80db0d21 0x26a12bc42516e1 0x15404e80c7006a))) (q (q (w 0x34e4a880d3123e 0xdb213cc5490ebd 0xb4c49544e186e6 0x6040928ca285a7) (w 0x9044ff412582fe 0x1cac45e89fe8303 0x10cc22e45138e4e 0x1eb4205878688bb)) (q (w 0x245420589708b7b 0x15b459286de8c13 0x191e2a1874c8c5b 0x20f2338c36905f9) (w 0x2be449046ad913e 0x85431647d59246 0xcce1cb83328c5b 0x1f6e3cf840d0f15)))) (q (q (q (w 0x25423f1c0831131 0x1fee03e80c70076 0x20c54c805d123d 0x32143fd89610ffb) (w 0xe441cb83b89003 0x120c21f86509023 0x27d421f863a8907 0x20461cc88108c77)) (q (w 0xa7449382ef0c75 0xafc328429d89ce 0xb5e1d782d70906 0x1ab2241c53d0e99) (w 0x18ee41e85c11022 0x1e32356c24110f5 0x1d32408c7b30816 0x3214564481b8a8e))) (q (q (w 0x20ac49882989067 0x2004222883d1556 0x1f8c41948999066 0x126c0ab813e8fc7) (w 0x25f45738c99122e 0x2cc42fc81070212 0xfbc17782f106e2 0xe5c494805d0bda)) (q (w 0x107c06180c70736 0x1f8c0418955107a 0xbfc40088331132 0xe5c1f7845280bb) (w 0x20f402e841f0732 0x20cc44c87e312aa 0x1b9a02ec2ff1002 0x30ca09fc6e30816))))) (q (q (q (q (w 0x2774268412b8256 0x2a94450867b05d6 0xb5449441579056 0x249c25989288817) (w 0x10641cb840b1056 0x10cc0ab882c8fc7 0xe5c3e9828282af 0x238c4e948018732)) (q (w 0x1f3c3e987c7192e 0x3b407887cb0fae 0x82c14f483381e6 0x15a41b983a50a46) (w 0x296c16b4899907a 0x19ea16bc2b90802 0xa7614e882b05d2 0xba4177882b124d))) (q (q (w 0x232e2b488e4913f 0x1f7437781810fc1 0xb9617287408303 0x15b440886090d59) (w 0x30bc06689fe8c13 0x1ab63f586d10fde 0x1822471c0d10d21 0x257410583730a7e)) (q (w 0x1744ad883d0736 0xe6c4ae80cd12ae 0x2d143984609907a 0x33443d48e580ba) (w 0x1f5c5bf86ed0482 0xfac1b988210ada 0x82c2a0883d07da 0xfa4400839b053e)))) (q (q (q (w 0x1d8a1f4c83d0722 0x23d62b685691862 0x241e50d88fb0e11 0x23d44838a010b79) (w 0x21ec27c84f705de 0xf2c2eb88870ab6 0x176440285250482 0x4fc2b680cd1316)) (q (w 0xfbc408892907ea 0x82c2b4837312aa 0xe6c14f83e912ae 0x182417f88e5107a) (w 0x24a41fa813f07de 0x23941f4883d12aa 0x2d9209fcabb05fe 0x25944b442ff80f2))) (q (q (w 0x4fe09f8961107a 0x1a4a1fac40d0f19 0x18b42dec0cd01ae 0xdc02d84e909d6) (w 0xc041b3842f0186 0x22d451b882b0ce2 0xa7c4f283cb0bda 0x150c41e841f0736)) (q (w 0x6644ce86a686cf 0x319c4f9864f06d2 0x9fc55587c70b82 0xd9c07980ed01e2) (w 0x286441e841f06e6 0x17441e841f0736 0x32a43954367827e 0x20ac47f80cd0fc2))))))) (q (q (q (q (q (q (w 0xdcc1cd85ed053e 0x28dc3f786f9083e 0x20f41b387d7053a 0x28644fe4367827e) (w 0x177420f839b053e 0x1bdc12088fb0d02 0x1f9c14e8a370fda 0x15b41b387d30fea)) (q (w 0xf2c09f805d107a 0xd9e41e841d0a6e 0x2e1c3f28a210f5d 0x18265fd84ed15fe) (w 0x1bbc24f84611195 0x23541208c2f0de2 0x13f2304c56d0c12 0x182227ec94b006e))) (q (q (w 0x100c17884fd0b7a 0x1992304c29f0796 0x1fbc3f0872b019a 0x17450c86090df2) (w 0x17b451b88ff053e 0xdcc1cd8157053a 0x20f420f89e5083a 0x55e1b3813f00ba)) (q (w 0x32c0c7c18f10c1 0x1bdc27e87290d62 0x28dc17887ed11fe 0x24a414e85ed053e) (w 0x1f9c20f841d0736 0x20f40ab87b10fea 0x17044194157827e 0xe6c1e5829f0416)))) (q (q (q (w 0x1cec33d841f083a 0x15a40ab827f0fa6 0xd9c09f805d107a 0x222c0518a6a82af) (w 0x17401d8a8f06d2 0x55c454883c853b 0x3fc49985248c13 0xa7414f871f0416)) (q (w 0x107c20e83730736 0x1f143e5842508c2 0x1f1c3e7867b0c76 0x182413f87d30e76) (w 0x20f42b4836702ae 0x19ba0abc13f00ba 0x238c35a429d80fe 0x1ca406b88d886cf))) (q (q (w 0x182636a86b10fbe 0x2bfc3598b230d25 0x32a4356462d8ada 0x15b436f81810a26) (w 0x28dc44f85470b7a 0x4fc41e8539053e 0x107402e8a190a7e 0x23fc415892906e6)) (q (w 0x4fc2058301006e 0x1d1231dc83d0736 0x17450c863b0c12 0xb447f882b0736) (w 0x20f42058301006e 0x2a8c1814609827e 0x2024353463b806e 0x242433985dd0c76))))) (q (q (q (q (w 0x319c4ef820b0f8a 0x1f4c39d85c10d96 0x10f407680f1087e 0xdcc1cd860901e6) (w 0x55c02e883d1576 0x208420e413f827e 0x55e55d813f107a 0x55c39d83e90839)) (q (w 0x4fc02e883d1576 0x20f440c8c8a827f 0x55e09f82bd0e9a 0xfa60ab89691079) (w 0x19fc40282070a45 0x15043e78b7f13a6 0x17042a287cb0f8e 0x1cec3e983730ad2))) (q (q (w 0xe7c3eb83cb00ba 0x4fc14083b7083a 0x55c1de883d1576 0x295c4b0413f87d2) (w 0x20f20abc83d027e 0x244a1cfc13f14ae 0x21341cf874d0a8e 0x55c15e813f107a)) (q (w 0x30bc5c3855882af 0x13b446a43b78fde 0xfd43d043e98482 0x1240af802a87eb) (w 0x10343c4402b808a 0x226447240498f3a 0x55a206c27b04ee 0x15144b546098a82)))) (q (q (q (w 0x1274266896d13a6 0x103433688870aaa 0xf2c304804909da 0x15a455d841d057e) (w 0x1f6c0ab813f107a 0x20f4424839f07ea 0x90447d404982ae 0x606484818087eb)) (q (w 0x107420f83eb05ad 0x1240ab813f107a 0x6041db42d7873e 0x3dc443880508b2) (w 0x99c2ed85d70bb2 0x16f448c862d0a26 0x2a3c01680370866 0xafc15c83030802))) (q (q (w 0x4fc2b6856906e6 0x182416b804902ae 0x20f41f683cb083e 0x17450c827902ae) (w 0x20f420e829f02ae 0x55e29d81568093 0x4fc0ab884d0091 0x8944634049907a)) (q (w 0x299a09fc0f301da 0xfd43b0415788e6 0x60636f87590eb6 0x115c13cc11f1625) (w 0x25e216bc97508e6 0x1e3c4db8a0b031e 0x25cc49d886b0f32 0x13f434f80cb11fe)))))) (q (q (q (q (q (w 0xea42f6892b05e2 0x2fac37283ad053e 0xaf420e887912c2 0x12441e841f0732) (w 0xa7e09f8936831f 0xeb41d4841d00ba 0x63c024883d083e 0x107c1cc896e831f)) (q (w 0xa7c0c7883d0092 0x107c20e83a9075a 0x12602e883d0092 0xd9a02ec7cb0505) (w 0x33436f418f8b7a 0x124409429f8d7a 0xd9e06e86a0857b 0x1b9a1cfc30f0fdd))) (q (q (w 0x1b3a1dbc6c5019a 0x266439643ed81b6 0x2d5c493818308a6 0xa7c1cc875f0a6e) (w 0xbbc1cb8a370736 0x1242a187551252 0x262c650883a87eb 0xfd40c086810bba)) (q (w 0x1af414f86df042a 0xe6c1cb8a370ebe 0x1d5429f83cb0732 0x6062a185370ec2) (w 0x1d7c1dd899910ad 0x15c06143f58092 0x282c293842f09d2 0x218c1e1809907ea)))) (q (q (q (w 0x105c432861b0642 0xd2c1b983cb06ae 0x1d443b085770596 0x14dc4c987590302) (w 0x1d545ab81830a7e 0x236a190c0490a86 0xf0e656807980f2 0x9dc1e183210b41)) (q (w 0x6041ff83fd0ea2 0x1d2c3a7829d0696 0x1d420c0c5430a6e 0x35c351429d861e) (w 0x16fa0a9c1530d8e 0x2a0a190c04901fe 0x1242cc43c388fe 0xff610f8b7887eb))) (q (q (w 0x182a1ffcc890f79 0x15f43c544018596 0x114e2be87b0881b 0x9821f6c3ed0f75) (w 0x2ef43254459831a 0x144e1cb83ee89fb 0x1fd22b4c0490d05 0x1e322b6c5770afa)) (q (w 0xe6c20f45998ba2 0x16f61298bb88b43 0x1d022dfc5770f65 0x16f44c586d1040a) (w 0x3fc34b45d18482 0x69451345d78d52 0xa743ad41a58346 0x414607429d8e96))))) (q (q (q (q (w 0xffe1ff87c28bb3 0x1a222edc5771585 0x1244cc46098092 0x18ee02489828c5b) (w 0x193e51b8b7d1481 0x7ea332c04915b1 0x1241af466d8102 0x105e024841686bf)) (q (w 0xefa1e0c0490781 0x1241b143bf8092 0xd96024836486c7 0xf121b0c04906c1) (w 0x12417c43c58092 0x19be02487fe85f3 0x2602338c049102d 0x12443f46738092))) (q (q (w 0x19fe02488148cf7 0x26922b7c0490add 0x12441a46818092 0x1a26024868a8d07) (w 0xcb22fec0490bf9 0x124035432d8092 0xa26024828880d7 0x29d2345c049103d)) (q (w 0x1244d746a78092 0x1c7e0248b208d5b 0x26aa3e2c0491049 0x1241f347db8092) (w 0x1ffe02489a887cf 0x2a52404c0491391 0x12455448118092 0x2056024887c9027)))) (q (q (q (w 0x306240bc0491885 0x12446e481f8092 0x20ce0248c70904b 0x2cea41ac04918f9) (w 0x124407483d8092 0x215e02489a6901f 0x1222430c04912bd 0x12406944898092)) (q (w 0x12602481f281a7 0xb620f9c47d0ac5 0x158e26889b705d6 0x219617789e9136d) (w 0x1f3c2bb864b0fe5 0x21e6343836290d7 0xd7a43dc5770f41 0x18665ac87e10c32))) (q (q (w 0xe641d785c105a5 0x21f64e284e885a7 0x1d8243fc5770fad 0x226643585770a86) (w 0x106244fc86b0a6e 0x1062465c2d3126e 0xe242f4435186a2 0x75411248d9870a)) (q (w 0x11cc13c8adc91bb 0x238e5ab841e84f3 0x23120d8c1b11741 0x90437a48c58102) (w 0x2d9a47ac7f311cb 0x362483c219166a 0x3665e3858f13f2 0x2632484c4b91845)))))))))) (q (q (q (q (q (w 0x308a0b0c9e902c2 0x47423749158346 0x30da48bc4c908df 0x1bd2490c5dd0b2e) (w 0x1b4c03880d511b6 0xbf43c4492381b6 0x24d620e87be9267 0x1c406180a30eb9)) (q (w 0x98415e85d49277 0x1d745e18726927f 0x2f0c3ae494b84a6 0x1bd406b86af129b) (w 0x255649d86d3019a 0x1fac4abc8e30839 0x60c4aa8727031a 0x8d24aac9230f7e))) (q (q (w 0x15c0b6895b825e 0x27c5468abf005a 0x21d413082370eba 0x252c15e86890baa) (w 0x35c35780cd0dea 0x8542bb893b0da6 0x1efc3e78bed0fe2 0x1b4c06686f51246)) (q (w 0x2f6c3f9495d9276 0x1bd449187bf12ba 0x248e49d86d3019a 0x2554491894d00d5) (w 0x1abc06686f51296 0x248e49d86d301ae 0x1efa40fc253103d 0x2536187894b8832)))) (q (q (q (w 0x27e24aac2410b79 0x25761338263022a 0x170a4afc285151d 0x170e27184dd037e) (w 0x1824b0c17915bd 0x29ca033c33700ce 0x18ea4b2c14b037e 0x29ec29a463b8652)) (q (w 0x11cc52989d092d3 0x1074174886492d7 0x15b449583a90732 0x219643485db10fe) (w 0x10943b085470fd1 0xca43f0845f0c32 0xbbc2df89e9099a 0xea41b988991042))) (q (q (w 0x15b4495839910f6 0x219443485db10fe 0x15b62bb8869083a 0x15b62b6841f10d1) (w 0x2eca2bbc16f00d5 0xccc1f745bf8b02 0x22b420c85c10667 0xccc20c45db8ada)) (q (w 0x2eec2df4333977a 0x219a30cc4b90a5e 0x15b419988218a7a 0x15fc3de45db8bb6) (w 0x13f45df48658b02 0x176c27ec56d10ca 0x21a662985be8bb7 0x21a243dc5390ad9))))) (q (q (q (q (w 0x20842b6486983a2 0x226662981a690ff 0x3cc07680f10b7d 0x176c1cc887e8b7f) (w 0x5dc29b845c92db 0x314c485856688bb 0x11740d3853701de 0x12dc26884cd08ee)) (q (w 0xa0c15188a10fc6 0xe5c2e083b907de 0x25b44568bbf0722 0x1fc22edc56d0bb6) (w 0x107c456496d8afa 0x25c629e814292df 0x3d24b9c8ff0281 0x19da111c2230442))) (q (q (w 0x19de438828313d2 0x28924bcc47f14f5 0x263426984b708fa 0x15b24bec4b109a2) (w 0x14e458f486990d2 0x11cc26585290ace 0x1332294c97d08fa 0x176c43485290c32)) (q (w 0x18664b789790ada 0x10641f781f310e1 0x15b44b785c10c32 0x1866265853483e7) (w 0xb6417484191041 0x21c44f489b70a72 0x15b44be81f30c32 0x7ce27e896f0bb6)))) (q (q (q (w 0x7cc174c53b0ad9 0x2efc1d4886483e7 0x18662be87e689fb 0x15b427e82e90cd1) (w 0x1704454882183e6 0x27b2434c56d115a 0x2d9c469853702ee 0x58425b8283069a)) (q (w 0x25f4239898513d2 0x21a417489b70602 0x176c0f988210b82 0x15fc02e434d8ada) (w 0x17413f864a80bb 0x2efc43288698746 0x20840f9856d069a 0x11fc44c8566869b))) (w 0x12dc4be84cd0a4e 0xba40f985db0ada 0xa4f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2435123355511966220294),(19,9334975834338937225364),(21,918820095622496392),(36,576491541783379985),(46,1080980472493310081),(51,40213568967689717743704510118698877078),(53,11677450286),(60,14429692057),(77,85771571437601),(92,9335043388333347782801),(93,12765709902292852490266),(96,10537345166),(105,9150620989088137683041),(108,2329632686237818402079537309984024668240970954764127060000),(113,203417369329699),(115,14905419600110310195234),(128,10846928735012546469894),(140,102816619372607),(144,14429921343),(145,70730757467960454830981289),(146,68915671633582329186009230),(149,127008761110697),(154,1342097980676988938),(155,1342130966025822218),(159,136904567079064),(167,25942769225122153478127861994331950864809295323162),(169,123155504037921),(171,75264524642109967430238414),(172,103915594293390),(176,136905372786861),(192,1094496220117393614),(196,13577348635934796931113),(199,85772108693537),(210,1085469776858718353),(214,168228903354419),(215,34458075442046894512341026),(216,118209849516213),(225,12550848575),(226,614091710067995925719780090034),(240,1035930730914758806),(249,118761148514433),(256,123617129618052973334986786),(273,1121521663957368985),(275,136351858475160),(276,11806492698715896414225),(289,262473513392650549699564290058),(290,1080977172481187894),(291,307039355139001662269479469084),(295,851282596235452572),(299,109412029908202684592807978),(302,1103507267864068296),(303,111829881547431942942285874),(314,2434136767347830231678982132613144),(316,1121528813870080169),(323,316947410474810426097557692478),(324,846849518089030855946956030024),(328,1085497268139040913),(331,487301631484064890391735115939970007236679),(332,127008090284239),(333,2069053393575331976329668780900358),(334,131956429406394),(335,102265051611169),(339,1035946675981107400),(350,27717009470),(353,128104380104841),(355,247615514018881117783834509318),(356,517250467903347459517702984790224400875586),(360,262473514573395310948597170186),(361,75264524637605818181296335),(363,9187564043226314096814),(370,1080977172481572918),(372,1794177),(380,1504245711217672206),(383,118209245290641),(400,38689426536200734379425806),(405,34458075595187426402336840),(406,846853145309220565352855535686),(407,15089945614031377539106),(409,9335174021313803772111),(416,4237315833064303522959802078134545244209348674),(417,819733753772818478),(422,113813010645121),(423,1013427026764472460),(424,9187568543526735552696),(428,13208413748962376736809),(431,1540279456911474758),(432,1540279456911474710),(433,1540279456911376406),(434,1540278906820018198),(435,981863890114265121),(454,1121528812594921645),(457,1121521666105204940),(458,1026940026482163865),(463,1135039055814991951),(466,1026944424662892697),(467,96718788480622846145724433),(471,1035947225669820618),(472,1117015867454570701),(474,1117015867454570648),(475,981870490875019297),(476,76473708761179824573808840),(479,1558296054712647754),(480,1558296054712647706),(481,1121528812863414441),(482,1558295504352788506),(483,927840490828922958),(484,101167352160422),(495,122408351372412926619615298),(496,123314123386407213708361757),(498,2515266406971510306941989988876316),(499,12483674158),(500,309521584070553913464849694749),(502,1053965468308422689),(503,1139536065151606984),(504,125359426855065),(506,2596457948433337581060219975884860),(508,1139536064882999453),(510,1121514516997619865),(511,9298240005718076661856),(512,109412398870107956041179215),(514,4612208489316584243260),(515,12618009843415447429145),(516,34760011924705551143452694),(517,71032804631086303169601739),(518,136353267327054),(523,12987084341976316444704),(531,194620672491619),(532,194621209362531),(533,194621209395299),(535,15705358563),(536,16242229475),(537,16242262243),(552,128106460790951),(553,136354072633434),(556,96718788444594050402025519),(558,76473192207292168823758991),(566,13282160193960348811304),(567,297137347494716231541116469282),(568,13282196226605859799080),(570,132506654941360),(576,5111783787408652626005325860470984),(577,16980295766),(578,9150666051479267508390),(580,8458081755156015649691427482067026),(588,16242204843),(598,1878064824006098994),(599,13429788193594314162220),(600,139104396075184),(602,132506923163821),(605,127005942538415),(606,1135039063399415980),(607,1135037413930541228),(618,129206509478086),(624,118211594076249),(627,74962293200719308108980422),(633,13892796561),(637,15053083660431359901748),(638,131955959603329),(639,921139219441970303187357696050),(640,1139547611231748280),(646,1135043461982863572),(647,1117027414004367540),(648,9298280542513306992820),(649,9335079445721964552407),(652,63145794043468081231188187460934246448),(653,13872528070710125060121),(659,616566985462250908574228283521),(660,5132066196709814533057691170341049),(689,596757829582484924594896044208),(690,14020088512500852293692),(692,576494841190809632),(694,2064513),(695,28992077886),(699,11142617080943813640206),(705,1751936541212622854),(706,14698127502),(707,1769950939722104838),(708,14315123789751604543522),(709,963869287847886934),(710,1823994135250550790),(711,15089887040847405711394),(712,1896072624640409638),(713,14161477815),(714,2810167),(715,3547439),(716,1135020366264647741),(719,3547417),(720,15101255833),(721,3514653),(722,3547421),(723,2271889873848535090615370251567138),(724,14794739135668052885538),(725,213862125977699),(726,3187015),(727,1261721),(729,3285287),(730,3350823),(731,3186987),(734,11806492730052850343968),(735,15369764993),(736,1974501),(737,7504776309786915115852745425616930),(738,3219763),(740,128108541427911),(741,3449143),(742,3449175),(743,3547447),(744,53173988060357629521007272634523844637),(745,136355079839911),(747,8486322008206566809616),(748,1121523314097250473),(749,118211392700545),(750,3547457),(751,13208765035231608365154),(752,297140974714950986839901093940),(753,14647165200672710262850),(754,3318099),(755,14942313105852063088706),(756,15052993570294320398402),(757,4612122917624927993888),(758,1026942225639629000),(759,6936754980772325261457),(760,12416393279),(761,11678195775),(762,3481935),(763,3514703),(764,1761467),(765,8892375604000712196296),(766,38690090862199362336251929),(768,2596433184796295188168745448374294),(770,12655551931824233791558),(772,28186771518),(773,13356005721448725102666),(774,3416411),(777,3514715),(779,13318999609771288756258),(780,136355146375274),(784,3514721),(785,122408203798455938494070850),(787,227808473316528056540720521230),(790,66524144861216),(792,3449191),(793,118761685926071),(796,133605160050871),(797,38689869393186286123597850),(799,3416427),(801,3481963),(803,16309207126),(805,139104932888801),(807,8523422706478744264861),(808,1135039612953886923),(809,1035927981598785678),(810,8486484121854260568154),(811,3383667),(812,35063091988392191936053318),(813,3449203),(815,9187564043225576104141),(818,316949224343182217754622492704),(819,104579721136910600143331354),(820,9335137988668561154249),(822,118209782366374),(823,562984041503260701),(824,4722803382616941117472),(825,4612231017210124419128),(826,15101173917),(827,616566986052672832369568940239),(829,4722645736836559159318),(830,5050916748228279694518374726336544),(831,4722911482202137542712),(832,27918336062),(833,28723642430),(834,16174678125),(835,3514711),(836,28455206974),(837,38689869460746876463071270),(838,1121523863249158325),(839,38689574245281106435366974),(842,12618090910408166268998),(851,4722888963654916128830),(854,436899747295903769),(893,100617260572735),(906,12349530278),(909,12282175630),(910,133606837706953),(911,53330005327897),(994,4464634545523806371902),(1002,8412728725739107090582),(1005,4722929496601989447742),(1009,614091105937177056826095231183),(1019,95667176218673),(1020,196819561537603),(1021,15436734647),(1022,126458267287735),(1023,4612231017210392854588),(1024,8302012232500166361208),(1025,113813010899089),(1026,3449209),(1027,9298086840444423774301),(1028,38689869460746876731506730),(1029,100067235586094),(1030,12215238719),(1031,4722911475605067776056),(1032,4612122918174683807776),(1033,4722645732437975711782),(1034,4722830383871055749134),(1035,544997681010171936),(1036,1532057),(1037,15772336214),(1038,3481959),(1039,62126433886240),(1040,113812943536257),(1041,9187564043226314367183),(1042,38690090848697359949873208),(1043,15200693644017212915768),(1044,1612345298024734790),(1045,127008023109834),(1046,9150666051479267893455),(1047,91277699689437103546294314),(1048,1441214006924009504),(1049,623996742129952822722539536440),(1050,38690238436166247341850686),(1051,100617260548135),(1052,113811266068646),(1053,12483739711),(1054,846820508149126327687409426454),(1055,12483674175),(1056,118209782169742),(1057,1396182408629731366),(1058,13577348635934797389872),(1059,139104396075240),(1060,16980386011),(1061,1044962122311065775),(1062,15101141145),(1063,13892722759),(1064,16711950489),(1065,14429667481),(1066,123314603015266129202921497),(1067,38690238350584107506073629),(1068,963866537121988686),(1069,13892968602),(1070,76171514204269013838307544),(1071,126458401571015),(1072,188030850195478),(1073,3383643),(1074,16107962497),(1075,15033909377),(1076,76473745650161622848176257),(1077,1121529363222765682),(1078,16980385997),(1079,139103523578009),(1081,102264245985359),(1082,3481903),(1083,113262181089393),(1084,1932092624492609558),(1085,1925249),(1086,9003105606936875688114),(1087,1835137),(1088,8486511180284925698087),(1089,1117010367546572857),(1090,1040432131183337622),(1091,3416445),(1092,1117015865104793657),(1093,113811198787734),(1094,113811266068650),(1095,14315123807345938333762),(1096,1135006073687965820),(1097,1080966174814380079),(1098,1135028616763613340),(1099,1135030266030686301),(1101,27808651550416138681237526),(1102,34760011924706101771681818),(1103,136904298209394),(1104,127008023109774),(1105,9187528005075795230806),(1106,136353804197974),(1107,1139547611231748312),(1108,139103523578056),(1109,139104395829424),(1110,16644833409),(1111,2454431560583041301546289728946210),(1112,15101173963),(1113,123708951339183),(1114,8412728724089839616198),(1115,1040432130981970062),(1116,8486484121853924925523),(1117,8929260079443331440723),(1118,1135002774078464046),(1119,1135035759427665981),(1120,13208413754460270542886),(1121,8634085096041432768608),(1122,118761685950647),(1123,16711983288),(1124,12550865079),(1125,616566985831280376638730789064),(1126,132505715417264),(1127,1135030815786868892),(1128,16174678121),(1129,833263249520951440),(1130,37783211921947516931080224),(1131,8486484158686758821927),(1132,123314123386405014953541657),(1133,1286294),(1134,1103483625746530456),(1135,1090000864007831664),(1136,1135037413930401964),(1137,132506252452016),(1138,1089956880120168509),(1139,247616118481759394950677610502),(1140,3367548648892281095422663763606074239930875910),(1141,264949393987766175309473579014),(1142,102264178589712),(1143,3416435),(1144,3088755),(1145,896376796195283413657660768326),(1146,1135040157474242621),(1147,1053944579131490446),(1148,136349642858551),(1149,14020088508102268911676),(1150,10334953487),(1151,13893189807),(1152,13208332681418425950255),(1153,129207314800782),(1154,13023977843318680387640),(1155,9187564043223428407462),(1156,76473487400254785128300658),(1157,1117027414004408500),(1158,132506990731465),(1159,1507511),(1160,136905372786737),(1161,74962034905763282190721176),(1162,73148904228073844054827122),(1163,4103511361042210295020694892911508331650449442),(1164,131953073455153),(1165,131951059410991),(1166,12618090910408166268950),(1167,1499290),(1168,8782736489774992624030804913422350),(1169,16241279009),(1170,1026942225639637192),(1171,9150670557827942875336),(1172,1026944424662982860),(1173,1121521666642092236),(1174,9298167905235635920957),(1175,136351858401432),(1176,1026944424662982859),(1177,1089982173786554446),(1178,133055671844960),(1179,1026944424931451080),(1180,1728662),(1181,16241598578),(1182,12282282134),(1183,576494841190875184),(1184,930969599781064652067789275161),(1185,125359426822301),(1186,8265123242997524987979),(1187,1794263),(1188,1914089222441615402),(1189,1089992070599164000),(1190,8929215042348351627343),(1191,1035928531555958934),(1192,15436538030),(1193,16711950551),(1194,96718788498665282604367901),(1195,16175079600),(1196,9298280542513307254996),(1197,846779546229489707),(1198,67963271972527425215291175320879906848),(1199,13892968519),(1200,69823804974949733257011343),(1201,1269902),(1202,289710916110942006585965477898),(1203,16711950537),(1204,1121528813937426601),(1205,75264635367615354703216865),(1206,136355683246194),(1208,139103925797035),(1209,1053956125815570603),(1210,75264524642109965081100456),(1211,126457998663854),(1213,119311374598343),(1214,76473745654661373983580336),(1215,101167352160409),(1218,1139547611097555175),(1219,4612122917624525439038),(1220,1121520016703504534),(1221,11806479191216153165853),(1222,136905372786864),(1223,2028466291749516060052333485178886),(1224,931027632500050764523706253337),(1225,9298244509318241878237),(1226,74962256293718160435437736),(1227,1040449725517127830),(1231,1085494518957400233),(1232,123314123386402266375880770),(1233,126455716888743),(1238,15101288653),(1240,15100256345),(1241,8486475169637500305608),(1242,15200693644017212915800),(1243,1035945575932575944),(1244,103367400792108542938767439),(1245,1121523315305160857),(1246,8486331036855090659496),(1247,130307229155533),(1248,15906644173),(1249,13208413754460270772294),(1251,1121523315976634537),(1253,1121523315976364201),(1254,13893189777),(1255,8560329705974331457736),(1256,1121530463808970968),(1257,114852565094406983399596124),(1258,1121523315976560841),(1259,1843289),(1260,1843293),(1261,15101263965),(1262,100067437764751),(1263,1044962122311327951),(1264,1121530461929537689),(1265,118209178165311),(1266,1843413),(1267,9298280542513911234761),(1268,136905372827879),(1269,1228827),(1271,11806425144171730042905),(1272,76473708761179824573751496),(1273,1053962173465329862),(1275,136903627759817),(1276,15089999657227509891106),(1277,2028456387322359838346025126608906),(1279,309521584070535899066608844832),(1280,72846488039968136269070368),(1281,127000640020519),(1282,1761437),(1283,16308879423),(1284,16308961463),(1285,76171514199766513923948765),(1286,1117024664621359281),(1287,120410416062609),(1288,316947410622438421332469669935),(1289,15975456862673662574624),(1291,1121528814004191399),(1292,136351656902713),(1293,2535600816102142132265419658395682),(1294,127008761258150),(1295,227808473205825071900833038350),(1296,37783101309053011734274065),(1297,1035945575932559502),(1299,102266662387880),(1300,309521584070549409864685453341),(1301,11806479223652149010464),(1302,114859759342597480827494432),(1303,284758853980834210783664201807),(1304,11437620870935627620390),(1305,2329668603827925542803029412029136331589442111276283396130),(1306,1261591),(1307,1026944424931295389),(1308,1639378441600868396),(1309,14905419600110645796898),(1310,114852675792886373922201692),(1311,14497276102),(1312,127008090284233),(1313,819754099772031030),(1314,13651153631026661310546),(1315,132506990485703),(1316,1085463729074946190),(1317,120958493655094),(1318,15200693611577592905760),(1319,12349530267),(1320,9298244509317235048649),(1321,75264524660127665212891353),(1322,102816015007790),(1324,123709823836361),(1325,1135039612953878729),(1326,8560329705972183711912),(1328,132506923630797),(1329,8633913992795529773222),(1330,1044962122311000233),(1331,8560329705974532849870),(1332,1121521666105114777),(1334,623997044361412295409798979800),(1336,1139547610493149365),(1337,30225064158939170161885194),(1340,1121521666642108633),(1342,102816619479190),(1343,1612416766616059942),(1344,1135041812513849533),(1346,9335174030111171870889),(1347,139104396075113),(1348,797232803033186448),(1349,132506923172011),(1351,13893157039),(1352,1040428282691272873),(1353,74962293182703810289180872),(1355,1237134),(1357,131956429406352),(1358,1040432681274695830),(1359,1040455772025569454),(1360,130306021105806),(1363,8523413693780991590574),(1366,1876080),(1368,12282183822),(1369,487304290122605574901487157182466651111458),(1370,125907906732129),(1371,9298244509316563935374),(1372,1121528813870399654),(1374,1026944424662507673),(1375,12550643862),(1376,1228815),(1378,1228949),(1379,1026944424662884552),(1381,2435177407504661430278),(1382,1794201),(1383,1139512972051587184),(1384,113262181089377),(1385,12550586510),(1386,12550611086),(1387,12282183833),(1389,1080983771161567322),(1391,1040455773099507878),(1392,1499315),(1393,1008926175781945437),(1394,12215083062),(1396,1062978720112394410),(1397,131956429242512),(1400,139103523578071),(1401,119858981978175),(1402,9335151509361906786461),(1403,1121528814205984944),(1405,981897978128900186),(1409,846779545961201815),(1410,963870387493060671),(1411,846779545692618903),(1412,8486321992267675230262),(1413,684626315781611544),(1414,1532046),(1415,100065759191064),(1416,138550679928895),(1417,136905372336297),(1418,132506721837225),(1419,9335174027362191507637),(1420,12765628834750780792858),(1421,1117024664621359272),(1422,1121523315976298665),(1423,70730646945145091893354696),(1427,972861642219094079),(1428,1116994972370542679),(1429,9150548930945954291766),(1430,1117015867252736089),(1431,7896134288640320413774),(1432,1499302),(1433,129207314800815),(1435,8634085150470546735193),(1436,8929233021562488823895),(1438,8634112174271495790734),(1439,113261912113215),(1440,117659958689855),(1441,15101288605),(1443,13208386729564038815782),(1444,927827294809759772),(1445,130307832889515),(1446,8744810635517526139046),(1447,136904500322508),(1448,13208337187767973437478),(1449,1026921882392559784),(1450,14161199246),(1451,132505983983792),(1453,103916131229846),(1454,1499293),(1455,16308953254),(1456,70730646931632093517963406),(1458,11745280145),(1459,1121530463808970936),(1461,1116991675178483832),(1462,846818694760842776950768074774),(1463,9298249001915302977622),(1464,13355924648408021327914),(1465,118210050842687),(1466,139104395591853),(1467,1058442681200779430),(1469,13651113095330339184727),(1470,8412728729038313152669),(1472,76171477310752275358351477),(1473,1089984369185931377),(1474,124806650757288),(1476,9150566931049000927325),(1477,8929206002164486258781),(1478,30225396227355194209665034),(1479,30225912776724953459679272),(1480,9150404784419448447030),(1481,71335294362919492103053487),(1482,113643749955257346237980728),(1483,1085463728873414798),(1485,123314603015258981706301506),(1486,846779546632380586),(1487,1085495065290563751),(1489,1040432681274720431),(1490,132506654736553),(1491,1040449723772100783),(1492,1053956124741853350),(1493,75264303263144142135746731),(1494,38688983890914605919617038),(1495,599230684468377668925912498208),(1496,67706708771828323725066272),(1498,1035926881885814886),(1502,16711983320),(1503,16644964481),(1504,132502896590993),(1505,102816082534545),(1506,747805852612919969107342098470),(1507,123315045737123898500644930),(1508,8296446401013628528566847202983970),(1509,113812004118673),(1510,1286297),(1511,11745312913),(1512,1914089222441812010),(1513,1121530462734844057),(1514,15680817926927519858730),(1515,8892294512816187367510),(1516,125359426347161),(1517,16980385949),(1518,96768768688143),(1519,224307486441571),(1520,891425031574052344718489354278),(1521,1121528814138876109),(1522,1121528812594897041),(1524,136904500322523),(1526,136904500322461),(1527,9187505493131817304092),(1528,14020538874663015440444),(1529,549957784193497929607120731413282958934050),(1530,103916131229862),(1532,101167352111273),(1534,623987672972052396215984635936),(1535,9298276025712023183453),(1536,32040223946947669726396443),(1537,1116989472665108589),(1538,1008923976758403161),(1540,108202661326189092844003375),(1541,136905372278929),(1542,1089984369185931361),(1545,819738704729284624),(1546,842269349196734606),(1547,95667712679960),(1549,1139547609419391129),(1550,70126220951324129169359015),(1551,12618469225971206258775),(1552,1067478468093370536),(1553,1089970077414260850),(1554,136905372827817),(1555,1116992772810154000),(1556,6490985146439458115533167367938080),(1557,104576695564622343550132250),(1558,9298140877039728304144),(1559,1135039057962598461),(1562,1693423836756484184),(1564,1121528813870317752),(1565,6490995067489639504845258354974752),(1566,2535548817784198423396314847182882),(1567,9335174030110903173301),(1568,123315045737123898500702274),(1570,132506654679185),(1571,1121529912375025817),(1572,886401642303803698614343491631),(1573,13872496536165609562167),(1574,9150404814659709632569),(1575,131955221282913),(1576,9298212975316300472413),(1577,139104395698349),(1578,9187573055923462537397),(1579,1139547611097522381),(1580,1040455770951761991),(1581,12618550336945597931607),(1582,1026919682966642856),(1583,108203104088588605979025455),(1585,931005871798895159291025457208),(1586,1080947480969617441),(1588,1116994972370608217),(1590,9298122867041077305433),(1591,9298140877040802078813),(1594,1040450275608486038),(1595,119310837670039),(1596,125903745982561),(1599,8855401009271242760281),(1600,963872585040011353),(1601,12483747868),(1602,1794231),(1603,128654740144299),(1605,1117016417008943256),(1606,1117010367815549017),(1607,981886983818158173),(1608,9297843626821280489496),(1609,9298167937122211668057),(1613,9150666047630171045977),(1614,1117015867253014617),(1616,14429904959),(1619,133605092688055),(1621,1532087),(1622,102264782725153),(1625,133600864116769),(1626,1035946124346056878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2531260,get4 s2531260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2531260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a3a438c9f105b1 0x21ec438489990be 0x20842b68bbf0fa6 0x21c62be834d05d2) (w 0x149c2ed889903e5 0x7cc49588210bda 0x1d6a4b7c34d10e2 0x15b44b789798a7a)) (q (w 0x25be2bf8aad0afe 0x21ec16c88990a4d 0x25bc43285bf0bda 0x20840f985db10e2) (w 0xb62293c34d05d2 0x21944c289e9096e 0xd34174856d115a 0xba64f282d98a4e))) (q (q (w 0x172293c41d05b1 0x15b42f683f30b82 0xd3416c82e90a4e 0x21a202ec1f31042) (w 0x21945df856d09fa 0x14bc15d89f283e7 0x2ef42af83f307de 0x2efc43281f30832)) (q (w 0x7ce2b6853b0a72 0x15b429e841f10cd 0x27cc1c9885e8577 0xba620e887e85b3) (w 0x19a417485ed1399 0x14ec0f985c10576 0x181202ec56d00ba 0xa3c51789b9093a)))) (q (q (q (w 0x21ac4b641f3884a 0x15f449587de85d3 0x279443f434d90fe 0x24a415f8a668a4f) (w 0x21fc02e886d0506 0x16fe2b685c10a4e 0xe5c1a681f31149 0x114c2df83b904ee)) (q (w 0x14ec2e086190866 0x149c1b9856d0a72 0x174206887f05d2 0x1742e0864a80bb) (w 0x15b429b887f0ada 0x13f44348bbe80bb 0x1762b6887f00ba 0x160a0f9c2a7066d))) (q (q (w 0x17415d42e9802e 0xaee23989ce80bb 0x229c4e38a850865 0x141c5f2434d88fe) (w 0x159a1dcc4b915ea 0x58407a440d98a6 0x27441a684430a12 0x114e15e8a4c8887)) (q (w 0x13f6266855d0a5d 0x149e2e084b901e9 0x3d22aec4fd08fe 0x15b627e847f0b82) (w 0x1c544bb86330a51 0x16fe26889a30a76 0x1d41b680530125 0x14ec23f82250a52))))) (q (q (q (q (w 0xdb417d8b5480eb 0x20543964093947e 0x1fc04942fb8eae 0xa0c17983030b92) (w 0x1d429985070abe 0x11fc009815f0b82 0x1ac17d802d08fa 0x68c0ce85bf101a)) (q (w 0x60c2b68c5309fa 0x14f402e855d09a2 0x3fc21287428027 0x1b3203ac44b088e) (w 0x24e3dc873d0e3e 0x112c07f80750e7d 0xbce19483c080eb 0x15844be833106a9))) (q (q (w 0xa0c26581d30a76 0x14cc2e0847d096e 0x74e27e80130a12 0x24c142863100e9) (w 0xf9c01b83030c12 0x14e40c18ba9034e 0xccc08781d309a2 0x11fc22f805d0a52)) (q (w 0x86441d8c1b01de 0x142429981d10a76 0x14dc29e84fd0026 0x1d619483648027) (w 0x1aa009c4430025 0x14f43a54093901a 0xa3422340138026 0xa36343836483a7)))) (q (q (q (w 0x1a02199c18d08a5 0x1742b44355895a 0x110e509856e87cf 0x1d32256cbc30dc9) (w 0x14a636184fd9032 0x2f6c645854714a1 0x2f6420f8bed0cea 0x1b0a2aec74d0f2a)) (q (w 0x157e3c880db1032 0x14a22aec74d0aba 0x1574372856d819a 0x94c11b893e8abb) (w 0x2c0a2dfca190e2e 0x63402685bf0bde 0x107c38b807d1256 0x2f0c5ec8abf0cea))) (q (q (w 0x1742ae879b0f2a 0x15762b686e50e9a 0x15722dfc9490d11 0x15b4372874d013e) (w 0x1e422aec74d0abe 0x157e2ae869f01ba 0x3443618bd90dc9 0x157434f855f01ae)) (q (w 0xf4420b455d8f2a 0x2d603280b48abf 0x26322b6c1d10d19 0x237429a45c997ae) (w 0x190c34445db8a5e 0x1816087817a8bdf 0x19ca30cc05d1029 0x18ce3ce879f1106)))))) (q (q (q (q (q (w 0x2fb41d685d10dc9 0x157420f83730c66 0x15bc2ee87170f2a 0x17432384c1160a) (w 0x205c325879e8ba3 0x1ccc2ae85d10f42 0x14a22e8c7170f2a 0x1e4438b818d0e3e)) (q (w 0x14a22e8c7330ba2 0x1ccc2ae8453040a 0x18ce2bf83328a53 0x2d04323c05d0579) (w 0xf7c5f687908d1b 0x132437280e7056a 0x155c12c8241047e 0x127c29984eb106a))) (q (q (w 0x1c0c3c9881b0f32 0x2d0402e87950eca 0x7fc101888303fa 0x1a3433c864d0e66) (w 0x15243c746e58f42 0xdcc1d687910abe 0x15743a687a10dca 0x814361888300ba)) (q (w 0x14f4346861b0e66 0x1a45b2468d8e9a 0x1a7c30485cb03da 0x15742ea82670332) (w 0x174402e8b410d1a 0x2d0402e82bd0e66 0x1b960348abe8d1b 0x362356c8550d59)))) (q (q (q (w 0x65c0c986ad0636 0x1b0c102871f12ba 0x120c3d0849f09fa 0x15743b287030f26) (w 0x2d0402e868d0e66 0x12b206cc6790baa 0x157436182051316 0x2d042e8874d0e66)) (q (w 0x12b63d085d509fa 0x994441824117dd 0x12b434f819904ce 0x1743ca855d0f42) (w 0x3643c885d51682 0x17415e874d0a7a 0x151c3cc40d99682 0xfba06cc74d01b2))) (q (q (w 0x46c2d3426588ea 0x5cc051823488eb 0x5ce2b681cb09a6 0x5cc0e5c5c90f3d) (w 0x1e7c23984570a62 0x72e0ea81ca82e7 0x134c32889dd0601 0x5cc0e58c3914ce)) (q (w 0x11cc22b84830e9a 0x151c06c879b0f3e 0x60c31641738e9a 0x12b639981cb8aba) (w 0x2d0444182bd104d 0x134c22f84fd8a2a 0x15c45b784ad0b4f 0x1e8406c879b02e6))))) (q (q (q (q (w 0x169c3cd41738906 0x72c3d0857101b2 0x2f820e5c4830e66 0x137c31e84ad83c6) (w 0x207432d820313f2 0x1a2430484530ad2 0x1c0c3c98799084a 0x60c2a387970aba)) (q (w 0x1e6c58986048b4f 0xb3c42c45c981b2 0x129c0bf80e70b1a 0x123c00880f701f6) (w 0x190c22381bb0892 0x1a2422f858b103a 0x134c58984251012 0x4bc09e81390f32))) (q (q (w 0x1745a085a70b92 0x1ccc3b287030f26 0x3643cd874d0f3a 0x5cc3cb84830f42) (w 0x1a22008c1cb0f3e 0x4f43cc842517aa 0x1e6c3a685c9025e 0x2d0402e879701b2)) (q (w 0x3ee3d084ed0f3e 0x15442468b8f091d 0x114c2b486430406 0x151c3cc84250d12) (w 0x1745a080fb0306 0x5cc3cb801109ea 0x15743c984830f42 0x59c3ce874d0e66)))) (q (q (q (w 0x3ee2a384328023 0x19fa008c74d0022 0x2dbc27e41738416 0x4458285288397) (w 0x317c451879e859f 0x364399845f0396 0x1a2440e87170f3a 0xb3a008c011160a)) (q (w 0x120c00884d30306 0x3643cd881b0f32 0x36615e866a8023 0x16fa008c05d0021) (w 0x150c00841cb8596 0x1742b740118e9a 0x92c12480f4859f 0x13d60e1872c8907))) (q (q (w 0x13f61ba83790bd1 0x14a62ea866b1321 0x1a0a2d3c30b1735 0x172614785bf90f2) (w 0xd7a2e8c4ed0fb5 0xae42f6468d931e 0xa9a34fc3010606 0x1a7c20f42a78732)) (q (w 0x1fa41ec86f08d3f 0x17be2f784928d5b 0x2b1a381c2070ebd 0xeae4e6841f0756) (w 0x1a0a399c18d02d5 0x12343b747958ae6 0x19da3cbc26d04e2 0x227c3f846778966))))))) (q (q (q (q (q (q (w 0xb0449248098ae2 0x3d204ac091012a 0x230c3dc4815833a 0x20861be86909037) (w 0xd8203ac28f00e9 0x1a0a413c5c91176 0x1ef242ac05d04a6 0x20f43bd485998fe)) (q (w 0x1a4e120869290cb 0x1efc3d1863b0f21 0x19962bd86648f23 0x219e42c830f165d) (w 0x182a237c2b508dd 0x86462a4869858a 0x6cc282887c90d7 0x51c51341b38432))) (q (q (w 0xd8e036836290db 0x258c42d487186fa 0x114426948798076 0x21e40ef8b3e88a3) (w 0x202e0ef82551016 0x1c3a388c0a30e21 0x202c38880c300fa 0x1fc008470f84a6)) (q (w 0x21ee40584f48e23 0xec43ec07d018d 0x1d2a43fc70f10f6 0x220e064887f0146) (w 0x23bc13481950b85 0x112431b862f0bba 0xca43c384cf08be 0x32c0a381631442)))) (q (q (q (w 0x1b8c1e3878d0ef6 0x74429e8549084a 0x8d43c482370906 0x40c0bb81790a86) (w 0x1dfc405856b01ee 0x2dcc3bc87010f02 0x7f401a869d10f6 0x1d2c38785470f0a)) (q (w 0x7ec43f85f10d82 0x6dc46488850f06 0x21fc3a588830146 0x21ec03e887b0e1e) (w 0x40e1b4885e8197 0xfba0b1c8090fe5 0x107c424841d0cd2 0x233420c41958b82))) (q (q (w 0xcd4040837083f7 0xccc3f540818546 0xf1e23f8b1486d3 0x105a0fdc1fb0505) (w 0x6dc0fa44cf86f6 0x170e2208c2083eb 0x2002317c18d0eb5 0x85c4bf43918722)) (q (w 0x16f62bf85bc842f 0x157a31bc255105d 0x287c065455f8aea 0x189e31380ca8cd3) (w 0x2552069c57b01a5 0x15c44a0457b8afe 0x1a7612987328aff 0x264a1d3c57d074d))))) (q (q (q (q (w 0x1704493457d8b82 0x1c065de885c8dc7 0xfd2387c30f0195 0x9dc54943f58ae6) (w 0x1de602f836c8e67 0x2d8223ac43708e9 0x15cc41a477f8076 0x1e1e2ba88568ae7)) (q (w 0x30ea400c2531851 0x2ef4240480984a6 0x202e12989208903 0x2092069c51501a5) (w 0x95419048258af2 0x1cce13f87328643 0x17423bcc0570ef1 0xdec33245d18ae2))) (q (q (w 0x20d60c28474905f 0x7d2332c20b0cc9 0x28b42d4485781ee 0x201c338485d830e) (w 0x217e6568750900f 0x157a43dc2050885 0x47c5d2487f920a 0x1af410a875e823f)) (q (w 0x47e08f810a9107 0x4a653281291521 0x1fb2381c7030e59 0x1e3244cc741040e) (w 0x9043b0478d87a2 0x1e343bd489f8dbe 0x228e45784748f1b 0xd7a40ac19f1029)))) (q (q (q (w 0x84413348a5851e 0x179c2f480e7065e 0xb74168432f84ea 0x229e52c86e285a3) (w 0x294c4b3825d0831 0x9762398a6112d6 0x10c427181a91109 0x2f62218c4d70846)) (q (w 0x2e2c3f948ad8b82 0x17ee1a585fa9177 0xd8439e806d0d99 0x34435148a5914a) (w 0x3092461c09b0dd2 0x24642b448c98966 0x2416620841691bb 0x15f20a7c2b3029d))) (q (q (w 0x13a22b0c4cd0ac2 0x18e40dc8ca70a56 0xcd4040842f038a 0x17f2040c6390372) (w 0x87c5e941c58652 0x13a602e8452866b 0x1b12295c2050d89 0x1743c787b10a36)) (q (w 0x17f6321848c8a37 0x111a31cc5f50d11 0x21bc3e04297852e 0x1f4c06680d50daa) (w 0x1f0406e86b09233 0x2d241e98afa9243 0x85435a43d38ce2 0x249e26b89e6924b)))))) (q (q (q (q (q (w 0x123249fc1391491 0x19da16ec2dd05c6 0x15d43ed42e384fa 0x1ad406a86c68aeb) (w 0x36c06686e88cef 0x10943ab49418cee 0x2c2439f49498eb2 0x194e01d865292ab)) (q (w 0x10724aec2ad1385 0x1c45b24963946e 0x25ae31e847092cf 0x182424586311811) (w 0xa3c31c82f90642 0x203c1ad81ec8917 0x1124215862b0402 0x15bc2e78689103a))) (q (q (w 0x4b609682c28403 0x2092161c64311e5 0x904377435b842a 0x2dec3c9442b8fc2) (w 0x10ec21a87a50f9a 0x10ee3438360886b 0x107c20e82f10749 0x1ee03d8a9c85e3)) (q (w 0x13dc33f833f0aa9 0x175413089f90bd2 0x132423482bd0cf2 0x28ca19fc2bd0c9a) (w 0x83e10782130a3a 0x2f22224c4c30ba1 0x47436c86eb0986 0x1bac28f8469178e)))) (q (q (q (w 0x19e433584ed0dc2 0x11a62088579057a 0x11a420886730ded 0x2fca234c6e90dee) (w 0x2e542358a1b037a 0x12ac27685790a42 0x196c25485e7041e 0x1ffc2e8864d0cf2)) (q (w 0x1b6437582bd0c12 0x13b42b985790dc2 0xe0c1c382bd0cd6 0x11a437486f70af2) (w 0xaf422489b4841f 0x13b42bc8469041e 0x1514373420f8dee 0x18ac21386a7064e))) (q (q (w 0x7042558a1b0b1e 0x1b6437587ff0ba2 0x15cc37885790dc2 0x148c28f811d09da) (w 0x36427687c50af2 0x83c4eb86f70af2 0x3644ec820e81b3 0x24942bf86b481b3)) (q (w 0x83e23f8968823b 0x1ca2224c49915bd 0x218c23986790aca 0xf641fa83bf0e4a) (w 0x1c8c36d88bd0596 0x42456f44698a9a 0x20ec2a187428933 0x2d7c21944ab84a2))))) (q (q (q (q (w 0x151c3ae451d8212 0x12ac28e842d0c57 0x14765038726885b 0x1472216c253085a) (w 0x4845d3451d84a6 0x18e60848adf0243 0xbd4255842d0a3a 0xbd431c442d8196)) (q (w 0x296c39244ab8196 0x1c8c23483f5139e 0xf6438b832905ea 0x151c2a688bd0db6) (w 0x94c21684ab107e 0x12ac41f8b730196 0xfd407d883e87eb 0x5ea07dc42d09ae))) (q (q (w 0x15fc0c1875f1756 0x195c2ee866b04d2 0x1af419484310cc2 0x15ac44f874d053e) (w 0x10cc03e85f103fa 0x1f453e854d09ae 0x3ec08481210e2a 0x94427a842d07ea)) (q (w 0x4860e1883a81f7 0x247a134c4330955 0x2cc21fac83f013e 0x3ec09083f50212) (w 0x70c5ae883a81f7 0x23f444d442d96ba 0x32ac0e144318c4e 0x109445785e088d3)))) (q (q (q (w 0x7241738155056a 0x112c2ad8559068e 0x19e405680af089a 0x184443185a5103a) (w 0xa3c2b58b190c2a 0x2141b240af8196 0x183c2d285cd015a 0xca444e83c10c2a)) (q (w 0x3dc01688f6810b 0x1d6416580af0cd2 0x264042875d0a7e 0x1bf414f86bd123e) (w 0xef464786df0e92 0x1d34147842d113e 0x1d5c41d854d1942 0x2b606580fb08d2))) (q (q (w 0x2be41d85f11411 0xdcc59380510df5 0x1dc650874d113a 0x1dc05789eb0eba) (w 0x32843a6828f015a 0x11a43ab883b191e 0x3ec06583bd085a 0x24a056c5f300a3)) (q (w 0x2be41f825303c2 0xca421882cb14a9 0x32c4f18717051e 0x1b6c1ec883f0e42) (w 0x2bc07d805104a6 0x14428e805101f6 0x556028851c815f 0x216065828f0109)))))))) (q (q (q (q (q (q (q (w 0x5540428ca10e2d 0x1ae406680af0132 0x1b6c45e83d9015a 0x94c39080930a9a) (w 0x24a042c05101f6 0x214129805107ea 0x3945b8870880a3 0xe2c43f408581c2)) (q (w 0x15cc19e832a815b 0xd5c50288bb0d1e 0x1441de81630f9a 0xc8c34740af8fe6) (w 0x2c62072c05107aa 0x1a404c88271362 0xbe401680c7018a 0x18a42148445051e))) (q (q (w 0x2bc3ce80e50bce 0xb2c20083070616 0x17dc1de87cd0ee6 0x190c34186130d0e) (w 0x1fcc0b180510d12 0x1ebc02887f2815f 0x3963ae85490a7a 0x15ba07dc5490f5d)) (q (w 0x21443f8415581ca 0xc1445141c98da6 0x71c0a68345056a 0x2ebc229867f101e) (w 0x3943b9870d0886 0x85406d840f00ba 0x1d720f0c6d30716 0x242426842e78a92)))) (q (q (q (w 0x14e43f943239816 0xf4429e87f28657 0x6f40f443478eba 0x17a43ee858f01fe) (w 0x60c0c28187131a 0xe141c485cb060a 0x182438f84430fe2 0x1dcc38681e10ce2)) (q (w 0x81419987eb0f9a 0x1b4c06d80e50e4e 0x8ec27d41bd80ba 0x1fcc24e89f90aea) (w 0x60c0c3801309a2 0x110c3f88373070a 0x1c345d786710e3e 0xccc3f5840f0f9a))) (q (q (w 0x36c0728727040a 0x1ebc1a381bd00ba 0x22a0dec2e70da6 0x11d415b84f700c6) (w 0x2b4291859d1316 0x1fc4516885d042a 0x614258898d0fe6 0x3943e6870d0306)) (q (w 0x111426087af0e4e 0x221c312859f0bba 0x105c30f88050c3a 0x1fca031c0db00ba) (w 0x211c24e84eb0aaa 0x1fc423989e916ce 0x18c13381fd042a 0x189430e85dd110e))))) (q (q (q (q (w 0x36c02e80e5082e 0x18c1e8832a80c7 0x29c461140638f5e 0x26443f8847302c2) (w 0x18242f588050fe6 0x10cc0aa899f0bba 0x36c02e80e500c6 0x245419140638f5e)) (q (w 0x8641e4408b9816 0x302c086808b015b 0x17543f989910fe2 0x182415e85eb100a) (w 0x36c02e80e500c6 0x215c34e40638f5e 0x163c045c1490eba 0xf3c43a831b0bd2))) (q (q (w 0x7f4108820d079a 0xccc40f86710d12 0x1dcc38680630fd6 0x17439380e50f9a) (w 0xcba031c7af01b6 0x21d42ea83150116 0x1a2415e81fd041a 0x1dcc3868333103e)) (q (w 0x17439380e50f9a 0xe2c1c4838501b6 0x30e43bc89bc8117 0x58465a875c83c3) (w 0x83c0f082191846 0x1e743f8808b0fd6 0x18c1b98b390716 0x1d0c17386d3081e)))) (q (q (q (w 0x215c0b54063837a 0x1c9c07281490eba 0x19c41e689a08117 0x15a20dec30511b2) (w 0x21d439381850116 0x22e02e80e50d12 0x7860c3821108a5 0x19c41ed83dd048d)) (q (w 0xc5c18e88d90bce 0x1d0c045858f01ce 0x1c7c2b481fd041a 0x1f343b9870d0092) (w 0x62c06d805d01ca 0x18c36987270d5e 0x8a42ee81548117 0x22c10880db0d5e))) (q (q (w 0x17439386d300c6 0x17407282bc80c7 0x17407282670baa 0x255c3df408b9246) (w 0xda4045818300c6 0x8dc0978b9c80c7 0x248c072856902d6 0x1c9c02e81550b2e)) (q (w 0x7f43ae81f501ee 0x22e36982050e86 0x6343f5898d12a1 0x1d0c3f8808b0306) (w 0x1b4c3938205042a 0x174393892300c6 0x243c3a1406381ca 0x110c2d1814e8117)))))) (q (q (q (q (q (w 0x53e1f186830f0e 0x1d72031c93b00c5 0x257c2df41558a7a 0x174034806301ca) (w 0x1c403f879d1672 0x2f3c357416b881e 0x28c0b587890622 0x2e7c55c416b80c6)) (q (w 0x21ec3a141f588e6 0x394038807d0da6 0x8d411b853d02c6 0x15c0b587bf1246) (w 0x2e0c46f416380aa 0x1f9407281cb093a 0x1545e7805d0f12 0x151c2a487af025e))) (q (q (w 0x2a5c0b1806302ea 0x18c01d8a9682c7 0x82c0f6416382c6 0x83625d874282d7) (w 0x8460bf84510605 0x48a114c38106c5 0x87c0fb412381d2 0x27e41038442856f)) (q (w 0xc8e54e80d285cf 0x1c7c369812d012d 0x73c0ed81f70e86 0x67c61185330a6a) (w 0x7f403181a1033a 0x1743ae816308a6 0x25e1b9892301ca 0xd0424f85470fc9)))) (q (q (q (w 0x1f343b987eb062a 0xaf43f9875d0cf2 0x104415980e500ba 0x13ac24e8574825b) (w 0x7f404b853309a2 0x248c072805d08a6 0x1454096841106e6 0xc8c3a140978fe6)) (q (w 0x18c04b87f10c5a 0x1d740b1845303fa 0x25e49180e500ba 0x1d7404b85eb01f5) (w 0x14f449180e50fe6 0xbdc49940978eba 0x19c207dc2c5050a 0xc5c07383df0682))) (q (q (w 0x6ec3578191063a 0x5ec0bf85c30072 0x1dcc38680f7022a 0xaf433c89230f9a) (w 0x5543f980e500ba 0x134424e83c70a2a 0x45604b818300c6 0x18c408a895f0895)) (q (w 0x1f74072805d0c12 0x18c269845f131a 0x18a08ac0970306 0x12443f2412d806a) (w 0x4b40be812f1516 0x174344864301f6 0x18c268849d01ca 0x45460680970306))))) (q (q (q (q (w 0x3dc01a817e81f7 0x45460680fb0896 0x263426987dd08be 0x39402e86090c62) (w 0x3ee03180970306 0x19c208ac10914f9 0x39c1ef85e70706 0xe9c0c8831d062e)) (q (w 0x6ee15e85d51456 0x1d720e7c10901a5 0x262c0f686f50dca 0x3dc0e78743040e) (w 0x18242e5812d02fe 0xaf42ea80630306 0x3ec3f881bb0d5e 0x17404b81550fe6))) (q (q (w 0x1dcc3e680e51246 0x18ac3f240fb8e1a 0xb140978491025b 0x1abc01c830102fa) (w 0xc3c18f84c70f12 0x25c0c180fb0fd6 0x174344864300c6 0x1ec369403981ca)) (q (w 0x18c10382150e86 0xe6461c407b83fa 0x1efc0fe807b0fe2 0x39402e84530072) (w 0x25e0c1879d1246 0x8fc03d830b122d 0x114c24f864d0476 0x1c343f282bd0ad2)))) (q (q (q (w 0x151c222892301ca 0x1fcc3f581830f12 0x1e7404b875d00ba 0xe64506845a80f7) (w 0xa8c4508c7502ee 0x1efc3ae816300f6 0x25c3ce80630072 0xa8c22e830280f7)) (q (w 0x107c1cc8a0c81f7 0x106463b80c682c7 0x115c150817707de 0x10cc07d816308aa) (w 0x1f3c04b807b0a72 0x1e7403180390f7e 0x31dc5b28b8280f7 0x1e2415083ef129a))) (q (q (w 0x10cc3e789df08aa 0x1efc29c87eb0f3a 0x2c6a04bc0630072 0x25343c440fb8732) (w 0x1f3c52083ef0fd6 0x1ec29e812301f6 0x1e7404b80630a72 0x3ec14c80390f7e)) (q (w 0x1e7429e80970246 0x18c01c87bf0a72 0x99420c409780f6 0x1f3c01c87bf00f6) (w 0x22ac49440fb812e 0x1efc3e7809701f6 0x25e03d879d0072 0x203c0fe820b0419))))))) (q (q (q (q (q (q (w 0x1b4c26987f108be 0x3941b9839b0732 0xe43df805d00f6 0x1efc20c80630f3a) (w 0xe43df88e30072 0x193c472407b80f6 0x1f94340888711f6 0x3943e783cb0c56)) (q (w 0x1fcc3ce80390f7e 0x1ec3f5809700ba 0x3ec01c894a81f7 0x20b4057878881f7) (w 0x1fac04b84330fca 0x1e7407d839900f6 0x1ebc2a380390f7e 0x72203dc75d0a92))) (q (q (w 0xe43df8207040a 0x1b449d86d2812f 0x3dc2b785cf03da 0x25c02e807b01ca) (w 0x5fc01d8ade815f 0x1ec1ab8063015e 0x1262057c62b0866 0x2bc3a181091072)) (q (w 0x10cc03d835700c6 0x25c04540638c56 0x248c072845303fa 0x18e02e80630306) (w 0x1f3c1f78a3711e9 0x1b4a03dc0390f7e 0x1f3c1b983a50a52 0xe43df892301ca)))) (q (q (q (w 0x1fc41ad86d28117 0x3943e7892b074a 0x18c3ee80390f7e 0xe449a406386e6) (w 0x22c13b807a812f 0x3943f882bd0ad2 0x2d5c0c1805d1246 0x1ec2b4408b812e)) (q (w 0x2d5c0c1808b0752 0x25c02e892301ca 0x4b2045c0390f7e 0x9dc33c807b11f6) (w 0x22c3f58063057a 0x17407280970796 0x1efc20f81550fe6 0x1cc49740398072))) (q (q (w 0x160c32240638286 0x340a884c5095e 0x2d1c0b888130036 0x1a2440e856f0b2e) (w 0x1ce21285ef05be 0x1ee05580a90ac9 0x1b5429c8c910f89 0x25e29f80388117)) (q (w 0xb5441586cd0116 0xe64365892906e6 0x24c2045c6c10196 0x270437140a98d96) (w 0xe643658929072e 0x3dc0fc8a188157 0x1b5414281031182 0xbf40fe86cd0732))))) (q (q (q (q (w 0x2a405586d1104a 0x1b5c2b88689103a 0x1b0406583730a6e 0x2a61cc86d50d9a) (w 0x13bc40e895d052d 0x15e423087c50d12 0xb6c1b983570d92 0x1b5436580cb1252)) (q (w 0x22ba055c0390732 0x155c24781c10292 0x19ac33c86430a3e 0x1a9c15e86890676) (w 0x13b42b886730ba2 0x27c437186d7093a 0xb6c36586bf0d6e 0x2be36684250daa))) (q (q (w 0x109405780ab0da1 0xdcc36680a90072 0x32c4948399072e 0x20aa054c6cf0d96) (w 0x24a436080a91162 0x1ccc3f140a98d96 0x2ac04586d08157 0x1b0405482d51056)) (q (w 0x22e36589290732 0x1af2054c1810839 0x14436240ab8a8e 0x1af429e85490dae) (w 0x39645486d6815f 0x3ee1cb86cb1151 0xa1463b8ac11759 0x19ac28f845f08aa)))) (q (q (q (w 0x13b42b882cb057a 0xe421986d70d8a 0xdcc2a1853d0a92 0x1b3c17a83990daa) (w 0x40e057808b0156 0x1af2091c5410071 0x150405441038206 0x392054c08b05ea)) (q (w 0xdcc05787c509da 0x1b5436886cb072e 0x1b3405480390732 0xb2c2fe40a98206) (w 0x1b14344849d084a 0x152405786e30072 0x15c436786cd0a86 0x22c1cb86d50dae))) (q (q (w 0x2ac35e80a90206 0x22e20f839901f6 0x1002054c1990d21 0x17434040ab884a) (w 0xf341e7888e815f 0x3ee502867681cb 0x1b1c1948cb30071 0xd8207dc0fb0d86)) (q (w 0x1a43418687082a 0x2c3c50280c30d86 0x3ec04e858116ba 0x1b1207dc6c70cee) (w 0x54c33b80fb141e 0x1b342198c588207 0x1b3c24585410b7e 0x1a436086bb0d72)))))) (q (q (q (q (q (w 0x1b0c58784150a8a 0xb40818bcf0b02 0x30c0a98b5d0b0a 0x1b1433b86c70142) (w 0x3ee33b8a0501f6 0x40e42c837d1615 0xe2096c8510d79 0x14dc01c41518a86)) (q (w 0x58e29e875482ab 0x420bbcc1d08ad 0x5f61b98399123a 0x1a9a0ddc0a310b5) (w 0x190c246868f0a9e 0x17416580510d12 0xa4c41485e28393 0x17bc09a8acb0b72))) (q (q (w 0x17430486310596 0xf2c45387c0839f 0x73c00e8b190176 0x72419483270f3e) (w 0x1fb424e84a5094e 0x184c32180ab091a 0xb2c34186890bde 0x10943fa87b100a2)) (q (w 0x151c3f3853d0a92 0x1dd43ef85430072 0x6ec3c581670fa2 0xab414d40bb80ba) (w 0x1dd4000801905f2 0x63d882cb0fa2 0xc340168b970d61 0x16e42f1828b05f2)))) (q (q (q (w 0x1fb400081351596 0x1f443ba8401094a 0x52c34185f702ce 0x190c5b882cb091a) (w 0x602e87b10d12 0x2e24125824916d5 0x4d602e82370ab2 0x1fb424e881509a1)) (q (w 0xf444a187c083b7 0x1ec43cf87d31712 0x28f40ed87da83f3 0xaf433c87d303f2) (w 0x4d411a81b500ba 0x14f43fa800109b2 0x1e2c24384330252 0xaf433c84d70376))) (q (q (w 0x11143d88329064e 0x2ea000c05d0176 0x1d140db807d110a 0xc4c601412984a2) (w 0x1f9c2a487b10396 0x5d4097878b00ba 0x1ac42a3803b0252 0x258c5c44135806a)) (q (w 0x1f0429e87f514b6 0x1a3c18983110fda 0xe42a487b10002 0x1f4c09a80bb0a86) (w 0x1e2c05181290fce 0xd435885470076 0x1443b0400180ba 0x4a602e84588177))))) (q (q (q (q (w 0x17419484ed0d4d 0xf5c25487da826b 0x6745bb417580ba 0x6ee53f8534836f) (w 0x14320edc5050071 0x135c28741f989ae 0x92626b8432841b 0x99a145c4e50071)) (q (w 0x174130426780ba 0xa4e02e852284c3 0x148214bc05d0a49 0x135c19b429b80ba) (w 0xaf602e84c88543 0x152a16fc05d0aad 0x140c01c42f789ae 0x6e60dc80388617))) (q (q (w 0x242a131c05d04c5 0x135c4ac430d89ae 0xc9e02e86708647 0x19fa195c05d0cf5) (w 0x174304432f80ba 0xcde02e86828667 0x1a3a1a3c05d0d11 0x282401c435b80ba)) (q (w 0xda626b8a6c86c7 0xa1a1a0c05d0681 0x1c7401c428780ba 0xe2626b8480870b) (w 0x1c021c5c4d71501 0x17434543a989ae 0xf2602e86a68783 0xe21e6c4d71701)))) (q (q (q (w 0x1745d643cf8a02 0xf6e02e881287af 0xb221eec05d1869 0x17430042c980ba) (w 0xfd602e8a1087bf 0x20ca200c05d18c5 0x174407441189ae 0x10a602e8488882f)) (q (w 0xe2024c05d0091 0x17419041818302 0x10b602e863a8643 0xbea218c05d1015) (w 0x135c1a842fb80ba 0x7ce26b81f286a3 0x2002033c4d700cd 0x1742e4443380ba))) (q (q (w 0x114e02e85ee88a3 0x133a0e5c05d0395 0x1742df445980ba 0x1176435803888b7) (w 0x1e42234c4d70a21 0x201a240c4d700ba 0x1741aa448980ba 0x126602e880886ab)) (q (w 0xf4a0d9c1b30071 0x17446e43d380ba 0x110e02e8442894b 0x24120b9c05d02e5) (w 0x1740e244a780ba 0x2060408038838b 0x9a20f0c05d03c1 0x174245426989ae))))))))) (q (q (q (q (q (q (q (q (w 0x10d626b84348917 0xcfa0dec05d0379 0x1740a7433f80ba 0x112626b8448829f) (w 0x802254cb5f0071 0x174173420180ba 0x1ce02e807285cf 0xe202ec05d0a31)) (q (w 0x1fdc2bb4039988e 0xdc04e88c28957 0x2c42257c0c70186 0x1d1a25dcaf300a2) (w 0x1fa2262c73500a2 0xfa2264c7ab00a2 0x81422143e9840e 0x135e50c84e8899f))) (q (q (w 0x2f42224c1090891 0x1e1426cc347084a 0x123a272c0cb0f06 0xd1c32181cb0caa) (w 0x56c24b81428397 0x19042e6807489f7 0x14424887e10f42 0xdec3d845018596)) (q (w 0x117c4df83230f46 0x18c441e844706e6 0x109424786410b9a 0x14043c787a9051e) (w 0x28d413e849d0396 0x14f411988e10bf2 0x56c24b812f09f6 0x72c2a481428397)))) (q (q (q (w 0x125c272815b092e 0x26ca0e5c49d025e 0x17ac1b9848f83e6 0xff415387bb07da) (w 0x85414d43fd8f56 0x1eec45688af0116 0x1ab41ea823f0476 0x13b42e882df07a2)) (q (w 0x1dbc24e83fd0fce 0x1eac3f487d90e12 0x191c33c8333100a 0xa6e2a4853d0992) (w 0x22c20c837302e5 0xf4435687bb115a 0x1fa426484ed0ba2 0xb7e2a487ab0a7a))) (q (q (w 0xdcc2f583a107d9 0x1f9c15387bb091e 0x127414d873f05be 0x132425e84bf0462) (w 0x72c2a487ab0fd2 0x238416d827d04ee 0xa6e24b815b0a7a 0x1f9c27582230a65)) (q (w 0x1eec628837b0aea 0xa1c1b989bf166e 0x1fa43d5829b0f32 0x14f42a488e10992) (w 0x4bc272815b0882 0x125c0e587d9093a 0x72e24b81cb0eb2 0x88e084866d0891))))) (q (q (q (q (w 0x115a14dcb9f08ad 0x1c6216fcb4d0996 0xf56395806b00a2 0x456f84e1052d) (w 0x14c02680c902f2 0x8c41138a1903ba 0x2b52026c233045e 0x201402685f912c2)) (q (w 0x7d413e81f90666 0x170c22f82310446 0x9240a0829b08ee 0x14f447084bd0396) (w 0x70c0ad84970286 0x50c0a082310446 0x1360ad84970396 0x2d2a029c0bb0e9d))) (q (q (w 0x13624b804d02a2 0x2ee22e842f0365 0x25ca0a1c6470ba9 0x56c24b88e105d6) (w 0xf043ab41b3809a 0x25c40d941c38eb2 0x5ea0adc15b092e 0x14e429e81f100c6)) (q (w 0x6ce23782bc80c7 0x72e29d853d0e9d 0x1d643ab8c5f0e59 0x7c61e5832683bb) (w 0xc9a0fac6330eb5 0xc9a0fcc75115c6 0x28643394223819e 0xec2113c7450e8e)))) (q (q (q (w 0x88c39b422f87e6 0xf2c1d083990d76 0x7c2111c6dd06e6 0x1cec289873706e6) (w 0x1cec289873701aa 0x8c6067878683e3 0x7c43a382410ffd 0x1b741e582230e8a)) (q (w 0x13d41b9832683e3 0xf8c29e87468447 0x214a111c6dd0446 0x88c06786bb0146) (w 0x13d40f88a4b0dba 0x3543c340cf8e5a 0x88e56686ba83e3 0x29e2119c53d0e59))) (q (q (w 0x1a1c48e87350e76 0x441b984f5066e 0x8c4111429b819e 0x247439a829b0e6e) (w 0xcdc34386dd06e6 0x33c00882330e8e 0x7c439b422389ea 0x7c63a386dd06e6)) (q (w 0x1cd41ec89eb0859 0x1a40f8892b135a 0x1d1c36e873b0446 0x13d406780110466) (w 0x1b741208bf083e3 0x7c43a286470cf2 0x88e27a82330e8e 0x8c639685490e69)))))) (q (q (q (q (q (w 0x1e1c1f1807b085a 0x191c33c86dd06e6 0x4427a82330e8e 0x33e0f88745019e) (w 0x33e06782230e6d 0x7c6067873b1579 0x2474111c5cd0665 0xfdc5f682268537)) (q (w 0xdcc39d81f1083a 0x8320f8c0cf09ea 0x33436e420d86a6 0x1aec06d873707ee) (w 0x3544378736844f 0xe8611383538e76 0x89c1d08bcd0db9 0x2f341a986dc844f))) (q (q (w 0x89c06d8a4a86a7 0x982113c3530d76 0x191c02585d50306 0x1cec27a808f05e2) (w 0x1d1c120841f03fa 0x1a5c11380cd0d76 0x1b7406a873701a2 0x23457280c28097)) (q (w 0x1aec06a8737083e 0x242046c6dd019a 0x33435d8071158a 0x2f34046804b0dba) (w 0x7c40a8872c8097 0x36c39b408d883e 0x12e02586bb011a 0xb92047c1f1083d)))) (q (q (q (w 0x78c26f409188e6 0x1d7c602832e83c7 0x10b41b3422784a2 0x2cc1e580990902) (w 0x5740af88c30ace 0x4425c84d10346 0x89e20f82268167 0xb9646181a309a1)) (q (w 0x246437b42f195ea 0x107c25c82f086a7 0x1e0a178c22709d6 0x1ea445c84e706b6) (w 0xb430c890d0fb2 0x159c1e580b1018a 0x6740ae88c30126 0x291c05981830346))) (q (q (w 0x89c27582f109a2 0x77c00884b9083e 0x159a058c2510a76 0x2bd412682bf0ac2) (w 0x2ce077830d0972 0x8bc14182bf0ac1 0xc3420680f10696 0x14e425c80ef0162)) (q (w 0xb430c40b18a7a 0x2c60588154844f 0x8be05880f115e1 0x9361fc8a47147d) (w 0x9342b3820d0179 0x57c46185390166 0x55407880ef0346 0x314c1178b750972))))) (q (q (q (q (w 0x81c1a940b18162 0x12c40a281650046 0x206425c81a312ce 0x2da011c0b111f2) (w 0x19404e8027012a 0x7f407880231186 0x23e403880b111f2 0x3c447c886f0162)) (q (w 0x1d42011cc530162 0xb92013c6df01aa 0x11f414840658972 0x1a6204ac4b90772) (w 0x19404a853d01ba 0x192c29e87510046 0x25d2011c0f10046 0x1960748af7033a))) (q (q (w 0x67422f81dd0125 0xccc26884cd0c62 0x14f429c824900ca 0x12e40aa825103be) (w 0x256194835480cb 0x2dd40c1862d0ebd 0x8e03280230a7a 0x1963af8c0503f1)) (q (w 0x198c31e84ad09fd 0x7fc10185a90b1e 0x2ce0c38ab28163 0x217a05bc18315ed) (w 0x1b0205ec53d07ee 0x13bc1df86b7058e 0x184c037806d086e 0xcdc14d8417065e)))) (q (q (q (w 0x94401580370652 0xdcc28a8c8b0556 0x3343764145883e 0xb040a2415f8d96) (w 0x107c5a78a1906a6 0x15740af818f1282 0x264216414583be 0x1b6c061825302cb)) (q (w 0x247a0d1c03500fa 0x68c0668c1702ca 0x514025802b006a 0x250420f82c10aba) (w 0xedc20f8929031e 0xfac1f9815f07de 0xae05e83cb1282 0x1cdc05ec5eb0461))) (q (q (w 0x516025837303e2 0x22944dc832507c9 0x55c39787390e7a 0xc243a085390492) (w 0x29c1b982f5061e 0xb840f88737019e 0x1cec1c9801114d2 0x7f461f415f8e8e)) (q (w 0x5dc53282671486 0x58423982490306 0x191c2ea8539131a 0x59602581450e8e) (w 0x14ec0e58c1f13e5 0x1cd4427869482ef 0xc7c34b81770a8a 0xe4c00881650e82))))))) (q (q (q (q (q (q (w 0x57c39887470e76 0xc9c19985cd028a 0x12c1b981f10e6e 0x1cec1de82d882cb) (w 0xc941a283c882ef 0xf9415a81d28347 0x14e40bb89550346 0x57c39881650e7a)) (q (w 0xe4c00881450e8e 0x29c39d872f0e72 0x12c19382e1019e 0x17340f8873706e6) (w 0xa220a2c3330c62 0x8cc3a3415f8652 0x5de5e680ce82cb 0x5140bb8a050769))) (q (q (w 0x51627a81f1019e 0xdcc02580bd02c9 0x2f640681f10e6e 0x3020b2ca05019d) (w 0x33c0b283b30686 0x9f413b81f10e6e 0x2f605e8167028a 0x273a067c3490541)) (q (w 0x13120a2c27b087e 0x82c339416584aa 0x1b414d87b30f62 0x19cc0f2835482ef) (w 0x1b54194829b09da 0x72e35d86c50dae 0xcca0e9c221144d 0x10f40a241f18cb6)))) (q (q (q (w 0x83641086a2828b 0x30e44e881d501e9 0x101a0cfc19f033a 0xd342ed41d58652) (w 0x8c65ff87c0845f 0xcda119c20704c5 0x1f408a424d851a 0x9562a38248822b)) (q (w 0x98213dc87915be 0x6d411a41438286 0x14aa0dac1790146 0x1a403881ed0536) (w 0x2441b980cf00c2 0xccc2e5856d0a66 0x75c00880f70146 0x7640e685490976))) (q (q (w 0x206408e406183a2 0xccc40287ff07b2 0x1acc06882328123 0x146a067c7470df2) (w 0x33c27680911032 0xccc16788050bba 0x18400084bb0022 0x6d411b84830a92)) (q (w 0x414084814501ea 0x14f443c803504f6 0x55c4934061961a 0x15241ea40918576) (w 0xbca067c53d00c2 0x221c057410587b2 0xa6c3d3411d91f6 0x6d624f84d8828b))))) (q (q (q (q (w 0x1f5a0e6c5490ea9 0x7343d380510a7a 0x1dfc3c040518eaa 0xca429e88910392) (w 0x1f1c2c58bb5084a 0x3cc2a385f91096 0x1e9c21f80f101da 0x5120e4c43d02a2)) (q (w 0xc8c1b9894f00d2 0x97c09a81a90fa6 0x10fc1408bb5084a 0xccc32d87a71122) (w 0x3b407980f10b16 0x276c214414582a2 0x1a541b98bbd079a 0x10fc21e8455050a))) (q (q (w 0x3cc07880ed1122 0x2bc2e681450652 0x1e9c02881c90666 0x3b407980f10b16) (w 0x151c3e3414582a2 0xc8a0a2c1450393 0xa0413f87d30722 0xf6412087ff087e)) (q (w 0x5140418abf0dda 0x3c407980ed1122 0x14f402881510f4e 0x231c62641458eaa) (w 0x3c407680f303fa 0x4fc1d68bbc839b 0x7460a88754827f 0x1f1c33989b10851)))) (q (q (q (w 0x14f42a38891079a 0x1f4c05781cd0eaa 0xca40288145027e 0x3cc078858b03a2) (w 0x1d5209fc7a701da 0x1d542a4813f0bf2 0x4fc55a87b6827f 0x1e9a0a2c5c10f96)) (q (w 0x58c44883d10a92 0x3c43aa813f0f6e 0x7220e6c0ed01e6 0x58c4488241023a) (w 0x3c407980ed0dda 0x1d542e087cb00a2 0x2f2c63c4051839a 0x1f2c3aa814500a2))) (q (q (w 0x14609f87b70b82 0x2202076cc930fe9 0x250a078c5d7063e 0x2ff439b40f380a2) (w 0x5940e581770096 0x4fe0288282823b 0xfba0a2c05110dd 0x1441ca416380a2)) (q (w 0x72602888b482cb 0x24aa0e5c0511251 0x1441d241cd80a2 0x75e0288a0a83a3) (w 0xda207ac05101e9 0x1441c941d980a2 0x9ee028864a84c3 0x294a13ec05114d1)))))) (q (q (q (q (q (w 0x1441fc427f80a2 0xa0e02885ec8503 0x2fb2144c05116a5 0x1445ec428d80a2) (w 0xa8602887d48523 0x492155c0510815 0x14449b412580a2 0xb060288b7c8577)) (q (w 0x120a16cc05105b1 0x14413242e580a2 0xbc60288c5c84cb 0x17ea179c0511195) (w 0x14412e430d80a2 0xb8e02882e284bb 0x258a192c0510d3d 0x1441d5434380a2))) (q (q (w 0xd2e02883f0868b 0x2bc21a6c05117d1 0x1440fd435380a2 0xd560288b4e83f7) (w 0x5aa028c051033d 0x9c4522416b80da 0x13b41e4419f84de 0x5921b3c26f04e2)) (q (w 0xa6441584d105d6 0x4bc5ee82f882cb 0x9ac19b84530bee 0x1dd21b4c27104da) (w 0x10424e862d13d2 0x17dc31f82f90f2e 0x9b41358337015e 0x68434d8251090e)))) (q (q (q (w 0xda612883690306 0x27a43ba82071461 0x1e5c0168169093a 0x17dc2e7863f05f2) (w 0x215416780af08a6 0x121c138826d04d6 0xda40ef809304a2 0x98414c41698ec6)) (q (w 0x33a1c8c65f06d3 0x5a41ab803b127e 0xa5a1c9c16702a2 0x1dd4103819f11e2) (w 0x277c411837308be 0x1ddc1c987650532 0x54412481690a7a 0xdec3b4419f890e))) (q (q (w 0xdcc4e8841f0eea 0x13ac553876506be 0x24c42a83c90d0e 0x9ac0a88249033e) (w 0x121c0ef826f04e2 0x24e3a4816904a2 0x1dbc0b4c5470e91 0x9ac12640938126)) (q (w 0xe4e3b2819f84de 0xccc1a386310585 0x944138826d04d6 0x5a43b780930eda) (w 0x182c29e87768127 0x90a161c3470c86 0x21c35f42438292 0x151c161876e810f))))) (q (q (q (q (w 0x24c3b8827104da 0x7c4271409384a2 0x24e04987488587 0x9bc135822306bd) (w 0x17d412983468447 0x20604b8080872b 0x1cba1d0c1510e91 0x1afa1d2c09316ba)) (q (w 0x1cbc3a4837d0232 0x124c3b741198126 0x190c5e0812f027a 0xc4430187710d36) (w 0x1d9408c835f061e 0x94c3a4871316e6 0x9c4136826b0196 0x466049872f04de))) (q (q (w 0x9c4161413d8446 0x6a4111c3a104de 0x1afc03b82b70587 0x4f41bd837d0eea) (w 0x4f6049872f0232 0xade3b481190585 0xb0e3bb853d0e91 0x7dc0fe84430482)) (q (w 0x4f43b28083056e 0xe9437080d50232 0x4663b480930e5e 0x9b4135839505f1) (w 0x1a40418392827b 0x94c09e802d018e 0x46209ec0930e5e 0x1a1c1af8373083e)))) (q (q (q (w 0x9ac1378253066e 0x105c0df8834856f 0x88c1e484e90c66 0xe6c3ba86bf042a) (w 0x1d9414c83730732 0x9c409e8763056e 0xe84139826f0dfe 0x4f622282530232)) (q (w 0x1dd210ac3530231 0x8543bb836712a6 0x85608c82530742 0x1c4c12983670585) (w 0xcd404342b78742 0x67c34384eb06be 0xadc3ba83370792 0x464137827104d6))) (q (q (w 0x4f4049872f04a6 0xe8438982150eca 0x4f6155882a810f 0x18c42268083106d) (w 0x9ac11183330352 0x21c3b6825304e2 0x67e049872f0e26 0x145c22f852f0ee9)) (q (w 0x18c41af87f906e6 0xf24199868709d6 0x9bc138826b066e 0x21c3b683a104a6) (w 0x21e0cf87650e26 0x145c1af83530ec9 0x1a1c31887770ff2 0xcdc1e4833306ce)))))))) (q (q (q (q (q (q (q (w 0x464137827104d6 0x20643a4419f8742 0x16c42e281ac842b 0x138c08b810109e2) (w 0x23bc22687f909ba 0xd7c30185ff103a 0x1d9410a86bf0702 0x1db40cf874916e6)) (q (w 0x9bc001827104d6 0x21c0b380930e5e 0x9a20cfc3a10eea 0x1cbc04383a102d2) (w 0x45439741698126 0x4560cf80870126 0x93a10ac3670741 0x2fd4031822b0522))) (q (q (w 0x6a42b388851746 0x7c426e84e309d6 0x4ac0b1899505be 0x1ddc29c8249143a) (w 0x4240b48115042a 0x9bc1388775033e 0x1cbc04381190742 0x45c08040638126)) (q (w 0x9c4135844d0ff2 0x21c0b380930006 0x2e8c10c81248007 0x16cc001876d0212) (w 0xbe40d6802d0b8e 0x17dc0d481bf0c62 0xcdc11183c90666 0x9bc138826d04d6)))) (q (q (q (w 0x21c1d080930e5e 0x25aa080c74900c6 0x1e5c08b85b50986 0x2074321844d0006) (w 0x9ac32c84dd0cba 0xe84139826f04e2 0x138c08b89648007 0x11343fc87970926)) (q (w 0x17fc40e864311de 0x9c4136826b0c06 0xe8413780050ed6 0x163b7808702ce) (w 0x17dc17c802d15a5 0x14bc22f84470c6a 0x21841af806906e6 0x151c00184eb000a))) (q (q (w 0x5a45b9876d0eca 0x9c4136826b0202 0x24c397851504de 0xe3b180630e92) (w 0x18fc1df854f0f2d 0x9b405783c90c1a 0xbd4065826f04e2 0x14f43bb85490ece)) (q (w 0xc1d087490a8e 0x1612a81508007 0x1fba031c50b027d 0x40c2f5832718de) (w 0x6f40f0858e810f 0x1082049c00304a6 0x1c3c3a841018752 0x289c41f8acf04f6))))) (q (q (q (q (w 0x3bc10c82888207 0x40e128872d0206 0x4561288c850e59 0x45e128887d0e59) (w 0x32841b98b271919 0x247c08b804f017e 0x2272027c2510e5a 0x13c0aa828f13b2)) (q (w 0x22143ab80d30ea2 0x26408b80bf00b6 0x1d3441f80cb123e 0x1d3c128872d1942) (w 0x13e3af811500a6 0x14e08a80530206 0x14c05fc21d17f1 0x13c41f82510e5a))) (q (q (w 0x48403e80c30146 0x1040218266809f 0xd1c2fa82cb05f2 0x10602782cf0bba) (w 0xefc1e2801711cd 0xdfc1bb82c707ae 0x10e02780030652 0xbe41e282e90c0d)) (q (w 0x14e00182c7071e 0x13c24483110419 0x40e02783368197 0x27ea08ac04f059d) (w 0x13c4c341178006 0x4860b3894e8233 0x11b2092c04f0c8d 0x13c19541638c7a)))) (q (q (q (w 0x13c44c841082d3 0xf040f38364833f 0x13c05741ad809e 0x6f602784ce815f) (w 0xc9a0f0c5490eb5 0x13c21641f1809e 0x16bc051875a841b 0x8dc4ad8170842b)) (q (w 0x13c16784430b2e 0x93e2fc875a8447 0x31942f5853d0fdd 0x1ef43ad81e10f5a) (w 0x13c10a824f10b2 0x13c07f816a849f 0x6f448f874084a3 0x8543688979185e))) (q (q (w 0x1b44066875b0146 0xa6a10ac6f3042a 0x1e6c03487ad13ae 0x93c10a8abf00fe) (w 0x54402781e10eb6 0xc9420e41e18eb6 0x5be027816e842b 0x5c20b6c04f02d9)) (q (w 0x13c1334171809e 0x7ae02781ea849f 0x98a0f6c04f03d9 0x13c0f44253809e) (w 0x7be02781ee83d3 0x23aa12ac04f0cdd 0x13c4c542638006 0x9a6027867284cf)))))) (q (q (q (q (q (w 0xcba135c04f0bd5 0x13c514426d809e 0x9c6027833284df 0xd6a139c04f068d) (w 0x13c500427b809e 0xaae00186228513 0x179a15bc0030b19 0xc2f442c38006)) (q (w 0xb7e0018586859f 0x2352174c0030681 0x13c33e4311809e 0xa1e0278286864f) (w 0x28b2035c04f00d5 0x13c515432b809e 0xcce02789fe865f 0xf2219ac04f0781))) (q (q (w 0x13c5e24337809e 0x13c00188e88683 0xd6e0278bb0868f 0xf9a1afc04f0ffd) (w 0x13c4084365809e 0xdde02783da86cf 0xf821bfc04f0809 0xc164438f8006)) (q (w 0x1e00180068593 0x13a21c9c04f082d 0x13c1d34395809e 0xe9602784508743) (w 0x13f213ac00304e9 0xc2d343a78006 0xeae02784528753 0x116a1d8c04f0f29)))) (q (q (q (w 0x13c1e943b3809e 0xede02784a4876b 0x5ca1dcc04f0885 0xc2534173809e) (w 0xf2602786328783 0x3621e6c04f0915 0x13c19f40d9809e 0x13c0a7433f8006)) (q (w 0x13c100414f8006 0x5d602781748403 0x1ce001804f00e5 0x73e001804f039d) (w 0x3921e9c0031879 0x13c09a40038006 0x4d602784aa81cb 0xb9a094c04f0251))) (q (q (w 0x13c26b42e7809e 0x8ce027823287ab 0xfa20dac04f0369 0x13c12643d7809e) (w 0xa6e027829a849b 0x13620fcc04f03f1 0x13c0e143d9809e 0x50e02781428387)) (q (w 0x5da032c04f00c9 0x13c0d14177809e 0x7d602781f48347 0x21a0b5c04f02d5) (w 0x13c04a4087809e 0x25608f8110809f 0x309a030c5f900c1 0x17741b282530332))))) (q (q (q (q (w 0xf8c1884111822a 0xc463438102823f 0x1aac2eb83350d51 0xf86084890687b7) (w 0xee21f2c2370771 0x136c21d43e783fa 0x1b40b981690206 0x136c0f541738416)) (q (w 0x26320f5c2070526 0x84c2c4405180a2 0xcbc1b28395047e 0x5ba109c1250baa) (w 0x103c07d432f8306 0xf7e1e883de87d3 0xb1a039c07307b1 0x53c1b242c786ea))) (q (q (w 0x12d4035414f8482 0x31a433286bc8483 0x60420e43eb8ebe 0x1be406c86f28303) (w 0xfbe468839281b3 0x521f8ca05004d 0x560228047024e 0x11642f809d0169)) (q (w 0x63a023c0d70d31 0xfc4502841f0736 0x35e5e0806a816b 0x33437b835f0df1) (w 0x10741e582c1113e 0x107c0c0839906a6 0x52045c5a10116 0x107c1cb81cb05da)))) (q (q (q (w 0x16840458037139a 0x5605a83f1128e 0x1aa045c44f0935 0x17e400a40b58342) (w 0x8042c88270802b 0x3545e686f0819b 0x1342093c40f07da 0xa140dd415b82b6)) (q (w 0x1640f6836b03fa 0x300408c405980d2 0x2c00683348303 0x7400f83aa8017) (w 0x760ce806a801b 0x1aa09cc13900d5 0x24743d8419d8bb2 0x1cd4143873c8377))) (q (q (w 0xc1416141cb8e62 0x17340f583608403 0x1d820f5c8050b96 0x7b2160c74f07be) (w 0x16b400142ed81ee 0x1a1c34a82ad02be 0xe92001c10303e2 0xa6c432415f80da)) (q (w 0x9c403685cd0537 0xb043a841cb8396 0xb06524806a855b 0x6ea1b0c3c700d5) (w 0x1d820ddc5cd03d6 0x1d3c64e836b84d6 0x38406f8170872f 0x1ee03d810482e3))))))) (q (q (q (w 0xd92082c18b02dd 0x11643c5439b8306 0x6a40f443a5861e 0xf1e317816e8757) (w 0x1d621eec3dd0fa1 0xa621efc7511856 0xd1435e413d827a 0x9a43b043458d32)) (q (w 0x157a1f6c75f0e06 0x32721f8c751193a 0x1d321f9c3730532 0xfde1b9837b0532) (w 0xaf621b84390579 0xd7a19dc33b0751 0x1d8436f889f07c6 0xade15b85ba8753))) (q (q (w 0xe9622c83a50fd9 0xc2416783830781 0x1a7438543e3860a 0x96c02e40df81be) (w 0x6340c48307067e 0x1d643ad8761093e 0x19343a9874b0ebe 0x39a02ec1250cf2)) (w 0x73c2390402 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1116995523670302840),(1,2332729674414680884921992781348896),(2,1859771),(3,153137782305406982),(5,517972787932028935),(6,58830448975883),(8,14362787926),(9,1139547611097399374),(10,1761313),(14,132503030833198),(17,139104395567159),(19,123157785837601),(21,1139532211961094177),(28,1121515066619011186),(32,3948013102775342137361),(33,470970902724739800220033610110804680785926),(34,8265132239205019254817),(35,102264245329945),(36,30789479956497),(37,12214255649),(38,15906488491),(39,522480784801194034),(40,1121528813870317743),(41,2121223767992764310939437550431490913023668970109857366022),(44,7261870236195257180351001994387494),(46,5111781310923889676399084816318497),(48,1040434330005241971),(49,1121531011081502901),(50,74961665939354409705373728),(51,36225803845735123880726898429572333683),(53,1425454),(57,2515303549404408793784615434502178),(58,103367400792108542871592982),(60,14429692057),(61,7708172341678216737237175869120541),(64,118211393020018),(66,1630431714076123171),(67,343044507239979076405511127419818387103776),(69,71335294376443485124878506),(70,15100985398),(71,123707272880182),(72,623997044324473768516387455091),(73,16617317566371967976878387134537662489),(74,132503366385831),(75,1925234),(77,85771571437601),(84,684626315781218328),(85,896306371617738378730550288463),(86,136901480063142),(87,416),(88,33801217365467661710479232388333880489371964375074),(89,3991996744684384869592982791661288652735299618),(90,132503030603822),(91,1121528814205984817),(92,9335043388333347782801),(93,9187564044872695849074),(94,119309226369078),(95,136901480013993),(96,10537345166),(101,41875225637054517871645300465569751072),(102,164715609238867092016240209018022726516770),(103,8523359635189950996526),(105,126456119107681),(107,132502560841774),(108,9298276037809067155484),(111,1360219032015683619),(113,203417369329699),(114,4612231017210795745367),(115,16617317549040808164815876629517844509),(118,9298276029016866521177),(120,69521499588920504027045927),(121,15101255837),(122,12081004712),(125,123155503128600),(128,9298280537015279353971),(129,428),(130,1360112928539418638),(136,9150404794864540024864),(138,432),(139,247614305093061503704348508170),(140,563003285842837578),(142,41875712459469586383053874963440918575),(143,37783211944464415287672861),(144,1035928531555762223),(145,1794162),(146,413),(147,128649974784033),(148,1441214007192518703),(149,127008761110697),(150,136904298676248),(154,11142617126028152455182),(155,1342130966025822218),(156,102815948431406),(158,1058472921126330575),(159,14228750536),(161,4026990640),(162,16980385945),(167,37782621648639761320222746),(168,1532018),(169,123155504037921),(170,2072690),(171,75264524642109967430238414),(172,103915594293390),(173,16174678187),(175,3800425643785434095641),(176,136905372786861),(177,15053047625036465766440),(178,8892371093253319426201),(180,30790016974870),(181,11437526309087280939033),(182,1360113478899417102),(183,1360113478899384334),(184,166029410197518),(185,4464630028179209642009),(186,563013732679770189),(187,623996741243946144036853047321),(190,846826250805483333048840445974),(192,20771337617174625257074402331877507099),(196,13577348635934796931113),(199,85772108693537),(202,139104395993295),(206,1121523314097201198),(207,76171477301746171789574232),(209,517967839459205205),(210,1085469776858718353),(214,6936868843000473018281953585455155),(215,34458075442046894512341026),(216,118209849516213),(217,61146921975065661993044060364001869858),(218,4612203994514123972650),(219,1085496714558021798),(220,12282388594),(221,1042420474522404676952757035030),(222,32989040082969),(225,8634112156672664846374),(226,36574286205931623916429337),(228,1013426478284079302),(229,569518312129322200471960215577),(230,136904298930380),(231,145657968881091017273216750488655281618954),(232,123709622419609),(233,9187316319954417287321),(234,103367400765086945107173401),(235,9298280541963685781725),(236,76171514199764863985320051),(237,136905640812658),(238,886435798775119776134854410287),(240,1966192),(241,111829918476946136319320103),(244,1396146674501828646),(245,127243907144467899847467030),(246,1396146674501730326),(247,1396146124410372118),(248,53332488683552),(249,569518312498392242719450267763),(250,1080966168908783648),(252,8265123232005696978976),(253,8892344074404670046384),(262,517964540790104090),(263,136905372663977),(264,8892262988718240293006),(265,117270416733627991049125920),(266,15101190286),(267,12282405017),(273,463043377573554475933295181838),(275,644071375254192175),(276,12618117929805699014681),(279,626472924403049035414726164632),(280,9298276029017134923869),(281,1441218405239021600),(288,132506923147310),(289,262473513724727971823355183114),(290,1080977172481187894),(291,307039355139001662269479469084),(292,15705333875),(294,47834259308566),(295,175925618933792),(296,93696215596118192817561625),(297,175925887434784),(298,68722698223645),(299,109412029908202684592807978),(302,1121528814138876129),(303,111829881547431942942285874),(304,136903762043084),(305,32342455257719094366240774),(306,9335137995815923720368),(307,1441220603993653277),(308,563016481593032760),(309,563003285842886688),(310,66528238829624),(311,37783396492986987569217565),(312,420),(313,424),(314,297135835857889432578000748568),(316,1121528813870080169),(317,481935743771099215),(318,136903761952921),(319,9187564045425740357849),(320,139103053611165),(321,121510599155912),(323,4243215057748501389391),(324,8892393559566422835232),(325,16443531378),(326,16711950493),(328,15100780697),(329,1693419988130136120),(331,1693419987324829752),(332,127008090284239),(333,846820508149536170096974290966),(334,131956429406394),(335,102265051611169),(336,1013428127551553686),(339,9187514500331140137160),(341,14942407690241203429452),(342,5111721883151140672952913604378646),(347,164379270135814),(349,123709890977992),(350,202317723639856),(352,1085462629361762350),(353,1824012830304206920),(355,16617317566374991582843641100199280646),(356,7707625169460437423101979533148232),(359,1837523629186318408),(360,32040223946947669726396426),(361,75264524637605818181296335),(363,9187564043226314096814),(364,75264266383184937822576844),(366,199018786078797),(367,216056316641286),(369,9187564045424532250829),(370,103916399558813),(371,1012672735531866478068896120864),(372,63140865398124028221031242144504447048),(374,1396207697464320022),(376,98967926169768),(377,75264524637605818181214408),(379,1135035763589070963),(380,1504245711217672206),(381,8486340043495864393742),(383,118209245290641),(389,136905641074802),(390,1085495068377948360),(392,343),(400,463901001343385614),(401,9298280537014675341427),(402,123709890879630),(403,616566985867709923647262523424),(405,14020966716625668972576),(406,846853145309220565352855535686),(407,1360184397399375886),(409,37783396492985339107278880),(410,517972787932479526),(411,63779392733266),(413,15053052125886710177871),(415,20771641885508445931559939152342745122),(416,91284894117780385517895718),(417,15101132957),(418,1013423728094281744),(419,50180385232885341968731617219062284294),(421,15101288601),(422,16711950555),(423,1013427026764472460),(424,9187491977383455948915),(425,16980386007),(426,16711950540),(428,13208413748962376736809),(429,8264979098123574673440),(431,563016481593065532),(432,136905372278830),(433,12349530226),(434,4026925088),(435,563003285909995552),(436,1121523315238363340),(437,9297996736012726501408),(443,26391433527334),(447,563013731606028348),(450,132505044328562),(452,623997044287575771271648575603),(453,1135041810500395123),(454,1121528812594921645),(455,15052993577442286829597),(456,1121528813870309583),(457,66527433523256),(458,3758489632),(459,623996741465771012958863499296),(461,11878760480),(463,1135039055814991951),(464,1441218403963764753),(466,871584749913088770774127009824),(467,15052993577442018517068),(468,9297996768450333007969),(469,1396214294534086694),(471,1035947225669820618),(472,28723617905),(473,48384350666774),(474,65894057930196371574030368),(475,1080959577744703520),(476,4026990624),(479,1558296054712647754),(480,1010265462141132823407404638240),(481,1121528812863414441),(482,1558295504352788506),(483,11142914386688873906190),(484,62126165450784),(486,32342566095827116572925966),(487,1139547610493157490),(489,309515236545922659105659748386),(490,1116992773346951200),(491,37783396492987537794793501),(492,517973337956999210),(493,579425458335449234233570484240),(494,206724829847640),(495,856725237610909689315068600346),(496,9187564043223428407471),(497,1010265462141227400649450840096),(498,12684034080),(499,12415631392),(500,83569393541144),(501,614074480144493365903556534304),(502,9298276008123998036056),(503,1085464275340427320),(504,871584749322829038142922383392),(505,9150625515233055555673),(506,34760565381070958293868591),(507,8523328109439380889689),(511,9298240005718076661856),(512,113648177709826069249294392),(515,12618009843415447429145),(516,34760011924705551143452694),(531,194620672491619),(533,1135033560404377661),(536,130872972157180921396854798),(537,96723215973965194959642656),(538,1666451723256750181),(556,12987052816778924843040),(564,9298280537012527595635),(568,13282196226605859799080),(570,277330306866150144393750085666),(578,9150666051479267508390),(588,96723363809133159824875552),(596,12282282098),(599,123159195074593),(618,129206509478086),(633,13892796561),(659,1139543212782157992),(661,981868287690743863),(686,14362001441),(687,12987070831177367224352),(688,132506856521949),(689,596757829582484924594896044208),(690,14020088512500852293692),(701,11806479219253095694365),(702,1135039612953886941),(706,14698127502),(708,14315123789751604543522),(711,15089887040847405711394),(713,14161477815),(714,2810167),(715,3547439),(716,1135020366264647741),(725,213862125977699),(731,3186987),(734,1441214007192444960),(741,3449143),(742,3449175),(743,3547447),(745,136355079839911),(747,8486322008206566809616),(750,3547457),(751,13208765035231608365154),(754,3318099),(763,3514703),(764,1761467),(770,8486322025807343861928),(773,13356005721448725102666),(777,3514715),(779,13318999609771288756258),(780,463901001410535438),(784,3514721),(790,66524144861216),(792,3449191),(795,11142297321521979711530),(799,3416427),(801,3481963),(808,1135039612953886923),(809,1035941725963935914),(813,3449203),(819,104579721136910600143331354),(826,15101173917),(834,16174678125),(835,3514711),(838,465522895143708307142464802077541291606022),(841,702640715096104976),(846,1360149213027319846),(897,136351925583929),(904,12215050326),(906,12349530278),(909,12282175630),(911,53330005327897),(921,1117025214175879373),(956,14497276083),(966,9298140911124588765262),(1021,15436734647),(1022,126458267287735),(1025,113813010899089),(1035,544997681010171936),(1036,1532057),(1037,8634112177563386011744),(1038,3481959),(1039,62126433886240),(1046,9150666051479267893455),(1047,36574286124867380379582496),(1048,1441214006924009504),(1050,277330306866150144393750110242),(1054,846820508149126327687409426454),(1056,118209782169742),(1057,1396182408629731366),(1058,13577348635934797389872),(1059,139104396075240),(1060,16980386011),(1061,1044962122311065775),(1062,15101141145),(1063,13892722759),(1064,16711950489),(1071,123157785804833),(1075,72543814282106352517783641),(1076,13356357008817132494946),(1078,102266662354989),(1080,12618009843414642122777),(1081,102264245985359),(1082,3481903),(1083,113262181089393),(1084,1695919),(1088,8486511180284925698087),(1089,136351925338169),(1092,1117015865104793657),(1093,113811198787734),(1094,113811266068650),(1097,1080966174814380079),(1098,1135028616763613340),(1099,1135030266030686301),(1103,138550948626493),(1113,123708951339183),(1115,1040432130981970062),(1119,1135035759427665981),(1121,123155772473377),(1122,118761685950647),(1124,1121528814138663081),(1126,132505715417264),(1127,1135030815786868892),(1129,833263249520951440),(1131,8486484158686758821927),(1133,1286294),(1137,132506252452016),(1142,102264178589712),(1147,1053944579131490446),(1148,136349642858551),(1150,10334953487),(1151,13893189807),(1152,13208332681418425950255),(1153,129207314800782),(1159,1507511),(1160,136905372786737),(1161,74962034905763282190721176),(1165,131951059410991),(1166,12618090910408166268950),(1167,1499290),(1168,1117015862554853409),(1171,9298280541962477576307),(1174,9298167905235635920957),(1175,136351858401432),(1180,1728662),(1182,12282282134),(1184,123155772538913),(1186,8265123242997524987979),(1188,1053968769125081187),(1192,15436538030),(1194,8634112154473641828406),(1195,16175079600),(1203,11745304721),(1210,75264524642109965081100456),(1213,119311374598343),(1220,1121520016703504534),(1222,136905372786864),(1227,1040449725517127830),(1231,1085494518957400233),(1233,126455716888743),(1240,15100256345),(1241,8486475169637500305608),(1243,1035945575932575944),(1245,1121523315305160857),(1247,130307229155533),(1251,1121523315976634537),(1253,1121523315976364201),(1255,8560329705974331457736),(1256,1121530463808970968),(1257,114852565094406983399596124),(1258,1121523315976560841),(1259,1843289),(1263,1044962122311327951),(1264,1121530461929537689),(1266,1843413),(1268,136905372827879),(1271,11806425144171730042905),(1273,1053962173465329862),(1275,136903627759817),(1276,15089999657227509891106),(1281,127000640020519),(1282,1761437),(1291,1121528814004191399),(1292,136351656902713),(1297,1035945575932559502),(1299,102266662387880),(1306,1261591),(1308,1639378441600868396),(1309,14905419600110645796898),(1319,12349530267),(1325,1135039612953878729),(1326,8560329705972183711912),(1329,8633913992795529773222),(1330,1044962122311000233),(1331,8560329705974532849870),(1336,1139547610493149365),(1337,30225064158939170161885194),(1343,1612416766616059942),(1347,139104396075113),(1348,797232803033186448),(1351,13893157039),(1357,131956429406352),(1359,1040455772025569454),(1360,130306021105806),(1363,8523413693780991590574),(1368,12282183822),(1369,487304290122605574901487157182466651111458),(1371,9298244509316563935374),(1372,1121528813870399654),(1384,113262181089377),(1387,12282183833),(1389,1080983771161567322),(1391,1040455773099507878),(1392,1499315),(1396,1062978720112394410),(1397,131956429242512),(1409,846779545961201815),(1411,846779545692618903),(1417,136905372336297),(1419,9335174027362191507637),(1420,12765628834750780792858),(1422,1121523315976298665),(1423,70730646945145091893354696),(1428,1116994972370542679),(1429,9150548930945954291766),(1430,1117015867252736089),(1432,1499302),(1433,129207314800815),(1435,8634085150470546735193),(1438,8634112174271495790734),(1441,15101288605),(1443,13208386729564038815782),(1448,13208337187767973437478),(1453,103916131229846),(1454,1499293),(1458,11745280145),(1459,1121530463808970936),(1462,846818694760842776950768074774),(1474,124806650757288),(1478,30225396227355194209665034),(1480,9150404784419448447030),(1481,71335294362919492103053487),(1509,113812004118673),(1510,1286297),(1511,11745312913),(1517,16980385949),(1519,224307486441571),(1521,1121528814138876109),(1538,1008923976758403161),(1540,108202661326189092844003375),(1545,819738704729284624),(1546,842269349196734606),(1549,1139547609419391129),(1558,9298140877039728304144),(1564,1121528813870317752),(1570,132506654679185),(1572,886401642303803698614343491631),(1573,13872496536165609562167),(1575,131955221282913),(1579,1139547611097522381),(1581,12618550336945597931607),(1583,108203104088588605979025455),(1588,1116994972370608217),(1590,9298122867041077305433),(1600,963872585040011353),(1601,12483747868),(1602,1794231),(1603,128654740144299),(1605,1117016417008943256),(1606,1117010367815549017),(1607,981886983818158173),(1613,9150666047630171045977),(1614,1117015867253014617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2531260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ac1c183870591 0x806092867907a2 0x28e41c182c30c91 0x96e0f882dd0566) (w 0xb0e35e81450ec1 0x263402888d31871 0x25d20abc16102ae 0x311407a81a114e2)) (q (w 0x6862398161131a 0x76e0ed82210a61 0x2b7a164c507027d 0x65c12743078492) (w 0x8640d841978406 0x8660b080f48363 0x211c12481a102ad 0xe74493415788e6))) (q (q (w 0x211c12481a0849f 0x157c56d41a188e6 0xc2e18589e0873b 0x265c1a481650775) (w 0x1af20b2c299119a 0x49c3dd429982e6 0x1ce0da8072824f 0x6ac039829504c5)) (q (w 0x7740f781c308c6 0x1d5c37e875301fe 0x18c42e587590e5a 0x82c14b407384e2) (w 0x1d3c03a874a83df 0xc46188820b8eae 0x166a15fc2bf0af9 0x24019c03305be)))) (q (q (q (w 0xdaa00bc01705bf 0xd263a8874f07e6 0xdae3a786670ec1 0x462100c4ed0401) (w 0x12544f443bb8652 0xa1432882fc87e7 0x7743ab890108be 0x52c06642fd9292)) (q (w 0x1d82066c8450c6e 0xb1a0a5c74f07e2 0xc24135811900de 0x1a1c3a587610416) (w 0x196c19480e30206 0xe741cf40e384e2 0xe943c6823106f6 0x1e2c3c684588463))) (q (q (w 0xe9647f806a873f 0x7be35e81ef0ebd 0x75636b81d50f65 0x8320b9c38102e5) (w 0x1b410543818132 0x31243a543f18d7a 0xfe63ad87570ebe 0xc9620e80370649)) (q (w 0x1d7c44984610199 0x165c3a986fd0eb6 0x3fc092864d022a 0xa3c0378042819b) (w 0x1d3c3a5820b050e 0x10e08186130d0e 0xd521fec18312ad 0xa643af440585c6))))) (q (q (q (q (w 0x102e3a68299991a 0xaac13481e51239 0x5d402784270c52 0x1d7c3a784ed01ca) (w 0x40c343875b0ec2 0x42e0b3810a809f 0xf209dc13b00d5 0x5fc035403d82ce)) (q (w 0x5060b3814082eb 0x1aa0bfc167034d 0xd403541098212 0x5e60bc806a806b) (w 0x1aa01dc03b00d5 0x59c086419b8336 0x5660ac806a821b 0x1aa0d3c80300d5))) (q (q (w 0x59c54f41e5951e 0x10360b38aa68557 0x1aa0bdc17b00d5 0x59c50b44119116) (w 0x109e0b38b02882f 0x1aa214c8b700d5 0x212c035442d96ca 0x10de0b38a5c885f)) (q (w 0x1aa21ccc1500d5 0x59c4a8443b9726 0x10fe0b389a2887b 0x1aa16bc16705ad) (w 0x59c5444441963a 0x111e5e7806a8887 0x1aa224c88d00d5 0xbfc035444d8c0a)))) (q (q (q (w 0x113e0b38c8685ff 0xeda228ca6500d5 0x59c04a43b782ce 0x114e329806a812b) (w 0x1aa22cc96700d5 0x84403540018002 0x6de0db806a8423 0x1aa09ac1670269)) (q (w 0x23dc035406180c2 0x116e531806a82cf 0x1aa028c05100d5 0x22cc03543e187c2) (w 0x11b643c806a88bb 0x1aa237cb3300d5 0xdac03540bf817e 0xdae00a855c80d7))) (q (q (w 0x14ca23bc47d027d 0x5da164c4790592 0x6c16f417786fa 0x8a4501816a8037) (w 0x1d7c35e8b2903de 0x724259808a82d7 0x21340e8830d0506 0x22e4f2841d083e)) (q (w 0x3ec22c8bcd0135 0x8dc1b2409b81b6 0xdec543839283a3 0x1a404e841083df) (w 0x227c0ba80f703da 0x4541dc81830b9e 0xec10385390c5a 0x240c502814a8453)))))) (q (q (q (q (q (w 0x4941dc861b113e 0x8a417a804911da 0x32720a5c2070a72 0x119c1c98229940a) (w 0x186c44f83e305ce 0x1d843a581250772 0x81c37e87530eae 0x52e3a8814b0a72)) (q (w 0x6bc11f81850285 0x173c23384f91086 0x4541c9826904da 0x1bf43a9875701fe) (w 0x14e43b082df840e 0x52c04d836b06f6 0x52e5e688c28137 0x26c3a842e788b2))) (q (q (w 0x274223409b8ebe 0x227c233c69906f7 0x18b423ec3b90332 0x120629c875b040e) (w 0x7ec01f8029069d 0x227c33a846711c6 0x18b41dc8183046e 0x26c2408241040e)) (q (w 0x18b2014c8170a72 0xa43ad803f87fa 0xec10a40298136 0x1ccc2a2840283f7) (w 0x10a10ac41d13ca 0x196c21a87570dfa 0x542a2846d04e2 0x10e04b802906d6)))) (q (q (q (w 0x1af4646815f0e95 0x238a0afc36b002a 0x1002120c41d016a 0x19ac1a7c76109da) (w 0xc941fc4401824a 0x9c4318809b019a 0x10c24382070802 0x1d5c014836b0a72)) (q (w 0x1af41488214819b 0x94406685390136 0xdac02181150b9e 0xa63af87570052) (w 0x3dc0f680690859 0x60c0cc81750d32 0x10e08a85cf072a 0x186431b80190485))) (q (q (w 0x4da04dc6fd0eae 0x240708149056e 0x186431b81ed0032 0x260c6812901fe) (w 0x10c0cc80350d31 0x7fc04d4019872a 0x7d40c6881f032e 0x4942ea87530eb6)) (q (w 0x9d2021c1150b2e 0x11b4627409b8672 0x121c02180cd8ea2 0x9c06e84668087) (w 0x5d602181378ea2 0x63430c802d0181 0x1d5c42f80270eb6 0x4b2021c1750086))))) (q (q (q (q (w 0x90e00c8175840a 0x9d602180290eb6 0xade1b28291113d 0xd52192c8510dad) (w 0xf2c1c0433988ba 0x1a41d6841b0186 0x15143a7831107e2 0xec434383390703)) (q (w 0x10c29c87610eb6 0x9d613a836b0052 0x1d5c3ad81750011 0x173c2cb81250baa) (w 0x121c0218275022a 0xa7a004c0970052 0x1c42021c28d10a2 0xa1416280690812))) (q (q (w 0x2640f283a50822 0x11bc3a7806b07a2 0x14e43b081030c26 0x112c22f832283cb) (w 0xdbc1b682850662 0x18c408a85cf00b2 0xdd40c0405984e2 0x1640088329041a)) (q (w 0xf4413582b306e6 0x7942a280ff0e9e 0x1d4c3a887570ec2 0x14e417a848703be) (w 0x134202cc0970052 0x60625982d50876 0x1af4640806d0559 0x7963a881df0022)))) (q (q (q (w 0x9f418584770a69 0x1d841dd874e84eb 0x23b418042ad8ea2 0x1d4415680dd058a) (w 0x1514185c36b05ea 0x16604b80590a72 0x164014818106a9 0x5420241818012)) (q (w 0x6f40c583448647 0x227c3b086df04aa 0xc8c0c08539051a 0x166014800900b2) (w 0x26a0c0c42d15a1 0x26cc44f81f3037a 0x441b9824f140a 0xc14071826b0612))) (q (q (w 0x1d4c3a5874f0ec2 0x15143a8851503be 0x2429c802900b2 0x1bc003820c8137) (w 0xab410583d1059a 0x1bf43a5874f0ec2 0x40c34380d50a8a 0x16429c809b06d6)) (q (w 0x30243a5409b8ea2 0x26c04b40e38eae 0x14e412782a68137 0x7cc1c0801083e7) (w 0x26c02c800903be 0x25c01481030d0e 0x77c38180188013 0x15422340198eb6))))))) (q (q (q (q (q (q (w 0x1d3a014c18f085a 0xfac02ac3d10a8a 0x20ba02cc75100f2 0x1d4402c801100aa) (w 0x1560ef87030ebe 0x15444f811f0dbd 0x1c0c29c876109da 0x1560ef87510ebe)) (q (w 0x166173837b02a5 0x16446184591281 0x7143a7405980aa 0x1af45a1801109da) (w 0x14e414880f30ec2 0x1663af805903be 0x1d841eb8545191d 0x1d7c02c86df0a72))) (q (q (w 0x116406886988137 0x26c02c829f0dbe 0x1d7c40b875a80b3 0x8343a7409b80b2) (w 0x5b420980170a8a 0x11ac1238149061e 0xe4c2cb81eb038e 0x454138814304da)) (q (w 0x63413480dd01aa 0x1d4c3ad8c9d0ea2 0xdac00a80590dfa 0x13a00bc2070136) (w 0x50c0a2889f1686 0x2422284870816 0x81c04d836b002a 0x1d6c0c68753002e)))) (q (q (q (w 0x1d7a00bc75f00b2 0x13e02a8017007e 0x1d4464e81ef07d9 0xdac00a875f0e06) (w 0x5e027801703be 0x1d3c36f807b0ec1 0xa440a286790c26 0x102c09281030696)) (q (w 0x13c3af836b002a 0x7b200bc097002e 0x9f460d404f8b2a 0x9f4164853480ab) (w 0x67462d89ba80b3 0x11ec53389c680f7 0x14cc23c80628137 0x1ec51382210a6a))) (q (q (w 0xca420386bd04fa 0x1d443a783690022 0x1514004801703be 0x18e14e81030d0e) (w 0xa7403182d50749 0x1af447680c080c7 0x207c102889f063e 0xbd429c875b0792)) (q (w 0x1ee29c830b0ea2 0x18e2a28063053a 0x9f461c89bb03a5 0xb8c2a2853903ca) (w 0x2400b80630722 0x9ac1b98050823f 0x14e43a887610e9e 0x2400b80630a8a))))) (q (q (q (q (w 0x541f9809080a3 0x18c29c846d00a2 0x3d2028c0170012 0x9f461c89bb0442) (w 0x67629c87608293 0x83c61c81d30d79 0x8ec11f83730126 0x1d2c1e8832703e2)) (q (w 0x1bf43a987510e9e 0x5c004811f033a 0x14602880630a8a 0x14442f8be30291) (w 0x14600b800900c6 0x4ec575819b0891 0x15440f1406380a2 0x196c2db81b30682))) (q (q (w 0x9c42c4864d0b2e 0x7fc1018125022a 0x1d841e4818d103e 0x121c37e87530eb6) (w 0x5c28a8009088a 0x151403d40938a72 0x2400b816100c6 0x5c0b0829d00a2)) (q (w 0x4b2028c0510012 0xa3444f4063837a 0x5d423e839480f7 0x5c0288539023f) (w 0x2f7c049412d8eb6 0x4b440f823f13f2 0x1d8409285d5032e 0x121c37e87530eb6)))) (q (q (q (w 0x24e29c8009088a 0x11cc13f85390201 0x14404980170012 0xa642880288013) (w 0x2400b804300a1 0x177c1ec4009812e 0xec229812f0606 0x9c431881df053a)) (q (w 0x1d6c3ac89490eae 0x14642480178012 0x29ca049c23b1719 0xee41b281ff0326) (w 0x6d430580210126 0x1d6c0cb80510ec2 0x1d4c3ab89490eb2 0x2bc31f81250baa))) (q (q (w 0x7442b340518012 0x3458c83cb098e 0x137c19e84eb039e 0x196c081861309c6) (w 0x1284251849d04e2 0x2bc31f82cb091a 0x2c6419d83c48203 0x6ac539858f001a)) (q (w 0xb2c24684a30202 0x184c236874b04ae 0x1bf4057863f0206 0x1d644a487570ea6) (w 0x1d6c0cb80510e9e 0x3600481250baa 0x1a64080c19906c9 0x843a581a70126)))))) (q (q (q (q (q (w 0x6d430580ab058a 0x1d3c0cb800d0ec2 0x1d5c4a487590eb6 0x18fc09285d50ea6) (w 0x360288009015e 0x5402181450531 0x79c0e1402186d6 0xc443a5828f04be)) (q (w 0x243ab87590e9e 0x34010801680a3 0x1d7c381834e8127 0x49433581df0086) (w 0x36049800d002e 0xf1c34e800b04c5 0x7d407f846303fe 0x1d5c0ee87590eb6))) (q (q (w 0x4542cb81df0ea6 0x3400482710c62 0x138c0df83368017 0x1bc34e835d04c6) (w 0x1cc07f890108c6 0x25240ee87590eb6 0x165c0ef87530eae 0x9c432d8631022a)) (q (w 0x2c1b5800d0012 0x6412180cc8017 0x8409b400d8eb6 0x1ce0a58152802f) (w 0x5c0064093806a 0x294035829c8157 0xc7c34c84470132 0x1d6c08186130ea2)))) (q (q (q (w 0x47c00c406b8156 0x66055875b00d6 0x1d7c1f689b113a5 0x4dc092867903be) (w 0x1d6c00487590032 0x4dc02180ab0ec2 0x38406f40198032 0x26ec436858e80d7)) (q (w 0xc1b983a71836 0x1034008853b0e9e 0x1bf42228c4f05ea 0x7f402c82db0ea6) (w 0x17543ad88310e06 0x21443a84059824a 0x1d6c418870300b2 0x6ca02cc1250baa))) (q (q (w 0x1d84055c49f047e 0x27bc0ff86bd00b2 0x65c418881f102e 0x1bf43ac875b031a) (w 0x2c222824903be 0x64092864d0baa 0xc3c00d40598012 0x98c251816d0922)) (q (w 0x11ac278806f048e 0x312c094829303d6 0x77c3af8703193a 0x49433585d504e2) (w 0x2bc31f81150b2e 0x63400487590ea6 0x94022401b8ea2 0x1d2a012c02707f6))))) (q (q (q (q (w 0xa04194827b13aa 0x14ec05c874f0796 0x15413e89bb144e 0x1a6400d809d004a) (w 0x217c01380d501ba 0xdac00a82490ea2 0x8400487590a9a 0x1ac02c800b0eb6)) (q (w 0x2e00c81150b2e 0x313c34c80370181 0x1d4442f802701ba 0xcfa010c0590037) (w 0x1c0c4e9818905c2 0x127c01080430ebe 0x1d643ad8761031a 0x19e432681df0ea6))) (q (q (w 0x1ac0058059024a 0x6400481150b2e 0xd9a00cc1550017 0x80c33c83d305d2) (w 0x207c092831b062a 0x1d8424f88170792 0x1bf400587510032 0x1d6c00487590ea6)) (q (w 0x1ec40f400b801a 0x2c00c88170ebe 0x59a005c75b001a 0xd4006c06905da) (w 0x1d2c1898699085a 0x240ef870308da 0x4dc08a85cf0086 0x2a010c00b0eb6)))) (q (q (q (w 0x2f6c14f401b8036 0x13cc34c4025828a 0xcfc44f809d0632 0x1c0c02e81890286) (w 0x127c32680430ebe 0x6c00c8761024a 0x1d6c0058021031a 0x77c37e87530eb2)) (q (w 0x34063400b8012 0xb3a006c0090126 0x1a641d0858f062e 0xe1c42182ff0356) (w 0x3dc64e8c690706 0x60c0a6845b07de 0x18b41dc85d50b9e 0x2c0118125022a))) (q (q (w 0x1d7c3a986fd0012 0x4dc3a881df0e06 0x2c00b803e8033 0x84200bc0190ebe) (w 0x5c0aa40198306 0x60c11483ee802f 0x6e103800b0c5a 0xe3c131825b07b1)) (q (w 0x6ac2c78465001e 0x252436f81dd0386 0x210c37e87530eb2 0x77c3ab80ff03da) (w 0x81c00584c10012 0x9c431881150b9e 0x61c0c280af0c7e 0x39c36f400f8c5a)))))))) (q (q (q (q (q (q (q (w 0xfdc3a586fd0ea6 0x3c1f78383070e 0xee42a6801b0ea2 0x6140c1800b040e) (w 0x55400b862d030e 0x213c34c400f8ebe 0x252406e890101c6 0xdac3a8801b8eae)) (q (w 0x27451a40218012 0x9c64e815503d6 0x3c138836b002a 0xd4c008400f8ebe) (w 0x77c3ab82c304a2 0x173c00780170a9a 0x99420e4017822a 0x3c3168183002e))) (q (q (w 0x3c012875f0016 0x5e0d58246801f 0x3dc08781e90226 0xe540c1814d08b6) (w 0x153400481df0772 0x2c3a986fd0046 0x554022c1150b9e 0x29c5e686bd040a)) (q (w 0x1af4488871e80ab 0x1d440078055179a 0x185c23840558016 0x2d1c08982b100b3) (w 0x116c07b810f0386 0xe5411e82390306 0x145401184c10772 0x1d5c3ac87530dfa)))) (q (q (q (w 0x240aa82710c62 0x1760ef800b001e 0x11641b281910d31 0x81405886bd047a) (w 0x196c0aa894900ba 0x243ab82710c62 0x3c28a854d0982 0x1b7c00587530dfa)) (q (w 0x14244e8407b80aa 0x7e42208373144e 0x1ec0aa853b0492 0x2c011800900aa) (w 0x61c00b4055801e 0xee41ca81e9029a 0x18da00bc1150b9e 0x2ca03dc131030a))) (q (q (w 0xee41ca80170472 0x2c26089490162 0x1d4c37e85150a9a 0x9c432d863101fe) (w 0x3c08a859700f6 0x5e00487590eae 0x24441ca409382aa 0x9241e781fd014f)) (q (w 0x154049847305ae 0x3c005800903be 0x1b4027887080ab 0x98400887510d7a) (w 0x8841868b17096e 0x27445b382b903fa 0x3dc14280f50a12 0x115c16b845508a2))))) (q (q (q (q (w 0x8c00481df0492 0x13e005800f08e6 0x5e00b805d0089 0x153400b82050585) (w 0x8ba00bc15500aa 0x11cc62b81cd0292 0x8c0ef8055002e 0x4da00bc00f0016)) (q (w 0x5c13886310042 0x860aa8017004a 0x11540ca897b083d 0x540048249009e) (w 0x3c0108473002e 0xea2007c1550016 0x1d4464e8c6900f2 0x3c0ef875f07da))) (q (q (w 0x4bc34283d8802f 0xe540c18b13089a 0xd9401d80188043 0x11645e6889f15a2) (w 0x1d5c01082050d7a 0x3c0ef87590ea2 0x6600580170012 0x94c1ca823b0165)) (q (w 0x9c431881250baa 0x7fc1018ab28043 0x1d8407f807b0042 0x1d4c3ac89490eae) (w 0x165c00584c10dfa 0x3c1388631022a 0x5c28a80190012 0x1d4400d8136802f)))) (q (q (q (w 0x9c4318801706d6 0x238c21040178012 0xfb431683730306 0x2c00781df0ebe) (w 0xa3444f80628033 0x6600780170032 0x1441a6834b0815 0x64236836b002a)) (q (w 0x5e00b82710cb6 0x38a00dc9d705bd 0x2c0ef894905fa 0x2400782710c62) (w 0x5e00c836b002e 0x9b200cc01d0719 0x2f34634835b0aa6 0x1d7c3818233113e))) (q (q (w 0x1d8409285d503be 0x1132010c751001e 0x1af2011c36102b6 0x7438f8a270072) (w 0xdcc1b080230306 0x84091874f04d6 0x1d8400b81df0ea2 0x2a011c00b001e)) (q (w 0x5d41294025807e 0x943af828d113e 0x3c09285d50046 0x3274502889e8047) (w 0x1d843af82df0466 0x61c0d74025801e 0x94c1ca81e90476 0x4542e781250baa)))))) (q (q (q (q (q (w 0x134401b8aa08073 0x48c1bf874e807f 0xf041b9853309d6 0x62c34c803f0e96) (w 0x163c30d83650306 0x1af413a81ff0406 0x1ec01c81fd040a 0x3fc3ac81150b2e)) (q (w 0x1bf43a987610eae 0x1d44012800b002e 0x3c09285d50046 0x29fc328403f8012) (w 0x1161818301050a 0xf041d38a050021 0xbec01680450e96 0xb6c01f889f04b2))) (q (q (w 0x77c3a8802504ea 0x49430d85d50016 0x1af40fe82710c62 0x7fc101858f040a) (w 0x1d4c3b080ff0072 0x165c011807b002e 0x1d643ab800f022a 0x1c0a012c6fd0012)) (q (w 0x81435e802510a2 0x8c07f807b0072 0x1d4c3ac87570ec2 0x165c00b81df0dfa) (w 0x5e004800f022a 0x81c47c84591241 0xdc022400d801a 0x2400782710c62)))) (q (q (q (w 0xf7a011c7570016 0xb42c2874f000e 0x1d2c1e6802f0062 0x37406a86990046) (w 0x1d843a8802701fe 0x184c37e81370eae 0x49c1b5800f0206 0x1b7a003c0170012)) (q (w 0x1164148869901a2 0x5c0fd875702be 0xa340144023800e 0x8e0038023002e) (w 0x3c3b0801b0ebd 0x1c0218023000e 0x5ac0084007802e 0x8cc44f8bcd01e6))) (q (q (w 0x1c0ef875f0042 0x173c092866b0baa 0x3c0818687022a 0x6e1a1889e802f) (w 0x1af406882910dbd 0x3412080470d32 0x2c00b81150b9e 0xe4c08d8376801b)) (q (w 0xcb2010c20901f2 0x28ec23a85e50562 0x27e40b14023830a 0x7b447e816e804b) (w 0x50c15a802501f2 0x165c1de80a10046 0x40c34381150b9e 0xa4c27b84f91896))))) (q (q (q (q (w 0x8e092866b040e 0xb7434681170065 0x5bc099842300de 0x3e4010843703da) (w 0x20d40a180250226 0x13dc011874f056a 0xfb4149845f09f2 0x9c60280dd1896)) (q (w 0x1bf43a987610ea2 0x1c22284c103be 0x173c2cb81250cd6 0x18fc0818687022a) (w 0x54007800b015e 0x24093800d06d6 0x363af8207002e 0x50a00bcc8f06bd))) (q (q (w 0x3452d83fd0036 0x1c103800f0012 0x2a006c75f0016 0x6e0068007014e) (w 0xd9434c831d07a5 0xdcc0c180b503e2 0x7f41018c39131a 0x1d4c3b087510036)) (q (w 0x34005800f0dfa 0x2d9a010c137000e 0x92400d81fd0516 0x1c005802105ae) (w 0x6e004800d03be 0x76c34c81a51319 0x11cc3a8885f01ba 0x2c01082d70492)))) (q (q (q (w 0x2400681df000e 0x75c20e401b8036 0x3c004800d0036 0x1cb4003c00b000e) (w 0x984462813e8013 0xe5c3a8400b849e 0x210402d8120801b 0x1f4218400f8106)) (q (w 0x6e01680371236 0x8603e81b90241 0x31c03b888303e9 0x220a011c46d0012) (w 0x8a012c0c700ee 0x11b400481150036 0x31404e829e8037 0x8e004801b0e36))) (q (q (w 0xdc34c80d11905 0x8e004801b0046 0x220a014c5390e8d 0x23b4024818b056e) (w 0x1d440ca807d018e 0x11b417a875f01a6 0x852017c0090046 0x34c3a88b5d032a)) (q (w 0xbc003804b0046 0x1f425740318ebe 0xebc15f82828067 0xcc20f8195083a) (w 0xbc00a804b0062 0xa2017c0070046 0xfdc2a2873504d6 0x1cdc0038745005e))))))) (q (q (q (q (q (q (w 0x24e44cb4029800e 0x1514006802f0106 0x1a62006c0290a72 0xb401b84310316) (w 0x45403e80a51562 0xc6004802988da 0x19ac3a783dd0005 0xbd441681250e9a)) (q (w 0xc40068249088a 0xa2201cc02f07ee 0x594265859303fa 0xa8c04189df06e2) (w 0x1d34001874e807f 0x92422282f5007e 0xf7400680310072 0xfdc00481250cd6))) (q (q (w 0xe3a8875f005e 0x5541a4400d8246 0xe0068003005e 0x63407285ab0425) (w 0x1d4c3ad87610e9e 0x4f42a2874d0dfa 0x14e4243844508da 0xbc2006c02f0006)) (q (w 0x243c4ab808b0436 0x220c1994031842e 0x227c001876113ae 0x34018803996ba) (w 0xbc00480030a72 0xb4012400d812e 0x165c3ad83c70792 0x11b424280f7022a)))) (q (q (q (w 0xbc00682490256 0x14ec01c40258012 0xbda018c0030696 0x340188039832a) (w 0x960048003004a 0xd0c44f83fd06c9 0x940aa801b14b6 0x1d7c001802f001a)) (q (w 0x227c00b87608007 0x14e45ae8545012e 0x1d7c00380030096 0x174c17b84a8801b) (w 0x27940e4830d0576 0x107c0ca8a5b083a 0x12c019800d0046 0xe003802f0006))) (q (q (w 0x249a006c1c10155 0xbd416982f30026 0xb45278ab08027 0x4541e4843103fa) (w 0x11b400bc18d00fa 0xb4200dc1e10012 0x2ba2011c37906ea 0x12cc46484d10886)) (q (w 0x3c01b800b05aa 0x25c29c846d0722 0x7c011400b8006 0xab41e8820d04d6) (w 0xbd43a987610e9e 0x1d3429c8545090e 0x6c00480970016 0x1fec004400f8ea2))))) (q (q (q (q (w 0x272c5388218803f 0x554124801f08e6 0x3c00180090036 0x2401482f6803f) (w 0x11b200fc00f003e 0x8600f80090042 0x841b1821d0431 0x2400d801f0176)) (q (w 0x23a007c00f0006 0x86007801f800e 0xf0c08683e70e29 0x2c44f82e3039a) (w 0x84146846d0a72 0xe4007801b0006 0x3c00d80030026 0x10fc29687148017))) (q (q (w 0x2c7c2b186510832 0x48c1c28081136e 0x2c0048155012e 0xc007846d0036) (w 0x11cc2b0841c8017 0xc005800f04ba 0x10c019400b8036 0xc00580070096)) (q (w 0x10b2005cc4f0007 0xc3a5400f80ee 0x2e00587508027 0x21ca00dc00310ed) (w 0xc3a580a5088e 0x20c188874c8043 0x6c001842d00d2 0x1d6c010800b003e)))) (q (q (q (w 0x32344418296803f 0x1184216800f0106 0x19ac3af87570036 0x863ad8009024a) (w 0xd8a005c28d0015 0x55444f83b903fa 0x2400f800b0047 0x10f4004400b8042)) (q (w 0x2cc2005c00b003f 0x2e004800b0212 0x22010c1fd121d 0x2e3ad800b002e) (w 0x3c223809d1281 0x3dc0c6816e801f 0x12c38d802d1662 0x2c1398875000e))) (q (q (w 0x12c5ae800f1282 0x10b2007c0070016 0x227c0a1401780fa 0x96487814503fa) (w 0x5c5ae818d053e 0x1c005804b001e 0x243a005c75b0036 0x2d744a0400f843e)) (q (w 0x1c025800f801e 0x1d2c5a88756802f 0x134268401b8006 0x6dc5c24029816a) (w 0xf8408480bf0492 0x2c2398009085e 0xf0c29389e8805f 0x11cc5388c57039a)))))) (q (q (q (q (q (w 0xce64280088063 0x20c1b9893906d9 0x245ae806503f2 0xca413d40398066) (w 0xd4c29c874d0eb2 0x1d8201fc41d0796 0x1d3c01f889f0aca 0x10741e580030e96)) (q (w 0x32145ae81250cf2 0xe4003841f017a 0x2d7402540398ebe 0xe201fc0070072) (w 0x1eca022c03f004e 0xf2c44f820d06be 0x2b5c04c841d028a 0xe4025836b0696))) (q (q (w 0x11e022803f000e 0xac6458c85119d 0x1c0258015083a 0x11401f8039008e) (w 0x6407a402b8ebe 0x1b1403a86cc8033 0x1a1c14d40398d82 0x2d74004403f8206)) (q (w 0x1dc0018180808b 0xac42887510012 0x13600187fc808f 0xed4014c02901ad) (w 0x2c00186bd06fa 0x14ec01480ca809f 0x103c0058003009e 0x5c02680130e9a)))) (q (q (q (w 0xac0228009081e 0x62014c751008e 0x2c1cc81b1118a 0x660158009017e) (w 0x136014834d0055 0x134c07b845f0035 0xee40c181fd0e2a 0x114004889f06ca)) (q (w 0x9cc40e874d0016 0x10200dc0290032 0x1d64143828f0112 0x1d3c3ab820b0d7a) (w 0x40c34380030d32 0x11c216801b0a72 0x6402680130e9a 0x275c41e401b8052))) (q (q (w 0x4c026801b00d2 0x643a681030d0e 0x9040c740138052 0x11400580290026) (w 0x4e015802f008e 0xb41974019803e 0x2942cb8841131a 0x2ae4048811501ee)) (q (w 0xc2a2853b0492 0x2c00c802b0026 0xc01e80c68037 0xe6c4c6401f8106) (w 0x2c00f81a1113e 0x11400980190012 0x125405b40138056 0x227c17b809106ca))))) (q (q (q (q (w 0x4c005800302ae 0x11400c80090036 0x225418640038056 0x1074018834d03b2) (w 0x11cc001804b002e 0x1c01580450032 0x4e0aa80038016 0xc00480450045)) (q (w 0xc02280268007 0x13440c18024802f 0x2794645840305de 0x1c0258015083a) (w 0xc0228013119e 0xe00580170066 0x10c003c0210771 0xa34009889f0012))) (q (q (w 0x14f4001c003002e 0x2e2a480028013 0xa009c5470005 0x28c0014017813e) (w 0x6e11a80028033 0xa00fc1510005 0x8b400140218272 0x9612580028047)) (q (w 0xa013c8190005 0x17e40014029960e 0xbe21380028057 0xa018c4390005) (w 0xb94001403384f2 0x60008002807b 0xa020cbcb0005 0x33c001404380c2)))) (q (q (q (w 0x160028002808b 0x1a5a001c2230005 0x1bca023c7410202 0x1f243de87ef029e) (w 0x2e4426e404d8e16 0x27e2027c9550e8e 0x8cc21283e306b2 0x1e943d487ab0f66)) (q (w 0x1cd43bd87b10e0a 0x49430d81150bba 0x3d2028c273103a 0x2fc0108179015a) (w 0x16e01d8b3c80ab 0xac005805d8026 0x1f9c10087e880c3 0x225c5e681d480c7))) (q (q (w 0x18c165827b0232 0x13040288329009e 0x44004839f0462 0x10d4092861b0b9a) (w 0xac00982710cb6 0x97c19481ac809f 0x1eec028c77d051e 0x13c39b87b90f46)) (q (w 0x18413885cd0cb6 0xac00580130022 0x16e015805a809f 0x12c0bb802707d1) (w 0x13c004802b0022 0x1443d140638016 0x173432d80630f72 0x49c025805b04e2))))))))) (q (q (q (q (q (q (q (w 0x440058013009e 0x247a027c01f0056 0x172027c04f0032 0xdf40e540518056) (w 0x1a4038803880bb 0x1a1c008805d0186 0x2c028802b0206 0x17401c4051803e)) (q (w 0x14600c80508073 0x1b415981a300a5 0x9ec2fb861300de 0x1eec081881b049a) (w 0x1cdc0098329050e 0xa3c3d187070f6a 0x18400f87b90efa 0x13c28a800b00a2))) (q (q (w 0x2ac2028c02b0022 0x8dc003405380aa 0x1440298ae10036 0x1440078019009e) (w 0x275c01f4007809e 0xdcc51a803e809f 0x1c02d8019083e 0xac00580130022)) (q (w 0x6f40544007803e 0x1b9c2958266807f 0x247c00340518f66 0x8cc3f640078032) (w 0x66413740538e82 0x1563a387350d2e 0xce00380330431 0x1c0108043003d)))) (q (q (q (w 0xf401488da8087 0xa202dc0e9007b 0x18601d841102b2 0x4942ea811100a5) (w 0x40f4805480a7 0x78401380c91432 0x8dc00d80290352 0x172c24280f700a6)) (q (w 0x4c124800b04e2 0x16c06c80e9088e 0x10c01580450012 0x9c0c74053800e) (w 0x16c029844700ab 0x1c021802b008a 0xc2021c019003e 0xe8c1a84031806a))) (q (q (w 0x7b40be852a806b 0xe2c033853300d2 0x11c0138225006a 0x3dc00582370046) (w 0x40c343824915be 0x2a6c01e82710b96 0x10c00480610026 0x3a401080190062)) (q (w 0x1c015804501de 0x11c01f83648047 0x6640f48696806b 0x34192403f84b2) (w 0xe540288205010a 0x22fc2cc803f011a 0x6a40f08027006a 0x2a6c01e80230036))))) (q (q (q (q (w 0x175432686430b96 0x494139827101ee 0x4c124800b15be 0x10c0048515088a) (w 0x8400c806101d2 0x1c01580450062 0xa401280548047 0xc401180258186)) (q (w 0x1c02280210032 0xe4a011c01f0056 0x273c0f4845f1656 0x28641f2801b0352) (w 0x4542e78a5b004e 0x18400982490012 0x5ec07b82c10002 0xac0228021003a))) (q (q (w 0x640188033004a 0x1c02280ef0042 0x600f80230056 0x10a4009803b060d) (w 0x42401580450042 0x600f80070002 0x1e3ec800d0fc1 0xc8408d813100b1)) (q (w 0x21d40b6401d8c32 0xaf41a3402184e6 0x175440f8197031a 0x4542cb81250c9a) (w 0x1ecc076891c8047 0x207c326800c804b 0x11a2006c1250792 0x1c5420b810d01d6)))) (q (q (q (w 0x1ec42af87f48053 0x275c0dd40318f82 0xbe418789448067 0x16f40168599117e) (w 0xa1403f81e10192 0x924000800b0556 0x4542ee81030bee 0x440098a050012)) (q (w 0x2b7c04d810a806b 0xd5c00982490002 0x22040b74035806a 0x3242cc802d061e) (w 0x78403f818d103e 0xee50281150b2e 0x9140ea88670739 0xf600886210d0e))) (q (q (w 0x1cdc01fc3f50f75 0xf24003803d0efa 0x784013818d103e 0x1454005803b0022) (w 0x49432681030012 0x4c08a859700d6 0x166201ac001006a 0x5c026881f125a)) (q (w 0x2400080350132 0x7dc0fe8498802f 0x1774570807d16ba 0xd60048001022a) (w 0x13541244017802e 0x420682a306d2 0xffc63683b28077 0xaac0d9800d050a)))))) (q (q (q (q (q (w 0x4c0028147117e 0xdc0648069005e 0x442228041004e 0x70411b81250c9a) (w 0x7840c68365072a 0x21c2958734805f 0x1eea01ec0270022 0x2c01e87c3001a)) (q (w 0x6341ca802f0026 0xec08a859700d6 0x111428a800103c2 0x1ad2006c0170012) (w 0x81436b86d10af6 0x3c409a402f8932 0xb401b81150b2e 0xee0f0807f0192))) (q (q (w 0xc0421288690e8d 0x9c01b88bf005e 0x1060f0881f0082 0x1eec19a82950045) (w 0x10401e88810e6e 0x704009800b000e 0x1ac40f818d0792 0x17742cb864d0c7e)) (q (w 0x2408a8125015e 0x1454000803b0022 0x640f0800d002e 0x10543dc4007806a) (w 0x4c1318b36801b 0x36c0c68b6d0042 0x5a407c80fd0356 0x9c07d820503da)))) (q (q (q (w 0x173c32d843503c2 0x40c08a82710d0e 0x30c034804b002a 0x400580c5005a) (w 0x1c40a94017800e 0x3c00b4023806e 0xf52003c0070032 0x40f0818d004e)) (q (w 0x32007c035000e 0x5bc07b800515be 0x165c0dd818d0c32 0x4005811504e2) (w 0x1a4003801506d6 0x12c062802d0186 0x67a002c00f0032 0x1c00480051936))) (q (q (w 0x247c011800f002a 0x3c00c80c3018a 0x1e16b8000800b 0xca41e882c7077d) (w 0x1b5c0378309050e 0x1aec36086cd0d8a 0x1a1c02e80390d6e 0x1b3a006c1030c26)) (q (w 0x3e35d86cd07ea 0x1df439b803f0f71 0x9240038009001a 0x9c432d84350026) (w 0x9c01580110016 0x2b7a006c0050002 0x14e408e4017812a 0xac59680110016))))) (q (q (q (q (w 0x8e0008027001a 0xac0118249002d 0x1b0200bc001000a 0x4c005805d001e) (w 0x9c0158011002e 0x5cc363400f8002 0x4400787c10e6e 0x3600680270056)) (q (w 0x32007cb5b0035 0x1fc064400d923e 0x18643f04017806e 0x1de41b980bd04d6) (w 0x8dc09788d70036 0x165c1b2802102de 0xabc00e4021822a 0xf6c195826b18be))) (q (q (w 0x1a5c35086a9185a 0x62c35286ab0d66 0x49433c85dd0042 0x165c0b882710c62) (w 0x2204082401d822a 0x165c28a801d0d46 0xb4124840d022a 0xeac001401d8192)) (q (w 0x62c12c86970bae 0x2222001c1150b9e 0x10cc00183950042 0x1fc064802d003a) (w 0x177400480170016 0x1304000840d022a 0x4c1248005001a 0x5e55b8a228007)))) (q (q (q (w 0x113c0bf815d0035 0xbac23f801d89a2 0xaa44f989b70ca2 0x9dc16c89268043) (w 0x400380570042 0xc00484f30492 0x34009800b000a 0x28641348030800b)) (q (w 0x140128071165a 0x188434380690016 0x2400180110206 0x64061807d0186) (w 0x1600c800c8007 0x64062803700e5 0x1aca001c003000a 0x1602483b90d26))) (q (q (w 0xbc04640079432 0xa94155804e801b 0xca010c011119e 0x24010808d051a) (w 0x2c12480c300d2 0xc015801104e2 0x8600980118002 0xddc0978ae10035)) (q (w 0x8dc0fe871501ee 0x6e48d83b7072a 0x8e01481fd0009 0x72010c91f0041) (w 0x17c4df8389041e 0x26244fb82a10662 0x236c00480070732 0x924000807f081a))))))) (q (q (q (w 0xc01084f30026 0x5c113842a800f 0x304c0c5808d06ca 0xa34006800505ae) (w 0x8427982490002 0x4542ee80090006 0x246a002c0070026 0x141ea818312ae)) (q (w 0xc01084f30002 0x5844cf817e800b 0x92400d8023131a 0xa34000800909e6) (w 0x50400740078006 0x484083892f0456 0x2b8403e893d03ee 0x4c0108005000e))) (q (q (w 0x42000c0270002 0x247c00980c5006e 0x63c1468912800b 0x2c00280150006) (w 0x9c00980010042 0x1f0032 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h29 h32 h40 h55 h59 h61 h73 h79 h80 h95 h96 h111 h119 h123 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2531260 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1398,Z2379,Z3719⟩,⟨(R u73 Z554 73),(R u98 Z1742 98),Z2696,Z3879⟩,⟨Z938,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2992,Z3993⟩,⟨(R (R Z1181 u95 95) u119 119),Z2233,(R u63 (R u32 Z3274 32) 63),Z4107⟩⟩,⟨⟨(R u1 Z213 1),Z1436,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3762⟩,⟨(R u79 Z648 79),Z1780,Z2756,Z3908⟩,⟨(R u82 Z998 82),Z2064,(R Z3093 u59 59),Z4028⟩,⟨Z1218,Z2259,Z3445,Z4123⟩⟩,⟨⟨(R u40 Z362 40),(R u32 Z1516 32),(R u98 (R u82 Z2586 82) 98),Z3805⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1840 98),Z2859,Z3928⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2131 34),(R u127 (R u125 Z3162 125) 127),Z4046⟩,⟨(R u18 Z1299 18),(R Z2299 u61 61),Z3543,Z4139⟩⟩,⟨⟨(R u73 Z455 73),(R u32 Z1628 32),Z2652,Z3841⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 (R u34 Z1916 34) 40),(R (R Z2935 u59 59) u61 61),Z3947⟩,⟨(R u82 Z1115 82),(R Z2193 u59 59),(R u125 Z3211 125),(R Z4064 u29 29)⟩,⟨Z1342,Z2344,Z3632,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1403,(R u63 Z2394 63),Z3726⟩,⟨Z575,Z1752,Z2706,Z3883⟩,⟨Z961,(R u40 Z2016 40),Z3004,Z4007⟩,⟨Z1189,Z2241,Z3321,Z4111⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1445 u96 96),Z2512,Z3773⟩,⟨Z674,(R (R Z1796 u67 67) u97 97),Z2767,Z3912⟩,⟨(R u82 Z1009 82),Z2076,Z3112,Z4032⟩,⟨Z1235,Z2266,Z3489,Z4127⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z1532,(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1860,(R Z2881 u55 55),Z3932⟩,⟨(R u18 Z1081 18),(R u98 Z2145 98),(R u127 (R u125 Z3166 125) 127),(R Z4051 u29 29)⟩,⟨(R u18 Z1308 18),Z2311,Z3572,Z4145⟩⟩,⟨⟨Z512,(R u32 Z1632 32),Z2664,Z3854⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R Z2962 u123 123),Z3952⟩,⟨Z1141,Z2205,(R u63 Z3235 63),Z4085⟩,⟨(R Z1363 u59 59),Z2357,Z3641,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1411 32),(R u40 Z2446 40),Z3738⟩,⟨(R Z612 u80 80),Z1764,(R (R Z2724 u55 55) u61 61),Z3895⟩,⟨(R (R Z969 u67 67) u81 81),(R u40 Z2020 40),Z3016,(R Z4018 u29 29)⟩,⟨(R u32 Z1196 32),Z2250,Z3333,Z4115⟩⟩,⟨⟨Z319,(R u125 Z1491 125),(R (R Z2538 u81 81) u97 97),Z3787⟩,⟨Z704,(R u34 Z1802 34),Z2781,Z3916⟩,⟨Z1027,(R u73 Z2094 73),(R (R Z3119 u123 123) u128 128),Z4038⟩,⟨(R u73 Z1264 73),Z2270,Z3500,Z4131⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u63 (R u32 Z1560 32) 63),Z2630,Z3829⟩,⟨(R u32 Z791 32),Z1875,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3936⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),Z3195,(R Z4056 u29 29)⟩,⟨(R u82 Z1325 82),Z2332,Z3602,Z4149⟩⟩,⟨⟨(R u79 (R u73 Z539 73) 79),(R u34 (R u1 Z1669 1) 34),Z2673,Z3861⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),Z2969,Z3956⟩,⟨(R Z1155 u55 55),(R (R Z2222 u111 111) u123 123),(R u63 Z3265 63),Z4095⟩,⟨Z1375,Z2368,Z3682,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1424,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3756⟩,⟨Z618,Z1769,(R u125 Z2744 125),(R Z3902 u29 29)⟩,⟨(R u18 Z981 18),(R u40 Z2027 40),Z3086,Z4024⟩,⟨(R u32 Z1202 32),Z2255,Z3341,Z4119⟩⟩,⟨⟨Z336,(R u32 Z1512 32),(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨(R Z721 u80 80),(R u98 Z1827 98),Z2794,Z3922⟩,⟨Z1051,Z2117,(R u127 (R u125 Z3152 125) 127),Z4042⟩,⟨(R u73 Z1277 73),Z2274,Z3521,Z4135⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u32 Z1617 32),(R Z2643 u119 119),Z3835⟩,⟨Z795,(R (R Z1903 u69 69) u97 97),Z2920,Z3941⟩,⟨(R u82 Z1107 82),Z2172,(R Z3200 u61 61),(R Z4060 u29 29)⟩,⟨(R u82 Z1332 82),Z2339,Z3616,Z4153⟩⟩,⟨⟨(R u79 Z545 79),(R u98 Z1736 98),Z2681,Z3873⟩,⟨Z922,(R Z1984 u55 55),Z2978,Z3960⟩,⟨Z1167,Z2228,(R u63 Z3269 63),Z4103⟩,⟨(R (R Z1392 u95 95) u123 123),Z2374,Z3697,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1399 32),Z2380,Z3721⟩,⟨(R u79 Z557 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3880⟩,⟨Z948,(R (R (R Z2009 u104 104) u111 111) u119 119),Z2994,Z3995⟩,⟨Z1182,Z2235,Z3317,Z4108⟩⟩,⟨⟨Z287,Z1440,Z2488,Z3763⟩,⟨(R u79 (R u73 Z656 73) 79),Z1789,Z2757,Z3909⟩,⟨(R u82 Z1000 82),Z2065,(R Z3094 u59 59),Z4029⟩,⟨Z1224,Z2261,Z3456,Z4124⟩⟩,⟨⟨(R u40 Z363 40),Z1519,(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1841 98),(R u40 Z2871 40),Z3929⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2132 34),(R u127 (R u125 Z3163 125) 127),Z4047⟩,⟨(R u18 Z1302 18),(R Z2300 u61 61),Z3553,Z4140⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R u32 Z1629 32),Z2654,Z3847⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1917 34) 40),(R (R Z2938 u59 59) u61 61),Z3949⟩,⟨(R u82 Z1120 82),(R Z2195 u59 59),Z3220,Z4079⟩,⟨Z1343,Z2345,Z3633,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1404,(R u63 Z2396 63),Z3733⟩,⟨Z591,Z1753,Z2719,Z3884⟩,⟨(R (R Z964 u67 67) u81 81),(R u40 Z2017 40),Z3007,Z4009⟩,⟨(R u32 Z1190 32),Z2242,Z3324,Z4112⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1446 u96 96),Z2513,Z3774⟩,⟨Z675,Z1799,Z2768,Z3913⟩,⟨(R u82 Z1011 82),(R Z2088 u9 9),Z3113,Z4033⟩,⟨Z1239,Z2267,Z3493,Z4128⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z1534,(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨Z788,Z1866,Z2898,Z3933⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),(R u125 Z3175 125),(R Z4053 u29 29)⟩,⟨(R u82 Z1316 82),Z2329,Z3575,Z4146⟩⟩,⟨⟨Z521,(R u34 (R u1 Z1663 1) 34),Z2665,Z3858⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z2965,Z3953⟩,⟨(R Z1151 u55 55),(R (R Z2217 u111 111) u123 123),(R u63 Z3236 63),Z4087⟩,⟨(R Z1364 u59 59),Z2358,Z3642,Z4162⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u32 Z1412 32),(R u40 Z2450 40),Z3739⟩,⟨(R Z613 u80 80),Z1765,(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨Z970,(R u40 Z2021 40),Z3017,Z4020⟩,⟨(R u32 Z1197 32),Z2252,Z3335,Z4116⟩⟩,⟨⟨(R Z322 u15 15),(R u125 Z1493 125),(R (R Z2539 u81 81) u97 97),Z3789⟩,⟨(R Z718 u80 80),(R u40 (R u34 Z1810 34) 40),Z2782,Z3917⟩,⟨Z1039,(R u73 Z2103 73),(R (R Z3120 u123 123) u128 128),Z4039⟩,⟨Z1265,Z2271,Z3503,Z4132⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u63 (R u32 Z1562 32) 63),Z2636,Z3830⟩,⟨Z792,Z1880,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3937⟩,⟨(R u18 Z1094 18),(R u98 Z2163 98),Z3196,(R Z4057 u29 29)⟩,⟨(R u82 Z1328 82),Z2333,Z3613,Z4150⟩⟩,⟨⟨(R u73 Z541 73),(R u34 Z1714 34),Z2678,Z3864⟩,⟨(R u82 Z914 82),(R Z1955 u104 104),Z2971,Z3957⟩,⟨Z1156,Z2223,(R u63 Z3266 63),Z4097⟩,⟨(R Z1388 u95 95),Z2369,Z3683,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1428,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3758⟩,⟨(R (R (R Z639 u9 9) u15 15) u29 29),Z1770,(R Z2749 u119 119),Z3904⟩,⟨(R u18 Z983 18),(R u40 Z2028 40),Z3087,Z4025⟩,⟨Z1211,Z2256,Z3384,Z4120⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1513 32),(R u34 (R u18 Z2561 18) 34),Z3795⟩,⟨Z722,(R u98 Z1828 98),Z2795,Z3923⟩,⟨Z1053,(R u34 Z2122 34),(R u127 (R u125 Z3153 125) 127),Z4043⟩,⟨Z1288,Z2275,Z3524,Z4136⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u32 Z1618 32),(R (R Z2645 u119 119) u123 123),Z3837⟩,⟨(R u32 Z796 32),Z1905,Z2922,Z3943⟩,⟨(R u82 Z1109 82),Z2179,(R Z3201 u61 61),(R Z4061 u29 29)⟩,⟨(R u82 Z1334 82),Z2341,Z3617,Z4154⟩⟩,⟨⟨Z548,(R u98 Z1737 98),Z2682,Z3874⟩,⟨Z926,Z1997,Z2989,Z3981⟩,⟨(R (R Z1177 u95 95) u119 119),Z2229,(R u63 Z3270 63),Z4104⟩,⟨(R (R Z1393 u95 95) u123 123),Z2375,Z3704,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u32 Z1400 32),(R u63 Z2385 63),Z3722⟩,⟨Z569,Z1746,Z2699,Z3881⟩,⟨Z950,(R u40 Z2013 40),Z2995,Z3997⟩,⟨(R u32 Z1184 32),Z2236,Z3318,Z4109⟩⟩,⟨⟨Z288,(R Z1441 u96 96),Z2499,Z3764⟩,⟨(R u79 (R u73 Z657 73) 79),(R (R Z1794 u67 67) u97 97),Z2761,Z3910⟩,⟨(R u82 Z1007 82),Z2067,(R Z3096 u59 59),Z4030⟩,⟨Z1227,Z2262,Z3458,Z4125⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z1520,Z2594,Z3810⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1852,Z2872,Z3930⟩,⟨(R (R Z1075 u69 69) u81 81),(R u34 Z2134 34),(R u127 (R u125 Z3164 125) 127),Z4048⟩,⟨(R u18 Z1303 18),(R Z2302 u61 61),Z3555,Z4142⟩⟩,⟨⟨(R u73 Z486 73),(R u32 Z1630 32),Z2655,Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1918 34) 40),(R u125 Z2943 125),Z3950⟩,⟨Z1126,(R Z2196 u59 59),Z3222,Z4081⟩,⟨Z1344,Z2354,Z3635,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1406 32),(R u63 Z2399 63),Z3735⟩,⟨Z600,Z1754,(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨(R (R Z966 u67 67) u81 81),(R u40 Z2018 40),Z3012,Z4011⟩,⟨(R u32 Z1191 32),Z2247,Z3325,Z4113⟩⟩,⟨⟨Z300,(R u125 Z1480 125),Z2525,Z3784⟩,⟨Z694,(R u40 (R u34 Z1800 34) 40),Z2776,Z3914⟩,⟨(R u82 Z1012 82),(R Z2089 u9 9),Z3117,(R Z4034 u29 29)⟩,⟨(R (R Z1256 u9 9) u29 29),Z2268,Z3495,Z4129⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1546,(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨(R u32 Z789 32),Z1867,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3934⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3177,(R Z4054 u29 29)⟩,⟨(R u82 Z1319 82),Z2330,Z3578,Z4147⟩⟩,⟨⟨Z522,(R u34 (R u1 Z1666 1) 34),Z2670,Z3859⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),Z2966,Z3954⟩,⟨(R Z1153 u55 55),(R (R Z2219 u111 111) u123 123),(R u63 Z3246 63),Z4091⟩,⟨(R Z1366 u59 59),Z2359,Z3644,Z4163⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u32 Z1413 32),(R u40 Z2453 40),Z3741⟩,⟨(R Z614 u80 80),Z1766,(R u125 Z2731 125),Z3900⟩,⟨(R u18 Z971 18),(R u40 Z2025 40),Z3071,Z4022⟩,⟨(R u32 Z1199 32),Z2253,Z3337,Z4117⟩⟩,⟨⟨(R u79 Z334 79),(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R Z719 u80 80),(R u40 (R u34 Z1811 34) 40),Z2783,Z3918⟩,⟨(R Z1044 u29 29),(R u73 Z2106 73),(R (R Z3122 u123 123) u128 128),Z4040⟩,⟨(R u73 Z1267 73),Z2272,Z3506,Z4133⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u63 Z1571 63),(R (R Z2641 u119 119) u123 123),Z3832⟩,⟨(R u32 Z793 32),Z1881,(R (R Z2911 u104 104) u128 128),Z3938⟩,⟨(R u18 Z1095 18),Z2166,(R Z3198 u61 61),(R Z4058 u29 29)⟩,⟨(R u82 Z1329 82),Z2335,Z3614,Z4151⟩⟩,⟨⟨(R u73 Z542 73),(R u34 (R Z1729 u2 2) 34),Z2679,Z3866⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1958,Z2972,Z3958⟩,⟨Z1158,Z2224,(R u63 Z3267 63),Z4099⟩,⟨(R (R Z1389 u95 95) u123 123),Z2370,Z3684,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1429,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3759⟩,⟨(R u79 (R u73 Z645 73) 79),Z1777,Z2753,Z3906⟩,⟨(R u18 Z985 18),(R u40 Z2029 40),Z3091,Z4026⟩,⟨Z1212,Z2257,Z3417,Z4121⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u32 Z1514 32),(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨(R Z723 u80 80),(R u98 Z1829 98),Z2801,(R Z3924 u29 29)⟩,⟨Z1064,(R u34 Z2125 34),(R u127 (R u125 Z3154 125) 127),Z4044⟩,⟨(R u18 Z1293 18),Z2276,Z3536,Z4137⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u32 Z1620 32),(R (R Z2646 u119 119) u123 123),Z3839⟩,⟨(R u32 Z797 32),(R u40 (R u34 Z1906 34) 40),(R (R Z2933 u59 59) u61 61),Z3944⟩,⟨(R u82 Z1113 82),Z2185,(R u125 Z3208 125),(R Z4062 u29 29)⟩,⟨Z1337,Z2342,Z3619,Z4155⟩⟩,⟨⟨(R u79 (R u73 Z550 73) 79),(R u98 Z1739 98),Z2690,Z3875⟩,⟨Z934,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2990,(R Z3985 u29 29)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2230,(R u63 (R u32 Z3271 32) 63),Z4105⟩,⟨Z1394,Z2376,Z3716,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u32 Z1401 32),(R u63 Z2388 63),Z3725⟩,⟨Z572,Z1751,Z2700,Z3882⟩,⟨Z952,(R u40 Z2014 40),Z3003,Z3999⟩,⟨(R u32 Z1187 32),Z2240,Z3319,Z4110⟩⟩,⟨⟨Z293,(R Z1443 u96 96),Z2511,Z3765⟩,⟨Z671,(R (R Z1795 u67 67) u97 97),Z2762,Z3911⟩,⟨(R u82 Z1008 82),Z2070,Z3111,Z4031⟩,⟨(R Z1229 u96 96),Z2265,Z3488,Z4126⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z1525 u29 29),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1854,(R u40 Z2875 40),Z3931⟩,⟨Z1076,(R u34 Z2137 34),(R u127 (R u125 Z3165 125) 127),Z4049⟩,⟨(R u18 Z1306 18),(R u125 Z2310 125),Z3559,Z4144⟩⟩,⟨⟨(R Z511 u66 66),(R u32 Z1631 32),Z2656,Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1924 34),(R u125 Z2957 125),Z3951⟩,⟨Z1129,Z2198,(R Z3229 u128 128),Z4083⟩,⟨Z1355,Z2356,Z3639,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1407 32),Z2435,Z3737⟩,⟨Z611,Z1763,(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨(R (R Z967 u67 67) u81 81),(R u40 Z2019 40),Z3015,Z4017⟩,⟨Z1192,Z2249,Z3328,Z4114⟩⟩,⟨⟨Z316,(R u125 Z1482 125),(R (R Z2537 u81 81) u97 97),Z3786⟩,⟨Z695,(R u34 Z1801 34),Z2779,Z3915⟩,⟨Z1023,Z2091,(R (R Z3118 u123 123) u128 128),Z4036⟩,⟨(R (R Z1260 u9 9) u29 29),Z2269,Z3496,Z4130⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R Z1547 u96 96),Z2623,Z3828⟩,⟨Z790,Z1868,(R (R Z2907 u119 119) u128 128),Z3935⟩,⟨(R u18 Z1088 18),(R u98 Z2158 98),Z3194,(R Z4055 u29 29)⟩,⟨(R u82 Z1323 82),Z2331,Z3579,Z4148⟩⟩,⟨⟨Z532,(R u34 (R u1 Z1668 1) 34),Z2671,Z3860⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z2968,Z3955⟩,⟨(R Z1154 u55 55),(R (R Z2221 u111 111) u123 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4093⟩,⟨(R Z1367 u59 59),Z2367,Z3661,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1423,Z2458,Z3745⟩,⟨Z615,Z1768,(R u125 Z2735 125),Z3901⟩,⟨(R u18 Z974 18),(R u40 Z2026 40),Z3085,Z4023⟩,⟨(R u32 Z1200 32),Z2254,Z3339,Z4118⟩⟩,⟨⟨(R u79 Z335 79),Z1500,(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨(R Z720 u80 80),(R u34 Z1815 34),Z2793,Z3920⟩,⟨(R Z1048 u29 29),(R Z2111 u97 97),(R u127 (R u125 Z3151 125) 127),Z4041⟩,⟨(R u73 Z1273 73),Z2273,Z3517,Z4134⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u32 Z1607 32),(R (R Z2642 u119 119) u123 123),Z3833⟩,⟨(R u32 Z794 32),Z1892,Z2912,Z3939⟩,⟨(R u82 Z1103 82),Z2170,(R Z3199 u61 61),(R Z4059 u29 29)⟩,⟨(R u82 Z1331 82),Z2337,Z3615,Z4152⟩⟩,⟨⟨(R u79 Z544 79),(R u98 Z1735 98),Z2680,Z3868⟩,⟨Z917,(R u40 Z1959 40),Z2977,Z3959⟩,⟨Z1161,Z2226,(R u63 (R u32 Z3268 32) 63),Z4101⟩,⟨(R (R Z1390 u95 95) u123 123),Z2371,Z3686,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1430,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3760⟩,⟨(R u79 Z647 79),Z1778,Z2755,Z3907⟩,⟨(R u82 Z997 82),(R u40 Z2031 40),(R Z3092 u59 59),Z4027⟩,⟨Z1215,Z2258,Z3439,Z4122⟩⟩,⟨⟨Z353,(R u32 Z1515 32),(R u98 (R u82 Z2583 82) 98),Z3803⟩,⟨(R u79 Z761 79),(R u98 Z1839 98),Z2804,Z3926⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2128 34),(R u127 (R u125 Z3161 125) 127),Z4045⟩,⟨(R u18 Z1297 18),(R Z2297 u61 61),Z3540,Z4138⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u32 Z1623 32),Z2647,Z3840⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),(R Z3945 u29 29)⟩,⟨(R u82 Z1114 82),(R Z2191 u59 59),(R u125 Z3209 125),(R Z4063 u29 29)⟩,⟨Z1341,Z2343,Z3620,Z4156⟩⟩,⟨⟨(R u79 (R u73 Z551 73) 79),(R u98 Z1740 98),Z2691,Z3876⟩,⟨Z935,(R (R Z2006 u104 104) u111 111),Z2991,Z3989⟩,⟨(R (R Z1180 u95 95) u119 119),Z2231,(R u63 (R u32 Z3273 32) 63),Z4106⟩,⟨(R u32 Z1395 32),Z2378,Z3718,(R u32 Z1395 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
