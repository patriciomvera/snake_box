import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2457317 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 696397) (lf 130307900137643) (lf 3244397)) (node (lf 53330676293649) (lf 16175079625) (lf 9224480056519836844242) (lf 10200834072)) (node (lf 12684992683) (lf 123709622493337) (lf 68727329366109) (lf 14362722390)) (node (lf 66524279136297) (lf 133606435250403) (lf 3211569) (lf 14630559834))) (node (node (lf 5033517067) (lf 127008023044231) (lf 68727060930605) (lf 3506547)) (node (lf 56628540153895) (lf 133055538446547) (lf 136905641320629) (lf 138548666662936)) (node (lf 62126769446953) (lf 1558297154224275530) (lf 1139548161054572732) (lf 827446)) (node (lf 103916399648939) (lf 13208364209916567371846) (lf 3408193) (lf 16643981413))) (node (node (lf 1761433) (lf 12175328511995280900106) (lf 7584211051) (lf 3391869)) (node (lf 11879653543) (lf 9003002018649834406036) (lf 1117028513516142806) (lf 136349911810076)) (node (lf 63225878470707) (lf 68725718556701) (lf 8658034801) (lf 133053390143546)) (node (lf 68723839311901) (lf 66528037642343) (lf 3408215) (lf 138555109113976))) (node (node (lf 1794235) (lf 1941709) (lf 16175177905) (lf 11678122000)) (node (lf 129205167055019) (lf 53332287348821) (lf 1121531563521933496) (lf 15033720928)) (node (lf 16443220149) (lf 9298154428528259072156) (lf 3383707) (lf 15435874371)) (node (lf 4228341815) (lf 1117020816129196200) (lf 3490145) (lf 4228341815)))) (node (node (node (lf 10872766598) (lf 1745101) (lf 1126029664987136202) (lf 3211631)) (node (lf 1368227) (lf 1728595) (lf 9224471048769685307570) (lf 102264782405656)) (node (lf 11879686285) (lf 136904298930329) (lf 14020102025498824900700) (lf 15436464230)) (node (lf 66524816023577) (lf 827491) (lf 3473719) (lf 133055537627226))) (node (node (lf 13624500363) (lf 7047028807) (lf 139104396091627) (lf 3342709)) (node (lf 127005338443943) (lf 7852466261) (lf 139104933028021) (lf 10469425180)) (node (lf 132503030849709) (lf 1126020867820241098) (lf 1056863) (lf 16241279030)) (node (lf 1548349) (lf 135805324288167) (lf 3522881) (lf 133056342933606))) (node (node (lf 1253401) (lf 15772377291) (lf 1974385) (lf 3539325)) (node (lf 15637815465) (lf 12617996333166656897094) (lf 66527500640313) (lf 442403)) (node (lf 133052988022946) (lf 139103322218715) (lf 8657969217) (lf 14362001472)) (node (lf 103916399599773) (lf 66527500754985) (lf 3539287) (lf 103916399599773))) (node (node (lf 10478164998020239958036) (lf 1843405) (lf 64329148555315) (lf 9664225296)) (node (lf 8633859947400709554314) (lf 66526426882073) (lf 16980599027) (lf 16107044899)) (node (lf 11437260579666835947558) (lf 1843297) (lf 3178789) (lf 16643981379)) (node (lf 35737953509409) (lf 61030211084331) (lf 3309923) (lf 35737953509409)))) (node (node (node (lf 1368199) (lf 56630687883271) (lf 1126029114627145898) (lf 3441009)) (node (lf 10773348927599370633250) (lf 102157552558725185994768402) (lf 66528306159669) (lf 119856968712216)) (node (lf 96768768688294) (lf 9150562459341049888920) (lf 139105067245805) (lf 16644423800)) (node (lf 101716906541208) (lf 1892455) (lf 3391803) (lf 126458870415456))) (node (node (lf 11879456909) (lf 15638012103) (lf 139104127639725) (lf 3424633)) (node (lf 1035923583015338118) (lf 14832804051) (lf 1117027414004367540) (lf 117658213859356)) (node (lf 132503030833297) (lf 68725987057755) (lf 778303) (lf 12482797626)) (node (lf 68723839311931) (lf 127008828350631) (lf 3227973) (lf 133056611369066))) (node (node (lf 1286283) (lf 6241755211) (lf 62129722695729) (lf 3441023)) (node (lf 58827831861259) (lf 14564384979) (lf 13872528070709319761976) (lf 524323)) (node (lf 7852171315) (lf 139103322218709) (lf 3227907) (lf 15704342592)) (node (lf 139100905906333) (lf 108807751488355205353373736) (lf 3473755) (lf 139100905906333))) (node (node (lf 35736342732825) (lf 1974473) (lf 1666395641519685682) (lf 9664503824)) (node (lf 3020251149) (lf 136903762043093) (lf 16846315755) (lf 16643981347)) (node (lf 1515577) (lf 12987084341976450695200) (lf 3309861) (lf 14362124374)) (node (lf 96718788228421268288176160) (lf 61030076801067) (lf 3457383) (lf 96718788228421268288176160)))) (node (node (node (lf 40134926016521) (lf 127008023060679) (lf 62129722712109) (lf 3539313)) (node (lf 1482921) (lf 133605361377491) (lf 112434676543674628493180980) (lf 128653061865496)) (node (lf 1450033) (lf 12765570287955625001034) (lf 139104664395965) (lf 548918)) (node (lf 11584834534455804051498) (lf 61029942616103) (lf 3522875) (lf 136354475212896))) (node (node (lf 10182981059645284720658) (lf 15638143177) (lf 1135039063399416012) (lf 3539321)) (node (lf 3825606697) (lf 14564368533) (lf 16712130775) (lf 126454307012636)) (node (lf 1466419) (lf 53332555767837) (lf 8658067577) (lf 12483076154)) (node (lf 35738221977629) (lf 1044962122311188646) (lf 3211591) (lf 136355548954736))) (node (node (lf 14698127499) (lf 14832738507) (lf 13577380161132323209264) (lf 83572547584016)) (node (lf 96218878664843) (lf 16577650899) (lf 136905775456473) (lf 14362632278)) (node (lf 12685058227) (lf 139103322218653) (lf 3449251) (lf 16912449600)) (node (lf 1135011022429847708) (lf 136904835915945) (lf 3375457) (lf 1135011022429847708))) (node (node (lf 53330676293661) (lf 1974417) (lf 138005152948451) (lf 133050571571216)) (node (lf 7315267629) (lf 136903762043081) (lf 16846250171) (lf 1425462)) (node (lf 35737953558569) (lf 1859683) (lf 3457321) (lf 133055269191766)) (node (lf 614467) (lf 13355938164155175485482) (lf 3342697) (lf 614467))))) (node (node (node (node (lf 1138823) (lf 11953940565911115726914) (lf 138004481728715) (lf 3309933)) (node (lf 319523) (lf 15101141137) (lf 9224480056519836844210) (lf 10939990040)) (node (lf 11611234445) (lf 136903762026649) (lf 68727329366077) (lf 14631157850)) (node (lf 66524279136281) (lf 128658297348258) (lf 3359031) (lf 126458467762266))) (node (node (lf 13624254603) (lf 1035945575462789254) (lf 110016382146554406048989228) (lf 3539315)) (node (lf 56628540137479) (lf 1744981) (lf 139104664576213) (lf 10469269532)) (node (lf 62126769446929) (lf 14832853203) (lf 1139548160517701820) (lf 15435874358)) (node (lf 12685107371) (lf 13208364209916567371814) (lf 3440961) (lf 16912449637))) (node (node (lf 14429659271) (lf 14698520779) (lf 7584211047) (lf 3416479)) (node (lf 12416524455) (lf 1761367) (lf 2039929) (lf 138548935098396)) (node (lf 63225610002451) (lf 68725718491165) (lf 8658034785) (lf 136351925076026)) (node (lf 95509714816837451367415836) (lf 62129454243913) (lf 3424599) (lf 95509714816837451367415836))) (node (node (lf 14698373259) (lf 15906611405) (lf 16175145137) (lf 9664118800)) (node (lf 129204361715851) (lf 53332287348809) (lf 1121531563521802424) (lf 15436374118)) (node (lf 9002857885867424759956) (lf 6510338139) (lf 3277077) (lf 15704342595)) (node (lf 35738222010417) (lf 1117024664621220008) (lf 3514795) (lf 35738222010417)))) (node (node (node (lf 1105927) (lf 14228750536) (lf 1126029664987136170) (lf 3285391)) (node (lf 1400995) (lf 63227757764691) (lf 9224480055968940048562) (lf 10201071640)) (node (lf 15906250925) (lf 136903761928345) (lf 14020102025498824900668) (lf 15704899690)) (node (lf 66524279021593) (lf 860261) (lf 3506487) (lf 136354072559706))) (node (node (lf 42333143965709) (lf 7047159881) (lf 132507057873101) (lf 3252619)) (node (lf 127005338427527) (lf 5973385237) (lf 136905641074869) (lf 102265050841116)) (node (lf 97318524493969) (lf 1810525) (lf 1056831) (lf 16643981366)) (node (lf 35738222026805) (lf 128108608413863) (lf 3547567) (lf 136354877866086))) (node (node (lf 48932092846101) (lf 14698504331) (lf 62129856946281) (lf 3359103)) (node (lf 15637881001) (lf 1540282755513507922) (lf 13872528070710125199448) (lf 1335350)) (node (lf 133053390676130) (lf 139103053766869) (lf 8657838145) (lf 14630469696)) (node (lf 139100906021037) (lf 66528037642313) (lf 3359067) (lf 139100906021037))) (node (node (lf 10478164998020239958028) (lf 1974477) (lf 64329148424243) (lf 117657408552976)) (node (lf 8633913990596238000266) (lf 66526963769417) (lf 16980599019) (lf 16107462768)) (node (lf 1396149973103861810) (lf 53332555800609) (lf 3195173) (lf 16912449603)) (node (lf 96716463925156082222497824) (lf 59930565173323) (lf 3342691) (lf 96716463925156082222497824)))) (node (node (node (lf 1630343) (lf 12027664485213765386246) (lf 1941613) (lf 3457393)) (node (lf 1384611) (lf 120410953392339) (lf 68727329415221) (lf 123155503644696)) (node (lf 11812593834) (lf 9150593986187843141784) (lf 139105067245789) (lf 16912859260)) (node (lf 136351858458792) (lf 57731273482311) (lf 3440955) (lf 128657893703776))) (node (node (lf 96766755176584) (lf 1777865) (lf 139104396091597) (lf 3449251)) (node (lf 1384489) (lf 16443416787) (lf 1135041812513849524) (lf 119857237147676)) (node (lf 1080961229026328720) (lf 53332555816989) (lf 1720445433782452286) (lf 117660227125306)) (node (lf 68723570860085) (lf 135805189808295) (lf 3293509) (lf 136355146301546))) (node (node (lf 1532061) (lf 7315497035) (lf 13577380161132323242088) (lf 3473791)) (node (lf 10994520700901422022666) (lf 135804250415303) (lf 136905775554793) (lf 1335360)) (node (lf 3825639445) (lf 123709890928797) (lf 3326211) (lf 16107044928)) (node (lf 851282596235411612) (lf 136905372803303) (lf 3490139) (lf 851282596235411612))) (node (node (lf 53328528777241) (lf 1646737) (lf 1666395090623021106) (lf 126453501706256)) (node (lf 7315234859) (lf 119311441764505) (lf 16846315739) (lf 16644333688)) (node (lf 35737953558581) (lf 12987084341976450662432) (lf 3326245) (lf 126458199326806)) (node (lf 96718788228421268019740704) (lf 13355938164705535475786) (lf 3506535) (lf 96718788228421268019740704)))) (node (node (node (lf 900812294115631238) (lf 15503909063) (lf 68726792478797) (lf 3359091)) (node (lf 1482925) (lf 119861130461395) (lf 112434676557187076642734132) (lf 131951596797976)) (node (lf 35737416605713) (lf 12765570287955625001034) (lf 139104127525053) (lf 14362001462)) (node (lf 1414164371881812018) (lf 57731273252903) (lf 3277117) (lf 138553498501216))) (node (node (lf 99516339658901) (lf 1663051) (lf 1080994218401956012) (lf 3187075)) (node (lf 7046832169) (lf 16443482325) (lf 16577880295) (lf 128653330300956)) (node (lf 32439284441139) (lf 68725987057741) (lf 8658067569) (lf 126456320278586)) (node (lf 68723839311925) (lf 1108013067185733798) (lf 3342667) (lf 138554572243056))) (node (node (lf 14698373277) (lf 15906480331) (lf 13577380161132188991536) (lf 85771570872336)) (node (lf 129204361732267) (lf 16577650887) (lf 136905641238745) (lf 14630469667)) (node (lf 16443154611) (lf 139103053717661) (lf 3482023) (lf 14362001475)) (node (lf 1135011022027194524) (lf 136905372803273) (lf 3408225) (lf 1135011022027194524))) (node (node (lf 35736342700049) (lf 16175079629) (lf 134706483716307) (lf 136349106503696)) (node (lf 7315365933) (lf 119311441666201) (lf 16846119099) (lf 12483674170)) (node (lf 35737953558553) (lf 63229100089443) (lf 3162411) (lf 136353804124246)) (node (lf 680003) (lf 130307900334283) (lf 3391851) (lf 680003))))) (node (node (node (node (lf 1335431) (lf 1679561) (lf 129207851638955) (lf 3342701)) (node (lf 352291) (lf 16174882961) (lf 9224480056519836713138) (lf 11678187544)) (node (lf 15906218155) (lf 136904298930377) (lf 68727329235005) (lf 15033811040)) (node (lf 66524816023605) (lf 133056343859362) (lf 3408183) (lf 128657491050586))) (node (node (lf 1400971) (lf 1646665) (lf 110016824868412175078228012) (lf 3277173)) (node (lf 10847144904496058220550) (lf 7852433491) (lf 139104664576181) (lf 10940022812)) (node (lf 11216124826914660876304) (lf 14698569931) (lf 1139544861982818492) (lf 15704342582)) (node (lf 12550824107) (lf 13208364209366475784230) (lf 3473729) (lf 128658296356966))) (node (node (lf 1761415) (lf 15772262603) (lf 7449960551) (lf 3441021)) (node (lf 15637749927) (lf 52232775721043) (lf 66528306077785) (lf 1425443)) (node (lf 133603213615283) (lf 123709890978005) (lf 8658034753) (lf 138550948364346)) (node (lf 103916399665309) (lf 62129454243881) (lf 3473751) (lf 103916399665309))) (node (node (lf 119859250954378) (lf 1663175) (lf 132506990739632) (lf 102264245534736)) (node (lf 129205167022219) (lf 66526963769431) (lf 1121531562716496056) (lf 15704342563)) (node (lf 31339772796967) (lf 6510338135) (lf 3391773) (lf 16107044931)) (node (lf 35738222010401) (lf 1925227) (lf 3539297) (lf 35738222010401)))) (node (node (node (lf 4765048839) (lf 1630279) (lf 1062978719843958954) (lf 3375473)) (node (lf 1466531) (lf 63228026216531) (lf 2007157) (lf 10201096216)) (node (lf 15906349229) (lf 9150593986187843240136) (lf 14020102025498824769596) (lf 16107552880)) (node (lf 136901614280857) (lf 893029) (lf 3522871) (lf 138553095848026))) (node (node (lf 918828891648401546) (lf 1646791) (lf 132507057873069) (lf 3375481)) (node (lf 783718705347707014) (lf 7852499029) (lf 139104664330421) (lf 10469507100)) (node (lf 132503030849705) (lf 53332555817045) (lf 909407) (lf 16912449590)) (node (lf 35738222026797) (lf 135805190037703) (lf 3178821) (lf 138553901154406))) (node (node (lf 14563877013) (lf 15772246155) (lf 62129856946225) (lf 3383707)) (node (lf 1400875) (lf 1540282755513507910) (lf 13872528070710125199416) (lf 12482723875)) (node (lf 1482805) (lf 121510733455517) (lf 3162371) (lf 15033172032)) (node (lf 139100906021021) (lf 66528037642281) (lf 3391835) (lf 139100906021021))) (node (node (lf 990895282651824268) (lf 1679505) (lf 1666395641519816786) (lf 119856431841296)) (node (lf 1417261) (lf 66526963769369) (lf 16980599003) (lf 16241279011)) (node (lf 1396149973103861798) (lf 12987084341976450695256) (lf 3227941) (lf 119861129461846)) (node (lf 96718788228421268288241712) (lf 59930565173291) (lf 3359079) (lf 96718788228421268288241712)))) (node (node (node (lf 13356032135) (lf 14430052551) (lf 68727060930667) (lf 3482023)) (node (lf 1417379) (lf 133605092925651) (lf 68727597867093) (lf 10201374744)) (node (lf 11812593830) (lf 1794139) (lf 139105067180221) (lf 12482723894)) (node (lf 1531963) (lf 57731273482279) (lf 3473723) (lf 131956428636256))) (node (node (lf 5570207763) (lf 1908937) (lf 139104396091565) (lf 3473785)) (node (lf 3288670247) (lf 14832836821) (lf 16712130803) (lf 123155772080156)) (node (lf 1080961229026295952) (lf 68725718605853) (lf 2056439) (lf 119859250413626)) (node (lf 33539064438813) (lf 1108013067185963206) (lf 3342661) (lf 138554169589866))) (node (node (lf 1794205) (lf 7315628109) (lf 111225898279995991999184944) (lf 3506559)) (node (lf 10994736873683535806474) (lf 135804116164807) (lf 136905775554777) (lf 1335363)) (node (lf 7852204085) (lf 139103322218701) (lf 3350935) (lf 16241279040)) (node (lf 1135011022429913260) (lf 132506789404873) (lf 3539291) (lf 1135011022429913260))) (node (node (lf 35736342732817) (lf 1974497) (lf 135806129692899) (lf 128652524994576)) (node (lf 4094042157) (lf 123709622509769) (lf 16846315707) (lf 16912449571)) (node (lf 31339772813337) (lf 15101305049) (lf 3162407) (lf 128657222615126)) (node (lf 96718788228420168508112928) (lf 13355938164705535475754) (lf 3178857) (lf 96718788228420168508112928)))) (node (node (node (lf 900812294652502150) (lf 14430036103) (lf 68726792478765) (lf 3391859)) (node (lf 98967590600866) (lf 133055269994707) (lf 139104933028083) (lf 133051108442136)) (node (lf 62126769446957) (lf 1558297154291458130) (lf 1139548161054703836) (lf 14630469686)) (node (lf 1414164371881812010) (lf 61029808365639) (lf 3350935) (lf 16107044965))) (node (node (lf 117108525703317) (lf 58829979623499) (lf 1135037413930401964) (lf 3219847)) (node (lf 7046897705) (lf 14832803989) (lf 16577880279) (lf 131951865233436)) (node (lf 63225610018867) (lf 53332555702301) (lf 8658067553) (lf 128655343566906)) (node (lf 35738221912093) (lf 1108012517094375590) (lf 3162451) (lf 136355683172466))) (node (node (lf 1532043) (lf 13758980237) (lf 16175177961) (lf 9663963152)) (node (lf 129205167038635) (lf 1108004270019068102) (lf 136904835801273) (lf 14631067738)) (node (lf 12685090997) (lf 139103053652125) (lf 3514795) (lf 14630469699)) (node (lf 4362592315) (lf 136905372803241) (lf 3440993) (lf 4362592315))) (node (node (lf 53328528744465) (lf 15101173905) (lf 135805995344083) (lf 138548129792016)) (node (lf 7315234829) (lf 136903762043033) (lf 9298289549712696230074) (lf 1425472)) (node (lf 66524816023607) (lf 106993846205060452603936802) (lf 3244331) (lf 138552827412566)) (node (lf 811075) (lf 130307900334251) (lf 3457387) (lf 811075))))) (node (node (node (node (lf 1335435) (lf 1745097) (lf 138004481532075) (lf 3162479)) (node (lf 811043) (lf 1080987069563076752) (lf 9076897096180008894642) (lf 10200989720)) (node (lf 12685025453) (lf 123709622395033) (lf 68726792364093) (lf 1425509)) (node (lf 66524279119897) (lf 133056612294818) (lf 3424567) (lf 131956025983066))) (node (node (lf 1663115) (lf 5973286983) (lf 110016824881924623227781164) (lf 3309941)) (node (lf 96218610196615) (lf 6241853525) (lf 139104933028053) (lf 11678220316)) (node (lf 97318524526737) (lf 16846119115) (lf 1056879) (lf 16107044918)) (node (lf 1126003273486450858) (lf 128108608643239) (lf 3506497) (lf 131956831289446))) (node (node (lf 14362542214) (lf 129207314784459) (lf 1648379043718709350) (lf 3506557)) (node (lf 12416589993) (lf 48934106587207) (lf 66528305946681) (lf 1425571)) (node (lf 102266662445218) (lf 123709890977997) (lf 8657969249) (lf 548928)) (node (lf 139100906021045) (lf 66527500755017) (lf 3490135) (lf 139100906021045))) (node (node (lf 1286173) (lf 1654982) (lf 1990771) (lf 9664200720)) (node (lf 6862972516324592599178) (lf 53332287348761) (lf 1121530463204868280) (lf 15704809578)) (node (lf 34638441930791) (lf 6376087639) (lf 3522845) (lf 16241279043)) (node (lf 35738221944865) (lf 61030211084363) (lf 3195235) (lf 35738221944865)))) (node (node (node (lf 1122439) (lf 56630687899719) (lf 1126029664986939562) (lf 3408241)) (node (lf 1859747) (lf 63228026183699) (lf 68727597867123) (lf 117657945423896)) (node (lf 97318524510375) (lf 8265118743802991411352) (lf 14020102025498287898684) (lf 16241770610)) (node (lf 136901614182553) (lf 958565) (lf 3359035) (lf 15033213024))) (node (node (lf 1187857) (lf 14564270279) (lf 139104127639757) (lf 3408249)) (node (lf 1035920284480454790) (lf 14564368595) (lf 1135043461982863540) (lf 10469531676)) (node (lf 132503030849681) (lf 53332555817037) (lf 909375) (lf 12482773050)) (node (lf 35738222026781) (lf 135805190037671) (lf 3195205) (lf 131957099724906))) (node (node (lf 972878684850651272) (lf 1053962173263995018) (lf 62129856913457) (lf 3408255)) (node (lf 58827831877675) (lf 1540282755446358086) (lf 13872528070710125068344) (lf 12483584058)) (node (lf 4094074931) (lf 139103053766861) (lf 3187075) (lf 15435874368)) (node (lf 139100905971869) (lf 108807456308923179341512744) (lf 3440987) (lf 139100905971869))) (node (node (lf 18143888220177) (lf 1843401) (lf 1666395641519816754) (lf 123154966773776)) (node (lf 4094009387) (lf 123709622509781) (lf 16980598971) (lf 16241680498)) (node (lf 1396149973036711974) (lf 106390194929471084095537184) (lf 3260709) (lf 123159664394326)) (node (lf 96718788228421268288241696) (lf 59930564976683) (lf 3424615) (lf 96718788228421268288241696)))) (node (node (node (lf 22541129293831) (lf 15503794375) (lf 62129722712141) (lf 3506545)) (node (lf 1417385) (lf 133605361361107) (lf 112434528969722038816768052) (lf 126454038577176)) (node (lf 11745444006) (lf 51133398278219) (lf 139104664527037) (lf 524342)) (node (lf 33539064487979) (lf 61029942616135) (lf 3506491) (lf 133055940280416))) (node (node (lf 5570453523) (lf 1646729) (lf 132507057627309) (lf 3506553)) (node (lf 3825541159) (lf 16443449557) (lf 16712130791) (lf 10469810204)) (node (lf 1080961228892078224) (lf 68725987057749) (lf 2048246) (lf 123157785346106)) (node (lf 68723570860061) (lf 1108013067185963174) (lf 3162439) (lf 133057014022256))) (node (node (lf 12550643851) (lf 1679563) (lf 13577380161132323242032) (lf 3539327)) (node (lf 102816082665643) (lf 14430134471) (lf 136905775554745) (lf 14362001443)) (node (lf 12416622771) (lf 123709890863261) (lf 3416479) (lf 16643981376)) (node (lf 1135011022429913244) (lf 136904835915977) (lf 3318163) (lf 1135011022429913244))) (node (node (lf 53328528777233) (lf 1843345) (lf 135806129692883) (lf 131951059927056)) (node (lf 3288702989) (lf 136904298930391) (lf 16846250203) (lf 16912769148)) (node (lf 66524279136309) (lf 15101296856) (lf 3424553) (lf 131955757547606)) (node (lf 581699) (lf 13355938164705535279146) (lf 3211625) (lf 581699)))) (node (node (node (lf 2885787659) (lf 15503777927) (lf 68727060930637) (lf 3424627)) (node (lf 1368103) (lf 133055538430163) (lf 136905641320661) (lf 136349643374616)) (node (lf 35737416572945) (lf 1558297154291458122) (lf 1139548161054703804) (lf 15033172022)) (node (lf 1414164371814629418) (lf 61029808136231) (lf 3375425) (lf 16241279077))) (node (node (lf 1253511) (lf 58829979607051) (lf 1135039063399170220) (lf 3375485)) (node (lf 89464347826477860678582280) (lf 16443416725) (lf 16577781975) (lf 133051376877596)) (node (lf 32439284424723) (lf 68725987057693) (lf 8658067521) (lf 131953878499386)) (node (lf 68723839311917) (lf 1908841) (lf 3359063) (lf 138554706460786))) (node (node (lf 1794187) (lf 1810637) (lf 132507057856689) (lf 10939924496)) (node (lf 102816082649227) (lf 1777753) (lf 1121531563521933528) (lf 15033172003)) (node (lf 16443187381) (lf 8265136760400524181660) (lf 3547567) (lf 15033172035)) (node (lf 4362592311) (lf 1080992019110232232) (lf 3473761) (lf 4362592311))) (node (node (lf 53330676293657) (lf 16174915729) (lf 135805995344051) (lf 85772107743256)) (node (lf 11879686315) (lf 136904298930389) (lf 2072701) (lf 1425475)) (node (lf 31339772715033) (lf 106994141370980030466244642) (lf 3326251) (lf 123159932829786)) (node (lf 630857) (lf 138004616011947) (lf 3178861) (lf 630857))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bf23e1c38d0849 0x1f1e33087c58246 0x99a3e4c2330415 0x1f1c22c47cb845a) (w 0x1c24221870c8f9b 0x1f46326859e8f9f 0x18c22d4c55f0b51 0x1f562d187d38c66)) (q (w 0x1f5e31886330c21 0x82a3ecc12303e5 0x77c37c42fb85f6 0x18c431985dc8fb7) (w 0x1f7e26783730fbb 0x14ca3f0c3c10995 0x18b23f1c5610c96 0x19342ec47e58c9a))) (q (q (w 0x1fa6326864a8fcf 0xdcc3f5c5330bb2 0x163e326858e8fdb 0x175c2b847ef8bb2) (w 0x1fc610180910b66 0xe943f9c55b0be1 0x1fa63f4862c8feb 0x18b426647f78a66)) (q (w 0x1f963f285828ff3 0xf8a3fdc2490651 0x95c3e447fd818a 0x2006326860c8fff) (w 0x9cc10548038c96 0x18ac300480584da 0x109610184250b62 0x14ca2d8c0e1022d)))) (q (q (q (w 0x157c32b46558caa 0x6bc36048078a66 0x202e10682669013 0x1c52406c1af0d79) (w 0x1e9a407c1dd03be 0x1db2408c441088a 0x1dfa409c36306ca 0x204e409876f06ce)) (q (w 0x1f3240ac7ff04cd 0x132422c47cd8782 0x176430681f306e6 0x23400444c98b3e) (w 0x20660be8168902f 0x206e11883ab07c1 0x17b240ec1b103d9 0x51a2f6c4531002))) (q (q (w 0x41428f480182ae 0x163c2cf481f8202 0x208e1e984649043 0x1212412c2fd09c9) (w 0x190c2ed4827893a 0x12fc29b48298c82 0x20b636c80089057 0x7c2417c5610c7d)) (q (w 0x178c2f0483183ba 0xdc441ac5a71067 0x20e62ac8586906f 0x20ee32086430b41) (w 0x164004483d83e2 0x210632685ca907f 0x15742cb48438bb2 0x16463218590908b))))) (q (q (q (q (w 0x1cda422c8450ba5 0x1e6a423c72f0a96 0x152c3a548498a7e 0x20fc39a484b8efe) (w 0x1b74004483f8d9e 0x20fc02d8057109b 0x213e420863e907f 0x1df2428c83703e1)) (q (w 0x22429c78d06ce 0x1b4c00448558dee 0x2166370800890af 0x144367c6cf0011) (w 0x158c305856e90b7 0x82a01cc0390122 0xd541a8856384de 0xd1c2b1485d86ee))) (q (q (w 0x2186328853290bf 0xc04431c2690415 0x219e42e8865860e 0x82a403c8070b19) (w 0xbea434c35506a2 0xb6c13342f385e6 0xd9c38e42fb8a6e 0x17c004486b8e36)) (q (w 0x160e326858290db 0x167a437c7d5099d 0x21ce0b688718b06 0xca22aec55d0b15) (w 0x21d627683490ffe 0x16fa43bc6330b85 0x21ee31688798c9a 0x194a43ec6cb0011)))) (q (q (q (w 0x364089487f8c2a 0x1c6c0be877a9103 0xd3c10548838e92 0x1c6c172872a910b) (w 0x21e42ec48878e3e 0x222e32186409113 0x16fa446c2fd09c5 0x5f43cc488f8fa2)) (q (w 0x272448c71f0e9a 0x16b410148938db2 0x1bde37b809c912b 0x15ca44bc05d102d) (w 0x215a2aac0910aaa 0x1274271457380ba 0x226e27785369133 0x2244ec83503e1))) (q (q (w 0x13b429b489f80ba 0x228e2c885849143 0x229e0b788a58336 0x102a454c49d0905) (w 0xa0443448ab8702 0x173632185cc915b 0x137a457c2750f75 0x1d5a458c4b5093a)) (q (w 0x1dca459c5410a92 0x1d5a45ac77707a6 0x1e6245bc74d0a86 0x22de45b854b0a8a) (w 0x1e0a45cc24b0651 0x6bc36148bb851a 0x1f4432548bd8362 0x1ae23e8c53303e2)))))) (q (q (q (q (q (w 0x1d0245fc73b035e 0x1c4a460c6bf035e 0x22461c6a70382 0x37c08948c58d8e) (w 0x119411a83e0918f 0x111422187ae9193 0x23362ad86129197 0x233e38684410e15)) (q (w 0x234638082e50e21 0x1ad43cd83350efd 0x404086840e91a7 0x235e130843e91ab) (w 0x23661038209050d 0x236e22987d709a1 0x164c30fc6330c3d 0x99c12b824e91bb))) (q (q (w 0x2386326861a91bf 0x238e286883b03dd 0x186a472c139034d 0x874133482f905e) (w 0x23a62c7862c91cf 0x1eda475c0450011 0x1ea2476c777097a 0x1de2477c4bf097a)) (q (w 0x23c647787730976 0x1424479c88b0c5d 0x8ec40548f5899a 0x23e6410819a91ef) (w 0xefc26648fb83de 0x23fe17684ce91fb 0x5aa480c6430c39 0x14c430e85570b0a)))) (q (q (q (w 0x5ac3f284ce8aaf 0x14a42ab8471058a 0x186c23742c58a62 0x155e2cf81390ac2) (w 0x186e3d584bf0ef5 0x186c25b84b90ee5 0x1ecc0be87508c37 0x12d425c87788c3b)) (q (w 0x1ef425e877a9207 0x12f439449059206 0x153400049078e36 0x8b4111454d8a9e) (w 0x2426445860e8a9f 0x1f94268490b8a1e 0x184409490d82da 0x153e2a78266921f))) (q (q (w 0x45c08a80ff01d5 0x2400887011223 0x22404581169227 0x1a7a488c911122b) (w 0x67248bc17b02fa 0x6c40f789199042 0x1bf248dc5310a52 0x82a48ec6f902fa)) (q (w 0x5040cf491f84e2 0x157c2cc49218a62 0x1666247850c8abf 0x1a3a491c0451099) (w 0x60c47f492582f6 0x239e12488e691ff 0x99a493c01304cd 0x23c1c243ad875a))))) (q (q (q (q (w 0x24ae2c7863e9253 0x1622496c2490821 0x93413345898ab6 0x940138410925f) (w 0x102a499c5351263 0x92413349358826 0x24e60f9874c926f 0x24ee0a0848f0589)) (q (w 0x134249ec2491025 0xf04268493f8fba 0x250e214840a9283 0x45a2adc55b0b49) (w 0x4524a2c09f019a 0x6bc47d4947802a 0x44a4a4c5310a52 0x156c309494b81c2))) (q (q (w 0x184e37088ea8ab7 0x1b724a6c93d004e 0x25341b188eb0492 0x148236ec93d004e) (w 0x14724a6c48d0352 0x5044a4494f8852 0x25460a084729293 0x254e25b84b50709)) (q (w 0x1044045802511d5 0x204c25f84bd1252 0xa1a4aac6dd0a6a 0x2212143c267042a) (w 0x255e19488858696 0x4c416836510b1 0x256602f826705b6 0x12c236ec9550dba)))) (q (q (q (w 0x12342904955856e 0xca410a888492b7 0x17f210ac53504ce 0x42c08945fd8c2a) (w 0x257e083811292bb 0x30408949618202 0x30400880ae92c7 0x8524b2c113022e)) (q (w 0x9408b421585aa 0x17c24b4c91112cf 0x58425845898b12 0x1b1a4b5c5230a3a) (w 0x66a4b6c009122a 0x1144b6496f8282 0x1c3a4b9c02712e3 0x1b2c47549758226))) (q (q (w 0x17ee32185fa8d97 0x25ce16d897304cd 0x14d41a582970651 0x25cc4ac881292ef) (w 0x12240ac814692b3 0x244438249798a42 0x256436e88130496 0x25e24bdc97306ca)) (q (w 0x444bd49798a6a 0x25cc409824b0012 0x1841b289590dc2 0xa72370c9731026) (w 0x118421d497b8566 0x243e4b9890e92fb 0x25fe30d837b1209 0x204c4ac824b1225))))))) (q (q (q (q (q (q (w 0x243c37086d90dba 0x157c0cc46d992e6 0x15642c381688dbb 0x161e15d85228ab3) (w 0x16b42dec63b0b79 0x1b8610182910b5b 0xddc42fc34510bd 0x14c429487d8921f)) (q (w 0x244e29489408fb3 0x143a4a0c09f02d9 0x17c42b4959882a 0x26060c1875692e7) (w 0x1b4c4c1c01110d9 0x26163a483670e96 0x17ba4c3c41508ad 0x86c13345ef8c66))) (q (q (w 0x218e13788629313 0x1ab24c5c3470415 0xbbc1bb498d836e 0x2bc0128962931f) (w 0x14d416e821b0162 0xbbc36988eb05f6 0x2c60088863130a 0x1d341b189830e95)) (q (w 0x44a058c6d30162 0xb5c13342fb804a 0x4da058c0b1130a 0x9c42b49838136) (w 0xdda058c0110162 0xbd41054985856e 0xc1410542f585de 0x2646158820a860b)))) (q (q (q (w 0x137c272815f0965 0x262e1a2898a9327 0x133a4cac4fb0a6d 0x25a437e499785d2) (w 0x4d404b81329333 0x1d3c1bd87508267 0x228e451816a826b 0x137a4cdc6d311d5)) (q (w 0x32c1ef499d891a 0x1bf24cfc4df09c6 0x45a4b3c0b112ce 0x259c47549a181c6) (w 0x2c44cc46d38da6 0xd9c3a580610492 0x25ca058c6d30e92 0xd9c058874b124e))) (q (q (w 0x22058c6d30e92 0x50445146838d06 0x143a369c5311242 0x222b0c5610c7e) (w 0xa0410540938126 0x248612f83769147 0x259e10282090622 0xdda474c8e91225)) (q (w 0xadc28e49138466 0x1ccc1b387349333 0x1dcc1b387829347 0x1c041b38702934b) (w 0x1a3c1b38690934f 0x105419a850e9353 0xd9c3c349ab8a52 0x152c3ac49ad8eee))))) (q (q (q (q (w 0x22741b749af8a7a 0x185e2f18616913b 0x12024d8c4bd0a6d 0x12d444c49b38576) (w 0x137c06584e29133 0x5ac43881f28197 0x26d6290871290e3 0x24a24dbc1b70339)) (q (w 0x1fa426749b98762 0x26ee24787e98a66 0x193a4dec7eb06dd 0x14cc18c89bf8b9a) (w 0x27061b1853d0662 0xe1625e84bf0709 0x270e11a822d0775 0x7ba4e2c10d0a39))) (q (q (w 0x7ba4e3c53f0382 0x14ca437c54510de 0x172a4e4c7db0a92 0xfca2b0c3190ac2) (w 0xdca4e5c441082a 0x13824e6c2cd1112 0xc0410549cf896e 0xbfc18249d1860e)) (q (w 0x228e13d88a2860b 0x8cc23284370415 0x82c130840c886f 0x69a4e9c2330ffe) (w 0x14da4eac15b02c2 0x13a428e49d789ea 0x276e198831e93b3 0xdba4b1c963022d)))) (q (q (q (w 0x18824eec31d1086 0x277e2e9846d0bc6 0x10224f0c44f0999 0x278e122842f885e) (w 0x143a30bc6170bc1 0x114a4f2c37103ce 0x201c0b543c38786 0x15762ae85c6900f)) (q (w 0x1a9a329c6530a65 0x10a438949e7807a 0x55c216809c93d3 0x27ae27180cb133e) (w 0x150429c89e90e19 0x1cc02886a693d3 0x27be327853293db 0x1a9a4f8c33f1379))) (q (q (w 0xcc41998713039a 0x26d619889b513e7 0x26d24fac3311379 0x190c32749b58656) (w 0x193e29986418c82 0x16d410149f78a12 0x27e61bc84108b6b 0x12f44fdc4f10a6d)) (q (w 0x14cc43f85f093fb 0x1c343e783c10742 0x27fe1cc816c90ff 0x143a4fcc10513f1) (w 0x17b41d04a019076 0x280e25a89fa8bdb 0x1422502c45d09bd 0x1c4c198836d1052)))))) (q (q (q (q (q (w 0x99a503c48d0946 0xdb2504c9fd0446 0x282e32587e78fce 0x27ae38282ff13d5) (w 0x143a2e3c5e30b8d 0xb02320c5330c82 0x279e195833513ce 0x283615b82bb06ed)) (q (w 0x67c507c55f0cad 0x104c5034a118a66 0x1f843eb8452940f 0x1c2438687cf0782) (w 0x281c38282750faf 0x1c0c25a87110826 0x281e24684bd134e 0x2344509c3770e09))) (q (q (w 0x12f415b82bb140e 0x16a44e34a07896a 0x24cc4624a158bca 0x27264e486fc942f) (w 0x27ea50cc64d0c96 0x282650483fb142e 0x201a2c6c5ab0b19 0x21a41bb4a178306)) (q (w 0x21b6363886c9437 0xf04133820d0bd9 0x6dc0cd45ed8e1a 0xb3430a85c4943b) (w 0xaec3fd8a068b8b 0x185c1b64a0789e2 0x39c4da861788a6 0xf041bc8411020a)))) (q (q (q (w 0x1b1c38687cf0bda 0x1c1400187090826 0x10440d280e6943f 0x288e3ed86fc9443) (w 0x1b1c23fc47f1441 0x1bf2510c00309e2 0x69c37d8a258362 0x6a4510848907fa)) (q (w 0x17842f186470a1e 0x10b4389833106da 0x104c2788a1f0852 0x1c0c5048a070e22) (w 0x12d438288d1134e 0x1c4a50fc9fb097a 0xcac19889b512f2 0xf0430b49798d8e))) (q (q (w 0x1c24209870d0f9e 0x19342e589da9443 0xfc3424a278bb2 0x289e513836c9453) (w 0x12d446889a70e06 0x28842148713097a 0x287c11d83fb12f2 0x1c44278870511a2)) (q (w 0x269c3818a07096a 0x28a24bcc9fb097a 0x24742684a1f85d2 0x236a326c64d0c5a) (w 0xf043868413123a 0x9d4384870d0f9e 0x25e450f84b50e22 0x12d438884bd0e02))))) (q (q (q (q (w 0x10fa46dca0913f6 0x104c3e785ed13f2 0x13c423f45ed8e12 0x6dc0d386fa88ff) (w 0x191c28749798352 0xdb44fcc5e10bc6 0xff44bc83290656 0x17b4216847f0912)) (q (w 0x1a9c38286d911a2 0x25dc1a683450e26 0x104c27886c70652 0x1c4425e80030412) (w 0x28244fd8a07096a 0xff646d824911b6 0xff423fc4bb0a6d 0xc1438243fd89e2))) (q (q (w 0x17b6386899f0a8e 0x10a4389853d13d5 0x120424283810bda 0x27a438884b5093e) (w 0x13c4363820907fa 0x17b617b899e87fb 0xff61fe82610415 0x14ca46dc0610df5)) (q (w 0x183422948039006 0xe824bbc3c10a8e 0x30c27249798782 0xef24f5c3d9076e) (w 0x1ff41de4a07843e 0xf4c26f47fd876a 0x104c50c89769413 0x1c24388870d0f9e)))) (q (q (q (w 0xabc15889a71426 0xff4130820b052e 0x27ec25a84bd0976 0x88c497800892ef) (w 0x28662ec836c925f 0xb2c2dfc7e70b7d 0x23441988701143f 0x269c509871113d2)) (q (w 0xa5c15782b10e06 0x10a421587130416 0x27ec25e84b512ee 0x27621fec3fd0512) (w 0x1b1c4754977893a 0x236e0f088da93d3 0x1c4c382886912ed 0xca2509c53b0a8e))) (q (q (w 0xb321a3c247068e 0x16cc10145bf8b7e 0x288607c84248b67 0x23aa505ca0b0a65) (w 0x1b1c03c86a700a2 0x16b62d6820291d7 0x174a514c30309c5 0x283c29945d38bc6)) (q (w 0x21fe43f8708941f 0xcc4515c7cf1415 0x1be40f086fa945b 0xf601e82c0945f) (w 0xdba160c34b13b1 0x173c4ed4a15942a 0x283e507819a9463 0x1c2438687cf12f1)))))))) (q (q (q (q (q (q (q (w 0x1fec1a2870492f3 0x28ce38089a706ca 0x128c51ac35113b1 0x150c3898705146f) (w 0x14743894a398a72 0x28f619583311477 0x24ba3f5c7eb06e1 0x1b1c1748685007e)) (q (w 0x12f425a87110e02 0x17142f8492f93f6 0x69424445c592f2 0x17141bc81a58816) (w 0x1be427881e10df6 0x12d438884bd0e02 0x18cc2e182cc8be3 0x24bc2f885330ca2))) (q (q (w 0x27ec25e87cf0e02 0x26fc18e45c387fa 0x1bec0f085f18a66 0x1a144f3803f113e) (w 0x1b1c16f82e9058e 0x14cc326864a8ca3 0x170c3288a230c97 0x1c4c25e87010df2)) (q (w 0xf043e783fd146a 0x27ec25a87110e1a 0xd143fd45c38e12 0x1c0c13a85c28c9b) (w 0x6922e1c4f10c9a 0x1f9c2e541a589e2 0x99c11d8a268b97 0x6941bc85c5041a)))) (q (q (q (w 0x234437c81e10df6 0x12f438084b50e22 0x1c1419883fd13f6 0x1c144688a2d0b86) (w 0x27ec25e84b50b86 0x1716511887e834b 0xa440f81a101cd 0x147c20584090912)) (q (w 0x26fc18f465189e2 0x834133823b1392 0xcac32883790b8a 0x1f3c0d2871313b2) (w 0x1c441fe86c70e1a 0xe8a0d2c9fb096a 0x17cc31b84d102ce 0xefc23241678a5e))) (q (q (w 0x7cc26881190b8b 0x17ce37e891d0102 0x178c2d386371446 0x1984198836d0bc2) (w 0x12f446881a504f2 0x12d438885c30e0a 0x17ca328c3fd13f6 0x17842f185a70c6e)) (q (w 0x2764511832b06da 0x9e433086510e26 0x234438883fd034a 0x12f425a85c30e0a) (w 0x26dc37d41a593f6 0x17842f1859700c2 0x103c1b686a7019a 0x1fec124832b069a))))) (q (q (q (q (w 0x1c0c46d82c10e26 0x170c38288d1034a 0x1be425a83fd09e2 0x27620d2c9fb097a) (w 0x69443142c190d2 0x178c0b38a2c8b87 0xdb428e85e10e26 0x914204825f06f2)) (q (w 0x1c2438683c1147a 0x91c12f832882cf 0x234413581670e06 0x69410585c30e0a) (w 0x12f437c83fd09e2 0x59e4fd84b50e22 0x69636c8a3310c5 0x6940b38a0d10c5))) (q (q (w 0x170e4fd84f1097a 0x18c42f0c91d099d 0x9243818a310c66 0x95c10584a30e26) (w 0x8ec2e1870511a2 0x59c24684750812 0x69425a871107fa 0x59e27889fb097a)) (q (w 0x28e438688a30e09 0x1c440b385410a86 0x59e1fe89fb096a 0x59a0d2c21b05b9) (w 0x1be20b3c4f108fe 0x1504388447591b6 0x9dc3e645c39426 0xe0e04783828bc7)))) (q (q (q (w 0xe1a056c0890159 0x2340a44387811e 0x39e04580e68293 0x3a2075c08b01d5) (w 0x22405740e98116 0x52e046814a815f 0x20020a3c08d028d 0x23c4a9408d811a)) (q (w 0x194627888aa8c63 0x28221c2c08f0709 0x21406a46c7896e 0x1b662a087e081ab) (w 0x12621e7c38b079d 0x7e41204499871e 0xf461c583d08483 0x125a24dc38f0935))) (q (q (w 0xe342134497871e 0x108e1c68422884f 0x34a148c1fb0521 0x20c05240d3810a) (w 0x84e0fb8212814b 0xdfa1bec08706f9 0x150c47f437f810e 0x1f861b189da8f9b)) (q (w 0x20623f3c1dd1039 0x24544b2480183be 0x207625b89ea9033 0x229a44fc35306ed) (w 0xd944e648a783c2 0x22762a5889c9157 0x16fa47fc36313e9 0x151c30b45bf86ca)))))) (q (q (q (q (q (w 0x24561b189dc8c2f 0x2264c5450991 0x154400045538aa6 0x15462b480908003) (w 0x2422b4c56b0121 0x15bc048456b8ada 0x2462b880908adb 0x2fa2b7c579017d)) (q (w 0x16bc10140bf8aee 0x15c630484468407 0x14ca223c607088d 0x190c2b245338cae) (w 0x2fe31980be8acb 0x159a2b7c6150add 0x18ec2db45678b56 0x15d631d85748aef))) (q (q (w 0x111a2bcc63b0af5 0x18f42f344478c76 0x15a631e85688af7 0x2101c63d0405) (w 0x18ac2b540018c56 0x15b6305856c8ad7 0x15fa2d5c5d70b65 0x16742a9457f8b3a)) (q (w 0x22604480088aa7 0x22047c08f0011 0x254004408b8116 0x167636a8008812b) (w 0x222d7c6e30011 0x1bac00445b38dde 0x175e35280088b6f 0x222f3c6f30011)))) (q (q (q (w 0x197c00446078dce 0x16002809c8013 0xdf2003c0070139 0x7f41bf409d83fa) (w 0x2761c4809c86fb 0x206a1bec38906f9 0x9844be437f818a 0x182e27b87fa8c13)) (q (w 0x23fa30ac53f0fcd 0xabc1bb462b8a7a 0x59c10586338562 0x18f610488628c77) (w 0x13c423f463b8c76 0x105416087128c87 0x11141e084530826 0x242a32bc63b0e16))) (q (q (w 0x18ec3858657082a 0x1a9613a870c8cbf 0xd4c35381b70cbe 0x78437c465f8656) (w 0x1b8e32b86a48dab 0x1c445178653119a 0x269c31d870b088a 0x9d44cf46e78e12)) (q (w 0x82c37382ff0dd7 0x18fc4d586a48dcf 0x66c2c8858f13de 0x11141a986a7036e) (w 0x18ec38583770e12 0x23427146ef8272 0xbbc36a86ee8de7 0x121c381820b0dce))))) (q (q (q (q (w 0x13d437d84e90e26 0x1b5631d83830902 0x14e438882ff0de5 0x13a427a87130daa) (w 0x82c1c18481090e 0x1b561058a0d0c76 0x1c4c373c4e90a6d 0x18cc36a46ef8a72)) (q (w 0x13cc29b46d58416 0x28ba36ac6d50de7 0x1440b47e789ea 0x9a436a47fb800e) (w 0x205e0d781ee8dab 0xf1e1e383c90fe1 0x115a40dc7e30b3d 0x156c22b48ff9006))) (q (q (w 0x133c43d82ca9217 0x9ec2e1870c925f 0x93c493495384c2 0x225e31d805d112e) (w 0x1b8e25a86e30e21 0x197c44bc8970df5 0xac415d87130912 0x14d4384838306a2)) (q (w 0x1b5410584b50e22 0x78444b465f8c76 0xabc15b84890df2 0x14d431d838306ee) (w 0x225e32f820b0daa 0x1f8c30689850dc5 0x1c24222865f112e 0x1b5425e89a70416)))) (q (q (q (w 0x1a9232fc63b0e16 0x1c4432f86e38a82 0x5aa32fc6d5096a 0x60c09c86190b1a) (w 0xadc34284890cae 0x9d4386890f0602 0x14d431d83830e12 0xa5c25a87110df2)) (q (w 0x1be432f820b11b6 0x151437e46578daa 0x1b5425a87110cae 0xac44d9465784d2) (w 0x120c159848a8cbf 0x1c4c29c87108dab 0x195a44bc4a3093e 0x43421d48db88fe))) (q (q (w 0x259651a89278a42 0x25e614b8295134d 0x25f613b87c708ad 0x1b1a0dfc1bf0aa9) (w 0x156c41849b3893e 0x18344be49b78362 0x233c20a87e70fc6 0x1c4c31d870b0e1a)) (q (w 0x1f9e46d827509d2 0x25e44d382ef0349 0x12ec46d84f30fce 0x114a3f3c20b0cae) (w 0x242428548039006 0x206e40d81f291b7 0x2312484c59f1061 0xeea4bcc007000a))))))) (q (q (q (q (q (q (w 0x8344dfc3bf013e 0x233c20a86409393 0x1f9a320c70b0e1a 0x105447f47e784d2) (w 0x6c402d86fa91ff 0x271e4e381ef0d4e 0x11fa4e6c0550d4d 0x26cc38849db89e6)) (q (w 0x1c4c29d85390e1a 0x170a4eec2b506a2 0x18ec38689650872 0x1f9c10589dd112e) (w 0xbfc4d944398cae 0x170c37787108b87 0x1f9c10584bb0872 0x170c38844398cae))) (q (q (w 0x170e29d85390e1a 0x170c38984e90871 0x254c32b87e70416 0x8ec18f44398fce) (w 0x14322e1c7030812 0x230c307863b9116 0x1f3c38686fd0bc6 0x1c3c24783530656)) (q (w 0x1c2410583510e26 0x178e38882750872 0x69a307c84f0639 0x210418e41498292) (w 0x1f4c4f081ec8caf 0x18fc32285a90fc6 0x230c3ed850d0c92 0xd4c19586fd123a)))) (q (q (q (w 0x10e43878711091e 0x1c3410583510e26 0x1f9e25f81a48ddf 0x9d43774897934e) (w 0xac415a85e3112e 0x170a2f1c20b068a 0x19044f784130b9a 0x1bf446187db0a1e)) (q (w 0xa34195860f0e26 0x1c3c38184b90e02 0xad4494899f0f9e 0xd141a983510576) (w 0x170e2f184390416 0x170c377c4b70a6d 0x12e42f645c38bc6 0x170c4d388970bdb))) (q (q (w 0xaec1588345056a 0x170e13a85e30416 0x14323edc4b90a6d 0x27ba307c1b70c1e) (w 0x50437c463b8c76 0x17542af8a2f143a 0x230e14686fb063a 0xcac22986570c19)) (q (w 0x16a40fa4953882a 0x233c4a941f58c92 0x1c3446184f90e16 0xa3435387130656) (w 0xd4c1a8870104ea 0x10e438783450e06 0xaec2f184df077e 0x82c15a85c30a6a))))) (q (q (q (q (w 0x14d40d2899e9187 0x267e235850c92a7 0xac4461827512a5 0xad42e182bb0bc6) (w 0x225c37548c38416 0x170c29a85e31186 0xad41a282b10576 0x41421f45c38416)) (q (w 0x1bae20485e38822 0x1f5a44bc5c306ed 0xb2a3ebc48f082a 0x7ca461c6550b8e) (w 0x9dc33087c700f6 0x123c26786390b52 0x24ba4a9c6fd0312 0x21e4165492f8306))) (q (q (w 0x278649786f893bb 0x1f1c165888f03d9 0x6a437e818904ee 0x278424787130a42) (w 0x1c3438885c31446 0xc0434282b705be 0x225c1778701051a 0x9d421c870f0416)) (q (w 0x108c2d58602911f 0x15a42fb83ce8c07 0xb241ce846c8bef 0x1f5e3eb870c93c3) (w 0x11d644784750e05 0x285a4f3c0271189 0x18437d86f90282 0x1a1413a860b119e)))) (q (q (q (w 0x11d444b82af0602 0x170c105888f0e06 0x11d621c870f0e22 0x2312447c9e704cd) (w 0x252437c49e78086 0x198403786fd0312 0x1c4421c870f04ee 0x18402a86fb0d4e)) (q (w 0xbbc18089a70d0a 0x170c105847506ee 0x13ac46787e288eb 0x25260f987130b3e) (w 0x1fc2307c3350c1d 0x25f43f8c421083e 0x132c0c3818b0796 0x1c1c306862d099e))) (q (q (w 0x9d438686c50dfe 0x1c44151848f13ba 0xa34180868505be 0x82c44b82ef0e02) (w 0x62e29784390e1e 0x62c38984ef145d 0x1ec4a4418b88ea 0x1bf44a987c50312)) (q (w 0x9d4330870d0316 0x10e4387871104ee 0x225c180868505be 0x21b20c5c4750416) (w 0x1f5c3fe87c5843e 0x1c2c1c3871304ea 0x1c0c3ebc4f709da 0x10e438787110316)))))) (q (q (q (q (q (w 0x225c16f84750a6a 0xbbc3eb89a68317 0x10e4387837705be 0x14d438885c30416) (w 0x114a0c5c18b08ea 0xbfc44b4475882a 0x25e20c5c20b0316 0x1474290843102ba)) (q (w 0x170e25380cb09c6 0x129c3ebc9270a39 0x249e253851c912f 0x1192375c2490dd5) (w 0x12342714949885a 0x1f424a9c50d02e2 0x156c22c497d8362 0x26aa4eec1f30ab7))) (q (q (w 0x20f629881c1107a 0x28ea2adc55b03e1 0x148a4d5c48d091e 0x277c18c49eb82c2) (w 0x27d614482dc93bf 0x148a504c0791139 0xf3a4f9c32b13e6 0x10434243cf817a)) (q (w 0xd6c1ae820a941b 0x23ae47586fc86bb 0x25ac4ccc2b51331 0x289e03f81ee9427) (w 0x1332516c88b0a11 0x28c61e684590172 0x86414fc29f05b9 0x143407d84229467)))) (q (q (q (w 0x18042114a358a12 0xf561ea83b48847 0x14da300c219097e 0x440564a3989f2) (w 0x86610c83b49477 0x102251ec23508c9 0x55424c4a3f8702 0xa542404a4189a2)) (q (w 0x290e25e84e90946 0x120a520ca410995 0xa5c0b34a45894a 0xf3c2674a478416) (w 0x1e437e43cf8996 0x11b401b82909493 0x91c204403788de 0x13dc29b42918856))) (q (q (w 0x116412a8a209497 0x29361e08a2188a6 0x293e12a825107e5 0x7fe51a81ff079d) (w 0xda1e7c5550bf1 0x8c41db45ad8b5a 0x6bc5044231877a 0x1f0c1008a409413)) (q (w 0x5542aa86050c52 0x1b6426880f90172 0x177446687d308b2 0xf041b686170bbe) (w 0x177e0c1816a8403 0x1f4c52046178df2 0x29342d586110c4e 0xf04100832f065a))))) (q (q (q (q (w 0x1b662cf81f28403 0xd1e104829d068d 0xa7a3e1c98f1145 0x28ca4c7c207045a) (w 0x25e2519c207097e 0x25340f74a418396 0x12f43734a518fd2 0x29562aa862894a7)) (q (w 0x273a52bc4f70ddd 0x7bc2868171091a 0x17942ed85a91116 0xdc252cc3d306e2) (w 0x27e619f81b713f2 0xedc1da80150159 0x2976450870294b7 0x138a52fc4b71141))) (q (q (w 0x298e0b88a6185be 0xa42532c42b0811 0xbc4105429189ee 0xf5c1da42f985f2) (w 0x12dc1eb821894cf 0xcdc170836c8433 0x29ae0a086fa94d3 0xc2e18583030415)) (q (w 0x1f2615a825f0f91 0x29b610383db1325 0x148a537c29d0651 0x25e2538c43111aa) (w 0x6c40f74a73831e 0x29de0d8883094eb 0x1482123c247085d 0x264a53cc4a9038e)))) (q (q (q (w 0x29da4c9c207046a 0x34a53dc6fd0f8e 0xdda069c5510af2 0x13dc1a345798692) (w 0x1ffe3ff8a6e868f 0x13ac21881d10a45 0x29fe27586ee94fb 0x62a540c4a912f1)) (q (w 0x1162541c2070412 0x13bc4f949b7936e 0x73c0e8897893e7 0x344147855292f3) (w 0x27cc2da86fb0642 0x1bfc383832f065a 0xfcc20983f90d8a 0xa3e275853681a3))) (q (q (w 0xcac1998a7d0d4d 0x2a164bc85248aa7 0x296a543c8410631 0x12d429b481d903a) (w 0x2a2e0d88a589513 0xccc29089790d4d 0x4342904a8d8656 0x120423f8382951f)) (q (w 0xcc450c4a91896a 0x26764ce85089527 0x2a5603c805b0d4d 0x290254bc4350a3d) (w 0x10cc4bb4a4182ba 0x2a6614b88850416 0x1b9a54dc29b0901 0xb7c5054a9d896a))))))))) (q (q (q (q (q (q (q (q (w 0x13e453d86fa953f 0x1f42d485370e1a 0x9b41b686610bca 0xbe417e868504d6) (w 0xa3450f4a7b85be 0x29ec550c701143f 0x1c0a53dc70f05be 0x1c4c53d8aa39496)) (q (w 0x2a9602986a694f7 0x1c22461c28d1185 0x1c2c22288cf07a6 0xb7c3828a0b154f) (w 0x1f3a53dc70514f6 0xbe4122826b1312 0x10ac1054aa9953e 0xb7c5548aa09557))) (q (q (w 0xed2554caa30e1e 0x27b44f44aad8436 0xb2443c8a9293db 0x1c0a557c713051a) (w 0x8343808aaf0f8a 0x111438483b5155a 0x2aa43858387153e 0xb7c387870514f6)) (q (w 0x1c0416f8a1e8f8b 0x2aa6157860a94f7 0xa4411987c90416 0x2a7c22287cf0e16) (w 0x18c43848a7b0e06 0x1c143e284b70972 0x1f2428e42918e1e 0x9ac14788ce8f8b)))) (q (q (q (w 0xbf434289ed137a 0xa4416f870505f2 0xb7c38787051542 0x27b61218a6e85fb) (w 0x297253dc4450e11 0x253a17ec29105fa 0x11143e7870b0f92 0x12dc26a8a9f0e12)) (q (w 0x1c1414882fd0a6a 0x4942b485808523 0xbf61ad85c2824b 0x1c22051c0a30df1) (w 0xe1c5538445155a 0x23ac1b844d58e16 0x1f8c2c0c5d90ad3 0x10ba52ec7050b87))) (q (q (w 0x263c14f820b04ca 0x9344f4442f89d6 0x99a4c7c21b04ce 0xb7414483190476) (w 0x103401288c4953f 0x210454f821d04ca 0x1bf210ec3710bb2 0x117410e8aa18102)) (q (w 0x28b2557c2790cc2 0xdc410e85db0826 0x137c2468aa1043b 0x1f3c13c8661155e) (w 0xa44382898f1252 0xa3c389498f94ba 0x297426a898f145b 0xf4c23a870c931f))))) (q (q (q (q (w 0x126a23ac81d077e 0x546236847302a2 0x2976387828d0be1 0x195e14686570bb1) (w 0x50403c8aa50df5 0x2a9623986f90dfa 0x107c22d89e50df9 0x116e1df83d30e1a)) (q (w 0x116c2b8841f1339 0x2742f4857b0b56 0x233430f863f154a 0x1c1c2e885cf1082) (w 0xdc453483910dfe 0x195c18e836d05c6 0x1c3c14687050e26 0xbf627582fc883f))) (q (q (w 0x1c0452e828f083d 0x107e1f28291131e 0x1984550865706e1 0x1c3c20f87cf04f2) (w 0x1c144c7870114ba 0x111440e8708883f 0x107c3858387154e 0xa444c7870114ba)) (q (w 0xaec159860a883f 0x173e17382ca88b7 0x20722e8c41f1545 0x28943204657954e) (w 0x183423a498f87a6 0x82a23ac70b0fc6 0x8244f64897912e 0x1c4c32b8474933b)))) (q (q (q (w 0xa442e883871142 0x1c0223ac41f0e06 0x13543f185d90ad2 0x135638187011496) (w 0x13b444289270415 0x1be454a8a6a8ad3 0x137c24686fd08de 0x2a9416383a1077e)) (q (w 0x17bc30f837106da 0xdec3f188610bb2 0x1354525870b088a 0x107c38184750e12) (w 0xb1e148870f0e0a 0x107e14687cf0be1 0x29ca23ac0130445 0x142424684e7031a))) (q (q (w 0x10b4214845d0e26 0x1a1411d84090826 0x210444585cf0632 0xdc42ec85db10f2) (w 0x9e433086fd0102 0x18c425b8535083e 0x107e25c8701051a 0x22542a68211059d)) (q (w 0xc640a1823d047e 0x173417182e108e6 0x27bc46188770c3e 0x1c2c222837b10c2) (w 0x1bfc383828d083e 0x1be425b87090d8a 0x88a108c4b90e02 0x1f1c1398267007e)))))) (q (q (q (q (q (w 0x115c1b682e70d0a 0x194c3f188cd0bb2 0x1f3c38684b90e02 0x9242048413096e) (w 0x271a11fc5350c62 0x2041b885e50b52 0x116c27381710dfa 0x1174330820b0e26)) (q (w 0x8fc13c82710852 0x14d4124840904c2 0xb1c10887030c62 0x8fe382870f0522) (w 0xdc420fca491399 0x1c2c22287e30bb2 0x1c241088703047e 0x1c1414882c7096e))) (q (q (w 0x112c28442118e1e 0xb2a11fc48f0996 0x8fc5164291851a 0x17743f1888b0fa6) (w 0xb7c1b685d90bb6 0x8fe386870f0e22 0x100c1fd89ab13bd 0xac41bc82670476)) (q (w 0x28cc144829f0ffa 0x1c3c38881a50436 0x234450f42c78e06 0x1c1411f82c70e02) (w 0x8fe38787030422 0x170c38088d11185 0x844382823f0f9e 0x7fa11fc7030e1e)))) (q (q (q (w 0x13ac4a741ff891e 0x17fc0ff8713058f 0x222c3e984470bea 0x176c2ee82b70fc6) (w 0x9ac1b6820b0bb2 0xf9416f82330f92 0x28d20ffc3910892 0x187c322850904a6)) (q (w 0x15ec04e846d13be 0xfee22385710bfe 0x13ac389848f0be2 0x174c54f444787ca) (w 0x1c4c24783fb0caa 0xac41598447129e 0x7fc0d2829f0512 0x1c0c1f283910436))) (q (q (w 0x14320ffc4490e1e 0xdb42ed888b144a 0x13ac37d8713091e 0x14dc16f870f09f2) (w 0xbb450643fb8e22 0x123c475821c8897 0x1c4438784eb0e26 0x7fc29b83fb1252)) (q (w 0x27820ffc7030e22 0x123c549887911c2 0x13ac2238713051a 0x230c29b828d0892) (w 0x8fc0ff870111a2 0x84438887050e06 0xad455441ff8e1e 0xa2440582c8843b))))) (q (q (q (q (w 0x292c0ff423f8c16 0xbb44f3868483ff 0x134422781f287f7 0x113e1228a64888f) (w 0x2b211fc249047d 0x99c12780ad8006 0x1ff413583bd018a 0x2ab411a82110436)) (q (w 0xfea26ac1ff070e 0x13b44cc40ad815a 0xa4c24781a50e26 0x9ac3e9820b0996) (w 0xdb43fe85dd08ba 0x31405684d5046a 0x86c55683bd077e 0x1c3c10887110e0a))) (q (q (w 0x1c0a056c1ff070e 0x8342df4293943e 0x132c1df83b509ab 0x14dc2768713091e) (w 0xa4c1b685dd0fa6 0x1c14056870111a2 0x7fc1c382110e22 0x112c1b640ad8e1e)) (q (w 0x1c2422287e30bb2 0x83416642938e22 0xa4c468836c8a9b 0x1c2422287e30bb2) (w 0x80c2dc42938e16 0x7fc05682928407 0xd7a056c2110e0a 0x10a42f941ff840e)))) (q (q (q (w 0x1f4c2f0848f0e26 0x19842f285dd0b52 0x12fc515827906da 0x1c1438782110e22) (w 0x4842aa4293815a 0x112c1494571823a 0xa4e38282110e22 0x12fc38484450b85)) (q (w 0x2b438282930e16 0x173c235816a815b 0x21e42f2858d0306 0x21e414842938bb2) (w 0x16e613888848af7 0x21b22dfc8cf1415 0xa3438185c3807e 0x1f342e8c6850596))) (q (q (w 0x1be42ee87d310f2 0xa4c2e845e18bb2 0x176443c86f90bc2 0x1c04388870f06da) (w 0x1c1410880ad11a2 0x125a108c9fb015b 0x16fa149c5ab0c4e 0xeea108c7050422)) (q (w 0x26fc26845bf877e 0x137c23c881c8ba3 0x13d427886fb131e 0x1c44389853705be) (w 0xaa411e829288f3 0x174c1e18509063e 0x19540d9860d0c7e 0x1c2c20a86410fc6))))))) (q (q (q (q (q (q (w 0x13cc27886fb0e06 0x119c37f870709ea 0x1f3c38487130e1a 0x295424b423d88f2) (w 0x84411e85368527 0x8f605686e7015a 0x8f4261844b11a1 0x84a108c7050422)) (q (w 0x1c2a11ec3a3001a 0xf0e27887e3088a 0x1bec3828a8b0df9 0x9e4330447989ea) (w 0x17ce382868500fa 0x17cc181826b0415 0x2b4389823308f2 0x11fc05644798422))) (q (q (w 0xf0c50c447988f2 0x247a2f9c5370e12 0x11e42f945f584d6 0x1f8a23cc0ad0e0a) (w 0x247c2ec89b314f6 0x27ec385826b06da 0x844056870508f2 0x17641e1853688f3)) (q (w 0x2a844d983710e12 0x9ac13886610416 0x1c1423c82df04f2 0x11e61088711015a) (w 0x10a411989990415 0x2b437384788be7 0x17fe1e1870888f3 0x8be103822f1029)))) (q (q (q (w 0x1be40c185d102d9 0x17fe2ff85d18436 0x17fc24281390c2d 0xa5415b858d0fa6) (w 0x17942ec85dd0d0a 0x9c41b682f30416 0x844056870504d6 0xc322ffc2df08f2)) (q (w 0x99a30bc2050412 0xfc4474641804e 0x8cc18982df09aa 0x130c2ff87010e0a) (w 0xa542fa44d588f2 0xf0c2c045ff834a 0xf0e29b85ff0e12 0x210416488f70631))) (q (q (w 0x291c2ec870310f2 0x59c144826b06da 0x160626188d10e02 0x99c2ffc027049d) (w 0x1604279826b0c8b 0x176443c87010a9a 0x14dc26188d106da 0x1c1426a83c304e2)) (q (w 0x84623c8211015a 0x291c11d83190e05 0xa2423e844f0812 0x172c29a816707fa) (w 0xf0e25a84bd11a2 0xf0c38584451415 0x12d44688a2b0e12 0x28ac13884bb097a))))) (q (q (q (q (w 0x1c1425e88d10976 0x2b60568211096a 0x147420482591321 0x59c1fe847708fa) (w 0x1fdc26842118a6a 0xf0e2bd85d884b3 0x8fa1fec21f04cd 0x1c141b985d910f2)) (q (w 0x1c0a11fc0ad0656 0xcfc353833100aa 0x113e38280ad0e26 0x174223bc21f0775) (w 0x1f4c2f2858d097e 0x1a1223cc7110bba 0x99c122847905e6 0x93c0d282f90436))) (q (q (w 0x9c190828904ae 0x176442082670476 0x1c0c25f821b06e6 0xbf20d2c7010e0a) (w 0x1fb2179c4b905e2 0x39a17ec7050f9e 0x11e6204840b049a 0x13ac214855313e6)) (q (w 0x135622287ec88fb 0xbf423e854d8e16 0x1c0c0d287091252 0x696056844f0e0a) (w 0x99c388824d07f5 0x12fc10d829f05e6 0x293217ec2df0e0a 0xbcc21743fb85d6)))) (q (q (q (w 0x18341fd87110972 0x11f438687cf0fc6 0xf9417e87091252 0xcb427f86ff0e0e) (w 0x1c1438183330d4e 0x28ea179c2df015a 0xef41da82fd818a 0x3421fdc4bf0436)) (q (w 0x123423683170146 0xefc11584b909be 0x21fc1d083a50e22 0xb7c22780ad0e0a) (w 0x17ec32a85d306f6 0x21842f789ef1202 0x27d2051c709088a 0xf0438881510972))) (q (q (w 0x189c109800d0746 0x89c44a85ab0aee 0x1c1c38680a3041a 0xcbc22784ff0dfe) (w 0x1c0438280ad065a 0x27bc480837b05be 0x1c2422288610bde 0x32c5028a848147)) (q (w 0x1c42068c4b9094e 0x9c410580d10896 0xccc353832b04d6 0xfec05182df0e06) (w 0x694179870b070e 0x1c0c387844f0e02 0xc82051c705015a 0xa3416585c10b9a)))))) (q (q (q (q (q (w 0x1c0c1e180a281a3 0x69638283730e1e 0x25aa113c5c70c41 0x1392179c2090866) (w 0xc5e25b83d9031e 0x13ac2a98a811519 0x5441f583208787 0x18342e9890108a6)) (q (w 0x233c3f1865513de 0x2b419684ff0e1a 0xf4c1df870b0e0a 0xc5c1e18387103a) (w 0x1c14056870f096e 0x5441c982ce8787 0x18342e389011442 0x1f3c3f1865513de))) (q (q (w 0x13fc1f2847d0e1a 0x16ac313844f051a 0xcbc19686ff0e0e 0xe4e38480ad0e0a) (w 0xdec4f7890102a1 0x24a41c9870b088a 0x1a1431383c30e12 0x234417182e70b56)) (q (w 0xa340d282df05ca 0xcbc19680a30586 0x1c1437f87070e06 0x1c3c22784ff015a) (w 0x54610d89368147 0xe1c55682fd0779 0x28c25f821b02a2 0x69610b8a6682a3)))) (q (q (q (w 0x85e05188a1089d 0x66c0d4895b0bc1 0x5041b985e50abe 0x1c4437c80610df6) (w 0x1c043828217096e 0x2b4195870f02a2 0xbf622780a309da 0x54417e8a5f11a1)) (q (w 0x546051844f0e0a 0xcac382860b0a99 0x54438480a3015a 0x1c0416a826685fb) (w 0xbf40518249047e 0x1c24382854d042e 0x201414342d582a2 0x68c290845b12f6))) (q (q (w 0x1024499842901ce 0x91c53888a10822 0x13b4195860b0492 0x544494844f0146) (w 0x8f41d040e7815a 0x15dc2de8037098a 0x12e438882eb112a 0xde37f87070e02)) (q (w 0xdc17385c30d09 0x24042f78a4f042e 0xdec4f788610bf6 0x1c14073870b088a) (w 0x54438480a3062a 0x2b416a82a70e1e 0x28e22786e7006f 0x253c23d827102cd))))) (q (q (q (q (w 0x39e274832b08fa 0x1f3c38882250401 0x12ec25a82110e12 0xf94073870d0146) (w 0x13fc36286ff0e0e 0x1c0c227803708ce 0x1c22073c705015a 0x1c2c05184bb09aa)) (q (w 0x39e382803701ce 0x28c25e84b511a1 0x28e01b870501ce 0xcac14c88b913d1) (w 0x113c01b84e9015a 0x12ec37340e78146 0x12ec373844e82a3 0x1c12100c03702cf))) (q (q (w 0x8fc38584450fda 0x1c2405180e70e02 0x4340e940a38402 0x14844bc818d1482) (w 0x25dc06584e30d0a 0x234417384b5093a 0x28c38084e905be 0x1c14227803701ce)) (q (w 0x1c0201bc0ad0656 0x2a8433040a38522 0x231412783fc81cf 0x39c13684eb00a2) (w 0x2b438183330d4e 0x39e3828037089e 0x80629b84bf0145 0x12340b589b514d5)))) (q (q (q (w 0x1634316891d099e 0x172443c87110df2 0x2b41b582010dde 0x39c3878705006e) (w 0x23ac05140e78e06 0x80614682c88147 0xdc056836b0145 0x1f3c32a85c70e0a)) (q (w 0x28e07387030e1e 0x12d438883c10c95 0x113c274836b0a6e 0x1f3c38280ad006e) (w 0x28c38681670e12 0xdc550866104f2 0xdc382841f0e0a 0x28e247886e806f))) (q (q (w 0x218a056c8450339 0x138a01bc0371506 0xaec10540e78952 0x14743e484de82cf) (w 0x85e25285208423 0x8f623f83830911 0xe8211fc55f0339 0x152c37e42478b12)) (q (w 0x14ec3524287806e 0xa1c38280370e26 0xb5613483048533 0x1c4217ec2870e0a) (w 0x1c1401b82fd0dc6 0x1c1414c885d050e 0xadc2594037850e 0x8e406483e2850f)))))))) (q (q (q (q (q (q (q (w 0x97612e802c8533 0x103a17ec0110111 0xd401c432d81c6 0x3dc02582ab02a6) (w 0x1ac034831d0172 0x159c42081ef1062 0x6bc2f285d90b52 0xe619f8a14806b)) (q (w 0x1a1a025c1890e55 0x9404540698082 0xcc441b8a768173 0x221c176806881ef) (w 0x10420a9c3690e56 0x6dc28742ab8702 0xe4e0668112865f 0xf0e1e583cd0fe1))) (q (q (w 0x21f21e5c441130d 0x280453b43cd80a2 0x6140dd81ee87d7 0x7bc0aa850c830b) (w 0x246453b43fb8376 0x210c18d441f8362 0x82a217c3710637 0x11fa1abc35706a6)) (q (w 0xccc504444b89ea 0x1f8c0d78908889f 0x12ce003887c88fb 0x245226ac48f08d9) (w 0x14259454d8666 0x14dc1d481108967 0xadc15784808aa7 0x15de06281108acf)))) (q (q (q (w 0x10040e789630965 0x1aa44cc852114fa 0xad419883330e5a 0x15ee10e871d056e) (w 0x1cb22c0c12f0225 0x7c40d485250fc2 0x17942ec85a91082 0x118438b808106e6)) (q (w 0x14b429785270232 0xea406283e08b13 0x100429b846509b2 0x162408a8113080e) (w 0x1f2416f82670476 0x9e433182750e3e 0x82c10e871d056e 0x136637c822f04d6))) (q (q (w 0x1c6c2ec828d150d 0x14dc2bd84bf06da 0x8ec296852705be 0x190c394821d0e3a) (w 0x1a1c03f80f68af7 0x1ff408c83030e2e 0x100c39687150226 0x14d427584f9080e)) (q (w 0x8bc29685270af6 0x1be413384430e46 0x1c9c40a821d0e3a 0x34438d440389b2) (w 0x1ca4201871f05ea 0x87411d86430e3a 0x1c8c40a82670412 0xb7c26c87270886))))) (q (q (q (q (w 0xe042b340d18a5a 0x136623181148807 0x19122b3c1290225 0x1104393826b062a) (w 0x21f22bdc0d10e4a 0x13cc1c34589807e 0xf4c25b83b50a6e 0x92c36585890626)) (q (w 0x9d4222872304ce 0x1c7411784410e4e 0x34606887250af6 0xed41c384f31521) (w 0x1362189c3d3096e 0x282438b457b8752 0x1c543968119067e 0x18c27681130d52))) (q (q (w 0xabc45c802500b2 0x9d4135871f0416 0x8bc296852f05be 0xe044e945bd8f92) (w 0x38c10e860b053a 0x110439187250436 0x1f242de87270886 0xabc14d45bd81a2)) (q (w 0x3441d881168b87 0x13ac4ae88d68b97 0x38c2e58411081a 0x110c22087230e4a) (w 0x3dc38a45cb8e4e 0x1ca429284f50e5a 0x21e40f882010352 0xdcc2f285d90b52)))) (q (q (q (w 0xecc38b85370102 0x44c08b811908c2 0x86c38d8025041a 0x14b4297852705be) (w 0x1c7c3e4871d01a2 0xadc13c866304ea 0x1746117826b0416 0x17864b180af022d)) (q (w 0x1114392862781c6 0xc2e585d10e46 0x56429045bd8b7a 0x16f601385bc8b97) (w 0x1be2201c4bb0805 0xcc41b645bd8b7a 0x1c5a2e8c52d0a4e 0x1a1c24784cf0312))) (q (q (w 0x1c7c16a83010e56 0x176429382df0ba2 0xb7c10088790c5a 0x191629680d1041a) (w 0x192e391821f10f9 0x1c9a32bc5bd01a2 0x198632b844304ea 0x222c28681b10e2d)) (q (w 0x1cac24785d10bb6 0x82c322871b05f2 0x1c54117852705be 0xcc4278872909f2) (w 0x13dc38e86610e3e 0x1c9c13584eb0e5a 0x1c9a2e8c6570886 0x195e391844304d6)))))) (q (q (q (q (q (w 0x86c43186ef0c2d 0x174406882090cae 0x34416985368caf 0x17cc322872c85a7) (w 0x1c7439184430e4e 0x8bc32b820b043a 0x1744169871b0e52 0x14840d4819c8cc3)) (q (w 0x38438a86450e5a 0x14dc1d98117019a 0x157c15b82b50a5e 0xb4c38d82010b92) (w 0x82c10e871d0ba2 0x1ca416f822f0cae 0x198429680d1041a 0x5408b46458df2))) (q (q (w 0x100c16984748cc3 0x8bc32b820b0c8a 0x192a169c5d101a2 0x3441698725088a) (w 0x4bc08a40d18b7a 0x100e05483b685a7 0x14d41c184890981 0x45c07088de88eb)) (q (w 0xdba2dec0110026 0x17443e431b8636 0x19161d980ae8ba3 0x14d4083810b0a45) (w 0x4c16d80468c97 0x195e06280ae85b7 0x178e51f83810bc5 0x1a960a284a10905)))) (q (q (q (w 0x255a353c0a90221 0x50423746c589da 0x25c09488c88d97 0x1b9e23181128dc7) (w 0x1a4a37dc9191061 0x5640ed46fd82f6 0x5ec43841db820e 0x1c2643981f28e0f)) (q (w 0x18402e86131025 0x17c42c470b8e6e 0x99c49e89108e1b 0xc02280130022) (w 0x2bc04b80ea8e23 0x1c32389c9110bc2 0x1c3638581950e22 0x122c240815b028d))) (q (q (w 0x178401287128f8f 0x1f3e20385368e27 0x1fc6133821b0bc1 0x21643fbc027004a) (w 0x65438688130e22 0x14a4383470b8e16 0x22408b47078a62 0x17c388870d8116)) (q (w 0xa42f0471180c2 0x1c260bd87089027 0x1db402287f71099 0x1c2c1b283630e22) (w 0x1e1c13c866c8e17 0x1c0e38587028cdb 0x1c460d780751061 0x1c123fbc07b0fb1))))) (q (q (q (q (w 0x1c0e385870306c6 0xef2382c70b0e09 0x1c2c38048158436 0x27a2382c70506ca) (w 0x1c2c381870500be 0x1c160a084708e07 0xefc24688db08a9 0x84a385c4e509c6)) (q (w 0xe8a101c1f70406 0x24042384213877e 0x20760a0816888e3 0x2c2421c21b0775) (w 0xc023486d83de 0x21c6479850a90df 0x88a439c3d3076d 0x6cc0cc487f84e2))) (q (q (w 0x1c22447c1e10276 0x225603d85310a52 0x213245cc35310c5 0xb5442e48c3807e) (w 0x1e240a089a2918b 0x2aaa468c9fb1472 0xb541bb48db8466 0x121c27e48eb8e06)) (q (w 0x229c29b813911a2 0x27c1d983b1036e 0x1acc4d182bb0562 0x21ac1bb8223022e) (w 0x1904012805100ba 0x230c01f89d10f1a 0x218c13489a710ce 0x2346381826f06ce)))) (q (q (q (w 0x6a44d288e90339 0x1e2c03683b90306 0x23ac16f82b90532 0x194016835306ee) (w 0x38406d84051346 0x45413388df019a 0x21ac0088013022e 0x23444d4886f109a)) (q (w 0x9a413b89a70a62 0x9d44d6836710c6 0xdec23742998e06 0x102c12d841091a3) (w 0x23ce315874a91d3 0x1eea484c33f06dd 0x14ec22949198a92 0x6c436e8532923b))) (q (q (w 0x1c00285b28dbb 0x140458110924f 0x1c0028089000e 0x1c00286ce927b) (w 0x2456146891492af 0x1c324adc1010225 0x37c045495d80ba 0x25e606b811292d7)) (q (w 0x1d419a81f512b1 0x21c426641f58382 0x14003885690e3 0x261e130843c92f7) (w 0xe041de498f88ca 0x268e1c083b69323 0x5224d2c15d034d 0xac414d49a78396))))))) (q (q (q (q (q (q (w 0x161e2c384b09357 0x26d608b80db1221 0x102a4dfc4350dc5 0x55c4d249c78862) (w 0x12be2c384ae934b 0x161e19883330d85 0x203c39781e10e2d 0x1cdc19986aa901f)) (q (w 0x274e2148464939b 0x4524f0c8ad0f85 0xac43f349e58186 0x27a601280ea93cf) (w 0x1e324f6c04512b9 0x161e2c386b3067e 0x27ce33e848f0cf1 0xd861bb892106c1))) (q (q (w 0x1c8a4fac49d0a3d 0x1842de4a0186f6 0x10ea2deca230006 0x71c0d34a0984c6) (w 0x16f44ae8a229417 0x25ec0ef84b28b7b 0x283600988de8967 0x104250ac0110b61)) (q (w 0x12ec23a4a1981c2 0x161e2c388d2943f 0x234e28f8a090a41 0x452191c3231355) (w 0xc241bb49ab8156 0x9f4141820a9413 0x289600881149443 0x97c434888506bd)))) (q (q (q (w 0x24a2515c2bb06ba 0x28b6207840d09e2 0x2792519c0c708c9 0xf0422a4a35818e) (w 0x10a44f5894e9477 0x147c5158522929f 0x12a40e3851e93d7 0x10a428f4a2b89de)) (q (w 0x291e22e851c9483 0x149429a815d09c1 0x82a524c4a90a3a 0xaec1b04a55850a) (w 0x1054401436186ee 0xf641db48038a76 0x24be174892e94bb 0x76252fc32b0a45))) (q (q (w 0x1d320ebc1d70136 0x14920ecc9af1092 0x22a2424c35d03a2 0x5ec40d48a989d2) (w 0x194a4d7c07f0a96 0x1a223fac37b0fea 0x1a1a532c74305d2 0x1c5a533c72b05d2)) (q (w 0xf8a0f0c1e103ba 0xba43494a69846a 0xb9c3cc4a6b85ca 0x1a3a538ca6b0d3e) (w 0x59a539c76f05da 0x13944908377046a 0xf7a53dc4e302cf 0x22211ac2350dce))))) (q (q (q (q (w 0x29cc3bd46e780be 0x20bc2854a7194e2 0x1e4c1738698905f 0x1a74173879694fb) (w 0x2a1607181129503 0x263c27082b711b5 0x89c23948db89ca 0x452113c28d0522)) (q (w 0x2a360648a87818a 0x2a46102824f0f95 0x1d224fac4e913e9 0x16ea549c71b03be) (w 0xbbc431457f8afe 0x6bc03c885085df 0xa6616182988b77 0x170a304c10b0c11))) (q (q (w 0x8c12e45c385a2 0x9762788a3e8047 0x29e2428c4bf1559 0x12dc0d24a3f89de) (w 0x191600a8644834b 0x22a2535ca6b14e5 0x219c38148a9896a 0x29de29f8a7694e7)) (q (w 0x1a921e5c53b0795 0x14e42cc46a589ea 0x256629d89588b33 0x159a148c3670521) (w 0x13ac4a74a7981b6 0x193627b864c929f 0x289a0c2c5390309 0x13dc3754a278a96)))) (q (q (q (w 0x17ce27585f28dd7 0x107a227c1dd089d 0x13c42f1441f83ba 0x26ee29c89ba8bc7) (w 0x28c241ec53b1079 0x14fc4714a318a82 0x26de29d89b691c7 0x10ba07bc36301ed)) (q (w 0xe2c1e1442f86c6 0xfee29f83fa8787 0x1c224bec1dd12f9 0x77436e470983be) (w 0xf1e1c583c68dbb 0x200a0fac54903e9 0x11143fa48038882 0x26be0ef89ae8feb))) (q (q (w 0x1c2a4b2c4e912c9 0x110c526470b8a76 0x7760ee8a8a949b 0x1a9201ac1e10069) (w 0x12fc40a46a5896a 0xd961b285ce902b 0x113a100c3670401 0x14fc20f444f86c6)) (q (w 0x173e29e89f8883f 0x25f207bc54b01ed 0x14fc36e497d8a7e 0x7d609181f48dbb) (w 0x7724fcc5411499 0x152c52c41dd8a96 0x10ee082843a949b 0xe8a52cc1c111c5)))))) (q (q (q (q (q (w 0xc0324a8b86f6 0x541d58656952b 0xa408280ea8757 0x81421e4a9f8802) (w 0x2a8e06d81129543 0xf8243fc87f04cd 0x2a4411143e19542 0xa42a74a9191be)) (q (w 0x2a9603986ac9543 0x8c61db823107c5 0xf8e3d683c10f81 0x1662553c2491221) (w 0x9243e54aa9836e 0x102c474843e9557 0x1ea41e087bc887f 0x1400385e691d3))) (q (q (w 0xc013854e955b 0xc126854e955f 0x1de4247877c9563 0x29162748a449567) (w 0x2a5a55ac4610811 0x102a55bc435095e 0x23a55cc4f901c2 0x1eda55dc005000e)) (q (w 0x34a55ec7bb091e 0x86042802101de 0x99a069c56d0b35 0x123c39540ef928e) (w 0x251e533871a8b37 0xf2a533c3c10999 0x13bc28f4abf919a 0x69a257c4af1583)))) (q (q (q (w 0x104c22a496192c2 0xf861f0898e9587 0x2b161b788290b31 0x2432143c28709c9) (w 0x5aa486c18305d2 0x20bc2374ac78282 0x7842de8688905f 0xac43f389a89593)) (q (w 0x1c0c431885f0f92 0x704091855a9597 0x14b4298852900ea 0x19fc34f83c10d16) (w 0x19644d486a10bda 0x21a434d82bb06a6 0x9d4431827710be 0x1c0c565869704de))) (q (q (w 0x2b2e16c85368ab7 0x1482566c0450d05 0x13b44e28acf89da 0x2b46002808a938b) (w 0x250a517ca2f006d 0xf4c52d494389d6 0x12d424e84e095a7 0x2b5e18584e695ab)) (q (w 0x1faa56cc0af0229 0x1442c4adb8a86 0x1dc0044add800e 0x2b7e00380050bae) (w 0x2072570c5430fd9 0x3ac089481d83c2 0x14ec3294ae38006 0x7845074ae583c2))))) (q (q (q (q (w 0x2b0e08c8ac2941f 0x271a522c1451489 0x7840cd40dd81ba 0x2b9e021808a938f) (w 0x29ea382c28d0e09 0x2ba629a8a7b8612 0x1d42530c48d14c1 0xd82575c7b50c2a)) (q (w 0x1ee21b0c3770a26 0x206a289c5490a8a 0x2b418f481b82fa 0xd7453b877c815b) (w 0x16ec2f286b10b52 0x2bb62a5832b06e2 0x16aa053c0a70229 0x6ec0df45ab866e))) (q (q (w 0x13443ea81ec837f 0xfc028882c95df 0x2bce2b8862895e3 0xcde19d83370b69) (w 0x2bd60aa8af3092d 0x281a19dc33b0b55 0x5dc2aa45ab8156 0x37c4b041778302)) (q (w 0x1de455986ca8303 0x20ee41d81ec8d97 0x25862a885750149 0x194212ac2550849) (w 0x17f41fa442581b6 0x281e19883708ca3 0x273a47fc44111fd 0xc242714af787a6)))) (q (q (q (w 0x29760548a5c95f3 0x263a211c56b0845 0x1ddc45a8823020a 0x194457248b58722) (w 0x14ca57dc441082a 0x4a4449423f847e 0x9142074afd825a 0xa5c431440f8856)) (q (w 0xf04438848d047a 0x1dec13a8777082a 0x1dcc1f281b10a7e 0xddc1a98a208857) (w 0x281e2968a0690e3 0x281c57fc2750edd 0x1dcc22187770eda 0x464576860a940f))) (q (q (w 0x17d4077876f052e 0x92443f87cb04ea 0x7bc2d38833140e 0x14b40d8853f03c2) (w 0x182e3b984430eee 0x9d4347807f0edd 0x2ac4305882d007e 0x182e3b984430eee)) (q (w 0x2a2444147cb8c86 0x1f2e3a487cb140f 0x784576c583158d 0x45451280889603) (w 0x2c042cf86150232 0x165c41983709607 0x7843b683310336 0x102423080ee960b)))))))))) (q (w 0x21fa583c24910fe 0x1dbc3f0823b007e 0x66c2cb85d304ea 0x5ec3478b070eda) (w 0x110c3bb8ab11606 0x6c40f087731252 0x2c1e38d87790282 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(2,98967590600839),(3,98967590600843),(4,79174099320848),(16,30225912776728252397215784),(17,111611974123661),(26,3936255768729775226597012765958295095372677149),(27,11677712446),(28,21270183473947891050308348524210946077),(30,73752592536779443454320793),(37,1116928445541433369),(52,14428848152),(68,11208310918),(69,11476746374),(70,12483764403),(71,15234842758),(72,14905419600110310195234),(73,11342528646),(74,11610964102),(78,194620672491619),(81,2535600816705830098665558319235104),(82,1324114368224616454),(83,96768768680071),(86,232760536037143350028504883242),(87,126455112851590),(88,778304),(92,1400966),(95,127243279689435022388150280),(101,1121531563521802409),(104,14563532854),(105,11695686131284848214050),(106,1342130966025822218),(110,9335178530411660140717),(115,9335174032858675609781),(116,1053937981860438154),(117,1053944578930204810),(119,111062486999175),(123,37782510941170765541015584),(146,277328793864097631546246447120),(153,131953275027600),(154,1053968764360220736),(163,12483723443),(164,9224462011331243311274),(165,16241868979),(168,16980533479),(169,136345952133174),(179,9187586568920965513400),(187,123617129618052973334986786),(192,9224214307853374431371),(194,96718677800160054565314592),(197,1013422079767593088),(210,136904701657289),(223,123617277192009961460531234),(235,138551150198940),(236,16913268865),(237,1135011021960126620),(238,41377110001486067257503549450413891616),(240,516155),(250,309519165923762277076787503121),(255,8265136760399987286172),(256,12618090910408166268998),(257,30226318708690562383929350),(264,76473782584193713597939944),(265,13208918155969268826150),(266,9335165010815946932423),(267,9335178534809304006837),(268,1121523315976626377),(270,129207314882773),(275,34760233299147434503102514),(279,1777865),(280,74962477695182193261084838),(282,1049465168759963816),(286,9224471048770222178482),(287,38689684934736803552256042),(288,1486246156249423882),(291,11474370266987869519942),(298,2515288693821595332952751874785324),(300,316949224121852815167011143736),(302,1094504467595583690),(323,623997044509004268445566959796),(327,16980558059),(328,1540294300586934359),(329,2434178864865468816020628893401122),(332,14630510679),(335,74357867112334850120122566),(341,9224466540772346904746),(352,9335151513212613828808),(354,299616552599009877521965965362),(355,1139544862318485724),(361,132502896558225),(362,16711950553),(365,16577519768),(375,15101272279),(377,76473782579687914745856205),(378,123709622509772),(380,136903762043084),(381,11812593803),(382,1368202),(386,136904298930380),(389,136903761952921),(393,616567892931500482128521085126),(395,1121523315305160857),(397,2596388618048186549767876863672352),(401,14832812243),(406,9224435015573008933003),(407,114852675792881974466011165),(411,123315045737123898500644930),(413,122408351372412926619615298),(419,8929282601297611768013),(427,123709890822301),(430,139103053611165),(432,9261369030620590309532),(434,1540284404713799705),(446,194621209395299),(447,136355079839911),(449,15705358563),(450,16577749207),(451,16242262243),(457,11812593707),(469,15637995687),(470,135805190037706),(481,2535600816102142132265419658395682),(483,2454431560583041301546289728946210),(485,1657393389933256752),(486,10537189430),(487,13318999609771288756258),(488,13282196226605859799080),(490,9076883578784056942790),(496,5111781311226231937892171847663784),(497,9298276032309361516649),(501,2596457946921626782605488307961888),(509,940931148534558564588705980448),(510,15503802503),(513,9076843046387410395305),(519,1126032413766033578),(527,4611978784841981575200),(529,2271899778577775211286597128749090),(530,8966180598543021367469),(531,13429788193594314162220),(533,187094865563587841313321549831664670194354726581526584),(535,38689205310399632244293664),(539,8892375597952793968813),(540,133605763907758),(541,1080994218401956011),(543,76171551088751611135492266),(547,511837851565370890597002415801707560108064),(549,16309346491),(551,29319808829428677921341469),(557,134705946779861),(568,1878064824006098994),(570,614092919657974896442769817778),(571,1108013067185471623),(572,75566571647587284057178284),(574,2596420804488211714854709530722333),(575,16779206887),(587,13724918087124272185396),(588,13724936101522781667380),(589,13724936103172250435636),(599,626473226892803394847127330996),(601,98967590600767),(612,68457696234292907224294430054264733728),(618,13651153631026661310546),(620,132506788946086),(649,136355549028417),(665,1945625415150977086),(678,38689205305894383349137437),(679,126458200146054),(680,14315123789751604543522),(681,9224421502573358735530),(682,15089887040847405711394),(683,1445753894462185570),(684,15532437764030356406310),(685,121506236194840),(686,2810167),(687,3547451),(688,2596457946921700691196017059119164),(689,15101231308),(690,3416349),(691,132502896615594),(692,9335174027361318961352),(693,14647165183078376472610),(694,14794739135668052885538),(695,128452205509049651562856456),(696,123616834470152191827386402),(697,12550455360),(698,3186983),(699,1049435481946013865),(700,139103322202328),(701,1112521614749917359),(703,2711851),(704,132502896590993),(705,3383607),(707,1135030266030686301),(708,10268786742),(710,3547447),(711,3383611),(712,3416379),(716,14020088512500852293692),(717,1116961434917298230),(718,9262121027),(724,3547457),(725,1108012517094187143),(726,503637179181652529255754080857739783372866),(727,126453099315302),(728,129205167055014),(729,133050169081970),(730,15052993570294320398402),(731,131950657454192),(732,139104395960539),(733,2596388618048186432659991357161501),(734,1531967),(735,1108012515215065193),(737,14631510227),(738,132506990280809),(739,3514711),(741,9335178535359059763379),(742,3416411),(743,37782916796577927833845789),(744,12550455350),(745,3514715),(747,85771169087516),(751,11437526295343385690137),(752,126455582638214),(753,76171292834334579537576138),(755,136348703965304),(758,75264635363109005894017224),(759,3449191),(760,38689684934753298307235902),(761,1139543212648243404),(762,1974484),(763,2271889873848535090615370251567138),(765,3416427),(766,3481963),(767,128657491853515),(768,1085494518957662409),(769,2271899778577775247328590166507564),(771,128652122570858),(772,15906717873),(773,330793511385012468461981802126894839586872),(775,316950433268988321034756644893),(777,123159731847264),(778,11806479192865622130736),(779,1117015867454570701),(781,135797739929686),(782,1117021357562339383),(783,3449203),(787,1058472368014450822),(789,37782990583552575351013408),(792,16712130787),(793,15101239507),(797,316950433269060380278733127740),(798,1843405),(800,1622155),(801,16309379303),(802,135803042070695),(805,1139546510176166061),(806,1058469622188777682),(807,1715941834155081790),(808,15680227917992938979370),(809,1909596618132013118),(810,1927611016641495102),(811,128108541042822),(815,9224480055968940138709),(816,109413152407687),(822,119854284357648),(833,83572145831960),(850,1121529913046163637),(851,1040428282691272873),(866,1139531116342493384),(867,1121530463808970968),(869,7505115548278825726657081645686839),(871,102263843504186),(873,4243179011357148635178),(874,9224480055968940073138),(876,124524082079557739037982752),(878,37782990570027480871485482),(880,2028463815567242959403672777801746),(881,9150670557827942441133),(883,14698209414),(885,9298240006267967594700),(887,16779256039),(889,16510771419),(891,1135006073687965820),(893,316932297389292601654705995808),(894,8264825944946160115767),(897,1835103),(898,111829918476942290041921591),(899,28714386540302495658541081),(900,38688024552122086167150617),(901,41377211376413717026236823139168780336),(902,11745181830),(904,96718788228419618215272465),(905,1053968769125572742),(993,132506252443863),(994,1139548161054703833),(995,9224480055968940048570),(996,1810649),(997,5071204110804298197822087214317627),(998,13872496542762679066649),(999,135255702462635),(1000,316945898985377406598542393376),(1001,3449209),(1002,3088705),(1003,76473782561672416254984396),(1004,96718234961208694821617681),(1005,16779256023),(1006,3088737),(1007,316949224343182218854134120480),(1008,1558314197057232970),(1009,1860057022230937662),(1010,3088695),(1011,127008090284242),(1012,316949224343240765649289986104),(1013,38689684948265196767920160),(1014,38689684948265196499484704),(1015,2892091),(1016,968384982304505990),(1017,3481959),(1018,316947410622438425180156444710),(1019,96718234961208694821560337),(1020,15200693644017212915768),(1021,98968060395688),(1022,74962477695182193261347014),(1023,75566792940958327951245524),(1024,11437526296992653131814),(1025,4612194984016132948030),(1026,1736849),(1027,38689684934736803283787826),(1028,9150287688076867641403),(1029,1654855),(1030,8855139778499468304443),(1031,1523775),(1032,131956831281259),(1033,1035939526470623366),(1034,127008761372838),(1035,792320313167227029267520159773),(1036,15436472490),(1037,2596448044005849196347997783719968),(1038,11437499272096421175334),(1039,1139548161054187691),(1040,2629947),(1041,1121528814205984944),(1042,9187586561773468582041),(1043,76473782584193713530618034),(1044,3121505),(1045,16779108567),(1046,117657006293078),(1047,316950433269082905973854011442),(1048,96718788228420168709439520),(1049,3514721),(1050,2892097),(1051,11843386209406458495008),(1052,3449143),(1053,115154906977544363202510896),(1054,2535581007247608264864172291129373),(1055,86320656105530),(1056,3383643),(1057,1108013067185873062),(1058,2842939),(1059,123157785616442),(1060,9335151509361906786461),(1061,123159933100122),(1062,119856029548634),(1063,3121499),(1064,127558852821207),(1065,1135026967227105375),(1066,138547727220860),(1067,9262121024),(1068,123154564431968),(1069,102265118572602),(1070,16980386008),(1071,15101305051),(1072,1891582219622531134),(1073,1843412),(1074,15101272217),(1075,16980385945),(1076,139103322218696),(1077,119861129502774),(1078,96718788363529257109356576),(1079,14362542219),(1080,123709554925713),(1081,9187586566722344992934),(1082,9335065931624279081170),(1083,3449175),(1084,3383639),(1085,3088727),(1086,9262121014),(1087,1085493968396435590),(1088,96768768712843),(1089,136353803845689),(1090,139103053766856),(1091,1117015867252219958),(1092,2892119),(1093,3416445),(1094,9187586568370538348697),(1095,11585118260682304167978),(1096,136354475016249),(1097,963869287847886934),(1098,28714386540301395475767313),(1099,626473226929687874697927688392),(1100,1139547611231617208),(1101,16980558011),(1102,1967626492090138453476072975892512),(1103,123709555384477),(1104,16980558043),(1105,16175079636),(1106,1400653572999700530),(1107,270248416926646310),(1108,1139547611231699122),(1109,4722803380417850818592),(1110,139104395993309),(1111,138553565610096),(1112,1139547611231748312),(1113,16644055153),(1114,5111783784990468873296556378161238),(1115,16644833409),(1116,15101304989),(1117,8486484121853924925523),(1118,1134992872366907451),(1119,8486340029205837258813),(1120,8929061886975671803965),(1121,119857036214362),(1122,16980582625),(1123,102816149790859),(1124,9150670557827942449320),(1125,131957099716711),(1126,3481969),(1127,131957100232815),(1128,13651113095330943262770),(1129,76473782561672416254722220),(1130,1126029113016426669),(1131,138554573168812),(1132,131956429463696),(1133,5111783788617615370635496721350828),(1134,3039547),(1135,128657491804298),(1136,3383667),(1137,309520072064607570598071566368),(1138,1126003273486385203),(1139,129207314866311),(1140,9150675058121249792105),(1141,16711909471),(1142,1112521057007173718),(1143,135804115370086),(1144,135797337276502),(1145,539779640119009350780491120672),(1146,316950433453554850310979813432),(1147,614471),(1148,1445689569273405490),(1149,316932297389292601655242932256),(1150,13873000952519625441336),(1151,38690238422652149052194864),(1152,3416435),(1153,136905774481494),(1154,135797740027990),(1155,135797337145398),(1156,871548477895258300936769241117),(1157,11843386218203625390128),(1158,316949223900415307494430392345),(1159,15101288664),(1160,1053944579131490442),(1161,15101296841),(1162,316947410253454002462005059616),(1163,1116976274834137143),(1164,1135039056150757441),(1165,37782437037097581654917152),(1166,13577366650333441130600),(1167,16174973132),(1168,15101264077),(1169,119861196963930),(1170,7895891057974410944567),(1171,1089970077414260850),(1172,16242229475),(1173,3121467),(1174,1126029114627285162),(1175,316949224343168704206558650393),(1176,137454725906571),(1177,135805458464907),(1178,1126029114626883693),(1179,15772377286),(1180,792349329711340657691714781216),(1181,309521584070567438007828676663),(1182,810744701695393960),(1183,13023977843318680387640),(1184,1396207697866981431),(1185,1139543212648317098),(1186,11744403495),(1187,1117010365533331510),(1188,1085496718383251629),(1189,129205167063215),(1190,1139548159443116093),(1191,1139543212648267957),(1192,13651108582383788974135),(1193,7707932217884106356745869977944121),(1194,1117027414004408500),(1195,837768498281513018),(1196,14020088508102268911676),(1197,103915661418669),(1198,12550791302),(1199,103915594293418),(1200,252569993078367505851036745734),(1201,11745444009),(1202,5132053817914142915542930924675276),(1203,1117016417008984216),(1204,128655344132262),(1205,102816082649222),(1206,1130630),(1207,11585073226335633498167),(1208,1761418),(1209,14697939008),(1210,133052719513714),(1211,1139547611231781084),(1212,102816149790893),(1213,98967590600768),(1214,37782990570027480871469088),(1215,1112455085839638614),(1216,1116927895785627673),(1217,1080963428250878096),(1218,134705275699413),(1219,138554371817644),(1220,15503909066),(1221,123709890977992),(1222,702630265642000443),(1223,9298244509318241452204),(1224,9076892588182670459046),(1225,9298280544713001599177),(1226,16510574779),(1227,113643749955257344492765209),(1228,1139548160517677269),(1229,14429536320),(1230,9224462028925577117901),(1231,940873120095320660024565923891),(1232,129204361674891),(1233,9076892588182737838246),(1234,1126002723596443818),(1235,76473782552636076317843626),(1236,981902376712265752),(1237,127005405601927),(1238,1080983771698561119),(1239,33249039131126704749543449),(1240,16779206871),(1241,9187573055923462799573),(1242,837765749569536138),(1243,309519166034501288314402111520),(1244,133056142303399),(1245,309521584070634995852476137528),(1246,316945899096188491924547026976),(1247,9335169526511208620205),(1248,37782990583552574948458558),(1249,135255434010790),(1250,1139544860909068461),(1251,172627352576050),(1252,1108012508973162535),(1253,13356005721448725102666),(1254,8264979100320718872634),(1255,1121530463204991160),(1256,123709622419609),(1257,1139543212648366256),(1258,1126034609567867050),(1259,16510771387),(1260,1139544862452711644),(1261,16309346523),(1262,2596428236965589565145073655873568),(1263,287236849347507371761057022026),(1264,139104395993303),(1265,1139548160450642125),(1266,101716638163113),(1267,1040453024454729941),(1268,128655344107691),(1269,1139548160517537980),(1270,14429937839),(1271,1873567821113049150),(1272,2596457947526274290473322548559901),(1273,9298248963432396005392),(1274,1139547611231781052),(1275,316950433269060387975448985662),(1276,500916249596007452945182747866694723108930),(1277,16510771435),(1278,16309379287),(1279,93695846670252714444128311),(1280,1035891143395270710),(1281,16712098027),(1282,9187586568372283613400),(1283,1126033511867400249),(1284,136904298954905),(1285,9335178504020361101482),(1286,128657491312775),(1287,4722861930509729488946),(1288,38689684934736803485073450),(1289,76473782579687914410311897),(1290,129205167054983),(1291,316949224121807761576336703513),(1292,9224430507025579335855),(1293,139103322177736),(1294,11585118262331840020509),(1295,614092919658015431038439407794),(1296,15101231249),(1297,1425471),(1298,11812593799),(1299,96717644530288698296041497),(1300,9187586568370404130969),(1301,1139547610761617589),(1302,1062978720112394410),(1303,12483674206),(1304,113652604392412726822813737),(1305,1085497268139139241),(1306,12416573609),(1307,1139544312227045589),(1308,16510705851),(1309,911162559004888583535338512432),(1310,132506990485680),(1311,1139547609687875765),(1312,9335178535360469491900),(1313,1139544311555875029),(1314,9335160520411197169845),(1315,9335178535360469475548),(1316,9335174027362191507637),(1317,16510705883),(1318,338961285132173862973469077097790801674272),(1319,13355938164155175641165),(1320,29232854131204595775171693578415912469214028824608),(1321,16980533463),(1322,132505379897489),(1323,136904970133723),(1324,309520072064607570597802934301),(1325,9076843046387410387112),(1326,9187586561224450891945),(1327,1139548160517439581),(1328,1121531559494459481),(1329,1121531563520761913),(1330,9150422813659485626426),(1331,113643749955257346237980728),(1332,136355549880488),(1333,1008923974476701785),(1334,76171514222288910778302665),(1335,75566792940958327749902538),(1336,1117015867252736089),(1337,16979796063),(1338,792320315380849830561017430048),(1339,11806479192865622065184),(1340,132506923163821),(1341,1121531562246471833),(1342,8634085116382599127127),(1343,139104932946151),(1344,8929233021562488823895),(1345,123709353738368),(1346,129204428857483),(1347,128104917229737),(1348,16779256051),(1349,108203104102101054196080678),(1350,15637799081),(1351,9335178535360200933549),(1352,8634112174271495225478),(1353,14362001471),(1354,119859250954375),(1355,9335178535360469106861),(1356,76473745663681217957617864),(1357,619044377583702044082964185300),(1358,16980582643),(1359,130305752514731),(1360,1035945573516140678),(1361,129204428857517),(1362,702614872478982169),(1363,8080588237275466612874),(1364,114852565094406981989916701),(1365,15772377289),(1366,1116991675178483832),(1367,15436791947),(1368,129208053055627),(1369,9298249001915302977622),(1370,9224457533572756619441),(1371,626473226892803397595906343085),(1372,1062978719843836079),(1373,124806650757288),(1374,9298249016208954138736),(1375,1914098568693375024),(1376,1139544861982556347),(1377,111229919958444332773392488),(1378,21270183533375360128731592733323919392),(1379,11437499273745889951799),(1380,10201063448),(1381,16778977491),(1382,118207701663768),(1383,1139544860909068476),(1384,810742502403670154),(1385,75264709154589450182181032),(1386,1139547611231748280),(1387,9187577554573475643545),(1388,1035924683063885958),(1389,36574064763939595712184352),(1390,1008905284121591904),(1391,54408008319310177917214753),(1392,36574064763939595443748896),(1393,8633913992795529773191),(1394,15643401986588910796859),(1395,118208976855178),(1396,1130540410768654489),(1397,96723363782084074471358512),(1398,15237528552930057584695),(1399,2596448042192239105997169842651184),(1400,117658281517142),(1401,112736502093620529255030818),(1402,19940793260981850140194676532354359330),(1403,1121530463808970936),(1404,9187586568371209437337),(1405,37783101309056862575353898),(1406,8892294512816187367510),(1407,132505513230422),(1408,1860049871982493751),(1409,433320726302863769043844137015),(1410,296761783400403530236817494736509470130208),(1411,340322580834746731128732044968840619630651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457317,get4 s2457317 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457317 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7840f78aed0b3d 0x2936526877695db 0x24ca584c6ef1105 0x2c0e58189a1075e) (w 0x2c2e0f08585158d 0x2c243bc8b030a6d 0x1c6c3ba87cb160e 0xfc436547cb8e92)) (q (w 0x2c2c2c889010332 0x23c430d814102fa 0x11143b9853708fe 0x13fc38d81e10f96) (w 0x18521f8c7490362 0x67408c858f0b3e 0x206441680cd144a 0x1b2e0d881e11562))) (q (q (w 0x1784001801511bd 0x67406687cb822e 0x1f8c381842b1563 0x6c429f81e10b1e) (w 0x14dc3658775096a 0x46451287128857 0x1b2c215859f0c2a 0x10ae39983f10e92)) (q (w 0x44365c0251059 0x1a3a581c9691032 0x281c2154b07807e 0x122c36a829a8857) (w 0x46445a81128917 0x10ae23f842a916b 0x2bb2584cb010b3d 0x44a585c1b10a7e)))) (q (q (q (w 0x2c3e0668b0d8232 0x20b4369803f1249 0x2c0c49980cd141e 0x1c6c0a085371032) (w 0x1ccc0d8853f0e66 0x1b4e3bc87491252 0x186c0be88a5158d 0x5040d881e10a6e)) (q (w 0x10ac36983910ef2 0x1ccc3a4871b07e2 0x7842c78ab087e3 0x18ac530850c8857) (w 0x1a3c574876f0662 0x7bc0b8888302f6 0x14d43a4853f0e36 0x44c51286ca8da7))) (q (q (w 0x1e402886b08d97 0x2ba401f876f105a 0x5c4441817b0d1e 0x1b4c36581190c2a) (w 0x1114215859f0c7e 0x6c438d81e10ee6 0x1dd4279876d0e92 0xfa40ce46d389e2)) (q (w 0x7843b783310a1e 0x163c3b681b10a7e 0x9d42d0888b0b3e 0x220a452c4410eee) (w 0x22940f78831116a 0x14fc27f81e10882 0x22963ba87490362 0x33445ac941022d))))) (q (q (q (q (w 0x167c2c187e31236 0x6c40f0853f03de 0xcc44ac8a4c924b 0x143c1f7831e9267) (w 0x2496492871a87df 0x1c0c3b7864f1265 0x220c0bd868f15d2 0x784452892502e2)) (q (w 0x1d240d8853f0e36 0x13c43ba84f30eda 0x2bc4358464f8da6 0x1b4e03d80750d1e) (w 0x1854452cabf0b49 0x20b402881d6924b 0x1a3c026803f02c6 0x220c0bd870b0942))) (q (q (w 0x110420a892502e2 0x49c09587771126 0x464369866b025e 0x13c43ba864f0d96) (w 0x1d240d884ff0e36 0x1361f885350e66 0x75e0d8853f1609 0x940bd8b071059)) (q (w 0x27c41c8117158e 0x5040cd88a70b26 0x1d240d8804d0ef2 0x136399871b03c2) (w 0x243a1f8c0e30821 0x190c3b9464f93a2 0x1c2e22084430eea 0x220a492c09f114d)))) (q (q (q (w 0x11fc3054933896a 0x220c222877509e6 0x1d2437984b511e2 0x75c3a4460b88ce) (w 0x1dda0ebc60b0a5a 0x1dbc305c70b04ea 0x1b2a0ebc13903ae 0x75c369866b025e)) (q (w 0x134399870b0eee 0x52e026814b0e92 0x167c08981191061 0x66c416858f004a) (w 0x13409c81e1007e 0x1ccc3a481b10a7e 0x1a3c0bd88fa83af 0x4e438d81e103ae))) (q (q (w 0x1d240d8853f009a 0x14fc50741d78e66 0x1ccc1b487030362 0x52c3a4804d0272) (w 0x1b4c13b866a809b 0x1d240eb804d0ede 0x1dcc47889a2809b 0x1ddc22084430eea)) (q (w 0x119c09680c90182 0x73c0e888928297 0x148c51e835c83af 0x10924a0c43511f7) (w 0x110c3ba87730862 0x13a44a087770882 0x11140548772884b 0x10c62148775022a)))))) (q (q (q (q (q (w 0x11fc3b948fb91f6 0x1dea4d1c7770886 0x31c56a8a4d9036 0x1df40f081d70192) (w 0x2932530c1190a96 0x129401d8163031a 0x784094812d1126 0x297a526c1190e66)) (q (w 0x20cc22b83710826 0x2ac62d285a7119a 0x27d429082630615 0x220c24e84b509c6) (w 0x1ddc55881f302e2 0x78408c8a61149a 0x1df4274871b0e66 0x29363a4854b009a))) (q (q (w 0x2764558c4a30be9 0x268c2188a3d06ba 0x242c0f9443189d2 0x148c24e84131106) (w 0x152408c84e90a42 0x2a1c56a49a38e92 0x52c530418f831e 0x1dbc381877d03ae)) (q (w 0x12743e6877a94c3 0x1f365308521091a 0x1ddc4e984450ee9 0x2a406287730886) (w 0x2afe2218772950f 0x13a40eb82171125 0x2b56199831c842f 0x452152c2a50935)))) (q (q (q (w 0x126e29081d7150e 0x75c28b83dd08c9 0x250447d8892950f 0x1dca47dc4a9150e) (w 0x1dd44118a87888a 0x23ee47d84eb0a22 0x1dcc411851115ed 0x1dd422084450eee)) (q (w 0x17ac04e451189d6 0x1ddc22084430ae2 0x10942188216813b 0x49c0958216884b) (w 0x109421881d6842f 0x29340a58892884b 0x148429184a50216 0x13a409c874914c2))) (q (q (w 0x1ccc38d81410ef2 0x1dbc381804d0efa 0x14840c781d68863 0x14ca0c7c4e9093a) (w 0x1343be81e1084a 0x1ccc38d81410ef2 0x10c4305853283af 0x5043bc81e103ae)) (q (w 0x1df453987330e36 0x63c44141d7809a 0x7c40f78119031f 0x1df40f081d70b52) (w 0x5043bc8749009a 0x1dba0ebc7330e36 0x10c63be84e90f9a 0xf042f5c4610eed))))) (q (q (q (q (w 0x1dec1888aef146e 0x11fc16f8773153a 0x46421883771226 0x168c3e9877d09d2) (w 0x784347817b03de 0x78438187e28c17 0x8f416387768f9b 0x134425182af0782)) (q (w 0xb7c3b9877b0622 0xddc489847f153a 0x1f4c30584250f9a 0x5ec0f7859f0b46) (w 0x1de427481d70d1e 0x1ccc0f081390282 0x1d24026877d0e36 0x46447c883083af))) (q (q (w 0x63c0f7423d83c2 0x29cc0f085330b52 0x1d240eb823d084a 0x63e026877d0e66) (w 0x123447d809d08dd 0x187c2cf81f10936 0x14444e385930b1e 0x2bb40b8888302e6)) (q (w 0x1df40f086d70ee2 0x1343a481d7047a 0x1c6c0c787790e66 0x1df43998a73141e) (w 0x5aa04ec1d7009a 0x160c38d873303c2 0x1a3c0bd81ef0b3e 0x1ccc0f081d7013a)))) (q (q (q (w 0xdda04ec7490e36 0x1ddc0c7c8a305fe 0x15142a4876f0ef6 0x23e40f641d78a96) (w 0x504578868f02f6 0x78408c82170ef2 0x1b2c369866b03ae 0x1df43a481d7013a)) (q (w 0x276399871b009a 0x82a10bc10b1125 0x244c24e84a312ce 0x1df427484310a42) (w 0x4640f985a30fa6 0x75c0f0868f02f6 0x8f45638778847b 0x4640f9859f0b06))) (q (q (w 0x1a3c0bd81d703c2 0x8f624682c683af 0x1c6c57881d70d95 0x1d2404e81a9009a) (w 0xae403641d78e66 0xddc51080310573 0x1a3c03f876f0063 0x1b2c369866b15e2)) (q (w 0x1d2404e81a903ae 0x2bb40a88778813b 0x11143b98af71106 0x1dd43e887490e36) (w 0x5840ae8137058e 0x78408381d30132 0x1ac40d7804d0efa 0x4643a48733013a))))))) (q (q (q (q (q (q (w 0x148c252821683af 0x52e274814b0a42 0x4bc3bc870b0eed 0x14b40cd81d70282) (w 0x167c2c7871b03c2 0x27435881af1062 0x75e08c87490e66 0x104c3bd8a3b0bd5)) (q (w 0x11fc4ec8a9d0ee6 0x2334026877d09d2 0x1ac40d788310b4a 0x58408c87490e66) (w 0x74e083809d03a6 0x74a10bc1e112dd 0x163c10b877903ae 0x6bc08c88310b3e))) (q (q (w 0x1c6c3a4809d0d62 0x4b43bb41d38e66 0x42c4d1889303af 0x1484291814b094a) (w 0x85c3bc84e903a6 0x1343be871b03c2 0x6bc418859f0b1e 0x1d24399809d0d62)) (q (w 0x28243bd43118232 0xc442a585450ede 0xc0451043118e92 0x19ac3b7842586ee) (w 0x1d2418886d300f2 0x75a188c09d0d62 0x42c3bd88931476 0x1dcc24e84a50826)))) (q (q (q (w 0x11fc0a585210a46 0x1de20a5c11909d2 0x163c54e81d7842e 0x1ac40d785450ef6) (w 0x74c0a587788863 0x1343be8431042e 0x1694466859f0b1e 0x78438d817b03d6)) (q (w 0x6bc188868f00e2 0x464399809d0d62 0x148204ec6cb0e92 0x21a20a5c4e9093a) (w 0x1343be81d38506 0x20dc0f941eb813a 0x1c0c19581e10232 0x1a3c1ac876f00fe))) (q (q (w 0x1a3c0bd86cb15e2 0x1df438d873315e2 0xc4604e8749009a 0x1dba0ebc4e903ad) (w 0xcac0f087030b76 0x1ccc18886b1013a 0x2fa218c1190e92 0x400b80a10792)) (q (w 0xf9421540018ad6 0x220c000857d01aa 0x11fc54e87730ef6 0x4ec09f801f01e2) (w 0x6740cd806b0ef2 0x163c2b281d7042e 0x1c442cf85a10b46 0xd240f5866b00ea))))) (q (q (q (q (w 0x1dc43ad81190862 0x1df438d81e10dae 0x6bc04e832b009a 0x1d2439983110d62) (w 0x22b43bb40018d96 0x42a585490ede 0x2743a4804d0efa 0x78419987ea8003)) (q (w 0x1362c88216802f 0xe8c1d2822907a1 0x2fe0b38af8813b 0xaaa09fc7d311f9) (w 0x22e4475416789e2 0x600087008337 0x11ca0ebc4a70be9 0x14820f5c46f054a))) (q (q (w 0xf7444942a58946 0xc4613f8a548557 0x147a0cec1e10339 0x27aa1d2c15f02ba) (w 0x27c08a442b947a 0xe4c0ce44318746 0x134415484988937 0x94c2134499899a)) (q (w 0x9f4182837684a7 0x9f613e8304884f 0x1b0a288c8db08c9 0xda2b5c6bf091e) (w 0x232c3d2457d9446 0x23cc3ac45eb9022 0x1b2e0be86a88c17 0x1b4e3e083310f15)))) (q (q (q (w 0x1eda385c0d7131d 0x7ec16747118252 0x47c0f947cd83ee 0x34c0e1481182f2) (w 0x70e198850c81a7 0x20c608681071045 0xc3a41bc4410f0d 0x138c27082b50472)) (q (w 0xc3e198863a856b 0x12e48b804b0d0d 0x18ee48b89810d15 0x2a6a465c00715a1) (w 0x5f433148db893a 0x7043dd48f38cf6 0x152c3a448f98d7a 0xf4c27248fb8ede))) (q (q (w 0x15e02b882c91fb 0x1cb2489c1bf066d 0xcac4a749678c56 0x26060a08a0e92df) (w 0x268e03c80810cb5 0x28260c684a109c5 0x152c0be82e509a1 0x28ee0e288929447)) (q (w 0x16da365c6cb0d81 0x11f2526c007000a 0x181a23ec54b00f2 0xcc43c24a5580a2) (w 0x2342414a618f6a 0x11cc46e819e9537 0xccc35648dd8a56 0x2bb607f88ca95a3)))))) (q (q (q (q (q (w 0x1cec39f8a670e85 0x2c0e3fd848a95df 0x2c1634d807f0ea5 0x2132581cabb1605) (w 0x1d0a426c007000a 0xbb43e04b0785da 0x2c1c3444b118d42 0x2c4e19f86c0960f)) (q (w 0x2c563dd833f0d79 0x2c5e35082e70ef9 0x1a5a589cb130f81 0x2acc2864b1985ce) (w 0x22a258dc77d0ef6 0x10a423c47fb8ff6 0x2c76534885088f3 0x86c3f382b3053d))) (q (q (w 0x2c860728410963f 0x2c8e00380050111 0x1cd2592c3c104b1 0x10544fb49cd939a) (w 0x2c9e06483b693ef 0x2ca634d82e70eed 0x1dd2595c9590f0d 0xb9c3994a7d94fa)) (q (w 0x8dc00e4b2d8d12 0x104566401d8066 0x67e0f0819e8067 0x28720ccc1e10331) (w 0x12e4412423783c2 0x28761b18ad4904b 0x11e2408c1df1021 0xd444b2447989d6)))) (q (q (q (w 0x2ade04d8ab692cb 0x180a257c4ef095d 0x7840564603871a 0x2b3625b8ad2815b) (w 0x952211c38d0845 0x7845084255871a 0x1f7e2a187de9423 0x206a2ddc54b0b75)) (q (w 0x14f4187481b83be 0xe629e8038861f 0x2b6211fc1e1047d 0x7845634ad3812e) (w 0x70e29e81c295ab 0x264a4b2c4a312c9 0x12fc58f49938466 0x16ee0f085ba95b3))) (q (q (w 0x206a113c367044d 0x14ec47f43678a8a 0xc3e1b1830e9037 0x250201cc0790071) (w 0x8043ad436383a2 0x271a47fc1f70ece 0x1e4a4a0c5d50abe 0x14442c4b1f882a)) (q (w 0x2cc65328732965f 0x2cce39a83350d55 0xae61a982b906ed 0x2cd61bb83011145) (w 0x1a6259bc7cd0eb5 0x1cda59cc77505d2 0x1ea2399c73305ca 0x1dd259dc7b1088a))))) (q (q (q (q (w 0xf844644a87950e 0x2c962218b2487c3 0x2cf63cd82e50ef9 0x2cfe39e84450e75) (w 0x2d0635c84450d75 0x6725a1c14f078d 0x31458e4b45819a 0x2aa258ec851102a)) (q (w 0x110c39d4aa9866a 0x110c3c84b478e7e 0xb943ca4b498f2a 0x1d0a5a5c7b90eee) (w 0xccc3c54b4d8e66 0x1ee422187aa969f 0x2d4e045843e96a3 0x199a00ec1030039))) (q (q (w 0x1fc344410380fa 0x42c46b4b558e5e 0x38c1268113145a 0x16dc22185ae945b) (w 0x3ce079819c96af 0x12625acc1030d15 0x1f4c2234af395e6 0xdcc2f285dd0b52)) (q (w 0x2b46568874a888f 0x1042223c4470fd9 0x157c24d4b5b89d6 0x1d3c22287508937) (w 0x16bc222860696bb 0x123c0d888e296bf 0x265a5b0c1e10662 0x10b43714b638312)))) (q (q (q (w 0x1f8c2cf8a50885b 0x250c080847894a3 0x56e0ad85ca88f3 0x172e040807f0cb1) (w 0x268c35680770ccd 0x268e487870280ef 0x6725b2c2430609 0xa544314b679042)) (q (w 0x6244ee42958e06 0x14b429885290782 0x82412d8a6e96d3 0x2dae2af819c84b7) (w 0x2db617e808f1029 0xbdc17a82611425 0x2dc61bb870296df 0x123429081a910d9))) (q (q (w 0x18442d487d3099a 0x184629885290c32 0x218a436c7131505 0x259613a826912ca) (w 0x23d25b9c7e515a9 0x1d432c48f58a52 0x1c403d865a96eb 0x1ec40fa878896ef)) (q (w 0x15ac24789f3157a 0x10541e088f48ad7 0x70447c86bb0d72 0x15ae298856b11c6) (w 0x1af43dd8787066a 0x23d635e867700ea 0x1a6a47ccb750cfd 0x196a55ec67700f6)))))))) (q (q (q (q (q (q (q (w 0x14c44f9867d14b2 0x2d4e04a8b5293e7 0x1f1e14b80610f8d 0x24e04480930461) (w 0x2da24f9c9f30cf5 0x23c5a94b698246 0x5c424688e296a7 0x1912471c4e509be)) (q (w 0x2dd648880eb012e 0x1fda5bcc4b71471 0x1f9a452c123114a 0xa563818375052a) (w 0x218c32f84f510d9 0xe0c38180450a52 0x2da43d24295852a 0x9d447a87b88cbf))) (q (q (w 0x1eca3d2c70304ee 0x27741f188a50ad6 0x2ddc3d289f30246 0x14b429885290096) (w 0x124381827704ea 0xe1c58e83570162 0xcac1378275052a 0x1042ad42958e06)) (q (w 0x1c0c1ba885d052a 0x229432f87b2852b 0x14a409189dd07c6 0x124025852d0a62) (w 0x9a417a8b708ab7 0xa5614a856b8e06 0x156a32fc2f506ed 0x2594381455b80f6)))) (q (q (q (w 0x1ac44e8889e8f4b 0x1c0c45281f51352 0x21720fac2990eda 0x13bc436c7d7056e) (w 0x5f40fa877d06a2 0x1dd4000886b04d2 0x9dc3358275135a 0x2c414c870310c6)) (q (w 0xa5614c82950ef6 0xbd444fc85d0e05 0x17404548f584d2 0x11454187130bc2) (w 0x12fc381852910c6 0x5f40fa4965852a 0x1dec13480b110d6 0x19ac13a89ad0eea))) (q (q (w 0xa64381886304ee 0x21b20fac96510a6 0x14d443181f510d2 0x9bc13a8269052a) (w 0x1f9c2f641f58e06 0xddc17b82b10576 0xbdc13a826f10c6 0x19fa14ac70303ea)) (q (w 0x1f640f8817b0382 0x14a41e586190b52 0x17822f6c1230a62 0x66c381461981be) (w 0x48c03a883c8337 0x26b43ba876d0162 0x1c0c13b866b04ea 0xa640fa819b0d62))))) (q (q (q (q (w 0x13bc44b419b852a 0x40cd877d10d2 0x9d413781f5052a 0x66e381829904d2) (w 0x19e43d888a50d39 0x6c4091866483eb 0x222c466850b0796 0x123c267862f0c6a)) (q (w 0x1a7a14ac4150a52 0x12c14a867b114a 0x15ac42f8702852b 0xd142b1456b8336) (w 0xd1612f87030336 0x1a6a2b1ca1f0909 0x1cfc4e8893b0306 0x13cc27d89a30f6e))) (q (q (w 0x1c0c13a872704d2 0x10e400881168c5f 0x10e6381826f019a 0x11d434d81390bbd) (w 0x243c25d803f056e 0x20e41fc83790f8e 0x6742ca85930bfa 0x1cfc35e81b70872)) (q (w 0xca411d806100aa 0x1c9c2968531052e 0x18bc02f85b70f5e 0x15ac3bb87b9115e) (w 0xd14134826f0416 0x11d638182750336 0x9a40c1864f0d35 0x165638182750e4e)))) (q (q (q (w 0x24ec2efc0610e7d 0x22bc23a87b70b2a 0x1ee42b587770336 0x11d638182750e4e) (w 0x123416281410bbd 0x1e943eb85950f6e 0x1ee4393847509da 0xd142b5819b0eee)) (q (w 0xb16381827504d2 0x7d414a893b0e79 0x4162870304ee 0xdda23ac17d0ad6) (w 0xd14381859590ca 0x19fc03a85ec8bbf 0x10e448d45ed8cb2 0x22945bb86650012))) (q (q (w 0x1c0c13b80550bda 0x27c23b443980be 0x225425d8607077e 0x48c2ad807b136e) (w 0x10e433a873d0d32 0x1c0c13b852d02fa 0x10e60cd805f058a 0x1c9433188a50d0d)) (q (w 0x9dc058804b0872 0x193a21cc2c50e06 0x10e42f6c70304d2 0x18ec45244398336) (w 0x17b4303c69f0162 0x10e439587b30cf6 0xb1438182770336 0x299449d81f48873)))))) (q (q (q (q (q (w 0x1c0c13b84750096 0x11d62b58001058a 0x7d44a382950e49 0x15ac058804b08ea) (w 0x10e4162870304ee 0x181c16241f58bbe 0x7d433d87b30e56 0x179c01f870304ee)) (q (w 0x7d60cd805f03ea 0x5041dd84bb0f7d 0x2774383809f077e 0x156c03d8895043e) (w 0x14b429885290246 0x1d1413b867d058a 0x66c02f870310aa 0x7d439687c10306))) (q (q (w 0xfc0fa86a10162 0x66c02f81f510aa 0x218a0fac19b00c2 0x7d427687d7130a) (w 0x1c0c1a2826904ea 0x217c47541f58336 0x66e38181f50336 0x12d44eb41f593fa)) (q (w 0x218c14b864c852b 0x66c0fa80010532 0x28b40c542c58e06 0xd5c15887e700ca) (w 0x9a40cd852910c6 0xa64000826f04ea 0x9a432f870306ea 0xd1614c80010e06)))) (q (q (q (w 0x17c5a9821f126d 0xd1427b86eb1252 0x9d4134819b058a 0x16c40c542c58e06) (w 0x1145a9418b8022 0x66c381827509f2 0x20b21a2c2c500ba 0xd14162837580ba)) (q (w 0x9a4294818b0532 0x66c38182c504de 0x18420c5c2c500c2 0x2c4358817d00ea) (w 0x14841e081cd08a6 0x128c47889050826 0x218c4348a39146e 0x1c6c4d680010cd6))) (q (q (w 0x14b4294846703ea 0x9d40cd818b09d6 0xa64381826f04ee 0x1c0c47a818a83eb) (w 0xd1644f818a858b 0x2c43fb81231215 0x284c3bd84130306 0x29cc347834505aa)) (q (w 0x1c6c4d6866b10d2 0x14a414c81f5058a 0x66c0c584eb0a5a 0x1c0c137827704ea) (w 0x218c10e83768163 0x66c0c580b10692 0x2ddc47c40b18e06 0x66e31d87168317))))) (q (q (q (q (w 0x1ee20facb2b0f09 0x29d210ec5390a76 0x1fc34c429983c2 0x1ec33742c58ea2) (w 0x25f21a2c5cb0d26 0xf7442644398162 0x14ec29f875288eb 0x14b605887ea8a53)) (q (w 0x1d4a298cb1f0f29 0x1c5a289c8b30a26 0x156e058819b100e 0x28f2162c2c50f25) (w 0x8140ff456b8852 0x151c2a5875283ff 0xd145ac874c840b 0x177e40687528b97))) (q (q (w 0x120a2bec0b10af9 0x2c451741a18342 0x88405583bc8bdb 0x14c6298879a8443) (w 0x1d6201bc0b1006d 0x7ca294c5291232 0x1e43ca4607961a 0x2c43f146118d7a)) (q (w 0x17c605885f08c5f 0x8da31acabb0ff5 0xb22327caa91256 0x2c41b942c98162) (w 0xdbe058836e86e7 0xc7218fc0b1063d 0x2c418c431d8162 0xdc605883708633)))) (q (q (q (w 0xb321b6c0b106d9 0x2c416742cd8162 0xb2e05882ca859f 0x1322190c0b10641) (w 0x2c42b044c98162 0x196605889bc8ac3 0x26ea32fc0b11139 0x2c440347038162)) (q (w 0x1e960588a168e0f 0x1fa2307c0b10c1d 0x2c429947c78162 0x1f6605888608a67) (w 0x19523f1c0b113dd 0x2c432946558162 0x1fa605889de8ca7 0x28423f5c0b1125d))) (q (q (w 0x2c40ee47f78162 0x173e05885ce83bb 0x1fb201ac0b10069 0x2c436e47ed8162) (w 0x1fee05888028dbb 0x1f7a3fac0b10fe9 0x2c44d747df8162 0x16ee05885ba9007)) (q (w 0x2b2403c0b1141d 0x2c41b340ad8162 0x20360588ae086cf 0x2b9241ec0b115b5) (w 0x2c457d484d8162 0xfbe05883ee90a7 0x1f4240dc0b11035 0x2c400b47d18162))))))) (q (q (q (q (q (q (w 0xe60588038802f 0x1f3211fc0b1047d 0x2c423e47cd8162 0x217e058898088fb) (w 0x27da430c0b11649 0x2c448448658162 0x966058825890d7 0x2cda436c0b113e1)) (q (w 0x2c456248958162 0x111e0588446913b 0xc6a44fc0b114a1 0x10d414340b18162) (w 0xa1e4118af707a6 0xb3218dc113006d 0x6dc45348a58b8e 0x22ce422831c914f))) (q (q (w 0x5c457c48eb833a 0x23e627789a691eb 0xcc435f80550f11 0x70435f4909867e) (w 0xa44c4490b8f7e 0x246625386c6921f 0x246e01f80510b65 0x1e434e892f8d7e)) (q (w 0x20cc1b6493b80fe 0x251e2a182e50caa 0x1d524b2c03f0b65 0x22e41bb493b9276) (w 0x24ec13b879692fb 0x261644587e29303 0x14ca4d1c17d0e51 0x1d449749a78b52)))) (q (q (q (w 0x26063aa89810cf2 0x26a60f080530e81 0x1c3c08c8a250b65 0xd640e78030935b) (w 0x6c45b386148063 0x33449380310f7e 0x5ec08b89b50256 0x16cc3948011144a)) (q (w 0x26b401b80530e82 0x19e403886bf1352 0x1d544c0869d00f6 0x1afc028893b0f2e) (w 0x1d544c0869d00e2 0x82c15b89ce8063 0x12dc1db81a50186 0xa443a543d987b2))) (q (q (w 0x260625d83bc9277 0x26a60f085bd0e5d 0x26b62e085cd0631 0x17c24cbc48f132d) (w 0xa3419049af851a 0x76413a8528936f 0x14a627c8b2083b3 0x26ee00380050e19)) (q (w 0xb4c01b49bd94f2 0x25ec2a58adc85a7 0x277e13a88b6939f 0x273a4f7c1af0d69) (w 0x15243a649f1820e 0x218c102c2050f2a 0x8124fbc5f513e7 0x235242ec1d910ba))))) (q (q (q (q (w 0x147c4e782dd04ca 0xb1c27583a50562 0x138c06582750852 0x21744ef81d9094e) (w 0x283e295831a91ab 0x6440218ad3006d 0x273c08389cf0a56 0x138c065827502ba)) (q (w 0x21744ef8919094e 0x1492021c1d913ee 0x129c26f82b108ba 0x28460ec885d13be) (w 0x91e1bd824715a9 0x1d3c3a887550e2e 0x91c38f4a178a4e 0x152c3c887930f2e))) (q (q (w 0x211a123c527142e 0xefc0ec82471136 0x834271817109be 0x290c0218a1105ba) (w 0x129c48c88d50706 0x27dc42e89df04ea 0x72c4e7404383b2 0x91e0ec8a2b1582)) (q (w 0xbdc17885f50409 0x9d428940438086 0x10c4fbc8b711ab 0x10c25c89f68087) (w 0x31c1d288ca8087 0x129c26f84e70a6a 0x3fc23184610bea 0x218a50bc1d91423)))) (q (q (q (w 0x2a3406384e7094e 0x285c1028133026e 0x3fe4fb81d901fe 0x57406581011195) (w 0x225c292853509c6 0x27cc25383510876 0x764102826f04d2 0xa340d788ea8267)) (q (w 0xd462a587970d6a 0xa3446e81410e2d 0x1d443a7875506f6 0x91c4fa884706a2) (w 0x33404b84350202 0xd4619581d9094e 0x3ac46ec0031541 0x11941ee824691d7))) (q (q (w 0x3a646e80e893eb 0x231c12780ef0a9d 0xd741a888eb01d2 0x10c47d826b04e2) (w 0x9d42fa89191096 0x27dc09981d901fe 0x10d4080852486a3 0x2376077887e8a9f)) (q (w 0x23ac07488c7049e 0x129c48c83510a9e 0x764099826b0bea 0x3a607f89f70086) (w 0x32c271815d1195 0x211c50b89f481ff 0x18c4204823b015a 0x21a40d480ff1096)))))) (q (q (q (q (q (w 0x207c163851f0656 0x9c406685f5094e 0x13ac42e842913ee 0x27aa056c0e903b2) (w 0x14d406383a513e2 0x182423184df09ce 0x2b450740e983b2 0x9ac10584a701d2)) (q (w 0x9d44fb827103b2 0x14d422e89ea81d3 0xa3a07fc4e309ce 0x76407489430c62) (w 0x25ea056c0ad13ee 0x2172074ca4d0a92 0x9d407440ad815a 0x138c4e2815d139e))) (q (q (w 0x129c1a585210196 0x17d4074c1d909da 0x812074c0e913e6 0x4ce05681d90af2) (w 0x273c2958a35006d 0x148422e84e702ba 0x81c2b489c509da 0x9d44fb84a70412)) (q (w 0xd2e0ec80ad0266 0x1d521a8c8eb0635 0x247a1d2c7970a96 0x13b41a58a6f0486) (w 0x4cc4fb80e9096a 0x16e402181d9015a 0x2b609981d9015a 0x1841a840e9845e)))) (q (q (q (w 0x10c23082490a56 0xc4c2768999086a 0xadc0ec82af0492 0x2b407482430416) (w 0x45c01b413393be 0x4ce1328132845f 0x4cc28983050409 0x812099c0ad0486)) (q (w 0x2b4289831385aa 0xabc54c829c8697 0x3a405680430d8a 0x277c1a5813303b2) (w 0x56458141338696 0x52c27484851062 0xed41dd83870186 0xa7657b84b707a6))) (q (q (w 0x1c5a1ddc15103b1 0x211c40e871f0a96 0x12160b881d9147e 0x273c21a88310a49) (w 0x27c2e4858d090a 0xe941ec83b70402 0xa7410683bb070e 0xb7c1e984b715ee)) (q (w 0x4cc425804311f6 0x76413585f30f92 0x2b42fa82af056e 0x1494083831a853b) (w 0x76429584350a9e 0xda1d2c0ad056e 0x14d44cc846111ba 0x9d414e85f50a56))))) (q (q (q (q (w 0x76402180ad13be 0x118c12383508777 0x14ac27083dd08ba 0x119428a8536848f) (w 0x7640ae89cf018e 0x1184277835087b3 0x13741ec85250a42 0x14ac1d283bb048e)) (q (w 0xadc13585f30f92 0x2b413a829d0bea 0x10e4ef81d90086 0x91e25a84e90901) (w 0x812021c0430695 0x17cc105851305fe 0x3a405681d9048a 0xc4c05640e98086))) (q (q (w 0x93c001881283b3 0x10c09981d904d6 0x27dc29580e9006e 0x3a613a89f28087) (w 0x10c45b829d0409 0x2b417f88d48087 0x3a402140ad8086 0x9dc1024043815a)) (q (w 0x3ca021c04304f2 0x12c0cd40ad81f6 0x3a61aa82f28097 0x3ce27484b511b5) (w 0x286a099c35906ed 0xa0450d419b8506 0x8164f2893c83b3 0x10d442484a70621)))) (q (q (q (w 0x148429a8a04848b 0x14d4523429d8a4a 0x24642fa42f389ce 0xd2e31786d88627) (w 0xc721d2c1290af9 0x221456743bb851a 0x1cdc40b86b487b3 0xd42240c0430e9a)) (q (w 0xbcc271435188c6 0x12164d381ee85e7 0x13761ee8a3309cd 0x250c56f8b5f0a59) (w 0x1400388cb06ba 0x10c56e84b31576 0xd464078350800b 0x11e408a8a950cad))) (q (q (w 0x2214231892906a2 0x138c27384b904e2 0x5740e781c71132 0x9e413a8271000a) (w 0x1628d851909ba 0xc6a1a8c4450f25 0x72c0808107101e 0x11844f54005800a)) (q (w 0x142be82710226 0x11e621489ea8637 0x2abc061864511bd 0x221450880ff022a) (w 0x11e429b84b903ae 0x1418d857d04e2 0x30e0eb829c800b 0x147421a84610409))))))))) (q (q (q (q (q (q (q (q (w 0xbcc0ae853709ae 0x30e061857d03ae 0xcac0614005800a 0xc46f4005800a) (w 0x118c08a86570756 0x14d42be81d709be 0xc4c00284ed09d6 0x30e0948978800b)) (q (w 0x3fe237861f0fb1 0x352102c0e10c0d 0xb3a06ac2410afe 0x261428542418b8e) (w 0xbce23887e2853b 0x1384441883b1635 0x24a41d383af1526 0xc7a189c7490086))) (q (q (w 0x104c11d850f109e 0xcd4189840b0822 0x26944ea81c70efa 0x3840d480c11376) (w 0x16c402181070232 0x8ac0a186e08183 0x11bc23683410686 0x30458d80a3099a)) (q (w 0x1d6c3b887791566 0x167c470877d0ef6 0x168c3e985a11116 0x14bc29381a903da) (w 0xcfc57f40a38232 0xc4e2978a590287 0x15ba0a1c1430ef9 0x180c1e380a10032)))) (q (q (q (w 0x1ac01580fd0846 0xc4c24a81430a1e 0x222c05183810ee6 0x16842d280750aca) (w 0x71c0f686b10efa 0x3840d381a9038a 0x149c3ad86d707ca 0x4641bc84490a5e)) (q (w 0x534097866b0e92 0x1dba00cc77b15fa 0x252444940a186e2 0x2bf408886a7074e) (w 0xfc1ba40a381c2 0x14c00040fd8002 0x1c407e868e8287 0x50c35840fd8e92))) (q (q (w 0xd5c59a40fd81fa 0xcc41b741438502 0x7260e48a3a829b 0x218dc5fd0ca5) (w 0x14ec14e43418896 0x42c4a5429d882a 0x2a459386a6878f 0x11b618588988847)) (q (w 0x5b20e9c1d30849 0x110c212c5330b1a 0x13d41a08a070ee6 0x10c000871b0ef2) (w 0x12dc40c43419526 0x18ba238c00101c2 0x1dca24ac7750882 0x13e431784430dde))))) (q (q (q (q (w 0x2a4c0218001092a 0x275444944b39106 0x24a4318831709c6 0x52218bc4f9087e) (w 0x38418b809b12be 0x4380844909f2 0x5ec347888302e2 0x84a0a4c7490e36)) (q (w 0x138c273861b12fe 0x142c0f184568427 0x1f642f78213091a 0x5243ba8441082a) (w 0x220c0b88a930086 0x18343a4871b02fa 0x119c3be84b30c7e 0x16c35841498682))) (q (q (w 0x1dbc0a6886b0eda 0x1df40a482df0612 0x220c02180fd0002 0x1d2438d817b0d1e) (w 0x225a0a4c4b30bb2 0x1124537820708e2 0x13bc4ce87010a6e 0x187c2d642138002)) (q (w 0x25fc3ec8225091a 0x9243ba88970fae 0x186c221899d0426 0x11243ad87710a6e) (w 0x13bc2338a930086 0xccc19e876d0002 0x5240be832b0672 0x220c3a4871b0682)))) (q (q (q (w 0x10c07e876f06e2 0x219c35884b30bb2 0x1c6c0bd868f0292 0x5ec3478af10e92) (w 0x23920a4c7490e36 0x160c24a816901c2 0x1f640a785588427 0x4843ba80d30882)) (q (w 0x7bc0f9820501ea 0x19c0e682130b3e 0x65407e86d70ee2 0xc7a0a7c4ef09fe) (w 0x110421241cd8666 0x167c10282258eea 0x2a4c3a4814901fa 0x438d87010086))) (q (q (w 0x18bc3538abe862f 0x119c24a80e10182 0x304030876c8183 0x84c0e581c71126) (w 0x13bc0a786b1062e 0x10c00087010e36 0x5241a087491526 0x9241fe882c8183)) (q (w 0x2ac08b414f80c6 0x2964235831c8427 0x84c02b86b1066a 0x110c3b9814f0eda) (w 0x160c420862f02d2 0x3f407082050b3e 0x524060877d044a 0x10c54987490682)))))) (q (q (q (q (q (w 0x30600087010e36 0x27c00085b10e01 0x18450640c18182 0x30402e882d0293) (w 0x12a446940c18002 0x2a408a414f8136 0x69a112c89315fa 0x2004416813901be)) (q (w 0x45218bc09f0156 0x20b410f83b908be 0x71c18b811701be 0xc5e2778435044a) (w 0x71c56084ad0be9 0x160c18b80d7044a 0x3f40be81f30b3e 0x2754560433983be))) (q (q (w 0x89219ec4ef038e 0xc5c19c833d11f2 0x160c00080c10eee 0x3f40be81f30b3e) (w 0xd9a112c71b03be 0xce607e8317950e 0xce21a0c0e11285 0x1ddc1a0871b044a)) (q (w 0x8963a480010182 0x45446380ab1059 0x10c11281190002 0x11c605d85f6884b) (w 0x3341fa84130855 0x17f40f786070352 0xdec31786530b3e 0x220c2128773150e)))) (q (q (q (w 0x89408c8a930e92 0x1de407e84c30086 0x1ddc1a0877509de 0x1192112c0010182) (w 0xfd42098a2b0556 0x1a3a155c0cd01ae 0xaac089442595ae 0x2a4c32985fd0002)) (q (w 0xaae06087770086 0x5ec219845f0849 0x7cc2548a2b02e2 0x167c155811915fa) (w 0x1dcc543837b0c5e 0x1dd438d80fd0002 0x1ddc3a48a930086 0x8943bd86ef0182))) (q (q (w 0x43bc84ef0682 0xdd2112c0c10eee 0x186c1db83b5002a 0x43bd83d30722) (w 0x44a155c0c10eee 0x11844a5434188be 0xdd627c80e10816 0x109606087770002)) (q (w 0x15e02b83130d61 0x1d2444183670426 0x1ddc38d80fd0232 0x44c26180010182) (w 0x87c02b43138efa 0x1f4c26683bf0772 0x220c1b381f30b46 0x4640878a930e92))))) (q (q (q (q (w 0x1ddc38d80fd0002 0x15e29c84c30182 0xea608a83a90a6d 0xdfe46f837f0229) (w 0x37c26183a909f6 0x35c0608777131e 0x18bc3fc43a98002 0x12562618a931106)) (q (w 0x109418980570751 0x8943be82ab1566 0x263c1df849480af 0x407080d7150e) (w 0x1df429c80c10eee 0x28e419c42ab8226 0x13043a482ab0232 0x894000871b0986))) (q (q (w 0x118420542ab80ae 0x59404e431389f2 0x6fc23785f9013b 0x1f443f9861f02f2) (w 0xdec32987d90696 0x1b5c3b88775150e 0xc4a19cc77301fa 0x1ddc08c833901c2)) (q (w 0xefc3f984308673 0x2a1c4c7837b0ca6 0x44c07080d70eea 0x10c54987490672) (w 0x1ddc00087790e36 0x1dcc112877d0182 0x2bfa06bc2ab00ae 0x17f41fa85010a5a)))) (q (q (q (w 0x1dd4543837b0ca6 0x408980cd01c2 0x1dcc060877701fa 0xaae3be8a930086) (w 0x1f442fe850307e9 0x1dd4543837b0ca6 0x1dcc07e80cd01c2 0xfcc01083f48673)) (q (w 0x1f442fe81790a06 0x2a1c1bd86530696 0x46419c83130eea 0x10c54987490556) (w 0x15c3b980d70926 0x3f43b882250efa 0x1ddc00081950e36 0x62010c7790182))) (q (q (w 0x220c1b381f30aae 0x3f408c8a930e92 0xde406087770e36 0x44c3bd800109f2) (w 0x1de43be8ab30a72 0x26944ea8af70ef6 0x1ddc49480a309f2 0x841c380e10182)) (q (w 0x10a419e40578002 0x24a405180e100ae 0x1ddc0008021070e 0x4fc2d140218182) (w 0x86010870080af 0x158a051c0c30e01 0x35e27a81450646 0x44c06f80a71059))))))) (q (q (q (q (q (q (w 0x10a406b889315fa 0x2ac427a85211582 0x3043bb80010042 0x401084f51512) (w 0x11fc543862e814f 0x167c27a82c701af 0x8414a888303de 0x10c00080c10eee)) (q (w 0x2a4c3a480fd0352 0x28f416080a081bf 0x20cc06f832b0a36 0xa5444181ef0b4e) (w 0x2a4c021802101fa 0x71c57e81a90e92 0x28606087770002 0x220c232805703dd))) (q (q (w 0x123424e85170ef6 0x6a40e38afd0142 0x1ddc07e8001014e 0x2a4c02180210182) (w 0x1ddc05187010e92 0xc7a02bc0010182 0x167a050c50f07ce 0x29e1f280a381ae)) (q (w 0x2bdc08983830341 0x5c444189330232 0xf9405381ef03e2 0x10c01084f501fa) (w 0xdc0d480c10eee 0x1dba06bc7490002 0x1a3c16f830910d6 0x220c0bd893309c6)))) (q (q (q (w 0x10c010871b01fa 0x37e3a480570efa 0x4fe00089d70041 0x4fc25a80190c5d) (w 0x167c2d3883301be 0x76c0f889a50816 0x44c08c8afd08be 0x8427a871b01fa)) (q (w 0x3043bb80570086 0x1dd407087490352 0x724358803701ae 0x4b42bb413f8002) (w 0x35c3ba80e1027e 0x3043bb8001006e 0x44a06bc0010b7a 0xdc57e813f8346))) (q (q (w 0x58400080c10eee 0x35e00085bd01ae 0x44c070847f07c1 0x8427a80370186) (w 0x4060877700ae 0x6863808a8d1526 0x252c44983830d49 0xf741e980370186)) (q (w 0x8406087770342 0xe0a061ca930002 0x51435281a701c2 0x1c040d0c4f515fa) (w 0x35c000802107a6 0x72606087770186 0x69c0f980e10145 0x2bf40a287491106))))) (q (q (q (q (w 0x30c08c81c9006e 0x13d407e80d71526 0x3043bb80430042 0x112c01040a38002) (w 0x6449a40c38002 0x1db419a87d10a1e 0x38429b84b500c2 0x222c419877501be)) (q (w 0x1ac42d085a7014e 0x7140b0815d03e2 0x13d438d80fd0352 0x46402b877d0086) (w 0x840008afd028a 0x3043bb87491526 0x38418b877a8033 0x30c00c81a70342))) (q (q (w 0x3f457e81450e92 0x13d406087770e36 0x1c0408c80010042 0x86198852c8033) (w 0x28c4a5870b0225 0x64060877700ae 0x143a00cc0010e02 0x16f438a4057930a)) (q (w 0xb8c2da40a383c2 0x8fc38a40a785c2 0x3060d480cd0346 0xa42061c0c715d9) (w 0x31e17383731112 0xee42318a8d14d1 0xc7a06bc5350dde 0x6c42e9872d14be)))) (q (q (q (w 0x14d411f80c10caa 0x30638b8043019a 0x107c396835d129d 0x9c413a8345137a) (w 0x110c39382d3025a 0x19406b87230182 0x38420284010e2a 0xfc001871d11be)) (q (w 0x33451281190146 0x99c11d8011022e 0x2a9a060c7170026 0x4c13380c100c2) (w 0x14b2060c0030022 0x45a06fc53d067e 0x2dd20a2c5e10766 0x3042e88145004a))) (q (q (w 0x584320887c82c3 0x93443e41618182 0x584060814504ce 0x684071887c8343) (w 0x1f42060c0c102c2 0x10c3e841618246 0x68e03a81af0343 0x15a0e2c8a50ca9)) (q (w 0xa344d640578362 0xc6c1fc41c98402 0x1d0c0be872e83b7 0xa5625b88fc844b) (w 0xaae04b84351191 0x2b52160c1410fed 0xb8616682d38aba 0x1362189c5f30009)))))) (q (q (q (q (q (w 0x93a18bc0030cae 0xeac1338327080e 0xc5c1358463022a 0x2641e982350a6e) (w 0x167c1b98938846b 0x149c2c585831066 0xab424b43178a5e 0x18fc0d880570a16)) (q (w 0xc2c14a40578c5e 0x5ec0be869d0f7a 0x9341f8431b82e2 0xc9e13a87b68647) (w 0x17d4442845b058d 0x2414147433984e2 0x102a1bcc2ed067b 0x4b43db43a98c62))) (q (q (w 0xece0bd816c8757 0x109a07fc37b01fd 0x24ec3a443e186ae 0xfc6468878487cf) (w 0x6421fccb290f29 0x127c4d98af70606 0xc4604b809b0622 0xb320efc1df1351)) (q (w 0x77c051442585ce 0x95e12b8266884f 0x1d443a780ff0ea9 0x26c47c40ff8086) (w 0x116e172836e8863 0x223222fc4b714b9 0x2dbc3ff44938972 0x228a15bc377056e)))) (q (q (q (w 0x12fc11044958412 0x91e24e82468443 0x2862259c4eb1481 0x14fc14c44d789f2) (w 0x36606c85668533 0x53226cc54706e1 0x13e406e414d8a7a 0x96e131825a81bb)) (q (w 0x205a131c539132d 0xf1c55c44dd83c2 0x11f60f0847c878f 0x68a143c4b7050d) (w 0xe2c23841a383c2 0x11c629d88648717 0x227226fc53d10d9 0x15244ee44f58a72))) (q (q (w 0x3fe4d480fe8a07 0x156a223c54b088d 0x14d447145138086 0x5e03c80168a2b) (w 0x218228bc545113d 0x26c14345198a82 0xa76220829c850f 0x11e2238c44108e1)) (q (w 0x2d7407f447989d6 0x144e4d4851281ff 0x261a00bc54b002d 0x209a188c8230622) (w 0x71c55d451b896a 0x11ec16e41c78396 0x11ee5aa873685bb 0x1f1a293c93f0299))))) (q (q (q (q (w 0x2a3c28e452b8306 0x89611287148a73 0x1c9c3a9817d0f71 0x52c08689768a77) (w 0x14fe0be8298821b 0x22f435581c10e89 0xfae0d883ea8383 0x4400989371221)) (q (w 0x1516030897300be 0x5041908845033d 0x12d40254547851a 0x164c41c853702d6) (w 0x155e38b89a9033e 0x1fb41cb839f1219 0x199c3a6807d1156 0x14643a9827904ea))) (q (q (w 0x12d43ab804b05d2 0x1d3c2ab81390916 0x1cbc2a387551302 0x1d240668407080a) (w 0x11434581170b62 0x8ec42b803f0022 0x26a402182670c82 0x122e38b85450e96)) (q (w 0x2d6c0a088a70eb1 0x1ab404f83b10eaa 0x268439785e102ce 0x15cc013802500a2) (w 0x1c5c245801310ae 0x5bc2ae82ce8917 0xcc416387588aaf 0x110c3a745598656)))) (q (q (q (w 0x2a7c232455b8ea6 0x35a2b1c94b0226 0x102a087c405021e 0x11840878117075e) (w 0x15ec13385350ac6 0x159e1328ab48ac7 0x19ba117c09f045d 0x1dc35a874d00ea)) (q (w 0x15be25a8a0880ef 0x218a141c28307c1 0x85a158c7e70562 0x50432743e1908a) (w 0x15de14687ea8ae7 0x15e639f84410e79 0x21a22bdc4151239 0x127406543d787ae))) (q (q (w 0x85c4a687048197 0x1d2a2bfc9010b22 0x1a422c9c69102f6 0x1db43a5878b16c6) (w 0xb7c0a645a58086 0x16e60d7823e8b5b 0x17463cc80810cf5 0xe8a2fbc46714d9)) (q (w 0x208a301c0bd016e 0x57431a460784c2 0x32e0a588990196 0x1a7c3ab863b144d) (w 0x13a41ad82a48297 0x12d454d84e282bb 0x1a4c03c868a854b 0x1c435a46098cfe)))))))) (q (q (q (q (q (q (q (w 0x1cf41bd873a8c37 0x18d650087248c63 0x2e2322c2e50fd9 0x264205cc581007e) (w 0x434065464f8976 0x19ae29a892c8197 0x11b444c83050569 0xda15ac49d096a)) (q (w 0xb2a236c4270a8a 0x93419645458b8e 0x18660018618865b 0x260a352c4430909) (w 0x186401b46a78132 0x5de0bb8a668c33 0x188e311858d15a9 0xf1e07083c7087d))) (q (q (w 0x1134287882906e1 0x1142f3443f8a7a 0x1ac641a8298889b 0x1b5e33a81230ea1) (w 0x82c11682dd0c01 0x181c17c89b30d8e 0x2c8c55d887285bb 0x1b6623188508c03)) (q (w 0x1b8610d82570415 0x1e42380ca1d0d75 0x30429b470b9632 0x13c449880648e37) (w 0xbb4293476d8702 0x8629e80208a4f 0x11a402bc62900ad 0x223c1fa86dd0ae2)))) (q (q (q (w 0x157c42685fd082a 0x6c414e84410a66 0x15c402b446983c2 0x78440d405783c2) (w 0x11a41c980368a7b 0x1e84378853d0232 0x1ecc0f08449043a 0x34052421d8e86)) (q (w 0xf1e27c83c6814b 0x384109805d011d 0x1b761e3892908d3 0x2cd23b7ca570f51) (w 0x1ef23b8c2811316 0x19023bac8f105ca 0x16cc19189a11372 0x23023bbc70f007e))) (q (q (w 0x1ff23bdc05100ba 0x29fc139810f080a 0xd2c22187a904ce 0x1ca408c811702f6) (w 0x16cc51280130022 0x109c02187550ef6 0x1dee01887b70e1e 0xd2c059844312c1)) (q (w 0x26d40bd8709026e 0x2c51280110e52 0x1c3c213879f0dda 0x19e43db81230a92) (w 0x1d040d681ab0b66 0x28542d9400b8062 0x2c3aa41378e1e 0x1ddc34e877b026e))))) (q (q (q (q (w 0x24a41d7828e8017 0x1c3c00589a11262 0x99c20280d68017 0x87c05582130a6e) (w 0x23c414740d79356 0x1bb40f18af28a93 0x1dde0d584590f3e 0x1d044a58ac31571)) (q (w 0x1dde38783c10eee 0x1de23bdc4eb0015 0x28342d9477d8fb6 0x5223e3c05100aa) (w 0x4de02e85b3026e 0x4520a4c1f10ea9 0x5b2054c0a9025a 0x9342d941f18306))) (q (q (w 0x2a409489268fb7 0x1c3c3d884410f6e 0x1fe619f83708fe7 0x3520a4c1190291) (w 0xc7c078801f0056 0x16442e6806b033a 0xba4166401f8aca 0x16602c85b28057)) (q (w 0x19e2035c18d02c5 0x1d5409180d584ee 0x181c3de40f1864e 0x58e394831b02fa) (w 0x3c63aa80f1083d 0x15963db8909087d 0x2cec41189a30f79 0x1ff638780db020a)))) (q (q (q (w 0x2cec394826b0635 0x24dc00a80588fff 0xcc41b840598ffe 0x1643fc86be8fff) (w 0x4542b287ff0f12 0x163c419859f03de 0x4640ce823f0b2e 0x1e5c3aa841f0362)) (q (w 0x1c3c213804301e2 0x249c4b7837080b3 0x2cea062c9d3018a 0x44c3fe80c502c6) (w 0x1c3c21381ef022a 0x522062c8330eaa 0x9d43cb4149884e 0x167c0a480c502c7))) (q (q (w 0x1efc0ce85970b1e 0x243c5b640c580b2 0x2cec17289ab0ef2 0x1408984790f7a) (w 0x52616f870f04e2 0xdca20fc56b08f1 0x20cc13a87970292 0x1ca418d816c8293)) (q (w 0x2cec1358115013e 0xc6e3878427083e 0xbb42b2c91b0d39 0x162c18d47f98f7a) (w 0x5263aa81a90292 0x17d41ae84ad0a49 0x4a4493846104e2 0x1d54460870f025a)))))) (q (q (q (q (q (w 0x65406281a90292 0x1aa062c0590f7e 0x1ef434e84a90076 0xd2c394817d02f6) (w 0x4b43aa89271182 0x1c3c0ca81190252 0xee09c84270352 0x1ef4035c4db0009)) (q (w 0x52648d869d0312 0x52426681d70f79 0xefc1ae8525091a 0x1f643e98465147a) (w 0xbec0754149884e 0x10a421a870f0226 0xec0ca88c10292 0x1efc3fb823f0352))) (q (q (w 0x10c3aa80c500b2 0x109c3bd86fa8077 0x46401d80590f7e 0x15920a4c7550086) (w 0x23041a5872902f6 0x5243d886fb0882 0x65421380430eaa 0x52608c803b0f6e)) (q (w 0x1d54460877b0f8d 0x1640ca823f0f7e 0xec3db87a90886 0x63414a41958086) (w 0xb7c54082e50f7a 0x3c43a041d786d2 0x3c638780cd01c2 0x8fe133802911bd)))) (q (q (q (w 0xda434e8a8106f1 0x1efc3f6891b0637 0x14b419986bf0662 0xde60218031084e) (w 0x33411f821b0329 0x241444d874112ea 0x1a7454082ed0ef2 0x1efc35f83791236)) (q (w 0xda418a83310666 0x10c21387ed0a5a 0x22843c441958062 0x12340bb4379832a) (w 0x106420b851d0b6a 0xbac22989070826 0x1bb43de88e905ca 0x1f643e9879f0ece))) (q (q (w 0xa9c195862f0c1a 0x10c21387ed0a5a 0x44a0bbc7a90062 0x4fc47544178876) (w 0x105c29189750202 0x1c3c0bb84b9133a 0xc4213852d0656 0x13b43d884490086)) (q (w 0x4fe1bc81950f12 0x4fc1c884b70ee9 0xc421387ed06f2 0x246c540413f8086) (w 0x1fb40bbc3691206 0x109c06f86bf0086 0x55424243798062 0x1d542b881bf053a))))) (q (q (q (q (w 0x14b43f6822b066e 0xf2c3fd80bb0ece 0x4fc3df862f0c1a 0x109c01880430f62) (w 0x1d0209fc6ed0f3e 0x3d44a580910366 0x1bb405d84510a16 0x1ea2048c70f0f3e)) (q (w 0xf0c1e287bd0dde 0x1d044e3813b0aaa 0x141c21086dd0e52 0x1e7c3b386ed08ae) (w 0x1644317860d0e1e 0x1efc22484270fc6 0x1ef41bc85368177 0x18fc05d8091098a))) (q (q (w 0x13dc3f682a70c5e 0xcdc0ca8789027e 0x109c29687670676 0x1efc3cf80430062) (w 0x1d0409d89c68123 0x164438786dd0e52 0x1dba05dc4270fc6 0x28c405a87bd0746)) (q (w 0x3e428080bb0aaa 0x24422984590a0e 0xcec19b85e906fa 0x1f4c3cf87670dda) (w 0x18bc30687d90bde 0x10c01884270a5a 0xf940ca87890892 0x1ef2048c7bf027e)))) (q (q (q (w 0x24417582e30efa 0x10c01884270fda 0x6543c4813f09ee 0x2d6481828e8123) (w 0x2ee17582e30679 0x2d43de89f90a91 0x18bc306879f0ece 0x2d627f83e5084e)) (q (w 0xefc27384a71009 0x5c412a867908a6 0x1f44242811d0246 0xb7c317860d0ece) (w 0xb943de84ff07ca 0x14b415380bb016a 0xc402184270fda 0x4fc04887550ef6))) (q (q (w 0x134c14740918892 0x24ba05ac9d3058e 0x1ef405a87bf01be 0x1fb41b48a8105ca) (w 0xc4213852d0656 0x2d604887b70086 0x1d0205dc9031495 0x1c3c21382050532)) (q (w 0x4fe0be80f98062 0x1ef429b89070eaa 0xcc43c484f70176 0x109c296862f0b3e) (w 0x2ee05a80430062 0x2a141c28ae71285 0x2ec3df831b051e 0x1fb438780b50ef2))))))) (q (q (q (w 0x1edc0218031084e 0x253426640b58122 0xefc3aa817d03de 0x200205dc031084e) (w 0xfdc1ca82511686 0x1234266839307ea 0x7bc0d480f50a42 0x1d9c376817d06ce)) (q (w 0x20e43e980310e1e 0x17f4317859f0fb2 0x1d5419584270ca6 0x1f4c05d84650826) (w 0xcac317859f0fb2 0x2d43d8852d054e 0x109c3f680910f6e 0x23bc48380310086))) (w 0x1ef417287790a6a 0xc402184270fda 0x16b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362820694),(2,139104932995288),(3,98967590600843),(4,79174099320848),(5,76473782552665217066483773),(11,4058720595412097916957),(12,1753174),(14,53199119406701092650754182),(15,8458027275819726496210583940210705),(16,4612181467718820020256),(17,111611974123661),(21,1540297598853234713),(24,16241279009),(25,14429536280),(26,480499971768766437902993168416275446366237),(27,1425470),(28,37782510927659966860296221),(29,8929309561861741821984),(30,73752592536779443454320793),(33,129),(37,16644243513),(38,1878064270559109175),(43,11693407058576611422750886823699308240361012731938),(44,8928787144304966844448),(52,14428848152),(53,1139547611366039785),(59,123155772473377),(68,11208310918),(69,11476746374),(70,12483764403),(71,15234842758),(72,8929016827889587175521),(73,74962477695182193260839046),(74,11610964102),(78,490066093753129246628832766188531055222824),(80,7708172342585058657895135346122812),(81,516150),(82,1324114370304999463),(83,123314123386405015691821122),(84,132506654728361),(86,172630640910381),(87,126455112851590),(88,316941969902793790644325793824),(90,626472622393000066394805354593),(92,132502896451729),(95,9187586557925244993689),(96,16577323062),(97,101716906614955),(98,599235821517635788712972730400),(99,38689869415704284260204569),(101,9335174032860487844056),(104,14563532854),(105,2515266397298923014271456770277404),(106,133056007389200),(107,1126029114962468999),(108,132502896615563),(110,1139539913509134509),(111,4612181467716873617437),(115,9335174032858675609781),(116,76473782579687914745897165),(117,1053944578930204810),(119,111062486999175),(120,73148683069803641351061536),(121,76473745663672971553325268),(123,37782510941170765541015584),(124,792354773825276305123429589048),(126,14362001441),(127,8929278100439850025010),(129,648571676950536217),(134,1139547611231649965),(135,611613412322190316905881264299),(146,277328793864097631546246447120),(153,139103322177693),(154,1053968764360220736),(155,16241877106),(159,6490970307176663491574986772586551),(161,132506251927705),(162,1112498521112920198),(163,12483723443),(164,8929021331485590110240),(165,792356584151810166637734625335),(166,12987070831177367224352),(167,76473782584190414391574709),(168,16980533479),(169,136345952133174),(173,1139548159443640499),(174,1139544310683238557),(176,316946806270037927929128943633),(177,133057081131104),(179,1094503917571096746),(187,75264746052540507781603417),(192,9224214307853374431371),(194,96718677800160054565314592),(197,702645114417717281),(199,136905372737756),(204,1414163272303001642),(205,139103322177681),(206,172627352576042),(207,172627285393450),(208,4058576464280767823904),(209,4058576462630694920209),(210,136904701657289),(223,123617277192009961460531234),(224,1135009371148263485),(225,14020088509750865256508),(226,4722861927213006635070),(227,1139535512979595432),(228,34760011924706101771714630),(230,1558298803491651613),(233,139103321661585),(235,599235825317966810723992150103),(236,139104395993304),(237,38689684993303390856921130),(238,5050916748228279694518374927654944),(239,516151),(240,516155),(245,921139219441970303187357696050),(248,11437526295343385591833),(250,940906974040123966614305194044),(255,1008927827197239452),(256,12618090910408166268998),(257,30226318708690562383929350),(264,76473782584193713597939944),(265,127005338452103),(266,9335165010815946932423),(267,1414193508939948087),(268,1121523315976626377),(270,614088988508747883508341940279),(272,1040455773166362759),(274,136351924568121),(275,4243192539750364536882),(279,11409014823),(280,74962477695182193261084838),(282,9187586566722478842031),(283,1414199006430904349),(286,1139543212648267893),(287,128657491804331),(288,235851083300934),(290,76473745654651475627057297),(291,1139547611231699154),(297,13429788193594314154028),(299,1679558),(300,38690090835187110823575608),(301,9224462038271425953997),(302,1094504467595583690),(305,113643639274792352479641625),(318,136904298930321),(321,136904298438801),(323,75264561580636857687212205),(327,16980558059),(328,1540294300586934359),(329,2434178864865468816020628893401122),(330,1121528813870317752),(332,11806479192865622130720),(334,4612208498113751007292),(335,74357867112334850120122566),(338,75567051303474945685389498),(341,9335169526511208628397),(344,1040455223813538007),(346,76473745663670222505738424),(347,76473782566177114790002907),(348,1013427026764472460),(352,4722884457303892221994),(354,1053965468308422689),(355,1139544862318485724),(356,1540279456911474758),(357,188022394642514),(358,188022394642502),(359,188022327492678),(361,1544797898066559031),(362,16711950553),(365,16577519768),(366,75264709163602147330941104),(368,34759864332729216101974071),(375,15101272279),(377,38689906390267669997142066),(378,123709622509772),(380,136903762043084),(381,11812593803),(382,1368202),(386,136904298930380),(389,136903761952921),(391,37783212003031553757659196),(392,623997044398305785206686482577),(393,1139547611097555148),(395,94002247116330381120765984),(396,1558296054712647754),(397,76473487373186453690130521),(398,190221686366290),(399,190221686366282),(400,190221619183690),(401,1126029114626924683),(403,133056007389296),(406,1126029664986718347),(407,114852675792881974466011165),(412,139104396075227),(416,1085497817961980074),(418,1008889889078911009),(419,8929282601297611768013),(421,38689684804132414089986080),(424,1053965465556934752),(427,123709890822301),(430,139103053611165),(432,9261369030620590309532),(433,9335178533706839466141),(434,1540284404713799705),(435,4464607497534541529120),(438,1585337444088905816),(439,12987084341976316444704),(440,1585337444088905760),(441,1585337444088872992),(442,1085496717980688559),(447,74962034941792076659286154),(449,15705358563),(451,16242262243),(453,277330306866150144393750085666),(466,16174686381),(468,9224493568967516709034),(469,8929021365028077322352),(470,135805190037706),(473,11437274093764252844057),(477,1558308699163549783),(483,9298240006267967332527),(485,1657393389933256752),(486,10537189430),(487,13318999609771288756258),(488,13282196226605859799080),(490,9076883578784056942790),(491,9335174025712856998109),(492,1139544860841803964),(496,1562812296643174455),(497,9298276032309361516649),(499,12618554848791562485824),(501,316950432973831394360954322976),(503,7708172342585058639872490432069675),(504,916146359274931756155043266610),(508,8855446079355061403737),(509,940931148534558564588705980448),(510,15503802503),(513,9076843046387410395305),(519,1126032413766033578),(527,1139543212648005808),(529,9076838540035581362345),(530,1540284404713701401),(531,63),(533,9335178533710866120880),(534,9150670557278186627245),(535,38689205310399632244293664),(536,1139543759182471338),(539,8892375597952793968813),(540,4612181450124486377504),(541,1080994218401956011),(543,309519166071363266107903713312),(547,299615645240530842604924239904),(549,16309346491),(550,136353871380600),(551,29319808829428677921341469),(557,106390195037559124419862560),(559,1121523315976298665),(564,1058472921260318895),(566,1794112),(568,4612208498113751253054),(570,75264524651112766155096154),(571,1108013067185471623),(572,1139543212648104124),(573,1008908581313396769),(574,4058720581118044012573),(575,16779206887),(576,792349331851433204911765389344),(578,38689684804132414358487072),(581,15772016704),(585,1121530462063755417),(586,16175079629),(587,13724918087124272185396),(588,7627107077052457967525339045756980),(589,1950155407419211835),(599,76473708765686720051503284),(601,1139544862318485692),(612,8356652372350208401387185548689440),(618,13651153631026661310546),(619,1058470170803527855),(620,1585329197751697440),(622,96718788228419618752167965),(623,37782990583550924338495517),(634,309521584070576447957808676896),(641,279807698175750879825491263520),(648,623997044508986248546278047916),(649,1116976277854093362),(650,41709579262212509613068532241888935968),(651,42041906513829068748479597303935991840),(652,4464621029226359275576),(653,9335178538109382574258),(659,2596457950851078562343032459624473),(660,1058470170803527819),(661,316949224343240762349010214937),(662,4722861932161144438816),(664,9298240005718076661856),(665,237503102435390),(668,1139548161054572717),(669,136355548889145),(670,563012083009413168),(671,96718677800160054364004384),(674,235851150450770),(675,34759975013195857382531114),(678,38689205305894383349137437),(679,9335151512112028033195),(680,14315123789751604543522),(681,9224421502573358735530),(682,15089887040847405711394),(683,26297162157932335384117286),(684,73753367385535152648839232),(685,131956831281216),(686,2810167),(687,3547451),(688,316950432973831408656149200956),(689,9113777069130834821295),(691,9224457533572756594865),(692,9335174027361318961352),(693,1139543212648112304),(694,14794739135668052885538),(695,1121529912375025817),(697,37783396492986988307603485),(698,3186983),(699,316949224343263281998092230681),(700,1080992565912526906),(701,13577366650333441122408),(702,174),(703,8458391277948605780475849130598455),(704,132502896590993),(705,3383607),(707,1135030266030686301),(708,10268786742),(710,3547447),(711,3383611),(712,3416379),(713,981868287690743863),(714,15101296793),(716,14020088512500852293692),(717,1116961434917298230),(718,9262121027),(722,113648177610738079072419930),(724,3547457),(725,1108012517094187143),(726,12987485177736650776608),(727,126453099315302),(728,129205167055014),(729,133050169081970),(730,15052993570294320398402),(731,131950657454192),(732,4722861914566743638045),(733,3579082717203458818077),(734,1531967),(735,1108012515215065193),(737,14631510227),(738,132506990280809),(739,3514711),(741,123155504037921),(742,3416411),(743,4612172460517417549853),(744,9150593946049359388705),(745,3514715),(747,85771169087516),(751,1080949679992578107),(752,126455582638214),(753,76171292834334579537576138),(755,136348703965304),(757,131957100691567),(758,1523886),(759,3449191),(760,4722861929412298424382),(761,1139543212648243404),(762,1974484),(763,76171514222288359344644211),(765,3416427),(766,3481963),(767,128657491853515),(768,75264709154589447095156904),(769,13208364209366475677737),(771,1121528813870227632),(772,1008892088638775320),(773,623987670315721249601943486496),(775,38690238436154151035953181),(776,8855446047466539458593),(777,123159731847264),(778,11806479192865622130736),(779,1117015867454570701),(780,126456387690558),(781,8264843959344669401113),(782,1117021357562339383),(783,3449203),(785,1670898687632932919),(787,1058472368014450822),(789,37782990583552575351013408),(791,227057741971518),(792,8634112156672665083962),(793,15101239507),(794,1053968764360220726),(797,136349642858551),(798,1843405),(800,1622155),(801,16309379303),(802,38690090835183262465769504),(805,1139546510176166061),(806,1058469622188777682),(807,1094503917571063974),(808,15680227917992938979370),(809,233105055924286),(810,235304079179838),(811,128108541042822),(812,38689684948264096987856928),(815,240188176162134634838995894304),(816,109413152407687),(821,1112518315745173674),(822,119854284357648),(833,83572145831960),(850,316946806011783510897195417632),(851,131953543487632),(856,13023964301730452537376),(866,1139531116342493384),(867,1121530463808970968),(869,1116978473857392668),(871,102263843504186),(873,9298276025712023183453),(874,9224480055968940073138),(875,1053921485226065969),(876,1085494518957662385),(880,127008023150792),(881,9150670557827942441133),(883,14698209414),(885,9298240006267967594700),(887,16779256039),(889,16510771419),(891,1135006073687965820),(894,8264825944946160115767),(896,104580717175511742178615378),(897,37783396492997435614281784),(898,111829918476942290041921591),(899,4722861912917274976306),(900,38688024552122086167150617),(901,8486511163792654278743),(902,11745181830),(904,8929021365028345757808),(905,1053968769125572742),(909,16778649654),(921,8265105217604838694970),(950,8966176092743498416284),(952,132506252435609),(955,281390220442215465356744877947351812841974028829204541),(957,9335142504364023627837),(978,38690090835164018864701465),(993,132506252443863),(994,1139548161054703833),(996,1810649),(997,1053968771273056426),(998,22951944259),(999,135255702462635),(1000,38689684804132414358421536),(1001,3449209),(1002,3088705),(1003,76473782561672416254984396),(1004,230906032668734),(1005,1090000316064120946),(1006,3088737),(1007,4464634536726706454560),(1008,1558314197057232970),(1009,228707009413182),(1010,3088695),(1011,127008090284242),(1012,35063091961364546388115530),(1013,38690090862199362336251929),(1014,4722861932160876003360),(1015,2892091),(1016,968384982304505990),(1017,73148646203342042988167279),(1018,38689869460746876463071270),(1020,9150675017989075247193),(1021,563012083009781822),(1024,11437526296992653131814),(1025,4058720581117775577113),(1026,1736849),(1027,576521229469966386),(1028,9150287688076867641403),(1029,1654855),(1030,4464607515128942280736),(1032,96718788228417418722279441),(1034,127008761372838),(1036,15436472490),(1037,563012083009437744),(1038,11437499272096421175334),(1039,1139548161054187691),(1040,2629947),(1041,1121528814205984944),(1042,1121523864993988761),(1044,3121505),(1045,16779108567),(1047,316950433269082905973854011442),(1048,1121528813870096557),(1049,3514721),(1050,2892097),(1051,1080983764786307162),(1052,3449143),(1054,4464607515129210716192),(1055,86320656105530),(1056,3383643),(1057,1108013067185873062),(1058,2842939),(1060,9335151509361906786461),(1064,127558852821207),(1065,4612194984015730008106),(1066,138547727220860),(1067,9262121024),(1068,123154564431968),(1069,102265118572602),(1071,4722884457303959363639),(1073,1843412),(1075,16980385945),(1076,139103322218696),(1079,14362542219),(1080,123709554925713),(1081,9187586566722344992934),(1082,9335065931624279081170),(1083,3449175),(1084,3383639),(1085,3088727),(1086,9262121014),(1087,1085493968396435590),(1088,96768768712843),(1090,139103053766856),(1091,1117015867252219958),(1092,2892119),(1093,3416445),(1096,136354475016249),(1098,22952984643),(1101,16980558011),(1104,16980558043),(1105,16175079636),(1108,1139547611231699122),(1109,4722803380417850818592),(1110,139104395993309),(1111,138553565610096),(1112,1139547611231748312),(1113,173179256135762),(1114,11437769549097361408055),(1116,15101304989),(1117,8486484121853924925523),(1119,8486340029205837258813),(1121,119857036214362),(1122,16980582625),(1125,98967590625448),(1126,3481969),(1127,131957100232815),(1131,138554573168812),(1132,131956429463696),(1135,128657491804298),(1136,3383667),(1139,129207314866311),(1140,9150675058121249792105),(1142,1112521057007173718),(1145,1116971876787626000),(1146,9187586568371209183289),(1147,614471),(1151,12618662935181008764995),(1152,3416435),(1153,136905774481494),(1157,9298248970028995584061),(1158,316949223900415307494430392345),(1160,1053944579131490442),(1161,20771215915288153484462613428554760226),(1162,316947410253454002462005059616),(1163,1116976274834137143),(1165,133051444306034),(1168,15101264077),(1169,119861196963930),(1170,752134127079579698),(1171,1089970077414260850),(1172,16242229475),(1173,3121467),(1175,133051175551004),(1176,137454725906571),(1179,15772377286),(1184,190769294434354),(1185,1139543212648317098),(1186,11744403495),(1187,4464607515129210921022),(1189,129205167063215),(1191,1139543212648267957),(1192,13651108582383788974135),(1193,7707932217884106356745869977944121),(1194,1117027414004408500),(1195,837768498281513018),(1196,14020088508102268911676),(1197,103915661418669),(1198,12550791302),(1201,11745444009),(1202,133051175747698),(1203,623955028838949287099879571488),(1204,128655344132262),(1205,102816082649222),(1206,1130630),(1208,1761418),(1209,14697939008),(1214,15101264029),(1220,15503909066),(1222,702630265642000443),(1225,1135044011805786313),(1226,16510574779),(1228,1139548160517677269),(1229,14429536320),(1231,940873120095320660024565923891),(1232,129204361674891),(1237,127005405601927),(1239,38689869474251629440720958),(1240,16779206871),(1241,9187573055923462799573),(1242,837765749569536138),(1243,1558308699096408138),(1244,133056142303399),(1245,98967791960232),(1247,9335169526511208620205),(1248,37782990583552574948458558),(1249,135255434010790),(1252,1108012508973162535),(1253,13356005721448725102666),(1254,8265123232005697019962),(1256,123709622419609),(1260,1139544862452711644),(1261,16309346523),(1264,139104395993303),(1265,1139548160450642125),(1267,1040453024454729941),(1268,128655344107691),(1269,1139548160517537980),(1270,14429937839),(1271,8264843959344669630523),(1276,500916249596007452945182747866694723108930),(1277,16510771435),(1278,16309379287),(1279,93695846670252714444128311),(1281,16712098027),(1285,9335178504020361101482),(1289,76473782579687914410311897),(1290,129205167054983),(1294,1558298803491717149),(1296,15101231249),(1297,113643491624268673533354039),(1298,11812593799),(1300,9187586568370404130969),(1307,1139544312227045589),(1310,132506990485680),(1314,9335160520411197169845),(1316,9335174027362191507637),(1317,16510705883),(1319,13355938164155175641165),(1321,16980533463),(1322,128653397639274),(1323,136904970133723),(1325,9076843046387410387112),(1328,9298212975316300472413),(1329,1121531563520761913),(1330,9150422813659485626426),(1332,136355549880488),(1333,1008923974476701785),(1335,75566792940958327749902538),(1336,1117015867252736089),(1339,11806479192865622065184),(1341,1121531562246471833),(1342,8634085150470546735193),(1343,139104932946151),(1348,16779256051),(1349,108203104102101054196080678),(1350,15637799081),(1352,8634112174271495225478),(1354,119859250954375),(1355,9335178535360469106861),(1358,16980582643),(1361,129204428857517),(1362,702614872478982169),(1365,15772377289),(1366,1116991675178483832),(1367,15436791947),(1371,76473782579687914745594029),(1374,8855121781696299016225),(1379,11437499273745889951799),(1380,10201063448),(1381,16778977491),(1382,9187564043226314031272),(1384,981870487184056384),(1386,1396179110363332663),(1388,9039994594235728462039),(1393,8633913992795529773191),(1396,1130540410768654489),(1397,96723363782084074471358512),(1398,98967926169768),(1399,7626800101776549144912080545464376),(1402,19940793260981850140194676532354359330),(1403,1121530463808970936),(1408,1860049871982493751),(1410,1080947480969617441),(1411,9150422813660022513722),(1412,1445718706264408119),(1413,37783174906860530037088288),(1415,11744452651),(1416,9298275989428407902297),(1417,9298275991627162722397),(1418,9298239962829606887517),(1419,9298122867041077305433),(1422,1117024664487215319),(1425,98967590600871),(1430,7896044216647773003834),(1431,123155839500384),(1432,9150548933144977547322),(1433,8043618171438351753274),(1436,8634040080387332194393),(1437,1089999768120082543),(1438,9298167937122211668057),(1439,1053968769125048378),(1440,1053968767111782428),(1442,172634801668155),(1443,1080990366889271354),(1444,1080990369439408224),(1445,9150666047630171045977),(1446,9150593984536695742522),(1447,9150566911255912357917),(1448,1117024664419237999),(1449,9298285045013623685254),(1451,1080990363668234351),(1453,1139539913509257386),(1454,128658296397888),(1455,1053968765904011375),(1456,2535600816706162257154124603129888),(1458,1121520016971997387),(1461,238048294428714),(1462,127008022544518),(1465,1697920285397155895),(1468,136904970133691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457317 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22843c48333125d 0x1ef4176869d016a 0xc4213852d0fda 0x1fb416f80050086) (w 0x1edc0218031084e 0x33401d40b58122 0x5dc29b84fb0e82 0x1edc3f680df0d7e)) (q (w 0x1efc19887890122 0xc4213852d016a 0x1fe438781130086 0x2d43df80df0d7e) (w 0x10c01884270fda 0x4641b387288123 0x1ef43aa80310122 0x115c1d58926816b))) (q (q (w 0x192c29084130952 0x5e448987bf0a46 0x14d448182e30e52 0x1c3c3cf87670dda) (w 0x6a408c832b0086 0x116438889268177 0x39c27283bf0192 0x1d0206fc1190e1e)) (q (w 0xcc453b8789132a 0x5c405d80df0f7e 0x2d43aa87d10696 0x14b416f80910232) (w 0x18342cf80310fda 0x24621380430c5e 0x1034085846111ad 0x2d613389b916b6)))) (q (q (q (w 0xccc42085d906e1 0x8ec1248789039a 0xc43878117016a 0x17c2d940bb8086) (w 0x1de40eb844f0f12 0x84c3db86d90eaa 0x1ec459d84410fe6 0x24438780bb070e)) (q (w 0x1c243aa40bb8232 0x1c3c08b809f0e52 0x1a7408c80430062 0x33405d86bf1236) (w 0x4dc3a080310292 0x165c41983728177 0x13ac18d800b033a 0x1d0402c80c50f7e))) (q (q (w 0x334021803101c2 0x2ec38780910226 0x334018803a8017 0x4dc3a0870f0226) (w 0x2c3d884410f6e 0x2592005c0bb0122 0x2c38780bb05f6 0xbd415883768017)) (q (w 0x2c3cb803b84d2 0x18f43cb40598ef2 0x7c06a40918016 0x138c0b880f90b42) (w 0x82c1ab82bb0d7e 0x6c41bb832b1326 0xc143a083e50062 0x10c3df800b0f2e))))) (q (q (q (q (w 0x295c53f87890eaa 0x22d2048c091096e 0x4fc0be859f0b06 0x1efc3aa80f10e52) (w 0x2c3cb8031084e 0x2443de85410e1e 0xb0c02340918f6e 0x2c3cb805910ce)) (q (w 0x244275870f01ae 0xa3c1d684d680b3 0x13e406b87db0e1e 0xf1a048c70f00b2) (w 0x164387809108d2 0x3a42f981d880b3 0x2ee00581628123 0x29fc048405980b2))) (q (q (w 0xb415c409189d6 0x1c3c17d85b2805b 0x29ea062c70f0156 0x5ec3de869d096e) (w 0x2c3cb817102fa 0x1c3c062811481ab 0x1d5406a8728818b 0xd2c220832681ab)) (q (w 0x1e5c018842701aa 0x46402c87b10016 0x1663aa8043018a 0x1e5c43483571215) (w 0xc241bb80c58016 0x1f441a5817b0d3a 0x109c1b380430f7a 0x35600587970062)))) (q (q (q (w 0x10740be81790525 0x143428784850546 0xcac062820b07f6 0x1e7c37683771242) (w 0x1ec400587970062 0x18bc31f859f0eaa 0x19e206fc4270086 0x15ec09188e904fa)) (q (w 0x2c3cb84271036 0x1e5c06f832700b2 0x18343aa87b10016 0x37e21380430c5e) (w 0x1ef4474804b04b1 0x1e5c21382ff0602 0xb7c02180590016 0x19e409180d481cf))) (q (q (w 0x2ec3db80e71442 0x37c3df886906ee 0x3563aa800b0f2e 0x37e005826f0f2d) (w 0x1ddc24240d581aa 0x18343168755027e 0x109c2a0862f0b3e 0x16449487a90062)) (q (w 0x2ec3db40e781aa 0x5f43aa40bb81ce 0x2c3c2dc40bb8176 0xd5c06286bf0fa2) (w 0xc4387842706ee 0x4dc3a0800b0f2e 0x1e5c0bd869d0612 0x2ec3de80df0016)))))) (q (q (q (q (q (w 0x1dea05dc0430eaa 0x6a408c87bf083e 0x2ec242834b01f2 0x10c3aa862f0b3e) (w 0xc606a8031084e 0x1e5c0188443064d 0x2e02c87a90016 0xc60c482e90a2d)) (q (w 0xa72005c00b0e51 0x27ec0054059891e 0x32c1eb88b08177 0x943f88684818b) (w 0x32e0198003004e 0x3560d889530531 0x1a5c133810f0f9d 0x45c488869b0886))) (q (q (w 0x28940088013025e 0x1a1402880530d06 0x39e327800a81bf 0x1a7a074c0510065) (w 0x1a5c10789f91406 0x2c1b5864f059a 0x26dc18f87e107ca 0x8ec127869b0546)) (q (w 0x9b41338279100a 0x4c18a86950d1a 0x3a434786830022 0x18342e385d300a2) (w 0x37c2a5862f0caa 0xd1434986091592 0x37c02a869081bf 0x12dc1db40e98c12)))) (q (q (q (w 0x3e62a1837281e3 0x2a085c44b0015 0xcac2bf410f82a2 0x4fe28d800a826f) (w 0x2a0a4ca030015 0x1643a941519512 0x267a0b1c7590ea2 0x18bc40385f10c7e)) (q (w 0x222c05041778086 0x1a2a050c0430b9a 0x10c32a418981d2 0x6ce279800a832b) (w 0x2a0e6c4bd0015 0x128400541d7896a 0x83e252800a840b 0x2a128c4830015))) (q (q (w 0x121c00542558912 0x9be278800a84db 0x12c213ec3810015 0x119c1c3429388ce) (w 0x7ce02181f2854f 0xdca0f6c04303d9 0x10c1b742b18086 0xbd6274800a8573)) (q (w 0x2a17fc49d0015 0x10c26743018946 0xc7e02184d08637 0x1332193c0430995) (w 0xa5c00543378086 0xa8623382a0852f 0x142219dc04308a5 0x10c287433d8086))))) (q (q (q (q (w 0xdbe021845486d7 0xdc21b9c0430a15 0x10c1b643718086 0xde6021850c86db) (w 0x2a1bec46709f9 0x119c26043818976 0xe1e24f800a870b 0x11620f7c04303dd)) (q (w 0x119c49443938086 0xeae23389548747 0x15821d6c0431155 0x10c32c43b78086) (w 0xf1602187068787 0x1e921ebc9d90015 0x28dc00543f78086 0xa7e233829e87f7))) (q (q (w 0x18ba206c9b30015 0x10c30744178086 0x10860218532883b 0x1f8a225c0430fb1) (w 0x10c329444f8086 0x114e02187ea88a3 0x2a22ac6d50015 0x11fc005425d84ba)) (q (w 0x11662338a6e88af 0x284a1a3c467068d 0x10c01a446988ce 0x10be021842e806b) (w 0x245223fc6430015 0x10c3f644838086 0x12260218708890f 0x1fd224ec5e30015)))) (q (q (q (w 0x294c005449f8086 0x128e454800a8943 0x14b2252c6f30015 0x119c55b44ad8086) (w 0x12d6021890c8963 0x20ba257c467095d 0x26c400544bb8086 0x13060218806897b)) (q (w 0xfba262ca450015 0x2a7400543ef8086 0x126602184988997 0x20420b3c1670015) (w 0x10c57744cd8086 0x1346021885e899f 0x2b62269c9db0015 0x10c2a644d788ce))) (q (q (w 0x13a623388fe89cf 0xcba12cc04304b1 0x119c12d432f8086 0x2c602180b084b7) (w 0x26ba143c467050d 0x10c1a544f18086 0x3ce079800a8697 0xb02123c2470015)) (q (w 0x10c26e42c18086 0x31e02180c689bb 0x116a0edc04303b5 0x10c0e2445b8086) (w 0xc46188800a838b 0xada07fc46701fd 0x10c17942b788ce 0x10c6233843085e7))))))) (q (q (q (q (q (q (w 0x582086c10d0015 0x10c24241618086 0xfae02183ea890b 0x15da279c0430a55) (w 0x57400544fb8086 0xad615a800a82bb 0x1a9227ec76d0015 0x27f400545078086)) (q (w 0x142e02185268a13 0x2a16ec2dd0015 0x10c02b42a5854a 0x2d623380b480af) (w 0x1912048c4670121 0x31400544678086 0x10e02180d4818b 0x1cfa005c56f0015))) (q (q (w 0x1fc08140d58bbe 0x14365a787988207 0x1212287c4170c7d 0xfbc0ce451b82f6) (w 0x19021f7c335036e 0x49c003451d8436 0x14744cd41278256 0x8de45982368257)) (q (w 0x1792290c0030c4d 0x197c15c81190936 0x1c3401481128937 0x147438645279312) (w 0xdec32842218442 0x24ac1b9451d88a2 0x1fbc1b8452b8332 0x14ce29780368a5b)))) (q (q (q (w 0x4141ff826b0879 0xd601a8370887b 0x1d5c360833309ce 0x1d0c3d086f10f32) (w 0x116c44482008a83 0x672100c33305ca 0x14b60d783330a5a 0x127e39e849f0e75)) (q (w 0xffc21e84ef13d1 0x98421d4105820a 0x1e12082c3ff020a 0x287436043ff906e) (w 0x1104393443b8f32 0x5f43a5443d8e4a 0x1e2c38e8141078a 0x78417a84eb07fe))) (q (q (w 0x150e27684ef0e6a 0x2b1a2a4c3c11515 0xbd42a5c4210b1a 0x1cd40f084eb07fe) (w 0x1d2a2a6c4ed09de 0x78c0cc456182e6 0x464088874b019a 0x44627684ef0e6a)) (q (w 0x18a40f583ed0581 0x4441b784190aaa 0x3c41df80370ac2 0x15340b7809f016e) (w 0x1e0436d82a709fe 0x150c26187870f0a 0x10842af858d0282 0x113c4808451119a))))) (q (q (q (q (w 0x78427583ff05ea 0x2de27684ef0e6a 0x8e41ef8a8d006d 0x150c29a84e109c6) (w 0x2dc3c183f1091a 0xffc22789010282 0x13bc39a81e109d6 0x5aa05bc2f509da)) (q (w 0x10842c680b702e2 0x13ac1ff82f50282 0x13b4277873503c2 0x149205bc4ed0e3a) (w 0x109c0ca41118f92 0x6542e382908473 0xf7e56a872e86df 0x3fa06fc07f01bd))) (q (q (w 0x2cba1f6c7170282 0x27341e143f1808a 0x1442c444198e6e 0xd561aa861689c3) (w 0x1be22a1c07309bd 0x27b401b454d8e36 0xb7c2434561884e 0x1cc2b2c42701a2)) (q (w 0x1a435482ef0e3e 0xfc02f887c80d3 0x1ce039856f8d0e 0x1aa4199871d0aca) (w 0xb7c03983c28acb 0x159421386a901a2 0x1cc278871c80e7 0x6421380d10aca)))) (q (q (q (w 0x1f24018407380d2 0xc634380d10e56 0x34416f836f0e39 0x15960348019084e) (w 0xca619482af08b1 0x9d443a864d0fad 0x171c1658289056e 0xb7c234825b032a)) (q (w 0x13b400c842701a2 0x1cc38f85650692 0x13b41948b6500d2 0x1cc38f85650692) (w 0x2d94405425b80d2 0x6542e382910e3a 0x6421382df038a 0x15ba15bc0d100d2))) (q (q (w 0x1c7415b871f0a86 0x171c35482df0522 0x6412d872d032a 0xade068842700d2) (w 0x1dc439280590e4d 0x166419a871d068e 0x6dc03087148653 0x18fc19489d0868f)) (q (w 0xa4438e8347082e 0x1a400c81950b8e 0x1cac039871f0d52 0x344213825b0e5a) (w 0x1552039c2b705be 0x1cc3438187015a 0xd0c03085b50e2a 0x1c841a3859906e6)))))) (q (q (q (q (q (w 0x18fc35487190d92 0x1c0c05e84210abe 0x71411482910e3a 0x105c316872b064e) (w 0xb2c14582b70b36 0x96c39681950b8e 0x6416f80d1084e 0xd5c2ca406980d2)) (q (w 0xdbc00c4073860e 0x15438e83cd008a 0xb7c06880690146 0x28e2ec82b080d3) (w 0x167a056c2bf0525 0x198a05ec1ed082e 0x1c7c03a818784ee 0x1384354871700f2))) (q (q (w 0x7b6184800a838b 0x9dc331807b0e2d 0xea212dc1c50d0e 0x1fc38b428b8a6a) (w 0x714343825b0e3e 0x12c0d881ee838b 0x105c2cf81c50e2e 0xc438b425b884e)) (q (w 0x1cb4099806905ea 0x714029871504b6 0xdda018c019084e 0xc601888b905de) (w 0xc445c80d106ed 0x14e0d481ee8063 0xc2068c48d0635 0x25f416a897d00e6)))) (q (q (q (w 0x1ce06086f88063 0x3062d0888b06e5 0xf1a12dc2d512f9 0xe9451e42b784fa) (w 0xbbe44282d5886a 0x43c183c9bf0af9 0x15a41ed82108653 0x75c08682ff069e)) (q (w 0x84627684350652 0x41c035c06b08c9 0xbbc29c84350a46 0xd0e18382ef89da) (w 0x10d423281010aa5 0xbbc2588343020e 0x8462be821109da 0x13c00782790035))) (q (q (w 0x3e04b809b0326 0x171c31682910b49 0x29c456a858b0b06 0xb5400c800f08f6) (w 0x1da00dc1d90422 0xa4c105884904fe 0x15f2027c4350136 0x9fe03b81938b02)) (q (w 0xaf415f854f1092 0x10d400d82d5009e 0x153c0c9401b83b2 0x16044d5801c8327) (w 0x4c42be86e30172 0x10d404b884900ee 0xb5400d848d03b2 0x10d411988488037))))) (q (q (q (q (w 0x1da00ec09b0756 0x743e482750326 0x6e04d801b0756 0x64e04d81cb095d) (w 0x9fa00dc4350036 0x1d5a15ec1d10202 0x6c19442d58ba2 0xaf64f082bc8037)) (q (w 0xa7a177c9e10035 0xca61ad835d045a 0xca429280ad00d9 0x4c40848077003a) (w 0x2b621a84a10136 0x26c29283ab09ad 0x4243e489e68213 0x2b451e82ab009e))) (q (q (w 0x732027c4350942 0xbbc02785350962 0x6e108801b057a 0xfc04a80d90af9) (w 0x1cda00dc01b0c76 0x13e39786ab00f2 0x1da056c8ad031d 0xa14122410984f2)) (q (w 0x14401f80948263 0x63e138835c812b 0x4c408180950311 0xd12081c01b0212) (w 0x4c4081874d012a 0x6c056801b0212 0x136c1d284368037 0x25621a8525094e)))) (q (q (q (w 0x25c41181291599 0x74404a8004812f 0x7600e8095831e 0xd74081c22d07a9) (w 0x12c429a84eb054e 0x1f7a084c09503a2 0x1a240a18737169a 0xb9407c4131844a)) (q (w 0x18840a1c83301f3 0x4cc0078692831f 0x13ec0988705031e 0x40c00e81930036) (w 0x12c429a84eb054e 0x26c14982bf091a 0x7440848525012a 0x1f7a007c2c3086a))) (q (q (w 0x5f4099877f05ca 0x84400d800f0e96 0x424292848d003a 0x62007c43503a2) (w 0xacc00e800f0fce 0x149404a809b0526 0x3e21a81d10212 0x4a423280d906fd)) (q (w 0x6414682f30a66 0x1e2c3a181410fce 0x123414982b3001e 0x84404d81090a4a) (w 0x77c27584350326 0x7404a81d10962 0xd8a007c095060e 0x3e00782f5074a)))))))) (q (q (q (q (q (q (q (w 0xdfa00ec43b0f15 0xe94232857d1102 0x2562758211086a 0x256c00284db0221) (w 0x15f421a8465012a 0x2740f54095874a 0x15b42aa86250bf2 0x1204dc17302f2)) (q (w 0x4a4371806b0f8a 0x1ae04a84350afa 0x68436581191045 0x21a4240409d890a) (w 0x224206cc4210b52 0xcac25680d910d2 0xa040ff40d983be 0x20c415384790a46))) (q (q (w 0x7ba04bc435012e 0x15f2081c3370faa 0x41c23281010aa6 0x84400780970962) (w 0x1ae04a843500d6 0x1204bc17d0205 0x272081c10d0f92 0x12b456880970a1a)) (q (w 0x44c299409d83be 0x6c108809d0213 0x40423283bf001e 0x10d418380950856) (w 0x1e6404b874c813b 0x10d423283bf013a 0x1ac08181df0036 0x20cc1b8409d874a)))) (q (q (q (w 0x362086c5a70203 0x41c0e5881f0212 0xf5c007821103fe 0x2742468a97086a) (w 0x40c00d809500d6 0xfec451401b80d6 0x6e035801b086a 0x148c28f82bb1145)) (q (w 0x25421a801b0352 0x1ac12f835e80d7 0x6a4291851f0576 0x84400780950036) (w 0x1442d7400f886a 0x9d43c880790d72 0xc0c2fa401b8e9e 0x1eac34b800500d7))) (q (q (w 0x1a5a04ac17d02f6 0x9d43c8807f007e 0x254391401b8036 0x16a402983d8812b) (w 0xac406385e50f06 0xabc3c88095048e 0xc1434b8773094e 0x8cc18582f90bea)) (q (w 0x6c1c1852f04d6 0x17ac3a7800505be 0x14e17285188037 0x1d3204ac07f0c35) (w 0x2560c48095154a 0x26ea04ec4570705 0xa3427340c7951a 0x40e247845281b3))))) (q (q (q (q (w 0xa9a083c61f0895 0x139c35e410981c2 0x4c61f08a1c8223 0x63e18686070415) (w 0xa54363815f0c01 0xd92094c12d0252 0x1b4c3cc4193851a 0x2ac02e80888397)) (q (w 0x7ba0ffc5b103a3 0x324534421182fa 0x32610f83b908c6 0xa9c08b811512d6) (w 0x226c25b81d103fe 0x2ac06441d18afa 0x12dc153870d1356 0x158c1e340c980ba))) (q (q (w 0x16c41098145075e 0x1a62064c0c901c2 0x4242d541458882 0x744064895d0426) (w 0x42614682f28193 0x1a820b1c1630ead 0x15f20e8c72d0766 0x17c36740c98192)) (q (w 0x38c01380b483ff 0x1d6210fc2fb1342 0xeea116c1c1131a 0x18fc0214245866a) (w 0x1754420859b0b52 0x91619a8245083a 0x1344278850505e5 0x256212fc141051a)))) (q (q (q (w 0x116a140c4410a1e 0x111a142c211106a 0xc7a149c17d05ca 0x1e42155c2cb10f6) (w 0xa5c10542bb86a2 0x24dc12b82a71386 0x9040ca42bd877a 0xb0e59e87c08483)) (q (w 0x8b611681c10e5d 0xbbe3c384430f05 0x218a183c4270c31 0x1c3401b430d8c66) (w 0xb2c43c80a2806f 0xc34144801914e2 0x824121829a8147 0x6542c689fe8487))) (q (q (w 0x60c15585c90b8e 0x1a4c3c887990596 0x75c0518a710e3e 0xa84073826f0a6e) (w 0xc3414484270492 0x11c00980110032 0x28c192824e8147 0x2b2c051c86f0486)) (q (w 0xc34320861281cf 0x2d7c4e042ab85ae 0x109c5b6892310aa 0xaac32080450512) (w 0xa7c11d80e705ea 0xc9416c82d105ae 0x8242ff40e78146 0xda073c32501ce)))))) (q (q (q (q (q (w 0x114073824d849a 0x932051c4270146 0x39e051803f084e 0xec42ab813904a1) (w 0x17fa126c09f041a 0x39c05180410486 0x39c125803681cf 0xde21380a3007e)) (q (w 0x62051c5330481 0xa2410682d7059e 0x90e01b826681cf 0x4c00c870d0145) (w 0x17c121820d05ae 0x2982051c289084e 0x90e3c98371021e 0xffc3ca833106e1))) (q (q (w 0x92e08786c70f76 0x1dfc18e810f0b0d 0x94417283ac84a3 0x11041258051003a) (w 0x904299870d0486 0x170c1868289084e 0xacc1508019041a 0x28c14d82070446)) (q (w 0x17042e6801305ae 0x90e07388790bb2 0x296c22e810f0939 0x115429481470132) (w 0x9f412e808b01c6 0xe04104816704de 0x81c11182430133 0xb5c00982a10536)))) (q (q (q (w 0xdc13380a3006e 0xe0419282a0806f 0xa8413e824e8147 0xbf405182bd077a) (w 0x4c12b8267008a 0x52453840a392da 0x59e01f8045061a 0x1e0c03e84430cd9)) (q (w 0x654190877f0d22 0xb2c2e085c70b9a 0xc34144842702ce 0xa8401b8019007e) (w 0xc9411d824f008a 0x4c13382570146 0xb5c320407d92da 0x161a051c07d10de))) (q (q (w 0x45c18e824d05ea 0x9412088cf07fe 0x834213827900a2 0xb941b641678702) (w 0x1441288587003a 0x59c46c840d021e 0x21e404c85cd0bb2 0x39c11182650b82)) (q (w 0xa6c10382b30c82 0xc3414485c30542 0x10400c807d0006 0x17c01b81c50146) (w 0x115c3c8401d80fa 0xde0d98793088a 0x2bd203ec34f0569 0xa0424281a1055a))))) (q (q (q (q (w 0x4fa04cc441053a 0x171c09c82cb0512 0x28e17a8195078a 0x39e0fd81fd09a9) (w 0xbe409fc01d0fcd 0x42a103c26b02cf 0x171c3e642098192 0x7f40a084730c42)) (q (w 0x1b9c3ae422383f6 0x7e44b483210156 0x1f342e085cd03f6 0x90e10485ed07ca) (w 0x1a34125c09f0911 0x10413a83451086 0x149c08c812f08c6 0x90c3ad84bf008a))) (q (q (w 0x8263a382090bda 0x107a121c1b10421 0x7cc10881190352 0x8f404b424d82fa) (w 0x15ac1df81a906ba 0x25e2148465083e 0x8f60fd81fd12a1 0x93e104847f0ec5)) (q (w 0x20ac3ad42518446 0xb7c274425184a2 0xcc43af87c306ee 0x1dac3ae83190656) (w 0x174c12884eb09ee 0x7e411e86210b8e 0x93c104876303f6 0x17cc1aa846884a3)))) (q (q (q (w 0x2404073876b0852 0x7dc16f82c90b82 0x9763ad876903f6 0x93435780790ebd) (w 0x1d742d4805b0692 0x7dc16481c90b92 0x2de43b481fb03f2 0x20ac0ef87470eb6)) (q (w 0x94439884f9049e 0x16e19582090ec6 0x24617280910ebd 0x21e4163862d01a1) (w 0x5f404882c900b6 0x1da40fd81f70e8e 0x93c415875b16f2 0x1d8c128873109f2))) (q (q (w 0xc643ae405b8412 0x1d7c1bb832b0ee2 0x171c2e982c905ca 0x39c08186210d1a) (w 0x1d6c12e805b0ed6 0x13e45bc882b0ed2 0x7e40fb82510e62 0x93c104876303f6)) (q (w 0x9e413a85ca80b7 0x1d7a048c59d007e 0x1a3413a82e9075a 0x2440fb859d007e) (w 0x148429b81d70ed2 0x12f43ad826f00b6 0x188c11e409184de 0x39e1d1837481a3))))))) (q (q (q (q (q (q (w 0x24407380d10e61 0x1392048c6ff00b6 0xc2c23084630516 0x5f40bd87690d1a) (w 0x384207894b0e8e 0x13e404881710dfe 0x39e111875a81a3 0x40e272882503ae)) (q (w 0x12ea0e4c3410751 0xe8c0a0840b0826 0x724271848d070e 0x2c24980e68393) (w 0x72406d88cb0956 0x6c408183db0416 0x2440b8805b03fa 0x2e18580d10e62))) (q (q (w 0x2443b4817d0e8d 0x123419887e881b7 0x9bc27b84e30eba 0x40c1ee800b0a6a) (w 0xc4c185876b0e8e 0x7e413a875f01b6 0x2440b881fb03fa 0x1d1a005c0d10e62)) (q (w 0x244005868d02f6 0x209444a400b84d6 0x112c2f783a1077e 0x5f40bd87690d1a) (w 0x16c3b081fd03ee 0x2c37f409182e2 0x24404081f28017 0x46421085a910ee)))) (q (q (q (w 0x1d7c13c866908ca 0x17bc1d083bf04ea 0xfcc20981f70896 0x7f421384510bfa) (w 0x1d840058763088a 0x2e3a381f900b6 0x1b1202dc1070479 0x14842ce40919556)) (q (w 0x178406681db0ec6 0x1bfc0fe81f9008a 0x2c3b287610886 0x7dc12040d1884e) (w 0x3443ad842703f6 0x2c3b287610886 0x16e0f0805a81a3 0x3742118b230461))) (q (q (w 0xadc07084cb098a 0x1cc206dc27d0702 0x34206ec1e10b7a 0x1d94220876308fe) (w 0x654310823d0016 0x71c46b40e781ba 0x604196832312c6 0x11cc09c81a70b3a)) (q (w 0x38406d84f90426 0x11043b180e70e62 0x7ec0fe8621032a 0x34406e800b0eca) (w 0x18c3ae40db8dfe 0x384109859d0642 0x3860fd81f900c7 0x13bc2188a0b000d))))) (q (q (q (q (w 0x272c2ce876b12c6 0x114406685fd0426 0x3843b1844103b6 0x2c3b281fd03f2) (w 0x36c2e980d101ba 0x18c3b140078dfe 0x11cc480844f0882 0x7f40fc80070272)) (q (w 0x1bfc005876503f6 0x36c2e980d101ba 0x18e10f86fe800f 0x1672070c0451129) (w 0x11043b180e100c6 0x1d94003873100b6 0x1e06d85c70016 0x1bfc19185ab0b39))) (q (q (w 0x1c13e826f0702 0x43c3b5405b81a2 0x110422885fd1396 0x344003805b0ec6) (w 0x2c3b281fd03f2 0xb7c021400781ba 0x16e2d680428017 0x298a003c0070e31)) (q (w 0xbcc1e2836f091a 0x346022885480c7 0x36e124821504cd 0x37621e89670e3d) (w 0x34c19981e70959 0x1372070c11d0242 0x90c39f40e780e2 0x1eec3a987270f72)))) (q (q (q (w 0x38c07285ec8207 0x396213842081c7 0x41e19f81b709e9 0x109c3a980d50909) (w 0x606213851a8273 0x5ec0cacb0909b9 0xcc40868298834f 0x39e0bd80e6836f)) (q (w 0x5aa0e3c42703e5 0x109c0b6416b884e 0x72621381ee82db 0x5a20efc4270991) (w 0x109c0b74169884e 0x78621383c282df 0xf120f3c4270c55 0x109c1fb41ef884e))) (q (q (w 0x7de213841683e7 0x113a0fcc4270895 0x109c0c241fb884e 0x7f62138486830b) (w 0x12b2104c4270ff5 0x109c25a4213884e 0x87e213880c842b 0x206a111c4271079)) (q (w 0x109c0d04231884e 0x8f6213830e8343 0x146201cc4270071 0x109c2384241884e) (w 0x93e21382588487 0x140a128c42709bd 0x109c2234259884e 0x996213851684bb)))))) (q (q (q (q (q (w 0x1452144c4270c15 0x109c278428b884e 0xa7621389468537 0x120214fc4270695) (w 0x1c05342a1884e 0x76e21381da814f 0x12120b0c42702c1 0x109c27942ab884e)) (q (w 0xace2138556855b 0x141a117c427045d 0x109c0a542b5884e 0x5de21381768297) (w 0x119a003c0071225 0x109c02c42b7884e 0xa16213828480b3 0x842149c4270525))) (q (q (w 0x109c0294211884e 0xaf6213854a80a7 0x1062164c42706dd 0x109c01042cf884e) (w 0xa0621382808043 0x127a168c4270a39 0x109c24d42d7884e 0x58e213816285b3)) (q (w 0x74205ec4270179 0x109c12f41d1884e 0x7c621381f084bf 0x28a04cc4270131) (w 0x109c12640a3884e 0x25e2138096849b 0x372031c42700c5 0x109c07040dd884e)))) (q (q (q (w 0x40e213810281c3 0x1af2084c4270211 0x12dc43942f380ea 0xc3625f884285fb) (w 0x180206fc36901bd 0x73416e430f896e 0xb4622282d085bb 0x312094c4b70251)) (q (w 0x11042a440c583ae 0x72409188f28633 0xc7607285a90342 0x1eca190c4410d75) (w 0x1c943a8873d0a7e 0x24442be43238f6a 0x8e42358544864b 0xab60c182ad03de))) (q (q (w 0x5f418d846b02d5 0x174028822c8637 0x2f642a80bd0653 0x268417d80b509f9) (w 0x17c01380250a42 0x16ea196c05100ba 0x22bc3ac879b0b0e 0x17c22082fb0232)) (q (w 0x144361805d0e8a 0x1f02196c32d0f6a 0x5f40b281d103da 0x2f426088390f36) (w 0x19f409381f908fa 0x1d6419484d10346 0x1b0c02e87450006 0x464196872d00a2))))) (q (q (q (q (w 0x45c2be400385f6 0x2f64da857c80bb 0x144093c0110e19 0x4be097875282cb) (w 0x5960b2807f1549 0x4bc220848b0589 0x1fc0b285cb022a 0x1262be804906d2)) (q (w 0x4be028803f0e19 0x1dc028803f0011 0x5961b480490312 0x215a097c12f0af9) (w 0x2040d1c03f00a2 0xda40c4807702ca 0x2e42be40818092 0x59619884828173))) (q (q (w 0x7460ce88450775 0x1b1a17dc39508dd 0x1442196c60705f2 0xa52143c3d3050e) (w 0xcb2199c60705f2 0x67a0afc33302be 0x8420cfc801128a 0x1d12196c2171042)) (q (w 0xcce1958331129e 0xc360b6809f0619 0x1ab21a0c1830481 0x1be0c5866700de) (w 0x15f408a80c3022d 0x175c03880328187 0x11402f805512e6 0x45e11684d080e3)))) (q (q (q (w 0x4fa04ac0410129 0xfc404a434385be 0x248c06f899a868f 0x1441a380710082) (w 0x1bc0654071812a 0x2403d803280df 0x26028804510ae 0x26004804100dd)) (q (w 0x26004827700e1 0xaf2019c21d0f81 0x25b2037c4d103ca 0xcea038c04500a2) (w 0x18b4193829d0a02 0x25617281f70c1a 0x32e35d803f14a9 0xda43a882c500f2))) (q (q (w 0x876055891083cb 0x5aa14ec8330561 0x4b42be416b8b1a 0xb160d881808563) (w 0x532148c2d30521 0xe7c10a42d38d62 0xe6c3c84327872e 0x21dc18d82ca8677)) (q (w 0x15f2165c7d31072 0x5943a241138226 0x27c0b6431b8e6a 0x28e0bd80a2868f) (w 0x85a18dc31b0e6d 0xa4c3c341e383c6 0xc7c3f2881c8693 0xb940b2434b877e))))))))) (q (q (q (q (q (q (q (q (w 0x1eac22287b282cb 0x10e40f18298869f 0x7ec2c881f70b3e 0x1c9c221872286a3) (w 0xc8619086bc86ab 0xd5e3dd84410f69 0x1e4c1afc1b10131 0x1b7c3c787950f36)) (q (w 0x2561e0809486c7 0x73e10781cf0965 0xdaa107c0570a79 0xcb21b4c45b1052) (w 0xd0c000436b835e 0xb7c04f834a8687 0xd2e09f881510a2 0x2d320efc12303bd))) (q (q (w 0x21b6c2df027e 0xdbe16f82e5027e 0x97439b437584ba 0x66212ec743044a) (w 0x5f41a5437f819e 0xdc21cac13f00d2 0x11043dc439b8bca 0xfa45b543a98f66)) (q (w 0x6c422d83690bca 0x1cfc02c874486d3 0xca02cc7430e7a 0x1e4a1d5c53b02fa) (w 0x3821d7c7850e02 0xd9c10884cf0922 0x278a070c715044a 0x163c0cf43b389d6)))) (q (q (q (w 0x38439a419f8b06 0x1ce436687430e7e 0x3860fb862d0b3e 0xa8c1758a4f0405) (w 0x20140fe82b70446 0x1f4c2e283368407 0xcf420983710bba 0x40432342238662)) (q (w 0x40619881190446 0x894080810d038d 0x76a080c48f0662 0x7ac0cb83f504a6) (w 0x6b42aa86050c52 0x4360fc861f0356 0x93c33e82df10e1 0x72208fc3c9023e))) (q (q (w 0xfb2060c4130182 0x65e39781e1098e 0xc7a08ac1150af9 0x9620edc1c90faa) (w 0x18a424c42238246 0xb7c13242538aaa 0x99616f824084b3 0xa8e1c7838d06e5)) (q (w 0x17d41ae8301058d 0x73c556812d0ad6 0x177c22188be825b 0xade09081c6839f) (w 0xbae39a80210e89 0xa1a15bc179056d 0xa1e14c811902e2 0x10e21aec5f70415))))) (q (q (q (q (w 0x3044114287850e 0x4a40d88171091a 0x1a439682950d8e 0x4a625b82868183) (w 0x21c37288530de9 0xbc43704085810a 0xe1c5144087827e 0x27c2df824e850f)) (q (w 0x8de19a823685e3 0x1e4a156c2ad0d11 0x19842f041e583ca 0xa5c362437384ce) (w 0x9ce124880504e6 0x256004809501f9 0x1a6c0f8839f0055 0x60c18f438d8886))) (q (q (w 0x5de19a81768307 0x1d0a1cfc09f03e1 0x1cec39f86890682 0x78422d83428683) (w 0x2421a1c2391066 0x25a2048c249003a 0xee62be8127824e 0x15f409384bd155d)) (q (w 0x49a1dec2f5021e 0x962be87cb004a 0x1c32093c05f0771 0x14842be43bf8a42) (w 0x148401f85e68787 0x36c1c243c58afa 0x102413086ea81b7 0xcba130c24909ee)))) (q (q (q (w 0x273426c432f867e 0x8742db43c78e7e 0xcbe20a832e843b 0x161a1e4c1470945) (w 0x60c3a143d589a6 0x239c04541838d12 0xf5e02f8a4b0cd6 0x64e35081930f19)) (q (w 0x123c40e82fb066d 0x2a541df42fb8282 0x2cc41a043378afa 0x4de09b829a8683) (w 0x13dc14dc03f16a5 0x49c01243d980be 0x76413d85f2804b 0x2cc41568742824f))) (q (q (w 0x24a13dc00103b3 0x2ac2be408f811e 0x2ae4b4857c8127 0x15f2156c8190af9) (w 0x1c4c2be43db9342 0xfa6512857c87bb 0x15f2077c0ef0af9 0x10b42be43ed95c6)) (q (w 0xfce22f857c87e3 0x15f21fac9ab0af9 0x100c2be4235846a 0xfee245857c87ef) (w 0x15f206bc0d70af9 0x31c2be4403942a 0xb6616c857c818f 0x15f2207c5ab0af9)))))) (q (q (q (q (q (w 0x149c2be42218442 0x2a6054857c882f 0x15f220ccaa30af9 0x8742be40038006) (w 0xefe1df857c843b 0x15f21b9c3730af9 0x4b42be40c18182 0x67e0cf857c825b)) (q (w 0x18a07ec00901f9 0xfc42d4063851a 0xa6e02f829a883b 0xb7c173813f0031) (w 0xac4e481f0883f 0x1a2453281830843 0x83417844238e86 0xe00183b885e3))) (q (q (w 0xffc106828d0565 0x104c29542b3813e 0x9242088409019a 0x5408a442789ee) (w 0x13ac06d8536802b 0x10ae08c811281b7 0x3865a380e10e6d 0x464400809f0229)) (q (w 0x50407283670b1a 0x71c08c83e8885b 0x2d5c0cf84318b3e 0xf0c216814102fa) (w 0x14c39f40e181c2 0x7ba029c7370e76 0x37a0cfc14102fa 0x2d2417783bf007e)))) (q (q (q (w 0x38407e8053033e 0x36c27f83fb02fa 0x27c08c8114833f 0x3942c6881d053e) (w 0x10d40978916886b 0x10dc09780de886f 0x1e2c5a880170d82 0x67c3a187570f32)) (q (w 0xccc15c40db81b6 0x4bc1588b0715da 0x9342d38833012e 0x1cdc19b83390e6a) (w 0x244a183fb0672 0x36c1d18537070a 0x167c2c18ad509d6 0xfec004817d049a))) (q (q (w 0x36c2758537070a 0x14dc1c283c3089a 0x104583409789d6 0x14c120801901b7) (w 0x1d0c39f873b0e6e 0x1f7415c4053844a 0x1044e68b070306 0x18da038c73700e2)) (q (w 0x1c400c8a230286 0x25c111866504e6 0xf04112872f0e6e 0xefa038c73b0e86) (w 0x1cfc038847b007e 0x25c400c4071968e 0x10c44b640df8526 0xf0c1fd817d03ee))))) (q (q (q (q (w 0x4740d582528307 0xd9c155862d0242 0xe3208ec17d03ee 0x73c2c68879025e) (w 0x288c0ed86390c5a 0xe5c1d6412182fa 0x645a58121033f 0x37c3d38b57008a)) (q (w 0xfec03881831692 0x9043ca40df8786 0x3a4538807f0f22 0x37c00483bf007e) (w 0xefa06fc3fb02fa 0x48614f811907d2 0x1b0400b80910f15 0x4860908917025e))) (q (q (w 0x60e1df803f01d1 0x1c409081cf80fe 0x37c5a8879907f6 0x156400f86ac80e3) (w 0x1d2c33380f90bb6 0x37e1f2872f0e9a 0x1dfc337801f0d69 0xcac2d082850e6e)) (q (w 0xb1c1ad80df0422 0x9c44f583010352 0xf9419c82790bea 0x14dc0e680190852) (w 0x37e04b84eb00e2 0xfec1df803f0689 0xfc4b6412184f2 0x37a0e6c07f01d2)))) (q (q (q (w 0x10aa06fc0710242 0x14b428685bb019a 0xce4096878b0d82 0x7343cc87570e86) (w 0xf0c06f87570f32 0x1c6038800f012e 0xbb43a480410d15 0x25e236828905ca)) (q (w 0xbba06fc74d0ab6 0xe8c13080e116c2 0x14c03880df02fa 0x1c406f842d1692) (w 0x50c2d340e180a6 0x37c1498103025b 0x1c407085090032 0x88e0d882aa81c3))) (q (q (w 0x14c0708b490f36 0x14e03880df02fa 0x1d4c2ad80950eb1 0x93a04ac74f0e9a) (w 0x5b4166807f0676 0xefc01f80e914d6 0x16340be80fd0012 0x37e11c85c701ca)) (q (w 0x3865a480490305 0x14c038809501be 0x72c137829a80a7 0x1f043cc821306a2) (w 0x37e09786c0812b 0x167c0a5809500f2 0x1f045a881f70362 0x14c3a187570f32))))))) (q (q (q (q (q (q (w 0xd1c08a405380e2 0x39408c858d012b 0xfec0be80e986ce 0x1b0c09684dc8307) (w 0xc9c1d6412d82fa 0xb0c096812f0d42 0x1d143d680d10032 0x60c1e183fb00e2)) (q (w 0x7fc2b38014825b 0x40439a84f7126e 0x67c28540158746 0x4bc02a86890e6a) (w 0x6439980390d56 0x14c39d80150a12 0x4b40c183fb02fa 0x109c0e18782802b))) (q (q (w 0xe8c0a0848f05f6 0x142407c80188203 0x222c3e988330202 0x168c2d3858311c2) (w 0x14fc0d8859f0b42 0xfec0be812d002a 0x9245a28372802b 0x4b609783368203)) (q (w 0x29ac0f8839903b5 0x184c080812d0d26 0xaac2c1858f0786 0x1e6c29f81b10b3e) (w 0x5f400a87370f22 0xfea00ac07107f6 0x2162096c015039e 0x9e41a24183807e)))) (q (q (q (w 0x4b43a683c30306 0x1e2a00ac053002a 0x167c2c78101036e 0x1f040d887990392) (w 0x1b0402a878a80a7 0x245a096c25103ce 0x73c029819f878a 0x1d5c03887430f32)) (q (w 0x66c3324015802a 0x1cfc120812305be 0x7dc1b3859f049a 0x49c5a340538e5e) (w 0x5439d822500a6 0xb04066822e80a7 0xba43a484a1103a 0x163412088670d16))) (q (q (w 0x219c025407181ca 0x1c63a7875300e2 0x6de099835904b1 0x196c0cd8265117d) (w 0x13740db86bd0246 0x1c40be83670556 0x167c02984eb002a 0x1c600a812703ee)) (q (w 0xab44cc840104cd 0x13ac09988630026 0x160c43c838c8267 0x1374196859f11da) (w 0x2d5c09986bd0bbe 0x5f414783c30886 0xefa0e1c8670ab6 0x8bc0f841338266))))) (q (q (q (q (w 0x160c2c7819d019a 0x4cc45f82110b3e 0x156c43381c30d2e 0x540298071024e) (w 0x1c601f885680a7 0x1a2c174899b0e91 0x12a093c24100e2 0xf0c3a7812700e2)) (q (w 0x49e1f4885a80e3 0x1e8c1f184350239 0x8b409382990dea 0x5f41b382ab0232) (w 0x167c029810300e2 0xbc01641c383ee 0x1eb408f81251146 0xa640d586f50f46))) (q (q (w 0x8b407a8495024e 0xd9c15581190352 0x11241f883fb02fa 0x14c00a83c30386) (w 0x952016c1f70b3e 0x51c2a3806d057e 0x8ec011840503aa 0xd4c35380cd080e)) (q (w 0x17405e826704ee 0x4c43183e90032 0x7417780450022 0xf0c5a38055077e) (w 0x163c08083368047 0x8c0e082110b3e 0xb413a8b470ab6 0xcda016c01500a6)))) (q (q (q (w 0x4cc19b402f8122 0x1b601f85b680a7 0x54029c09100a5 0x2f616f819a8123) (w 0x62a038c0710ea5 0x541ec805504ee 0x4060388091005a 0x2af430a83e30725)) (q (w 0x9dc08c859f0c1a 0x8c1f4834103ee 0x541df8337007e 0x5f4048802d0012) (w 0x5413a810100e2 0x574510867a8047 0xa7c36081a90246 0x7dc2cf84dd056a))) (q (q (w 0x4641f485e6805b 0x1c40cf861480e3 0x7dc2cf87570786 0x1d0c04887c116a2) (w 0x9d400a40238046 0x4bc34540158046 0x11b409b874a8047 0x252038c1fb0e5e)) (q (w 0x3942c6829f0232 0xbe097802e8123 0x1c4048817b0d12 0x14dc0eb84b90032) (w 0x164a04ac01509d6 0x11f433f8055026e 0x10d40bd802f03c6 0x3942af81fb012a)))))) (q (q (q (q (q (w 0x75c25c801900e2 0x25600a84eb0a6e 0x1a4c0d0812f13dd 0x1cdc21a817b03c6) (w 0x1c4072855f012a 0x14dc0eb84b90032 0xd92038c01509d6 0x162c49b85c71176)) (q (w 0x5ec1708ad5041a 0x110c01786970e16 0x14dc25c801903ae 0x2d1c5a4801509d6) (w 0xbba017c0710ab6 0x8341ce8937044e 0x1a6c1fc817b05c2 0xbc3d38b57007e))) (q (q (w 0x1c45a3855b0282 0x12e400c81d70786 0xbe00a84eb0a6e 0xefc01f806f08f5) (w 0x13ac29b81d707f6 0x156a038c02f002a 0xbe017807101c2 0x1c61c7838908dd)) (q (w 0x1cba017c053005d 0x98419b40538122 0x14c0bd8689025e 0xe8c017872f168e) (w 0x406097822c812b 0x78c0bd86a10342 0xbc1fd843506a2 0x47e04a80e50abe)))) (q (q (q (w 0x6c4198843f01ed 0x19207bc4430f5a 0x2c2c0bd869b025e 0x98417780f70f76) (w 0xf0c08f8b490ab6 0x1961d1802f012a 0x13e23d841d009d 0x13c1fd80e100dd)) (q (w 0xc144be406580ca 0xbc1308269066e 0x52400a80650746 0x5ec169402f802a) (w 0x1992032c3f90d36 0x256355807504ee 0x79a070c3b30625 0x18fc2cf83310016))) (q (q (w 0x104c1db400b83ee 0x3de208840b0476 0x138c27284ab08e9 0x106208fc6910616) (w 0x47c1ae4125874a 0x18fc02d411f8616 0x165c2c788330b3e 0x102423080ee80b7)) (q (w 0x13dc12483d710fe 0x21fc11d842e81df 0xc6a099c12f152a 0x4cc39b8019165a) (w 0x4ce39a828d0662 0x38407787370e8a 0x12e400c802f0746 0x5ec0b54137802a))))) (q (q (q (q (w 0x51e0c986a10b92 0x4bc11681310d85 0x1e6c3c6828d028e 0x164a0a3c1410eb2) (w 0xf0c3a58b0b1186 0x12e400c8137028e 0xbc1d180e101de 0xb9c241415d802a)) (q (w 0x5ae356812f0d16 0x6c407b80cd03a1 0xa3411b833102d6 0x2c2c09786fc81ef) (w 0x3dc0c5c74d0d6a 0x51c0ae828d046e 0x12e400c81370282 0xe8c07080ef0a6a))) (q (q (w 0x1d1207bc02f002a 0x4cc39b4137828e 0x4ce4b88019026e 0x5c40bd811f0b25) (w 0x85a08fc74b1616 0xcc40b5805b0362 0x62c0a0828d046e 0x50408f828d046e)) (q (w 0x25c400c81370266 0x9ac09280ef01ee 0xbc1d180e10786 0x48400a8149002a) (w 0x560178275005e 0x602017c03f0b5d 0xb94164405b845a 0x3863ab874d0e96)))) (q (q (q (w 0x3be3bf83490f15 0x3bc146836f0a81 0xa4c36040f78032 0xa3407b811109ce) (w 0x1ad2077c01901de 0x3be077879906d6 0x23a07bc0230d59 0xa7a047c4bf00a2)) (q (w 0x11404741118246 0x464093822c811f 0x35a090c2ab023f 0xff4049805d080e) (w 0x2d408940d792da 0x35c01380e307b6 0xfc42a4027802a 0x1fbc0f140b580a2))) (q (q (w 0x98a06bc5bb06e2 0x1dc4025868b16e6 0x4ac2b980190e96 0x19f2071c6ad0eb2) (w 0x52093c6c300ea 0x5b200ac02708fe 0x97c3a540278aba 0xcc40ee41338eb2)) (q (w 0x4ac0998018826f 0x7dc2cf8128828f 0x5ec57486888253 0x2520a4c72f02e2) (w 0xa7a04ac72f04b6 0x2d4a090c1490242 0x9bc25b840f1262 0x920aec4cb04fa)))))))) (q (q (q (q (q (q (q (w 0x15408b416d802a 0x1a6407386ba822f 0x25443381d88303 0x620c5c0fd0012) (w 0x3862368b1d01c2 0xa9c07088670a25 0x1104397814102da 0x38600a87530ea2)) (q (w 0x6423680630e95 0x12dc0a081a5010e 0xa9c07087530882 0x543a8872f02da) (w 0x64e236874a81c3 0x3840cdc2250121 0x541538220833f 0x4bc1e341a582da))) (q (q (w 0x5ec27686890e6e 0x3840b680910dde 0x6a60cf81f70bb2 0x6a404881490ddd) (w 0x246070816d033e 0x134448b81af01bd 0x21a06fc2bd02fa 0x18c00c40878432)) (q (w 0x12dc0a082a7010e 0x37c00a86ef016e 0x18e0b680e10122 0x24622082930f25) (w 0x3bc0a4c12f10dd 0x15e4048821d00be 0xa9c58e80190752 0xffa048c16d002a)))) (q (q (q (w 0x69c148832100aa 0x640be86991672 0x1104437821c80ab 0x2c74048886700aa) (w 0x3840b682a70752 0x15600a80630af2 0xf82043c2a7010d 0x24619083af035e)) (q (w 0x1a6453e817b0521 0x641468091025e 0xc8406a81308123 0x52406ac0150af2) (w 0x2442208795043a 0x14dc05b84ed051a 0x1540438019096e 0x5b407080630af2))) (q (q (w 0x15602a88c5002a 0x384037818b009d 0xacc320406380aa 0x5041dc80ab00be) (w 0x15407e80630af2 0x7fc1754055802a 0x14c0bd8689007e 0x14e02a872f0e6e)) (q (w 0x16458e810104f5 0x1540b68015054e 0x16409086ee80b3 0x1540b6872f00a6) (w 0x18e236814680a7 0x5408b837d0a6d 0x5b403180df096e 0x8b2029c05300aa))))) (q (q (q (q (w 0x1d5c0b181f30046 0xdf2011c055002a 0x8e01186ef08da 0x18e3a984410ea1) (w 0x35a048c05f0439 0x1a640978321067e 0x2c2c0bd84410f26 0xffc14680d4816f)) (q (w 0x1e5434d8091025e 0x21c00c817b016e 0x1541ab8b0b0756 0x5b4029857900c6) (w 0x5140484087802a 0x21c377837d15d2 0x2c2c0b883ab02f6 0x14c1ab857900c6))) (q (q (w 0x14e02a816d002a 0x13c03781170265 0x504011408781fa 0x15400a816d0e5e) (w 0x21c04a80588047 0x8c037805500a6 0x4bc582402380a6 0x79422087950c22)) (q (w 0x2494055405380c6 0x15e403181b10282 0x5402a802306ae 0x15606d8b4c8047) (w 0x16639b872f04ba 0x128c1e48159029d 0x2de01182f5002a 0x35605b810f0705)))) (q (q (q (w 0x8c00a873f00b2 0x27604e80b681af 0x1cec33280bd0481 0x8941b384570246) (w 0x2f617a872f0e86 0xc2400c80a30d11 0xe0c06282df05ee 0x15e401180bd016e)) (q (w 0x35c39f872f002a 0x2de15484968147 0x82205ec24303c2 0x2f400381fd0456) (w 0x2640dd81bf0c52 0x1b3439b80590986 0x84202cc72f0e72 0x167c3a18367023e))) (q (q (w 0x8b205ec72f03ee 0x2f4261809904b6 0x7dc2cf82b700b2 0x15e439c86cd0046) (w 0x1cfc05187450e5e 0x59a02cc0150e7a 0xef204cc21b04ae 0xa02051c0150046)) (q (w 0x2ac37383291666 0x1d1439e83b9025e 0xd1c05540bd807e 0x5405e8422818b) (w 0x171c0b68381012a 0x39411c862d0b1a 0x8c02780a303ee 0x3f439f80150af2)))))) (q (q (q (q (q (w 0xf0408e405980b2 0x5402283dc812b 0x19c432e8094817b 0x35e1b381230ce6) (w 0x1b205ec0bd0031 0x115c0b6406d80a2 0x3a43a940db85ea 0x115a070c53b0f72)) (q (w 0x25c3ab40e98046 0xf8c08e40978e9a 0xeac01982990f46 0x167c08180850046) (w 0x16400a85eb03ee 0x28c2f5809701df 0xdbc1444097802a 0x18c3a6875708da))) (q (q (w 0x1e6c22082228203 0x5401983750f26 0x6cc16983fe8067 0x1ee407480e106de) (w 0xeac01987bb0f2a 0x28c02c80230202 0x312019c097002a 0x1441dc40978756)) (q (w 0xcbc074c6ad01c3 0x7943a987590e9a 0x40602981f70c7e 0x40208bc0150189) (w 0x14c072858d012e 0xcc00a80a300b2 0xc0c14b803c8067 0xf64028387069a)))) (q (q (q (w 0x40619280930111 0xcbc356816d00a2 0x1d4c02c81f70c7e 0x1d6400a80630ea2) (w 0xa08ec74d0146 0x19d208fc0a3002a 0x298435d8699007a 0x84c0b0835f067e)) (q (w 0x18fc15184c3010a 0x7d201ec1b103ee 0x1af458a805f07de 0x44c09783f50116) (w 0x3942af81f70c7e 0x10e408c82390ba6 0x6c401e869b0f5e 0xb14011803302da))) (q (q (w 0x28c02c811d023e 0x10fc2dd403d802a 0xee2045c1b1067e 0x26404583210292) (w 0x5b408e803300b2 0x48600a803d023e 0x1af458a803505b1 0xd63ce86e90362)) (q (w 0xffc01a812f00c9 0xf409080990122 0x540518059023e 0xd8c0b6811d0066) (w 0x5405180590046 0xd608e80330986 0x7ba01ec0b50d85 0x7a402b80658276))))) (q (q (q (q (w 0xa8c04284150462 0x2460fb863f0362 0xf4048806d0c21 0x79403f80790312) (w 0x5cc032403d80a6 0x1e54298879b041e 0x14c01e86df0f1e 0x130c08e803503ca)) (q (w 0x8c00a80a30066 0xba405e403380b2 0x219c345804b0482 0x1d4c3ab84570e9e) (w 0x274019802305ea 0xd601182f5002a 0x68c35683ef0325 0xbc4015403d8ea2))) (q (q (w 0x1a2c02581f105d2 0x4ac00c803d807a 0x171c2e9816d0702 0x8e431f858d0abe) (w 0x8c3ab81f701ca 0x1d6400a806300b2 0xfbc3564053806a 0x164236825b0e96)) (q (w 0x14c01a87590ea2 0x157c0fb863f0066 0x18c11c85d301ca 0x35c2f34035802a) (w 0x1b402884ff03a6 0xfc17a84570bd6 0x16401980350046 0x202418e403f802a)))) (q (q (q (w 0x14ec09c406381ae 0x13fc01f81d300c6 0x16401a84570bd6 0x5401182f50066) (w 0x1ee401687aa807f 0x1adc3518094805b 0xb40db8139117e 0xfc02582ab09ba)) (q (w 0x115c2f581f70b3e 0xbd427f803500b2 0x35401980150046 0x292016c023002a) (w 0x15440f8802b0aea 0x23c15b86a10032 0x1bd43d180b50f82 0x6ac0d6822d0206))) (q (q (w 0x167c2c685c70362 0x7dc07282390556 0xb41d580ef0722 0xae00a8059006a) (w 0x14fc2cf8583022d 0xeac01583570752 0x54016803500b2 0x1a6c340835e8057)) (q (w 0x6c416282a30d32 0xaac0b880be807f 0xcac02180b5045a 0x18fc2cf830906ee) (w 0x44433e404383ee 0x1eec350828302f6 0x7dc31f803e80c7 0x1a84031805a807f))))))) (q (q (q (q (w 0xcc02c8043007e 0x130c00a802d006a 0xfe011802b03ae 0x30c04683a704d9) (w 0x2ba4145801d06c2 0x75c25281ed0612 0x9dc33a401d82a2 0x7e0c085a1003e)) (q (w 0x28434d85a101cd 0xcd400e801f0882 0x3840d883ff0642 0xfc2f58357094a) (w 0x54016803500b2 0xcc015802303ae 0x7e1438a20803b 0xae33a80750d75))) (q (q (w 0x54072858d0189 0x163404b8052805b 0xfe00a80a301ca 0x10e33e807b0d41) (w 0x110407082770055 0x740198015007e 0x1b4179403f80a6 0x9dc02dcabd0cee)) (q (w 0x740198053007e 0x7e0eb801e807f 0x7c0c0853d0d41 0xb40b881e902f6) (w 0xfc01980230506 0x540fb859f006a 0x14e051801d00b2 0x49a031c6d715d5)))) (q (w 0x123447a4065816a 0x6c4140837900c6 0xc241bb832b00ca 0x15a032c63f0b3e) (w 0x18540f784150276 0xa8c042859f00c6 0x15e0fb863f0362 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362820694),(1,138554170097788),(2,139104932995288),(3,2535548817784198423395765091368994),(4,1761313),(5,5050929095591584926210689746821152),(7,139104395567159),(10,15772106807),(11,4058720595412097916957),(12,1753174),(13,9335174026262544769126),(14,131953878032416),(15,9187491959788853665906),(16,563010433071144992),(17,131953878523959),(18,15705358522),(19,188570002710566),(21,8633778867209891225633),(22,102261963817015),(23,126454105981030),(24,15100780598),(25,131956429242423),(26,131953878106167),(27,8634085153216775708768),(28,4612122915974116999197),(29,15503990999),(30,19084510505347536042016918116484342288946496672701829498757175),(31,136355549495351),(33,9297843639466133561377),(36,61029405171737),(37,16644243513),(38,1878064270559109175),(39,123157785034785),(41,8855274904633452904503),(42,9150593969137560264762),(43,2810212423238936036704312375867645438982553655),(44,131953878057015),(45,1080943082922844193),(46,1392806),(50,4594296556900376094119480009088698039732232225),(52,14563565622),(53,136905372672153),(55,4243246568650295402529),(56,203417369485362),(57,2023478),(59,123155772473377),(62,76473745564589931191795826),(64,79172287078433),(67,76170591614799419877548065),(68,11208310918),(69,309519166071363251264429490205),(73,15503515783),(76,16711999703),(77,2268361299213607606126558323157389044126509716443119321122),(81,139104328564791),(83,15052993577442018517068),(84,16175128745),(85,15704998054),(86,139104932995297),(87,126455112851590),(88,29319845736440270149992480),(90,138549002444924),(91,13724918087124272226356),(92,16174489745),(93,16510705778),(96,5111783787106088611704763912208416),(99,15637840044),(100,15503679603),(101,128653128974364),(104,138552894636156),(105,2515266397298923014271456770277404),(108,34760196392146838866886685),(109,139100704096311),(110,623994323983093619145927213088),(111,9150103034994587295799),(112,15704998045),(113,343045836812808014349177322641051586355255),(114,3539054),(116,128655343222812),(117,1053944578930204810),(120,1121523866068074662),(121,76473745587107379573063794),(123,4295196696),(124,1585333595798167584),(126,704545),(127,8634112118189757825074),(128,128658364121226),(130,16846266539),(131,309521584070576445756839034909),(132,4280162599537010729010),(133,15503679602),(134,270891887445349445381204131372375632683115359720767522),(135,16980435058),(137,1441962),(138,1441958),(139,170436785012791),(146,16175161517),(148,41875732783973078276245515462655828000),(149,15503908928),(150,74958013042617871153954848),(151,1286297),(154,1053968764360220736),(155,5050916748228279694517825171841056),(159,15503917271),(161,1932110767105695776),(164,14362583179),(165,96723215838844014482128951),(166,12987070831177367224352),(169,136345952133174),(173,1139548159443640499),(174,1121528264383062130),(175,9187564043225575891120),(178,37783396492990288990232608),(180,1396146674501828646),(181,284755528881373902945984446492),(182,15436562487),(183,170427993702438),(187,37783175109540105723273245),(193,123155571097696),(194,11806479223652350337056),(195,15099936784),(199,596756922666754781139208569008),(202,34759015656393339046199325),(203,318542514515705020662458412406382992498720),(204,1414163272303001642),(205,74960263500334125816406048),(206,172627352576042),(208,495431697165582368),(209,10537345088),(210,118209983176759),(217,16846119026),(226,442401),(227,1441187618644951072),(230,1008882189343399969),(235,16712130674),(239,1020099166546656298997458927633),(241,94904919883651758609063985),(242,128657893703713),(243,4612181467718820233248),(245,921139219441970303187357696050),(248,1396182408629633049),(249,544996031742754841),(251,3383406),(252,3440750),(253,3407982),(254,60479649808416),(256,299616249703454172813558284317),(257,492752962013386437888113182934430059331590),(258,136905640812658),(259,136905372786903),(264,11806461178467179749408),(266,4464580488031405129753),(267,1414193508939948087),(271,544996034561638432),(272,15503999191),(274,136351924568121),(278,138550948626493),(282,1121531563320615093),(284,3506286),(286,4612208496463812714556),(287,128657491804331),(290,2743285684155806473816440471491931483301740573),(291,1139547610090717298),(293,6161505284834560573465),(304,1135039063265132763),(310,9076897086833086054514),(319,1085490666908385313),(322,299610809352780439751368302624),(324,76170369911587066601799712),(325,5091501374781800489876529814667296),(327,16980558059),(328,34759975017706603835490359),(330,1121528813870317752),(332,11806479192865622130720),(334,235851754438688),(335,495431696897146912),(336,96722330548270654896406560),(337,208915598712892),(338,75567051303465599165218930),(339,15705333875),(341,495431697165647904),(344,16174686377),(348,1585320401323098144),(349,1053968771675185248),(350,517974434247016503),(352,517974434247008298),(356,517974436394762327),(357,127243907144467899847548983),(359,554663030919910777885697720352),(360,517973337956999210),(361,309514329630174497402702463008),(362,1117015862554853409),(363,70730646787462470421659686),(364,29319845722916825407643680),(365,16577519768),(366,9187564043225575850098),(368,34759864332729216101974071),(373,76170370253867785711468576),(378,16980598898),(380,136903762043084),(382,1121528813870399654),(383,139104933027954),(387,15436570763),(390,11438026287821493829687),(391,9187564043223227007144),(392,623997044324487282061497999474),(395,94002247116330381120765984),(396,108203325485551235583762470),(399,1693419987324829752),(401,96723363845204846521958432),(402,128655344058506),(414,1711436585663037532),(417,69822328816536289354154016),(418,1008889889078911009),(421,571996610391298864027663794231),(423,1117021365884354671),(426,131956831281206),(436,20771641880556383432355124590804426784),(438,9150625515231645474874),(439,1040433776624935001),(440,193520556802080),(446,9298289545313575714931),(447,11585037196439035723821),(448,16577781874),(449,15705358563),(451,136905641074802),(453,277330306866150144393750085666),(458,69823804979406599612801083),(461,237501021913120),(463,1396207701826396185),(465,15436898419),(466,16174686381),(477,1558308699163549783),(479,15772467334),(484,9335174021861546033266),(485,1657393389933256752),(486,10537189430),(487,13318999609771288756258),(488,13282196226605859799080),(490,9298199467819308826717),(495,11437819058456826937399),(499,12618554848791562485824),(501,37782916774043986778521632),(502,1053944579198648455),(503,940939013525403961419945697309),(505,136904701657257),(507,1108013067185963177),(513,15772115079),(518,9187564043225643262066),(519,135255434215559),(523,127008022855814),(526,102265118728250),(527,127000103297049),(528,6937351681630689067815430565322777),(530,1540284404713701401),(538,34760675890383220004806688),(540,4612181450124486377504),(542,131957099716662),(566,1794112),(571,1108013067185471623),(574,4058720581118044012573),(575,15772475506),(577,34760196396652087829258272),(580,2398324453952576552985),(593,1139547610090455154),(594,16510574706),(613,16980582514),(614,11806208971389213605905),(617,15503941746),(622,11806208973589243494429),(627,3579078226249758539805),(634,309521584070576447957808676896),(646,9150593986731289845789),(649,1116976277854093362),(671,96718677800160054364004384),(678,2048054),(682,15089887040847405711394),(686,2810167),(687,3547451),(688,1761467),(694,14794739135668052885538),(705,3383607),(710,3547447),(711,3383611),(712,3416379),(724,3547457),(739,3514711),(743,4612172460517417549853),(745,3514715),(757,131957100691567),(759,3449191),(762,1974484),(765,3416427),(769,13208364209366475677737),(771,1121528813870227632),(782,1117021357562339383),(783,3449203),(792,8634112156672665083962),(794,1053968764360220726),(811,128108541042822),(867,1121530463808970968),(869,1116978473857392668),(883,14698209414),(891,1135006073687965820),(952,132506252435609),(996,1810649),(1001,3449209),(1007,4464634536726706454560),(1025,4058720581117775577113),(1038,11437499272096421175334),(1041,1121528814205984944),(1042,1121523864993988761),(1049,3514721),(1055,86320656105530),(1056,3383643),(1069,102265118572602),(1079,14362542219),(1084,3383639),(1091,1117015867252219958),(1093,3416445),(1096,136354475016249),(1119,8486340029205837258813),(1135,128657491804298),(1145,1116971876787626000),(1147,614471),(1163,1116976274834137143),(1184,190769294434354),(1195,837768498281513018),(1196,14020088508102268911676),(1220,15503909066),(1254,8265123232005697019962),(1316,9335174027362191507637),(1317,16510705883),(1336,1117015867252736089),(1339,11806479192865622065184),(1343,139104932946151),(1349,108203104102101054196080678),(1352,8634112174271495225478),(1384,981870487184056384),(1386,1396179110363332663),(1403,1121530463808970936),(1408,1860049871982493751),(1413,37783174906860530037088288),(1416,9298275989428407902297),(1417,9298275991627162722397),(1419,9298122867041077305433),(1422,1117024664487215319),(1439,1053968769125048378),(1440,1053968767111782428),(1454,128658296397888),(1461,238048294428714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457317 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x7a40bd83cb0d31 0x14c032804300ae 0x75c261803300b2 0x183401a8023007e) (w 0x54051801d03ee 0x5ec00f869a8087 0x10c02d802d02e2 0xfc00e80330046)) (q (w 0x110402d401f806a 0x7c07082770056 0x740198015006a 0x33c0da8198803b) (w 0x3942c683de803f 0x2b441a181968047 0x543ab802308da 0xae0d185128047))) (q (q (w 0x8e39781410046 0x10435680d90031 0xa4400c402d8346 0x1d2c016804b0696) (w 0x8c5ae836f08da 0x5415387570e5e 0x5bc2ae83e68047 0x2ac04f80110dce)) (q (w 0x8c00480fd05ca 0x1d5c39780150282 0x72011c0db0e9a 0x8e011802d84ea) (w 0x13c39b805503f9 0xd602f81008067 0xa3410088f70161 0x6401a8735139a)))) (q (q (q (w 0x5409780410d56 0x122201fc04f0e6e 0x3ac04f81130232 0x2732021c015064a) (w 0x10c15c814900be 0x88400c82cb0bba 0x2cfc1b6803f0d12 0x3c39b804f0066)) (q (w 0x541538023003a 0xce00e82750e86 0xfe01980df0045 0x8fc16d81050a6d) (w 0x3ac32b805f08ca 0x54089811507da 0x2c02029c01d001e 0x4bc029405582fa))) (q (q (w 0x71c26e81191682 0xd3c0be80550b3e 0xfc01980150046 0x52407c82a0807f) (w 0x71c08c811301d6 0x15400c859f0bb2 0xa9c00e800f072a 0xcc011817d002a)) (q (w 0x25041dd4053807e 0x1b04286878b035e 0x1b0202bc12f006a 0x1a7c0ca80430292) (w 0x88400c80570096 0x74007803f00a6 0x50400a82a70046 0x2e403b40238066))))) (q (q (q (q (w 0x22402380510067 0x8c00480ab0022 0x36c016801d002a 0x2cc09e80d28023) (w 0xfb404f80af02d2 0xa7c08c80f5022a 0x3c27f80150556 0x7439787390d9a)) (q (w 0x5ec26580e50b1a 0x1cbc008841d0d12 0x109400c402380ce 0x171c4ab820d02be) (w 0x8e41f983b50232 0x43c34482a71006 0x8c25b83d3083a 0x1cbc008800f002a))) (q (q (w 0xf42011c01d0e6e 0x2a2c0598229079e 0xfb404f80af05ae 0x6f40dc8119022a) (w 0x3c22482ab053e 0x1cf439c86cd0986 0x7e42f7873b0e5e 0x7400880150996)) (q (w 0x68408d8664807f 0x26c34481bd0172 0x132c318803f02f6 0x1cec0fc85ef0c3e) (w 0x130c27f8449002a 0x1cbc39c86cd0022 0xfe01186ab003a 0xb7c4ab84a90d8d)))) (q (q (q (w 0x13b415382cf07e6 0xfc25b853705ea 0x7400780150046 0x33c16040238022) (w 0x5fc0f586250ada 0x68c3458ad502ea 0x3942c684c309fe 0x4d43a886d100e2)) (q (w 0x7e430f8141002a 0x7c2b6403f8022 0x55430181eb0c4a 0x4d401f86ad057a) (w 0x1b443a880ff0e9e 0x157c26184ff002a 0x50403885ef01ca 0x8c00881f90c3e))) (q (q (w 0xfe1bf809a803f 0x78c34c847d0195 0x3942af80150f26 0x43401f404782f6) (w 0x17bc072855f06f6 0x50403881fb0bf6 0xfe0bc81f90c3e 0x85a017c051005d)) (q (w 0xfc34b802f117e 0x157c26184ff0892 0x5ec00e801101ca 0x20c0b7402f886a) (w 0x7c21a8047005e 0x8c072858d0282 0x2bda00fc0110996 0x27c254881d02e2)))))) (q (q (q (q (q (w 0xa9c1f980f1061e 0x7c08783d3001e 0x8c072858d002a 0x162a00fc011003a) (w 0xb7c59f8ad5053a 0x4400a84cb000a 0x1ac34c4023803a 0x1114002802302f6)) (q (w 0x545ae801b0576 0x7e00f8011003a 0x1cdc34480270849 0xbe400c82e10047) (w 0x6343e48a490866 0x1b1c57b82df02e2 0x27c106830f0952 0xa9c07883b507ee))) (q (q (w 0xf4c25b800f002a 0x43c007c01d0022 0x3ec0cc401f803e 0x18942b680cf05a2) (w 0x4d40aa81eb0c06 0x1b443a880ff0e9e 0x1c42f780e50abe 0x7a013c1f90c3e)) (q (w 0xbe027801f805a 0x1bc013403f857a 0x13fc0178141007e 0x7c00a80110986) (w 0x9c222801a804f 0x7c008801503ca 0x6e008801d015a 0x55c0ad807d01e5)))) (q (q (q (w 0x128c1e482a5055e 0x6c17a82ff048e 0x2400880150706 0x9d40074009803e) (w 0x24087801d0012 0xbb41f780f68013 0x11b43ac82890e96 0x1d2c1f780e8801f)) (q (w 0x3942af875108da 0x174c3ac81f70c7e 0x4600a80090472 0x5f448b80b905a9) (w 0x44397401b822e 0x18fc007874c8023 0x174c072855f03ee 0xaa007c7570472))) (q (q (w 0x7e3ab80e30282 0x7c013c3810079 0x1d5c0958019001e 0x18fc0b6872f0eb2) (w 0x171c072855f0b1a 0x167c19182390ba6 0x54004801d03ee 0x87a00fc19b001f)) (q (w 0x84411680b51622 0x7dc2cf879b0f82 0x1e2a015c00f0012 0x15b2017c23d09a6) (w 0x2dc33d86250236 0x5e4096802f0172 0x1e64378814b02e6 0xa8c29f84390532))))) (q (q (q (q (w 0x18fc2cf802b0362 0x7c06f801d03ee 0x7413a816d001e 0x12c0d18032801f) (w 0x1d2a00fc01d022e 0x7cc084868b0ee2 0x7c0138141091e 0x5b439787590eae)) (q (w 0x157c2c681f70c7e 0x8e42e985c701ca 0x3f400a8009003a 0x6c00e401f801e) (w 0x7c2c682750037 0x3e00e80e5001e 0x44155883f0459 0x7f200fc3150012))) (q (q (w 0x9e0b8829505be 0x2439b82eb003e 0x5415382fd0126 0x7e0b6800f003a) (w 0x4a415e80270f35 0x740088009003e 0x24043800f02da 0xb8c2668006803f)) (q (w 0x643328413067a 0xb741888823091a 0xa7c16f81190d8e 0x5b400e81fd0556) (w 0x18fc2cf8011001e 0x1ce4366801503ee 0x255a003c0090e8a 0x20940c783a50562)))) (q (q (q (w 0x1a241198387040a 0x5c40bd829515ee 0x3c1e98737000e 0x7c008801d02da) (w 0xb7405a8b16800f 0x8b43cd811903fa 0x741558299053e 0x7c008800f02da)) (q (w 0x1c00481f70b3e 0xac421c86f6804f 0x82c3038119074a 0x2bdc1198387040a) (w 0x1c0138171052a 0x5b400e800f0012 0x60a003c01f0022 0xd1403b8051039a))) (q (q (w 0x4400e800704f2 0x5aa003c01d04ea 0x41c3a580190662 0x1d341b7846d0256) (w 0x2439787590eae 0x123c3ef400f82da 0x1d0c112873706da 0x460b680090e8a)) (q (w 0x15400c85d901f1 0xa9c3cd87c10442 0x5f402b8916803f 0x7c0d280191616) (w 0x3c0b680150012 0x1a2a007c0110282 0x1d3402480810172 0x5400480028023))))))) (q (q (q (q (q (q (w 0x6c02685848007 0x13c00880030362 0x3e003801d001e 0x524345839f0649) (w 0x222c1f786ad025e 0x176c2c6855f1082 0x1d2c0a685e50bb2 0x1d341b7846d0256)) (q (w 0x1cbc3a887590eae 0x7e0b68009002a 0xe2a013c04510b5 0x160c114859f030a) (w 0x7c401182150912 0xc94021809f01da 0x1a2401380190292 0xdb401c86ab025e))) (q (q (w 0x1d143a182250e6e 0x2422480150d9a 0x7c00e816d0722 0x1a84125805c8047) (w 0x262402080290232 0x9e0688045082e 0x2d411683d50509 0xa6004879b02da)) (q (w 0xae0f881430b15 0xac04f886f0649 0x9c00c80290d42 0x54004879b0f82) (w 0x9e00f800f02da 0x12c23183170619 0x105c02082df0232 0xdc2014c13f008a)))) (q (q (q (w 0x169c41982e51626 0x1294359402b8532 0xae01582d30072 0x29da017c41b0b9d) (w 0x29c2d485550236 0x2c4c01782d90736 0x1b2c47987a10de2 0x5f40b981790c3a)) (q (w 0xe0409780b90056 0xa742d3402b8362 0xac0258a710532 0x8c01380290032) (w 0x5b4003800f003e 0xae00a801d0012 0x1ad41f780370efd 0xc7a017c793025e))) (q (q (w 0xbc53886930842 0x21e4420888b0fa6 0x16842d185830b1e 0x22443cc82990b3e) (w 0xa400c83810056 0x3c00f8023004e 0x5400e816d000e 0x334028827e801f)) (q (w 0x2ac0ce80930112 0x6c400d85850b22 0x3c001804f0022 0x1c00e816d002a) (w 0x24c23b4003805a 0xdf437382fc800f 0xf4c0038537054e 0xc00a816d096e))))) (q (q (q (q (w 0xc92003c009003a 0x5b400a88df0762 0x6440ab826d10de 0xe1c18182af15ee) (w 0x1c0d985f5081a 0x7429b82070152 0xe0b68003096e 0x1e00184eb0a99)) (q (w 0xd5439680210e39 0x984004c0030e3e 0x80a003c3a3000e 0xf041d08663001a) (w 0x1c9431a81df0632 0x1c9c38f872b0e46 0x7dc00187170e42 0x7ec2fd81f90bde))) (q (q (w 0x22003c0070bd6 0x1cc29b84a505ea 0x1c72003c0070006 0x292c00c872d02ca) (w 0x1a4039813f051e 0x1c001871f0e56 0x3e01a871c801b 0x10f400c88870592)) (q (w 0xc00682a7163a 0x37438e400d800e 0x1cac1b7810f09a6 0x1c006847f0e3e) (w 0xa3c00440078006 0x9400180731496 0x107c09786868013 0x22c241800d8d52)))) (q (q (q (w 0x1c7439683310016 0x2e25b8a4b14fe 0x3c00b800d0591 0x1c9c38f800b087a) (w 0x400187170e2a 0x2e00480070132 0x46408980cd16d5 0xcc44ac83eb0c92)) (q (w 0x1cb438e81b1082a 0x574392810f094a 0x1c5c38a87270e3e 0x1c00484b70006) (w 0x1e00181c50016 0x2ec38e81770e59 0x6bc0398a4b051e 0x1c541aa80310d52))) (q (q (w 0x9400380030e2e 0x1cb414682448013 0x292c14780690e3a 0xec000807308fe) (w 0x1aa438a87170012 0x2600180070062 0x1c9c0d08123030d 0x1c01886a9035e)) (q (w 0x2421e87150e2e 0x1e00181c50006 0x6c4395815309e9 0xcc400187170e2a) (w 0xa2c11a80c68013 0x1cc00383310012 0x1c5c38a81b100d2 0x9d438f40098006)))))) (q (q (q (w 0x1cb438e81250012 0x15341478a4b0176 0x26003800300e6 0x14060400b804a) (w 0xf34354400580d2 0xd438e828d09ce 0x4fc000871f110e 0x14039840f00d2)) (q (w 0xc00387170e2a 0x9d400482a70016 0x10400c4001800e 0xb4c0f3804b06d2) (w 0x1c5c38f836f0662 0xc395872d0e2a 0x1cb413a871f026e 0xe04252810f0e3a))) (q (q (w 0x24392800b0002 0x1c00187170e2a 0x184000c003038a 0x1608580008007) (w 0x2003c3070001 0x158400040098806 0x606480008017 0x1c46f80131521)) (w 0x241df40078016 0x4001c003000e 0x3000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h59 h61 h71 h79 h80 h91 h95 h96 h97 h103 h104 h111 h114 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2457317 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 Z1723 34),Z2736,Z3813⟩,⟨Z797,(R u104 Z2054 104),Z2959,Z3920⟩,⟨(R u82 Z1107 82),Z2262,Z3194,(R Z4023 u23 23)⟩,⟨Z1403,Z2525,Z3546,Z4125⟩⟩,⟨⟨(R u1 Z213 1),Z1792,Z2768,Z3840⟩,⟨Z926,(R (R Z2116 u73 73) u97 97),Z2995,Z3939⟩,⟨Z1200,(R (R Z2302 u13 13) u61 61),(R Z3226 u128 128),(R Z4042 u91 91)⟩,⟨Z1478,(R Z2615 u59 59),Z3615,Z4149⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R Z1875 u39 39),(R u63 Z2808 63),Z3874⟩,⟨(R u82 Z997 82),Z2166,(R Z3068 u91 91),Z3959⟩,⟨Z1248,Z2348,(R u63 Z3269 63),Z4062⟩,⟨Z1516,Z2652,Z3718,Z4167⟩⟩,⟨⟨(R u79 (R u77 Z660 77) 79),(R u104 (R u98 Z1943 98) 104),(R u104 Z2901 104),(R Z3900 u23 23)⟩,⟨Z1064,Z2224,(R Z3119 u128 128),Z4000⟩,⟨(R u82 Z1332 82),Z2380,Z3341,Z4091⟩,⟨(R u63 Z1566 63),(R Z2697 u114 114),Z3762,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R u98 Z1739 98),(R Z2747 u119 119),Z3820⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,Z2963,Z3924⟩,⟨(R u82 Z1114 82),Z2268,(R Z3198 u61 61),(R Z4028 u23 23)⟩,⟨Z1413,(R u34 (R u18 Z2551 18) 34),Z3577,Z4130⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1802 34),Z2781,Z3849⟩,⟨Z950,(R u34 Z2131 34),Z3004,(R Z3944 u91 91)⟩,⟨Z1212,(R Z2323 u111 111),(R u63 Z3235 63),(R Z4047 u91 91)⟩,⟨Z1500,Z2629,Z3619,Z4155⟩⟩,⟨⟨Z565,(R u103 Z1892 103),Z2859,Z3879⟩,⟨(R u82 Z1009 82),(R Z2191 u59 59),Z3091,(R Z3983 u91 91)⟩,⟨(R (R Z1285 u73 73) u91 91),Z2358,(R u63 Z3273 63),(R Z4068 u96 96)⟩,⟨Z1534,Z2656,Z3724,Z1534⟩⟩,⟨⟨(R Z694 u13 13),(R u104 (R u103 Z2039 103) 104),Z2921,Z3904⟩,⟨Z1072,Z2233,(R u127 Z3151 127),Z4009⟩,⟨(R Z1363 u59 59),Z2435,Z3488,Z4099⟩,⟨Z1623,Z2704,Z3773,Z1623⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1766,(R Z2752 u119 119),Z3828⟩,⟨(R u18 (R Z900 u2 2) 18),Z2086,Z2969,Z3930⟩,⟨(R (R Z1177 u95 95) u119 119),Z2273,Z3208,(R Z4032 u23 23)⟩,⟨(R (R Z1441 u91 91) u96 96),Z2594,Z3591,Z4135⟩⟩,⟨⟨(R u104 Z395 104),(R u98 Z1828 98),Z2788,Z3860⟩,⟨(R Z969 u91 91),(R u98 Z2148 98),(R Z3015 u114 114),Z3950⟩,⟨Z1224,Z2332,(R u63 Z3246 63),Z4051⟩,⟨Z1504,Z2636,Z3635,Z4159⟩⟩,⟨⟨(R u79 (R u77 Z646 77) 79),(R u34 Z1910 34),Z2872,Z3883⟩,⟨Z1043,(R u75 Z2200 75),(R Z3096 u59 59),(R Z3987 u96 96)⟩,⟨(R u18 Z1297 18),Z2367,Z3321,(R Z4074 u96 96)⟩,⟨Z1546,Z2673,Z3738,Z1546⟩⟩,⟨⟨Z789,(R u104 (R u103 Z2043 103) 104),(R (R Z2935 u59 59) u61 61),Z3910⟩,⟨(R u18 Z1082 18),Z2252,(R u127 Z3161 127),Z4013⟩,⟨Z1394,(R Z2459 u40 40),Z3495,Z4116⟩,⟨Z1630,Z2713,Z3789,Z1630⟩⟩⟩,⟨⟨⟨Z160,Z1780,Z2757,Z3832⟩,⟨(R u82 Z907 82),Z2102,Z2990,Z3935⟩,⟨Z1182,(R Z2297 u61 61),Z3222,(R Z4036 u91 91)⟩,⟨(R Z1469 u61 61),Z2601,Z3596,Z4139⟩⟩,⟨⟨(R Z483 u2 2),(R u98 Z1839 98),(R Z2800 u114 114),Z3864⟩,⟨(R u18 Z981 18),(R u98 Z2158 98),(R u127 Z3050 127),Z3955⟩,⟨Z1235,Z2342,(R u63 Z3265 63),Z4057⟩,⟨Z1512,(R Z2643 u119 119),Z3644,Z4163⟩⟩,⟨⟨(R u77 Z653 77),(R u98 Z1936 98),(R Z2884 u40 40),Z3895⟩,⟨Z1052,(R u75 Z2212 75),Z3105,Z3996⟩,⟨(R u82 Z1319 82),Z2371,Z3333,(R Z4078 u96 96)⟩,⟨(R Z1550 u96 96),Z2682,Z3758,(R Z1550 u96 96)⟩⟩,⟨⟨Z793,(R u104 (R u103 Z2047 103) 104),Z2943,Z3915⟩,⟨(R u18 Z1089 18),Z2257,(R u127 Z3165 127),(R (R Z4017 u23 23) u91 91)⟩,⟨Z1399,Z2488,Z3512,Z4121⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z2726 u61 61),Z3800,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R Z1729 u2 2) 34),Z2743,Z3816⟩,⟨(R u18 (R u1 Z833 1) 18),(R u104 Z2055 104),Z2960,Z3921⟩,⟨(R u82 Z1108 82),Z2265,Z3195,(R Z4024 u23 23)⟩,⟨Z1404,(R (R Z2537 u97 97) u114 114),Z3572,Z4127⟩⟩,⟨⟨(R u65 Z227 65),(R Z1796 u97 97),Z2776,Z3841⟩,⟨Z937,Z2117,Z2997,Z3941⟩,⟨Z1202,(R u77 Z2309 77),(R Z3227 u128 128),(R Z4044 u91 91)⟩,⟨(R u77 Z1481 77),(R Z2616 u59 59),Z3616,Z4151⟩⟩,⟨⟨(R u75 Z547 75),(R u103 Z1880 103),(R u63 Z2811 63),Z3875⟩,⟨(R u82 Z998 82),Z2170,Z3071,Z3960⟩,⟨Z1251,Z2349,(R u63 Z3270 63),Z4063⟩,⟨Z1525,Z2653,Z3719,Z1525⟩⟩,⟨⟨(R u77 Z664 77),(R u98 Z1948 98),(R u104 Z2904 104),(R Z3901 u91 91)⟩,⟨Z1065,Z2228,(R Z3120 u128 128),Z4006⟩,⟨Z1337,(R u63 Z2385 63),Z3417,Z4093⟩,⟨Z1617,(R Z2699 u114 114),Z3763,Z1617⟩⟩⟩,⟨⟨⟨Z88,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2748 u119 119),Z3823⟩,⟨(R u82 (R u65 Z862 65) 82),Z2067,Z2964,(R Z3925 u96 96)⟩,⟨(R u82 Z1115 82),Z2269,(R Z3199 u61 61),(R Z4029 u23 23)⟩,⟨Z1414,(R u34 (R u18 Z2557 18) 34),Z3578,Z4131⟩⟩,⟨⟨Z262,(R u34 Z1813 34),Z2782,Z3854⟩,⟨Z962,(R u34 Z2132 34),Z3007,Z3945⟩,⟨Z1214,Z2329,(R u63 Z3236 63),(R Z4048 u91 91)⟩,⟨Z1501,Z2630,Z3620,Z4156⟩⟩,⟨⟨Z581,(R u103 Z1893 103),Z2860,Z3880⟩,⟨(R u82 Z1011 82),(R (R Z2193 u11 11) u59 59),(R Z3092 u59 59),(R Z3984 u91 91)⟩,⟨(R (R Z1287 u73 73) u91 91),Z2361,(R u63 Z3274 63),(R Z4069 u96 96)⟩,⟨Z1535,Z2664,Z3733,Z1535⟩⟩,⟨⟨(R Z695 u13 13),(R u104 (R u103 Z2040 103) 104),Z2922,Z3907⟩,⟨Z1074,Z2240,(R u127 Z3152 127),Z4010⟩,⟨(R (R Z1364 u11 11) u59 59),Z2448,Z3489,Z4101⟩,⟨Z1627,Z2706,Z3774,Z1627⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R Z1768 u39 39),Z2753,Z3829⟩,⟨(R u82 Z901 82),Z2091,Z2972,Z3931⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2274,Z3209,(R Z4033 u23 23)⟩,⟨(R (R Z1442 u91 91) u96 96),Z2597,Z3593,Z4136⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R u104 (R u98 Z1836 98) 104),Z2793,Z3861⟩,⟨Z970,(R u98 Z2151 98),(R Z3016 u114 114),Z3951⟩,⟨(R Z1232 u96 96),Z2333,(R u63 (R (R Z3247 u59 59) u61 61) 63),Z4054⟩,⟨Z1507,Z2640,Z3639,Z4160⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),(R u34 Z1911 34),(R Z2880 u40 40),Z3884⟩,⟨(R Z1044 u23 23),Z2204,Z3099,(R Z3988 u96 96)⟩,⟨(R u18 Z1302 18),Z2368,Z3327,(R Z4075 u96 96)⟩,⟨(R Z1547 u96 96),Z2678,Z3739,(R Z1547 u96 96)⟩⟩,⟨⟨Z790,(R u104 (R u103 Z2044 103) 104),(R (R Z2938 u59 59) u61 61),Z3912⟩,⟨(R u18 Z1083 18),Z2253,(R u127 Z3162 127),Z4014⟩,⟨Z1395,(R Z2460 u40 40),Z3496,Z4118⟩,⟨Z1631,(R Z2721 u61 61),Z3791,Z1631⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u103 Z1789 103),Z2761,Z3833⟩,⟨(R u82 Z910 82),(R (R Z2112 u73 73) u97 97),Z2991,Z3936⟩,⟨Z1196,(R Z2298 u13 13),Z3223,(R Z4039 u91 91)⟩,⟨(R (R Z1470 u13 13) u61 61),Z2604,Z3602,Z4140⟩⟩,⟨⟨Z497,Z1852,(R Z2802 u114 114),Z3866⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),(R u127 Z3055 127),Z3956⟩,⟨Z1236,Z2343,(R u63 Z3266 63),Z4059⟩,⟨Z1513,(R Z2645 u119 119),Z3670,Z4164⟩⟩,⟨⟨(R u77 Z654 77),(R u98 Z1937 98),(R Z2885 u40 40),Z3896⟩,⟨Z1053,(R u75 Z2216 75),Z3111,Z3997⟩,⟨(R u82 Z1323 82),Z2374,Z3335,Z4081⟩,⟨(R Z1552 u96 96),Z2690,Z3759,(R Z1552 u96 96)⟩⟩,⟨⟨Z794,(R u104 Z2051 104),Z2946,Z3916⟩,⟨(R u18 Z1094 18),Z2258,(R u127 Z3166 127),(R Z4018 u23 23)⟩,⟨Z1400,Z2499,Z3517,Z4122⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2732,Z3803,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1735 98),Z2745,Z3817⟩,⟨(R u18 (R u1 Z836 1) 18),(R u104 Z2056 104),Z2961,(R Z3922 u23 23)⟩,⟨(R u82 Z1109 82),Z2266,Z3196,(R Z4025 u23 23)⟩,⟨Z1407,(R (R Z2538 u97 97) u114 114),Z3574,Z4128⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z1799,Z2778,Z3847⟩,⟨(R Z940 u23 23),(R u34 Z2125 34),Z2998,Z3942⟩,⟨(R Z1205 u23 23),(R u77 Z2320 77),(R Z3229 u128 128),(R Z4045 u91 91)⟩,⟨(R u77 Z1490 77),(R Z2620 u59 59),Z3617,Z4153⟩⟩,⟨⟨(R u79 (R u75 Z556 75) 79),(R u103 Z1881 103),(R u63 Z2817 63),Z3876⟩,⟨(R u82 Z1000 82),Z2171,Z3085,(R Z3981 u23 23)⟩,⟨Z1268,Z2356,(R u63 Z3271 63),Z4064⟩,⟨Z1532,Z2654,Z3721,Z1532⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),(R u104 (R u103 Z1985 103) 104),(R (R Z2907 u119 119) u128 128),Z3902⟩,⟨Z1069,Z2229,(R Z3122 u128 128),Z4007⟩,⟨Z1343,(R u63 Z2388 63),Z3452,Z4095⟩,⟨Z1618,Z2700,Z3764,Z1618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1746,(R Z2749 u119 119),Z3826⟩,⟨(R u82 (R u65 Z864 65) 82),Z2076,Z2965,Z3926⟩,⟨(R u82 Z1120 82),Z2270,(R Z3200 u61 61),(R Z4030 u23 23)⟩,⟨Z1436,(R u34 (R u18 Z2560 18) 34),Z3579,Z4132⟩⟩,⟨⟨(R Z296 u66 66),(R u104 (R u98 Z1826 98) 104),Z2783,Z3858⟩,⟨(R Z964 u91 91),(R u34 Z2134 34),Z3010,(R Z3946 u96 96)⟩,⟨Z1215,Z2330,(R u63 Z3244 63),(R Z4049 u91 91)⟩,⟨Z1502,Z2634,Z3632,Z4157⟩⟩,⟨⟨(R u75 Z595 75),(R u103 Z1894 103),Z2863,Z3881⟩,⟨Z1023,(R (R Z2195 u11 11) u59 59),(R Z3093 u59 59),Z3985⟩,⟨Z1288,Z2362,Z3317,(R Z4070 u96 96)⟩,⟨Z1536,Z2665,Z3735,Z1536⟩⟩,⟨⟨(R Z723 u80 80),(R u104 (R u103 Z2041 103) 104),(R (R Z2933 u59 59) u61 61),Z3908⟩,⟨Z1076,Z2242,(R u127 Z3153 127),Z4011⟩,⟨(R (R Z1366 u11 11) u59 59),(R Z2456 u40 40),Z3491,Z4114⟩,⟨Z1628,Z2707,Z3784,Z1628⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u103 Z1777 103),Z2755,Z3830⟩,⟨(R u82 Z902 82),Z2093,Z2977,Z3932⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2276,Z3212,(R Z4034 u91 91)⟩,⟨Z1447,Z2598,Z3594,Z4137⟩⟩,⟨⟨(R u1 Z415 1),(R u104 (R u98 Z1837 98) 104),Z2794,Z3862⟩,⟨(R u18 Z971 18),(R u98 Z2154 98),(R u127 Z3045 127),Z3952⟩,⟨(R Z1233 u96 96),Z2339,(R u127 Z3253 127),Z4055⟩,⟨Z1508,(R Z2641 u119 119),Z3641,Z4161⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),(R u34 Z1922 34),Z2881,Z3885⟩,⟨(R Z1046 u23 23),Z2210,Z3100,Z3991⟩,⟨(R u18 Z1303 18),Z2369,Z3328,(R Z4076 u96 96)⟩,⟨(R Z1548 u96 96),Z2679,Z3741,(R Z1548 u96 96)⟩⟩,⟨⟨Z791,(R u104 (R u103 Z2045 103) 104),Z2940,Z3913⟩,⟨(R u18 Z1087 18),Z2254,(R u127 Z3163 127),Z4015⟩,⟨Z1397,(R u104 Z2472 104),Z3498,Z4119⟩,⟨Z1632,(R Z2722 u61 61),Z3793,Z1632⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u103 Z1790 103),Z2762,Z3835⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2114 u73 73) u97 97),Z2992,Z3937⟩,⟨Z1197,(R (R Z2299 u13 13) u61 61),(R Z3224 u128 128),(R Z4040 u91 91)⟩,⟨(R (R Z1471 u13 13) u61 61),Z2606,Z3613,Z4145⟩⟩,⟨⟨Z498,Z1860,(R Z2804 u114 114),Z3868⟩,⟨(R u18 Z985 18),(R u98 Z2161 98),(R u127 Z3056 127),Z3957⟩,⟨Z1239,Z2344,(R u63 Z3267 63),Z4060⟩,⟨Z1514,(R Z2646 u119 119),Z3697,Z4165⟩⟩,⟨⟨(R u79 (R u77 Z658 77) 79),(R u98 Z1938 98),(R u104 Z2897 104),Z3898⟩,⟨Z1058,(R Z2217 u111 111),Z3117,Z3998⟩,⟨(R u82 Z1325 82),Z2375,Z3337,Z4083⟩,⟨(R u63 Z1557 63),Z2691,Z3760,(R u63 Z1557 63)⟩⟩,⟨⟨Z795,(R u104 Z2052 104),Z2952,Z3917⟩,⟨(R u18 Z1095 18),Z2259,Z3175,(R (R Z4019 u23 23) u96 96)⟩,⟨Z1401,Z2511,Z3521,Z4123⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2733,Z3806,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u98 Z1736 98),Z2746,Z3818⟩,⟨(R u18 (R u1 Z840 1) 18),(R u104 Z2063 104),Z2962,(R Z3923 u91 91)⟩,⟨(R u82 Z1113 82),Z2267,Z3197,(R Z4026 u23 23)⟩,⟨Z1410,(R (R Z2539 u97 97) u114 114),Z3575,Z4129⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R u34 Z1801 34),Z2779,Z3848⟩,⟨Z949,(R u34 Z2128 34),Z3003,(R Z3943 u23 23)⟩,⟨Z1211,(R u77 Z2322 77),(R u63 Z3234 63),(R Z4046 u91 91)⟩,⟨(R Z1495 u95 95),Z2624,Z3618,Z4154⟩⟩,⟨⟨(R (R u75 (R Z562 u73 73) 75) u91 91),Z1886,(R (R Z2829 u23 23) u39 39),Z3878⟩,⟨(R u82 Z1007 82),Z2172,Z3087,(R Z3982 u23 23)⟩,⟨(R (R Z1282 u73 73) u91 91),Z2357,(R u63 Z3272 63),(R Z4065 u96 96)⟩,⟨Z1533,Z2655,Z3722,Z1533⟩⟩,⟨⟨Z671,(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z2912,(R Z3903 u96 96)⟩,⟨Z1070,Z2230,(R Z3123 u128 128),Z4008⟩,⟨Z1346,(R u63 Z2394 63),Z3458,Z4097⟩,⟨Z1620,Z2703,Z3767,Z1620⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z1754,(R Z2750 u119 119),Z3827⟩,⟨(R u82 (R u65 Z866 65) 82),Z2083,Z2966,Z3929⟩,⟨Z1156,Z2271,(R Z3201 u61 61),(R Z4031 u23 23)⟩,⟨Z1440,(R u34 (R u18 Z2561 18) 34),Z3589,Z4133⟩⟩,⟨⟨Z353,(R u98 Z1827 98),Z2787,Z3859⟩,⟨(R Z967 u91 91),(R u98 Z2145 98),(R Z3013 u114 114),Z3947⟩,⟨Z1218,Z2331,(R u63 Z3245 63),(R Z4050 u96 96)⟩,⟨Z1503,Z2635,Z3633,Z4158⟩⟩,⟨⟨(R Z617 u80 80),(R Z1903 u97 97),Z2866,Z3882⟩,⟨Z1032,(R (R Z2196 u11 11) u59 59),(R Z3094 u59 59),Z3986⟩,⟨(R u18 Z1293 18),Z2363,Z3318,(R Z4073 u96 96)⟩,⟨Z1545,Z2670,Z3737,Z1545⟩⟩,⟨⟨Z788,(R u104 (R u103 Z2042 103) 104),(R (R Z2934 u59 59) u61 61),Z3909⟩,⟨(R u18 Z1081 18),Z2250,(R u127 Z3154 127),Z4012⟩,⟨(R (R Z1367 u11 11) u59 59),Z2458,Z3493,Z4115⟩,⟨Z1629,Z2710,Z3787,Z1629⟩⟩⟩,⟨⟨⟨Z147,(R u103 Z1778 103),Z2756,Z3831⟩,⟨(R u82 Z906 82),Z2096,Z2989,Z3934⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2281,Z3221,(R (R Z4035 u91 91) u96 96)⟩,⟨Z1452,Z2600,Z3595,Z4138⟩⟩,⟨⟨(R u1 Z426 1),(R u104 (R u98 Z1838 98) 104),Z2795,Z3863⟩,⟨(R u18 Z972 18),(R u98 Z2157 98),(R u127 Z3049 127),Z3953⟩,⟨(R Z1234 u96 96),Z2341,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z4056⟩,⟨Z1510,(R Z2642 u119 119),Z3642,Z4162⟩⟩,⟨⟨(R u77 Z652 77),(R u104 (R u98 Z1932 98) 104),(R Z2883 u40 40),Z3886⟩,⟨Z1051,(R u75 Z2211 75),Z3101,Z3995⟩,⟨(R u82 Z1316 82),Z2370,Z3331,(R Z4077 u96 96)⟩,⟨(R Z1549 u96 96),Z2681,Z3756,(R Z1549 u96 96)⟩⟩,⟨⟨Z792,(R u104 (R u103 Z2046 103) 104),Z2941,Z3914⟩,⟨(R u18 Z1088 18),Z2255,(R u127 Z3164 127),Z4016⟩,⟨Z1398,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3510,Z4120⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z2724 u61 61),Z3794,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u103 Z1791 103),Z2767,Z3837⟩,⟨Z917,(R (R Z2115 u73 73) u97 97),Z2994,Z3938⟩,⟨Z1199,(R (R Z2300 u13 13) u61 61),(R Z3225 u128 128),(R Z4041 u91 91)⟩,⟨(R (R Z1473 u13 13) u61 61),Z2613,Z3614,Z4147⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z1872,(R Z2805 u114 114),Z3873⟩,⟨Z995,(R u98 Z2163 98),(R u127 Z3061 127),Z3958⟩,⟨Z1247,Z2345,(R u63 Z3268 63),Z4061⟩,⟨Z1515,Z2647,Z3716,Z4166⟩⟩,⟨⟨(R u79 (R u77 Z659 77) 79),(R u104 (R u98 Z1942 98) 104),Z2898,Z3899⟩,⟨Z1063,Z2223,(R Z3118 u128 128),Z3999⟩,⟨(R u82 Z1329 82),Z2377,Z3339,Z4085⟩,⟨(R u63 Z1560 63),(R Z2696 u114 114),Z3761,(R u63 Z1560 63)⟩⟩,⟨⟨Z796,(R u104 Z2053 104),Z2953,Z3918⟩,⟨(R u82 Z1103 82),Z2261,Z3177,(R Z4020 u23 23)⟩,⟨Z1402,Z2513,Z3525,Z4124⟩,⟨(R u34 Z1719 34),Z2735,Z3810,(R u34 Z1719 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
