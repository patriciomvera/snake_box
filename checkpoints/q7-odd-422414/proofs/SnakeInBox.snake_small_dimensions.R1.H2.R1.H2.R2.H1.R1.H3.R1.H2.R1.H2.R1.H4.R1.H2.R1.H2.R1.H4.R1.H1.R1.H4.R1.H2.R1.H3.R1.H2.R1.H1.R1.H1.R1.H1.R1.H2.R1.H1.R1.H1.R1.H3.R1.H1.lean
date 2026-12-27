import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2532065 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15369453626) (lf 548871) (lf 548871)) (lf 63225610018867) (lf 47834326425623) (lf 3547567)) (node (node (lf 44532435656719) (lf 1876070) (lf 44532435656719) (lf 44532435656719)) (lf 66524816023593) (lf 68725987057741) (lf 3277139)) (node (lf 12550627475) (lf 1745097) (lf 56631493189671) (lf 3383707)) (node (lf 100066766635142) (lf 43435743043599) (lf 136905641320629) (lf 12215148598))) (node (node (node (lf 4764917767) (lf 16643981376) (lf 4764917767) (lf 4764917767)) (lf 133603213598867) (lf 53332287348809) (lf 3260711)) (node (node (lf 5570224147) (lf 136355683172466) (lf 5570224147) (lf 5570224147)) (lf 103916399648923) (lf 123709890863261) (lf 3318163)) (node (lf 990895282651824268) (lf 1646665) (lf 58830516477995) (lf 123154966773776)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 13872528070710125068344) (lf 1335397))) (node (node (node (lf 1812062219) (lf 827470) (lf 1812062219) (lf 1812062219)) (lf 16443154611) (lf 136904298930377) (lf 3211577)) (node (lf 47830433718291) (lf 35738221977629) (lf 1843297) (lf 3342697)) (node (lf 53330676293657) (lf 14564270217) (lf 1941713) (lf 639000)) (node (lf 7315234859) (lf 102158438002440724053245970) (lf 68727329235005) (lf 639022))) (node (node (node (lf 86321394720907) (lf 123159932829786) (lf 86321394720907) (lf 86321394720907)) (lf 101167352135846) (lf 121510733439131) (lf 3195205)) (node (lf 48932092911641) (lf 35738222010401) (lf 63229100089443) (lf 3473779)) (node (lf 1482921) (lf 7315497035) (lf 134156727894226) (lf 10469507100)) (node (lf 26941189349391) (lf 7852433491) (lf 8658067577) (lf 119858981978166)))) (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 63225878470707) (lf 12617996332616565440534) (lf 3490065)) (node (node (lf 82209907429036952849072136) (lf 16242221170) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 136901614297257) (lf 68725718491165) (lf 3408215)) (node (lf 14698373275) (lf 1876181) (lf 1612345298024710182) (lf 3506559)) (node (lf 2751782921) (lf 12322848423038629232654) (lf 139104933028021) (lf 1335360))) (node (node (node (lf 11208351879) (lf 14630469699) (lf 11208351879) (lf 11208351879)) (lf 8929061900174174208146) (lf 66526426882073) (lf 3457327)) (node (lf 10134659219) (lf 846779546229620890) (lf 9298167940976811344076) (lf 3490145)) (node (lf 1261718) (lf 5973352521) (lf 1630361895557480490) (lf 9664544784)) (node (lf 58827831877675) (lf 15101206673) (lf 136905641107641) (lf 868387))) (node (node (node (lf 5033385995) (lf 16241279054) (lf 5033385995) (lf 5033385995)) (lf 16443220149) (lf 1117012018962530504) (lf 3506491)) (node (lf 47832446984199) (lf 68723839311901) (lf 53332287299617) (lf 3457387)) (node (lf 352291) (lf 58829174317131) (lf 15906709713) (lf 827416)) (node (lf 7315365933) (lf 133605361361107) (lf 14020102025498287898684) (lf 827438))) (node (node (node (lf 112710479126669) (lf 14630600794) (lf 112710479126669) (lf 112710479126669)) (lf 100617260679318) (lf 990912328639266970) (lf 3342661)) (node (lf 50029725442067) (lf 11806492703664571351088) (lf 1876069) (lf 3309941)) (node (lf 1876149) (lf 7315628109) (lf 133605831098546) (lf 119857237147676)) (node (lf 1360113478899384334) (lf 14564368595) (lf 8658034753) (lf 12214648886)))) (node (node (node (node (lf 1335443) (lf 14362001472) (lf 1335443) (lf 1335443)) (lf 92487031301390908245950482) (lf 118761685926038) (lf 3490077)) (node (node (lf 936828446616682632) (lf 16913309820) (lf 936828446616682632) (lf 936828446616682632)) (lf 33539064487979) (lf 139103322218715) (lf 3539287)) (node (lf 1286173) (lf 56630151028807) (lf 13282128667113555558440) (lf 10939924496)) (node (lf 7046897705) (lf 53331750412361) (lf 9298276040562678857908) (lf 1335374))) (node (node (node (lf 13356032135) (lf 835651) (lf 13356032135) (lf 13356032135)) (lf 7852171315) (lf 53332287234073) (lf 3277107)) (node (lf 12013723795) (lf 35738222026797) (lf 9298154428528259072156) (lf 3309923)) (node (lf 18143888220177) (lf 99135754527527676485877768) (lf 13429720636300764741676) (lf 10469212184)) (node (lf 58827831861259) (lf 63227757764691) (lf 136905573990584) (lf 16643981347))) (node (node (node (lf 13624254603) (lf 123159664394326) (lf 13624254603) (lf 13624254603)) (lf 31339772698647) (lf 51133398278219) (lf 3375425)) (node (lf 118209782145171) (lf 103916399599773) (lf 106390194929471083827036192) (lf 3244397)) (node (lf 1400995) (lf 58829979607051) (lf 64329148555347) (lf 16241279000)) (node (lf 12685025453) (lf 133605361344659) (lf 139104127525053) (lf 16241279022))) (node (node (node (lf 1171471) (lf 15033213024) (lf 1171471) (lf 1171471)) (lf 35737953558569) (lf 1810525) (lf 3359055)) (node (lf 50031738707979) (lf 581699) (lf 958565) (lf 3424633)) (node (lf 56628003282983) (lf 15906480331) (lf 66528306159669) (lf 10469818396)) (node (lf 35737416622121) (lf 14832836821) (lf 3285391) (lf 138550679928886)))) (node (node (node (node (lf 2617319431) (lf 1876032) (lf 2617319431) (lf 2617319431)) (lf 133603213615283) (lf 1777753) (lf 3260709)) (node (node (lf 936845489248239752) (lf 16912449638) (lf 936845489248239752) (lf 936845489248239752)) (lf 1414163272303001626) (lf 139103053766813) (lf 3473755)) (node (lf 990878240020267148) (lf 56630151012359) (lf 136904835670185) (lf 9664200720)) (node (lf 12416589993) (lf 53331750363153) (lf 66528305946681) (lf 14631067738))) (node (node (node (lf 110510650499207) (lf 16912449603) (lf 110510650499207) (lf 110510650499207)) (lf 7852236853) (lf 123709622509769) (lf 3424567)) (node (lf 14161436819) (lf 68723570860085) (lf 6510338127) (lf 3506535)) (node (lf 53328528777233) (lf 13490512009) (lf 15906480301) (lf 12214255640)) (node (lf 102266058326154) (lf 50033618214931) (lf 70926889558125) (lf 12214255662))) (node (node (node (lf 11476885643) (lf 14362165334) (lf 11476885643) (lf 11476885643)) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3506497)) (node (lf 118209782145159) (lf 139100905906333) (lf 15101296848) (lf 3482023)) (node (lf 1384611) (lf 13691871370) (lf 1666395641519816754) (lf 10940022812)) (node (lf 15906349229) (lf 1089990970819895442) (lf 139104060407996) (lf 12214337590))) (node (node (node (lf 43433863536647) (lf 133055940280416) (lf 43433863536647) (lf 43433863536647)) (lf 35737953542169) (lf 53332555816989) (lf 3490127)) (node (lf 12550643867) (lf 598083) (lf 2007269) (lf 3375485)) (node (lf 56628540137479) (lf 15906611405) (lf 112434676543674628493180980) (lf 138548935098396)) (node (lf 11879653521) (lf 14832803989) (lf 3416479) (lf 117660227125306))))) (node (node (node (node (node (lf 548875) (lf 12483084346) (lf 548875) (lf 548875)) (lf 63225878454323) (lf 12617996333166656897094) (lf 3383707)) (node (node (lf 44533509398543) (lf 868453) (lf 44533509398543) (lf 44533509398543)) (lf 66524816023577) (lf 53332555702301) (lf 3293523)) (node (lf 14698111123) (lf 1876169) (lf 1612345848116297798) (lf 3408255)) (node (lf 1384489) (lf 12322848423588720623686) (lf 139104664576213) (lf 12482723875))) (node (node (node (lf 9597689991) (lf 16912449600) (lf 9597689991) (lf 9597689991)) (lf 6863008549520194945170) (lf 66526963769431) (lf 3359023)) (node (node (lf 3422773267) (lf 138554706460786) (lf 3422773267) (lf 3422773267)) (lf 103366643826858) (lf 139103322218653) (lf 3375457)) (node (lf 10403111055) (lf 5436416071) (lf 1630362445917470794) (lf 9664503824)) (node (lf 1400875) (lf 15101206729) (lf 13872528070709319761976) (lf 1876131))) (node (node (node (lf 2885804043) (lf 1876046) (lf 2885804043) (lf 2885804043)) (lf 12685090997) (lf 9150593986187843240136) (lf 3359035)) (node (lf 47830433718279) (lf 68723839311925) (lf 53332555800657) (lf 3359083)) (node (lf 53330676293649) (lf 15638012041) (lf 1941681) (lf 14362001432)) (node (lf 4094042157) (lf 102158438020455122562727954) (lf 14020102025498824900700) (lf 14362001454))) (node (node (node (lf 95118293049483) (lf 14630559834) (lf 95118293049483) (lf 95118293049483)) (lf 101167352135830) (lf 121510733373595) (lf 3227973)) (node (lf 48932092846089) (lf 35738221944865) (lf 106994141352965631956762658) (lf 3506547)) (node (lf 1876137) (lf 6241787981) (lf 134156727894194) (lf 10469531676)) (node (lf 25841409253391) (lf 7852466261) (lf 8658067553) (lf 123157516910646)))) (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 63225610002451) (lf 119311441748119) (lf 3162391)) (node (node (lf 82209907429036952849055752) (lf 16643981413) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 101717040857256) (lf 105181121517887267174711324) (lf 3424599)) (node (lf 120409073868947) (lf 125358554317000) (lf 1908841) (lf 3539327)) (node (lf 7046766631) (lf 1712209) (lf 9298276040563618513076) (lf 548899))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 66526963769429) (lf 3506479)) (node (lf 10403094675) (lf 102816283967642) (lf 8265136760400524181660) (lf 3514795)) (node (lf 1261710) (lf 7047094345) (lf 1941613) (lf 133050571571216)) (node (lf 32438747488267) (lf 1008921229187940496) (lf 136904835801273) (lf 1335402))) (node (node (node (lf 9597722763) (lf 16643981390) (lf 9597722763) (lf 9597722763)) (lf 1499191) (lf 1117015867454570696) (lf 3522875)) (node (lf 10256777027746147745798) (lf 95509714816837451367415836) (lf 106390194929471084095537232) (lf 3506539)) (node (lf 417827) (lf 58829979639883) (lf 15638077617) (lf 1875992)) (node (lf 11879686315) (lf 133605361377491) (lf 139104664527069) (lf 1876014))) (node (node (node (lf 112711552868493) (lf 133055537627226) (lf 112711552868493) (lf 112711552868493)) (lf 1515577) (lf 120960977617050) (lf 3424585)) (node (lf 32437539397643) (lf 11806492703664571351072) (lf 827491) (lf 3342709)) (node (lf 1026919682631073954) (lf 6241755149) (lf 2007157) (lf 123155772080156)) (node (lf 1360112928808026126) (lf 14832804051) (lf 8657838145) (lf 12214681654)))) (node (node (node (node (lf 89070240874630) (lf 14630469696) (lf 89070240874630) (lf 89070240874630)) (lf 92487031319405306755432466) (lf 972895731106496662) (lf 3522845)) (node (node (lf 7674638247921714299016) (lf 868454) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33539064422427) (lf 123709890977949) (lf 3359067)) (node (lf 85837127663781805736280084) (lf 56630687899719) (lf 13282196222757233557544) (lf 9664053264)) (node (lf 11879653543) (lf 44535523123217) (lf 2039929) (lf 14362001443))) (node (node (node (lf 7305658333200028598407) (lf 868419) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094107701) (lf 66526963769369) (lf 3326259)) (node (lf 14161207443) (lf 35738222026781) (lf 9298167940976408625308) (lf 3408231)) (node (lf 35736342732825) (lf 14027399367) (lf 13429788191944442740780) (lf 286744)) (node (lf 102815948431499) (lf 63228026200147) (lf 136904768684216) (lf 16644333688))) (node (node (node (lf 10403045515) (lf 14362124374) (lf 10403045515) (lf 10403045515)) (lf 1396146674501828646) (lf 51133398278171) (lf 3408193)) (node (lf 12282159239) (lf 139100906021037) (lf 123709890961617) (lf 3309933)) (node (lf 1466531) (lf 99740291179273090748661770) (lf 64329148424243) (lf 16643981336)) (node (lf 11879686285) (lf 1089990970954121427) (lf 139104597410012) (lf 16643981358))) (node (node (node (lf 25839664226311) (lf 15369764960) (lf 25839664226311) (lf 25839664226311)) (lf 35737953558553) (lf 53332555817045) (lf 3408207)) (node (lf 10404368996933625331722) (lf 614467) (lf 1876195) (lf 3449251)) (node (lf 30239724199943) (lf 14832771277) (lf 68727597867093) (lf 10469851164)) (node (lf 35737416622097) (lf 16443449557) (lf 3293443) (lf 12482773050)))) (node (node (node (node (lf 1543626759) (lf 835648) (lf 1543626759) (lf 1543626759)) (lf 102816619585683) (lf 53332287348821) (lf 3309861)) (node (node (lf 1204243) (lf 16241279082) (lf 1204243) (lf 1204243)) (lf 1414163272302936090) (lf 139103322218709) (lf 3490139)) (node (lf 990895282651873428) (lf 56630687883271) (lf 1117020815994978472) (lf 9664315408)) (node (lf 11879653513) (lf 12396576851988690042896) (lf 66527500640313) (lf 15033172003))) (node (node (node (lf 109960827576454) (lf 14362001486) (lf 109960827576454) (lf 109960827576454)) (lf 12416622771) (lf 136904298930391) (lf 3473719)) (node (lf 116560313360530) (lf 33539064438813) (lf 6376087639) (lf 3211625)) (node (lf 53330676293661) (lf 14564335817) (lf 139104127393965) (lf 12482723864)) (node (lf 1417261) (lf 63227757748243) (lf 70926889492573) (lf 12482723886))) (node (node (node (lf 13624369291) (lf 133055269191766) (lf 13624369291) (lf 13624369291)) (lf 101717107957911) (lf 12765570287955624935450) (lf 3522881)) (node (lf 963870385950048390) (lf 851282596235411612) (lf 15101264080) (lf 3359091)) (node (lf 1417379) (lf 1679437) (lf 1666395641519685682) (lf 10469359644)) (node (lf 15906218125) (lf 1744981) (lf 1139544861982818492) (lf 12214362166))) (node (node (node (lf 9731956875) (lf 136354475212896) (lf 9731956875) (lf 9731956875)) (lf 66524816023605) (lf 68725718605853) (lf 3539279)) (node (lf 14698127515) (lf 630851) (lf 57731273482311) (lf 3391869)) (node (lf 88858040197222780681601030) (lf 14832738445) (lf 112434676557187076642734132) (lf 376867)) (node (lf 97318323159184) (lf 16443416725) (lf 3449251) (lf 119859250413626))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483117114) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225475784723) (lf 12617996333166656897046) (lf 3293449)) (node (node (lf 44533509529617) (lf 1876074) (lf 44533509529617) (lf 44533509529617)) (lf 94298575369917379513745432) (lf 68725987057693) (lf 3342675)) (node (lf 12550627467) (lf 1745101) (lf 1612345848116297766) (lf 3441023)) (node (lf 3288670247) (lf 12322848423588720623630) (lf 139104664576181) (lf 12483584058))) (node (node (node (lf 11208302727) (lf 639043) (lf 11208302727) (lf 11208302727)) (lf 8929061901273753084066) (lf 53332287348761) (lf 3408175)) (node (node (lf 5570256915) (lf 138555109113976) (lf 5570256915) (lf 5570256915)) (lf 103366643826842) (lf 139103053717661) (lf 3408225)) (node (lf 10335993998) (lf 5973286983) (lf 1630362445917470762) (lf 15369109520)) (node (lf 32438747504683) (lf 123709085524113) (lf 136905641238745) (lf 835619))) (node (node (node (lf 5033287691) (lf 835662) (lf 5033287691) (lf 5033287691)) (lf 16443187381) (lf 1008925627905638600) (lf 3391803)) (node (lf 47832447000599) (lf 35738221912093) (lf 53332555800609) (lf 3391851)) (node (lf 1335331) (lf 1663051) (lf 1908945) (lf 14630469656)) (node (lf 3288702989) (lf 120410953392339) (lf 14020102025498824900668) (lf 14630469678))) (node (node (node (lf 112710479093899) (lf 15369715802) (lf 112710479093899) (lf 112710479093899)) (lf 828762948696850582) (lf 120410684874907) (lf 3260741)) (node (lf 1269787) (lf 35737953509409) (lf 106994141370980030466244642) (lf 3539315)) (node (lf 1482925) (lf 7315529805) (lf 134156727763122) (lf 10469621788)) (node (lf 1360113478899417126) (lf 5973385237) (lf 8658067521) (lf 12214640694)))) (node (node (node (node (lf 1204363) (lf 548928) (lf 1204363) (lf 1204363)) (lf 63225878437907) (lf 118761685926086) (lf 3162395)) (node (node (lf 114908697059469) (lf 16644874360) (lf 114908697059469) (lf 114908697059469)) (lf 136351858458792) (lf 123709890978005) (lf 3473751)) (node (lf 120409073868939) (lf 1630279) (lf 66527500755017) (lf 9663873040)) (node (lf 3825606697) (lf 53331750412365) (lf 9150688575524852891828) (lf 1335363))) (node (node (node (lf 11208417415) (lf 827459) (lf 11208417415) (lf 11208417415)) (lf 3825639475) (lf 53332287332377) (lf 3522863)) (node (lf 12013707411) (lf 1548349) (lf 9298167940976811344028) (lf 3539297)) (node (lf 1228942) (lf 7047159881) (lf 68726792478797) (lf 136349106503696)) (node (lf 58827831894059) (lf 1728595) (lf 136905574121688) (lf 16241279011))) (node (node (node (lf 10403029131) (lf 16912449614) (lf 10403029131) (lf 10403029131)) (lf 31339772796967) (lf 1117015867454554312) (lf 3277117)) (node (lf 12282159251) (lf 103916399665309) (lf 106390194929471084095537184) (lf 3539307)) (node (lf 811043) (lf 50033081278475) (lf 129757943038128) (lf 835608)) (node (lf 12684992683) (lf 120410953375891) (lf 139104664527037) (lf 835630))) (node (node (node (lf 918828891648401546) (lf 136354072559706) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737953558581) (lf 120960977551514) (lf 3244363)) (node (lf 50031738724379) (lf 11806492703664571285536) (lf 860261) (lf 3252619)) (node (lf 1368103) (lf 14027432139) (lf 68727597867123) (lf 10469810204)) (node (lf 1450033) (lf 16443416787) (lf 3162371) (lf 133053121708086)))) (node (node (node (node (lf 1105927) (lf 15033172032) (lf 1105927) (lf 1105927)) (lf 102816619602099) (lf 118761685827734) (lf 3178789)) (node (node (lf 936845489248256140) (lf 16241279078) (lf 936845489248256140) (lf 936845489248256140)) (lf 32439015923739) (lf 139103053766869) (lf 3391835)) (node (lf 85837127663781805736280076) (lf 56630687948871) (lf 16712016073) (lf 100065222246416)) (node (lf 12416524455) (lf 53331750412305) (lf 66528306077785) (lf 14362632278))) (node (node (node (lf 9740205152083657170950) (lf 16241279043) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3825639445) (lf 123709622509781) (lf 3359031)) (node (lf 12013756563) (lf 68723839311931) (lf 6510338139) (lf 3424615)) (node (lf 53328528777241) (lf 14564270279) (lf 16980484301) (lf 1335320)) (node (lf 102266125508770) (lf 63227623530515) (lf 1121530463204868280) (lf 16912449571))) (node (node (node (lf 11476787339) (lf 15369683030) (lf 11476787339) (lf 11476787339)) (lf 1396146674501828630) (lf 51133398212635) (lf 3440961)) (node (lf 14429642887) (lf 139100906021021) (lf 123709823844560) (lf 3342701)) (node (lf 1859747) (lf 99740291233316286277107722) (lf 63228563054643) (lf 16912449560)) (node (lf 15906250925) (lf 981902380739747986) (lf 139104597409980) (lf 16912449582))) (node (node (node (lf 43433863553039) (lf 15033221216) (lf 43433863553039) (lf 43433863553039)) (lf 66524816023607) (lf 53332555817037) (lf 3440975)) (node (lf 10537361555) (lf 680003) (lf 1908965) (lf 3187075)) (node (lf 56628540203047) (lf 15906513101) (lf 68727597867061) (lf 133051376877596)) (node (lf 35737416572945) (lf 14564368533) (lf 3326211) (lf 12482797626)))) (node (node (node (node (lf 2617368583) (lf 868416) (lf 2617368583) (lf 2617368583)) (lf 133603213631667) (lf 66526426882133) (lf 3326245)) (node (node (lf 1812127763) (lf 16643981418) (lf 1812127763) (lf 1812127763)) (lf 1414162721943142426) (lf 123709890928797) (lf 3539291)) (node (lf 990895282651873420) (lf 118210990497927) (lf 59930565173323) (lf 117657408552976)) (node (lf 15637881001) (lf 15101206733) (lf 13872528070710125199448) (lf 15033720928))) (node (node (node (lf 109962438189190) (lf 14630469710) (lf 109962438189190) (lf 109962438189190)) (lf 12685058227) (lf 136903762043081) (lf 3506487)) (node (lf 1237015) (lf 68723570860077) (lf 6376087631) (lf 3228009)) (node (lf 35736342700049) (lf 15638077641) (lf 1135037413527748780) (lf 524312)) (node (lf 4094009387) (lf 63228026183699) (lf 68727329366109) (lf 524334))) (node (node (node (lf 13624500363) (lf 136353804124246) (lf 13624500363) (lf 13624500363)) (lf 100617327796375) (lf 12765570287405265141786) (lf 3547567)) (node (lf 48930482233367) (lf 1135011022027194524) (lf 123709823844560) (lf 3391859)) (node (lf 1482915) (lf 5436448843) (lf 1666395090623021106) (lf 100066027552796)) (node (lf 8707709976289488486540) (lf 5973385299) (lf 1056863) (lf 12214452278))) (node (node (node (lf 9731956871) (lf 138553498501216) (lf 9731956871) (lf 9731956871)) (lf 66524279119897) (lf 68725987057749) (lf 3211601)) (node (lf 120407060603019) (lf 11953940565911115726914) (lf 57731273482279) (lf 3416479)) (node (lf 100616656707719) (lf 44535523139655) (lf 139104933028083) (lf 1335342)) (node (lf 1466419) (lf 1761367) (lf 3482023) (lf 123157785346106))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 32439284424723) (lf 12617996333166656798742) (lf 3375377)) (node (node (lf 82209907429036952849072140) (lf 16241279077) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 136901614297269) (lf 68725718556701) (lf 3359063)) (node (lf 14698111115) (lf 1876173) (lf 1612345848116068390) (lf 3473791)) (node (lf 3825541159) (lf 12322848423588720590862) (lf 139104933028053) (lf 524323))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 8929043885775664726162) (lf 48934106505241) (lf 3440943)) (node (lf 5570453523) (lf 103366643761306) (lf 139103053652125) (lf 3440993)) (node (lf 10335993998) (lf 7047028807) (lf 1630362445917274154) (lf 9664512016)) (node (lf 58827026571307) (lf 14027399313) (lf 136905641238713) (lf 1335398))) (node (node (node (lf 2885902347) (lf 868430) (lf 2885902347) (lf 2885902347)) (lf 12685058197) (lf 1117015867454570708) (lf 3473723)) (node (lf 47832446984211) (lf 68723839311917) (lf 53332555735073) (lf 3441003)) (node (lf 319523) (lf 50033081294923) (lf 1908913) (lf 15033171992)) (node (lf 7315267629) (lf 133605092925651) (lf 14020102025498824769596) (lf 15033172014))) (node (node (node (lf 95118293082253) (lf 14630568026) (lf 95118293082253) (lf 95118293082253)) (lf 101167352037526) (lf 120960977617098) (lf 3293509)) (node (lf 32437539397651) (lf 11806208974138999439392) (lf 15302680738) (lf 3277173)) (node (lf 1876141) (lf 5436448781) (lf 1099011914909499570) (lf 117658213859356)) (node (lf 1360113478899417102) (lf 7852499029) (lf 8658034785) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 639040) (lf 1335435) (lf 1335435)) (lf 92484965266054652776169490) (lf 972895731106496662) (lf 3293467)) (node (node (lf 792713258540826760) (lf 16912449637) (lf 792713258540826760) (lf 792713258540826760)) (lf 1531963) (lf 123709890977997) (lf 3490135)) (node (lf 8043618171440365453450) (lf 47834058006599) (lf 66527500754985) (lf 85771570872336)) (node (lf 7046832169) (lf 44535523155985) (lf 9298262528114529304756) (lf 639011))) (node (node (node (lf 13355901063) (lf 1876035) (lf 13355901063) (lf 13355901063)) (lf 4094074931) (lf 66526963769417) (lf 3162419)) (node (lf 10403111059) (lf 35738222026805) (lf 9298167940976811278492) (lf 3162467)) (node (lf 10335993998) (lf 5973286921) (lf 68726792478765) (lf 138548129792016)) (node (lf 58827026554891) (lf 50033618231379) (lf 136905574121656) (lf 16241680498))) (node (node (node (lf 11476770955) (lf 119861129461846) (lf 11476770955) (lf 11476770955)) (lf 31339772796951) (lf 1794139) (lf 3350935)) (node (lf 14429642899) (lf 139100906021045) (lf 106390194929471084095471648) (lf 3178861)) (node (lf 1368227) (lf 58829174300683) (lf 1990771) (lf 868376)) (node (lf 15906218155) (lf 133605092909203) (lf 139104664395965) (lf 868398))) (node (node (node (lf 918828892453707914) (lf 138553095848026) (lf 918828892453707914) (lf 918828892453707914)) (lf 31339772813337) (lf 120410617757850) (lf 3342667)) (node (lf 50031738707987) (lf 11806492703664302850080) (lf 893029) (lf 3375481)) (node (lf 30239724216359) (lf 14832738507) (lf 66528306159701) (lf 15369207836)) (node (lf 35737416622125) (lf 14295916693) (lf 3187075) (lf 136351656640566)))) (node (node (node (node (lf 1006706695) (lf 827456) (lf 1006706695) (lf 1006706695)) (lf 133602945179827) (lf 118211594469526) (lf 3195173)) (node (node (lf 936845489248256136) (lf 16643981414) (lf 936845489248256136) (lf 936845489248256136)) (lf 1414163272303001642) (lf 139103053766861) (lf 3440987)) (node (lf 846763051944411276) (lf 47834057990151) (lf 16712016041) (lf 102264245534736)) (node (lf 11342766217) (lf 53331750395921) (lf 66528306077753) (lf 14630469667))) (node (node (node (lf 92918464454791) (lf 16643981379) (lf 92918464454791) (lf 92918464454791)) (lf 7852204085) (lf 136903762043093) (lf 3408183)) (node (lf 14161240211) (lf 33539064504349) (lf 6510338135) (lf 3457383)) (node (lf 35736342732817) (lf 15638012103) (lf 16980484269) (lf 376856)) (node (lf 94569476931722) (lf 63228026216531) (lf 2072701) (lf 16912769148))) (node (node (node (lf 13624270987) (lf 14362132566) (lf 13624270987) (lf 13624270987)) (lf 1396146674501730326) (lf 12765570287955625001034) (lf 3473729)) (node (lf 14429905047) (lf 139100905971869) (lf 15101296856) (lf 3285391)) (node (lf 10773348927599370633250) (lf 120410282221707) (lf 1666395641519816786) (lf 10469269532)) (node (lf 12684992653) (lf 1089988771796639890) (lf 139104597278908) (lf 102266795671606))) (node (node (node (lf 43433863536651) (lf 15033253984) (lf 43433863536651) (lf 43433863536651)) (lf 66524279136281) (lf 68725987057755) (lf 3457359)) (node (lf 10537361547) (lf 811075) (lf 1941733) (lf 3219847)) (node (lf 56628003266567) (lf 14027432077) (lf 112434528969722038816768052) (lf 136349911810076)) (node (lf 11879686289) (lf 16443482325) (lf 3350935) (lf 12482887738)))) (node (node (node (node (lf 4764852231) (lf 16241279040) (lf 4764852231) (lf 4764852231)) (lf 133602945163411) (lf 48934106603545) (lf 3211559)) (node (node (lf 3422740499) (lf 16912449642) (lf 3422740499) (lf 3422740499)) (lf 103916399648939) (lf 139103322218701) (lf 3244381)) (node (lf 8117414155484147122316) (lf 13423403142) (lf 59930564976683) (lf 119856431841296)) (node (lf 15637749897) (lf 123709085556881) (lf 13872528070710125199416) (lf 1876003))) (node (node (node (lf 1138699) (lf 15033172046) (lf 1138699) (lf 1138699)) (lf 12148170901) (lf 136904298930389) (lf 3522871)) (node (lf 30238247673875) (lf 68723570860061) (lf 6376054863) (lf 3309929)) (node (lf 53328528744465) (lf 15638143177) (lf 1941737) (lf 548888)) (node (lf 3020251149) (lf 102157552558725185994768402) (lf 68727329366077) (lf 548910))) (node (node (node (lf 42333143965709) (lf 138552827412566) (lf 42333143965709) (lf 42333143965709)) (lf 828762948696850582) (lf 121510733439179) (lf 3178821)) (node (lf 48932092846103) (lf 35738222010417) (lf 1859683) (lf 3424627)) (node (lf 1417385) (lf 6241755211) (lf 134706483585203) (lf 102265050841116)) (node (lf 26941189349415) (lf 6241820755) (lf 25636634718) (lf 117659958689846))) (node (node (node (lf 79174434898054) (lf 835685) (lf 79174434898054) (lf 79174434898054)) (lf 35737953443865) (lf 53332555767837) (lf 3162451)) (node (lf 120409073885339) (lf 1679561) (lf 57731273252903) (lf 3359103)) (node (lf 92370185240710) (lf 44535523139599) (lf 136905641320661) (lf 12214255651)) (node (lf 32439284441139) (lf 48934106587159) (lf 3514795) (lf 12483076154))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x140a453c3cb0819 0x1412454c2f105ee 0xc2a455c147029a 0x1c0432848ad8676) (w 0x196e300865a915f 0x1bc2458c0e50549 0x22d632a88b38de6 0x1a9a45bc7010c45)) (q (w 0x1bc637886a78de6 0x22e630186ff0bbd 0x1bfa45dc2830b41 0x177c35188bd8e02) (w 0x190a460c4d1117f 0x17f435b46438e02 0x98a462c5091187 0x22f437748c7832a))) (q (q (w 0x188a464c5df117b 0x10cc3a14623915e 0x233613582629197 0x1822467c36d1159) (w 0x5d40f246098d56 0x234e214874691a3 0x177a46ac21d0545 0x5b413448d78e12)) (q (w 0x236e09f873c91b3 0x4a46ec1ad03cd 0x18ba46fc1530442 0x84430a862f8dea) (w 0x35c097421182ae 0x238e13a825291c3 0x1642472c2b505d1 0xcec20a48e7848a)))) (q (q (q (w 0x8ec11148e98666 0x7340e785d491d7 0x23be321865091db 0x204c40a84911045) (w 0x13641f488ce91e3 0x23ce236846b09ae 0x1a9637d86fd0d49 0xa9247ac5150b59)) (q (w 0x1e5400948f785aa 0x1aa635586a891f3 0x23f626788fb8cb2 0x136a33bc6d90ced) (w 0x1aac33c48ff8746 0x18e2315c62b0cf3 0x1bf432945fb8bf6 0x1c0434946398df6))) (q (q (w 0x1922480c6a30d27 0x1bf432245ff8bfe 0x17fe2ff869a9207 0x24163f985eb0ff9) (w 0x204a483c5e510f9 0x4a484c8610bd6 0x1edc00947998f32 0x24363c480129217)) (q (w 0x4a3cec79d0025 0x17dc33447858f0a 0x177a487c61d05fa 0x126c18547058e0a) (w 0x12fc4274911893e 0x17f43144913897a 0x195e32b81e9122b 0x13dc27c82db0ba9))))) (q (q (q (q (w 0x20ea48bc16702d2 0x214248cc83f096e 0x246648c84b9097e 0x1e8e18587a30025) (w 0x246e08181070025 0x168248ec7010c69 0x247432848b5916a 0x13dc27c85d2923f)) (q (w 0x136423388cf1243 0x1bcc34549238922 0x1a1e3808686924b 0x1c1a3c0c7810025) (w 0x18a62ef86290db2 0x1804316492783d2 0x24a634881e90c5b 0x2172495c9250ce9))) (q (q (w 0x24b640887df04ea 0x1fba497c4970615 0x24c63f187df0846 0x21ea499c6fd0df5) (w 0x24d63f1881504ea 0x186410985f10c61 0x21543ca816a8be3 0x1e5632f82fc8c63)) (q (w 0x24de27b84f90ba9 0x1ede44887b702d5 0x17de0ab85f70c39 0x8d617e82350cd2) (w 0x158a30ec57d0b61 0x24ee279893989f2 0xbb249ec0550555 0x424097493f91f6)))) (q (q (q (w 0x250e1e684109283 0x25160a7815304d1 0x42408281010f31 0x25262be8562928f) (w 0x3344a5c1030251 0x19c63808670929b 0x1a244a7c6fd0d29 0x17942f0882092a3)) (q (w 0xc2c1ce84d492a7 0x16cc2c385151222 0x17a442e49558b62 0x25662be85ac92af) (w 0x256e40a85e71041 0x256c2f585e910f5 0x22541db886692b7 0xad4159877892bb))) (q (q (w 0xbb445786fe92bf 0x22be16486ff8bbe 0x258640182b30ee1 0x258e3ba82b3100d) (w 0x259640983b7103d 0x259e3ad82c90fa9 0x25a63b982c9113d 0x4a4b5c77d0025)) (q (w 0x1e440094945928a 0x25b627088768f23 0x25be27984f90ac1 0x1c220bfc14f02fd) (w 0x13e42d747098d56 0x108c3e9497189ea 0x11ec43049738f86 0x1b0a4bac76b10fa)))))) (q (q (q (q (q (w 0x6b414d46c38e02 0xbba4bbc2bf0e03 0x195c177497983e6 0x1b7a32bc5dd03e6) (w 0xdbc1ac497b8de6 0x7ea4bec46b08de 0x18e4175497f8332 0x5d432b49818b8e)) (q (w 0x1b7437e86368caf 0x35406780129307 0x261e27b853c930b 0x262611d82430549) (w 0x6da4c5c1410e85 0x263615282ab039a 0x263e41f84bd10c1 0x18544c8c6f50bd9))) (q (q (w 0x6bc4c9c157000a 0x1f438f4995834e 0x16824cbc109128e 0x1bf436e49998866) (w 0x26760d681ea9337 0x1ace36e86fd0d65 0x267e44e82751039 0xbb24d0c2730e85)) (q (w 0xad44d1c1e70c46 0x124d2c5dd03e6 0x4aa2f6c5ef0bda 0x15ac2e245ef81f6) (w 0x26a62b6855a934f 0x19144d5c6fd0c49 0x26be1418742935b 0x12ca4d8c9a105d5)))) (q (q (q (w 0x9d43a944b387d6 0x23bc14d49b384e6 0x20240d687d291df 0x21e425c8848936b) (w 0x1f8c25c87dc936f 0x26ee084846a9373 0x263c25a84b91079 0x26f60ba8256931f)) (q (w 0x192a4dfc17503d5 0x15b42e346018c02 0x266613b89988c97 0x203a4e0c1750a11) (w 0x17f431d49c3856a 0x82415587fc8bfb 0x9d417749c583fa 0x27262b585d2938f))) (q (q (w 0x15ac4e5c2ad0bad 0x273e02a812a939b 0x24ba4e8c2730e8d 0x274e233892f892a) (w 0x16324eac91b08dd 0x247c12a49d787e6 0x26ac36e49d985d6 0x155c29589c88dbb)) (q (w 0x11c42b585d69357 0x42e085846a9393 0x191c364c6d90d91 0x9242e946478a52) (w 0x17f435b46d98bb2 0x174c124858c8bfb 0x82414c46b78bb2 0x27760d6852693b7))))) (q (q (q (q (w 0x18dc362c6fd0d89 0x1e7425c879093bf 0x278e1f683d693c3 0x17624f2c4e10a51) (w 0x26bc17549e78a56 0x1b7c37986c693d3 0x27ae2ab85230dbf 0xaaa4f6c601052d)) (q (w 0x5d412949ef8212 0x27ce1fb85d893e3 0x197c33fc6f50cfd 0x27de2b585a093eb) (w 0x26324fcc56d1099 0x16b24c6c2ab02a2 0x12fc40749fb8a16 0x9dc41049fd9022))) (q (q (w 0x280619a831e93ff 0x4a2501c4170822 0x12f440980d71236 0x233e46784d8940b) (w 0x4b2232c465025d 0x11ba503c02d0052 0x1e245024a098796 0x1ad2502ca0713fa)) (q (w 0x231c0bf46b58de6 0x2816502880e918f 0x1d82503c48f0615 0xc420b4a0b857e) (w 0xfc41854a0d805a 0x28462708508941f 0x12f44098a0d13a9 0x27564fe8789101e)))) (q (q (q (w 0x204c509c4bd101d 0x27544fe83c5142b 0x28143c48180942f 0xab42eb88228303) (w 0x168414c856b0ada 0x180c2fc86ef0c8a 0x82412986350c6e 0x11b407281090fe6)) (q (w 0x20841858277091e 0x106421d84390e7a 0x1f640b688190bba 0xf2c40f8a17140a) (w 0x275440784bd1026 0xb4018841513fa 0x203a2fcc9fd0302 0x17e431ac8150972))) (q (q (w 0x15b42d688208bf3 0xdbc23549d58ad6 0x285e081812e940b 0xb401484651419) (w 0x60440784bd1026 0xc2a0c0c9fd0bf2 0xc2a232c3f30682 0xb6a2fcc4350872)) (q (w 0x99c3ec4a1983a2 0x205250dc26b04ee 0xdbc40784b909b2 0x4bc02d835906da) (w 0x287e220830a943b 0x233a510c15f0519 0x105c20a83e908be 0x204c25c88151032))))))) (q (q (q (q (q (q (w 0x203c25f8811097a 0x104450285f888bf 0xac48d8013079a 0x15c3c4881908be) (w 0x204c25c8815143a 0x203c25f8811097a 0x20642fc84d688bf 0x288e0d687f2943b)) (q (w 0x2874512c39d09b1 0x105250ec63513fa 0x2054409848f0bf2 0x206440784b9097a) (w 0x163a50ec9fd143a 0x289e2d685b3048a 0xac05c80550025 0x11bc09782a5054e))) (q (q (w 0xab415f87f30212 0xf2c4fe4a298f12 0xcd420889fc9457 0x24f40094a2d943a) (w 0x204410483cd0fe6 0x156c0fe82690fb2 0x12fc37c86030db6 0xac4ea880f0b8e)) (q (w 0x1184515812f103e 0xcdc5148a2d075a 0x123c3b0830b066a 0x11c44788493091a) (w 0x6043c488190bba 0x204c2608a1d08be 0x117c233418189b2 0x180e2468a0688bf)))) (q (q (q (w 0x16820c0ca130301 0x27562b686db8852 0x117c1e2839d0615 0x28740c083331032) (w 0x12fc40884bd1026 0x123450a445f901e 0xccc22f83730616 0x18d450e88190302)) (q (w 0x117e270881c8303 0x23fc1854a139036 0x123c50ec5f9091a 0x2612514c8190c6a) (w 0x28b60c08a2b8f12 0x119a517ca2908d5 0x28a45168a2f00b6 0x28be0cc828a945b))) (q (q (w 0x13524d5c9ab0a45 0x11b41ab830b0746 0x28a431a8819020e 0x28b41e281810816) (w 0x6060c08789130a 0x16b231ac5fd04ad 0x8ec14547898ad6 0x6060c08a149453)) (q (w 0x27f250ac6c90a4d 0x231c13441818302 0x4a4516c0b513fb 0x1cd40094a31819a) (w 0x1e6425e87908e6b 0x210c25e88649467 0x144c8865e946b 0x81c4c9465f85fa))))) (q (q (q (q (w 0x9242c8499183fe 0x12f44364a378b9e 0xe8c1854a399096 0x28f61f584d69477) (w 0x289a0acc1590025 0x4aa51fc5ad09f2 0x12f43ee4a4180f6 0x12f43a24a438fc2)) (q (w 0x137c2b14a458e82 0x292651285f8948f 0x135a525c21d04d1 0x1124526c4db06e6) (w 0x20ea527c2ff060a 0x244e489883d0976 0x210a528c26b04c1 0x25f2529c855097e))) (q (q (w 0x40c0948a558166 0x12fc47c4a57801a 0x4a40138a598f22 0x297610e82aa94b7) (w 0x1532487c90f02ad 0xcec26b4a5f83da 0xab42ec4a6189b2 0x29961f985d294c7)) (q (w 0x299e1ce85410616 0x29a642384bf10b1 0x29ae38e84bf0e35 0x29b63e084bf0f85) (w 0x23fa537c57d0ba5 0x6b44234a718882 0x29ac0f98a6c94e7 0x7cc3e04a758302)))) (q (q (q (w 0x12ec3e24a778e36 0x5d43a64a798f86 0x173c12482dc94f7 0x139e27984e694fb) (w 0x29fe2f185eb1045 0x12ba49fc93f0999 0x1042256c4ad060a 0xfdc2b044af8796)) (q (w 0x2a0e1e4846b1503 0x16c2542c4910bad 0x1042543c5ad033a 0xbba544c417066a) (w 0x55a48fc255123e 0xdec04945f18be2 0x28142374a8b86e6 0x2a3610e8568940b))) (q (q (w 0x1682547c39f09b1 0x15b445ec5df117a 0x2a4e45f84cc9523 0x115c54ac94f0e05) (w 0x178c23b8a978bbe 0xd3432f4a99896a 0x16c1ac4a9b868e 0xbaa54ec46b08ce)) (q (w 0x163254fc5e50592 0xbaa550c2410abe 0x14f245ac5e9116a 0x424152453d86f2) (w 0x14a414a855c9547 0xee41d7865e954b 0x287e21f8a1e954f 0xa8a554c39d1475)))))) (q (q (q (q (q (w 0xf2555c2410492 0x8e04c80950046 0x1332556c47708b5 0x1b8a557c4591202) (w 0x2ac634d85570d56 0xd4c2fa864f0cdd 0x8742b14353800a 0x1a2c35384cc8cdf)) (q (w 0x1a9e15587ba8d17 0x1342559c4791525 0x10cc2664ab58722 0x49603d8124956f) (w 0x1a3a55cc19302fd 0x101c384c5df0e12 0x1c0c2ef4abb862a 0x2afe2428a92957b))) (q (q (w 0x11e43ea82d50eb5 0x11dc5494ac188ee 0x2b1621987369587 0x177c37d86fd0e05) (w 0xbf2563c5c30df7 0x50439b46698cd2 0x10a439b4ac98f7a 0x2b3621287369597)) (q (w 0x135a347c6ab0d1d 0x2b461f98acf87ee 0x177c14e86010e15 0x2b4e32d8a9e853b) (w 0x197431f4ad58d5a 0x177c12a870b0c7f 0x2b6602b812a95af 0x246a56dc2bf0eb5)))) (q (q (q (w 0xbc208491b8efa 0x5045494add881a 0x2b8656687c295bf 0x177a571c2bf0531) (w 0x18fc12c47078e0e 0x2b7418f840c95cb 0x16ca574c41915cf 0x10ec26a4aeb8512)) (q (w 0x2bbe016817e95db 0x2bba578c26104c6 0x2bbe130826302c2 0x1362579c37509b1) (w 0xa0c39b4af586f2 0x28f61f48a3c95ef 0x99a565cacb0805 0x2cc1314af98332))) (q (q (w 0x160410b856295f7 0x198e33182fc95fb 0x191632286fd1579 0x9241524aff8536) (w 0x2c0e1f685ac9603 0x98a3bec77d1309 0x2b3426549858b52 0x171c23884d6960b)) (q (w 0x2c2605e812c960f 0x135a585c56b0b8d 0x199c17e4b0d8832 0x15a412085908ccf) (w 0x62c2894b0f8ac2 0x2b9a0c5c5030a12 0x27d417e4b118876 0x1a6e355869a93eb))))) (q (q (q (q (w 0x174a589c10d08dd 0x10d45734b15892a 0x2b5656a84cc962f 0x4a257bcaf70f79) (w 0x191414c4b19816a 0x2c6e24d85d28c8b 0x174c3ea4b1d8b06 0x133a58fc47108ee)) (q (w 0x2a5422c48bf917e 0xfc426d4a958bbe 0x174a591c4d91643 0xc541c14b259222) (w 0x2ca60728128964f 0x1c0c37e869508b2 0x14c09646958bbe 0xa0c45a46fd8252))) (q (q (w 0x2cae526830a8e07 0x100a596c29b0f75 0x5542734b2f8e12 0x8a60a9822889cf) (w 0x163a2c6c4f90b19 0x54c113458f89f2 0x6d60a881b4844f 0x162a0dbc151036d)) (q (w 0x54c112458b89f2 0x88e0a98222844b 0x1642473c4f911cd 0x5440dc459189f2) (w 0x146e27a851a8373 0x1192475c15311d5 0x13e44eb446589f2 0x2a8627c8aa093af)))) (q (q (q (w 0x144251bc3f7146d 0x13c42bc451189da 0xd5617983548af3 0x15ea289c4ed0a25) (w 0x13c42bb457b89e2 0x84e0a582128aef 0x5ea107c14b041d 0x13bc299417b828e)) (q (w 0x14c627785308a67 0xefa1e1c2f50785 0xbd41e043bf85ea 0x138e0a684e28783) (w 0x2662272c14d09c9 0x12d455649998bce 0x8460a58210955b 0xd4a50dc2831435))) (q (q (w 0x5244ca435385e6 0x2a6e1798a9a932b 0x24fa533c4d314cd 0x12d4561493f8bd6) (w 0x2a9e17a8aa69587 0x2552557c4b5155d 0x1794457495592e2 0x17ce2f98004915f)) (q (w 0x55a002c5f50009 0x185c0ab45f58c2a 0x185e30c81568c2b 0xbf20abc61b02ad) (w 0x199417e46198cc2 0xcc6335833085fb 0xcc22efc70b0bbd 0x1aac30843318de6)))))))) (q (q (q (q (q (q (q (w 0x184e32e86128c23 0x182a30dc6f50d5d 0x1bd4306460b8dea 0x185637b86148c1b) (w 0x1af230cc6f70c31 0x1bb4331465d8dda 0x188636b86208cc3 0xbf230bc6d70c2d)) (q (w 0x1a8430242fd8dae 0x183e350860e8c0b 0x17ca331c6a10d05 0x1a8433345f38d42) (w 0x18ce32786328ccb 0x4a002c64f0009 0x574009414f829e 0x5560aa801282bb))) (q (q (w 0x4a0a2c1450025 0x54c009415182a2 0x56e0ad801282a7 0x4a327c78d0025) (w 0x1e9c00946678f42 0x1a0e3d780128cd7 0x4a350c7590025 0x1eac00946ab8f66)) (q (w 0x4e38880128d5f 0x5aa005c00b02d5 0x440b5400f801e 0x5ae17b84e28023) (w 0x5aa271c2f709c9 0x13ac271416b89d6 0x13961f68aa089c7 0x239235ec4f9146d)))) (q (q (q (w 0xe8c53346d78bca 0x1bce2f18ac28ddb 0x1f0437ac34b164d 0x139c56885608def) (w 0x1c462a285ac8e17 0x1f2c1858a3d0e15 0x1bde1c586f68e17 0x23aa3acc0ed15c5)) (q (w 0x139c2b0478d84b6 0x96012817e8f43 0x9a23d3c0b90ac5 0x2c0a947ab8052) (w 0x1e9c1ea47af801e 0x13623d9c5610f4f 0xe7422c88e588e2 0x235c34d812901ca))) (q (q (w 0x1f1425e87c0946f 0x127c5798b24947b 0x28f451b4a678faa 0xeb43e28a4d0816) (w 0x28de18280b907aa 0x158a550c2b305d5 0x1e8438584e7146e 0x128437b84d8946f)) (q (w 0x19dc48187590eb6 0x2af2561c707157a 0xd2c54b4ad1929e 0x1f2c2f08a66952f) (w 0x2c9e526870a94cf 0x1f4c593843b0f4d 0x139c51b856114ce 0x28923d3c70b060a))))) (q (q (q (q (w 0x1f2c5878a37893e 0x299e385830509ce 0x2cc6286850f121d 0x4ac094802701b5) (w 0xd4429785229667 0xc4c3328aa702ae 0x61c13781790a02 0x2b5c12c8407075e)) (q (w 0x8743dc80c5080a 0x1eec362868f0c7e 0x2b0c55e88d70bbe 0x10ec3e18a790e6e) (w 0x15a40fe8b270832 0x139c3bd87bf0f92 0x1f14385835b0f9a 0x299c2be87d50f9e))) (q (q (w 0x34c55c41798f4e 0x171a137c26304c2 0xc4e23884a115b6 0x5941a8c059036d) (w 0x1af42c882a50546 0x2cc4fe4a679222 0x2dc4c64ab98012 0x22e43284ac3801a)) (q (w 0xc143e58a6695b7 0xe740bc84d90abe 0x22e2533c70b0f4e 0x1f5418986f9147a) (w 0x1eec26c87cb1222 0x15ac385839d14ce 0x2ae43dc43138f4e 0x235c3478405018a)))) (q (q (q (w 0x1f0c53c83d50e6e 0x2c9c20c83130876 0xc140bc83ad0abe 0x1f520bcc7a70e16) (w 0x1c2c3e985e1146e 0x1f542f287bc8627 0x1e9c0bc83130afa 0xc4e1b684d882f3)) (q (w 0x4243d3c35708d9 0x1c2c2478a24946f 0x24ac1c4417982f2 0x28961f58a808e17) (w 0x28f62b183ed0ad1 0x1c4533c0e50255 0x2c9e07c82a49503 0x46259ac2c70bed))) (q (q (w 0x2cde07b812b0096 0xf5259ccadb05dd 0xc142244b3b8166 0x2cfe26f8568967b) (w 0x47405482470175 0x2a3a054c1290232 0x1540db42478942 0x2d0e0c785f69683)) (q (w 0x3c008800b12d5 0x2d1e1d68564968b 0x14ec1a84b4983fa 0x2d2e2ec82a50546) (w 0x4b25a6c009021d 0x127c26c4b4f80e2 0x7f41d68b3e96a3 0x291e0fe8a46967f)))))) (q (q (q (q (q (w 0x98a5a9cad108b5 0x23325aac21f019a 0x2cf426a4b5783fa 0x2d661b68466967b) (w 0x2d6e2ab897b0ce9 0xedc3e784e10dee 0x5e43e88ae70f86 0x2d763e084bd0f9a)) (q (w 0x2d725afc3bd1535 0x1f442b683eb07e2 0x1f4c24d87d502f2 0x1f2c185848d0f8a) (w 0x1f2c590830a96bb 0x1bec2e34b2196ba 0xa8c080822696bb 0x1a6c35c4b61854e))) (q (q (w 0xd2c18a850308ae 0x1f3c3e084e116c7 0x2c443e14b65876e 0x1f442d6850b16ca) (w 0x1f141f5847102f2 0xfdc1f887cd091a 0x2d9659087cb0616 0x29e25b3cadb05d5)) (q (w 0xfac5908b651622 0x29e63e5830b091a 0x115c2ab851d0b85 0x154c22c4b219266) (w 0x135a3acc5c70eb2 0xc3c54d4b6594f2 0x2dae33286be96d3 0x2d6a5b6c0050d81)))) (q (q (q (w 0x1f5437b84e10ada 0x136437687cf0f9a 0x1f443e183b70f96 0xc2c21a8a7902f2) (w 0x1bde3e98b650f96 0x100c5b7c3150f99 0x14c433286d296e3 0x185435d85108a63)) (q (w 0x148c364868c96e7 0xd2c18a84e10806 0x1f40964b75876e 0x2de6084846c96ef) (w 0x2bc4b54b7b868a 0x25aa5bec41115ba 0x119c23580af00b6 0x2a725bfc41115ba))) (q (q (w 0x1f145b28b8187d2 0x29e43e5830b0dee 0x2e0e069812c8def 0x1bdc26b843514d9) (w 0x1bde53c87cb0616 0x4a253cc0711611 0x2e160728b09817a 0x2e1e14182b51169)) (q (w 0xc2c37b843f16c9 0x151458146f78f96 0x174a5b2ca9d1607 0xeb42084b898b0e) (w 0x9ac2b585b09717 0xad437f4b8d8b8e 0x11ec0768758971f 0x2e4652686f68eb3))))) (q (q (q (q (w 0x163255cc0b91571 0x7f41524b938492 0x25ec34b4b9581ca 0x2ac655884568d2f) (w 0x1cdc54882830f79 0x1f4c0bc87d10832 0x174c5c985d8972f 0x1bdc24f8af29727)) (q (w 0x127c0bc83051726 0x2e445cb87d50dee 0x2e461d6840c95e7 0x14a429181c10a65) (w 0x2d163e58b44972f 0x115a1e0c9f50781 0x2b9c3e783ad0696 0x17625cccabd129e))) (q (q (w 0x132a560c4711582 0x1aa4201845706fa 0x2af446b8925129e 0x13843e64b9b8e0a) (w 0x1f3c1a5852b0a46 0x16740c88510973b 0x22cc2708551117a 0x1aec3688b970e0a)) (q (w 0x2a5c1d986190cc2 0x144655e86c50696 0xc2a2a8c2eb0f79 0x49a5cbc4a5094e) (w 0x11325cfc0e500e2 0x17dc36a4ba1860a 0x29961f88a649747 0x2e4a5d2c1f71689)))) (q (q (q (w 0x2a9422e4ba794ca 0xe441c68510954b 0x50417545118996 0x103405983d89753) (w 0x2b143e94bab882a 0x6442978156975b 0x16742e185c70466 0xecc2b68a910cca)) (q (w 0xe343e78a970a22 0x24cc5d684cb0722 0x1c1455e86a91166 0x1dec3df87c911ae) (w 0x5043de45118fa6 0x29941f68ae6975f 0x2e7435b85d30602 0x2e763ea854f0f96))) (q (q (w 0x2e743e183b716e1 0x235c55e868f0d8a 0x2eb4288847708e2 0x7b417787bc8a23) (w 0x2e765648a9296e3 0x6c1c44bb1975a 0x5aa5d9c317080e 0x2ed61c48529062a)) (q (w 0x2ede2d182370af1 0x2ee62c183c70ac1 0x15425dbcbb70b39 0x196c45e85790472) (w 0xe0c2638af70bbe 0xbf43738bb709f6 0x148c5dc830b0642 0x14d43e784e70696))))))) (q (q (q (q (q (q (w 0x1efc3e487cb0a56 0x1f5423984750fa2 0x1b1438288b308ee 0x1f3446b8679157a) (w 0x22f457b87d28aa3 0x1f4c2a88b1f0ad6 0x14465d685111762 0x154629585270f9d)) (q (w 0x176456082ad1659 0xe4455380430aa2 0x114c5d983830712 0x1b1433c840308a2) (w 0x2af446b8601124a 0x1f3418a85df0e0a 0x1dec3e485110f86 0x11dc3ea847508e2))) (q (q (w 0x158a288cbad1762 0x14d454e45518b0a 0x5c128817a95ef 0xe1c28385a30312) (w 0xbf41c8850d0662 0x1ad43df87c90c42 0xb1c3de40179166 0x1434119866502ae)) (q (w 0x2a442ce85c50322 0x5c34083c30ada 0x14ac57b87d50902 0x1f143bd87bf0f92) (w 0x2af449988b308e2 0xf7c1d688d70cf2 0x249420184070142 0xe0a0c4c3150e0a)))) (q (q (q (w 0x2a72119c36306be 0x1422128cb93060a 0x138413a8bb302f6 0x119c3e787bd068a) (w 0x25cc20183ad0fa6 0x120bdc7c3062a 0xe1c1c180450036 0x186430f817a8663)) (q (w 0x2a442ce81910a1a 0x153c12887d50ada 0x8cc00b86810786 0xeb41ef80a10312) (w 0x22cc33c8403080e 0x1c1446b89250d6a 0x1f4c3df87c9062a 0x1f0c23885110f8a))) (q (q (w 0xa040ab401792e6 0xbb4177822b058a 0x7b40fc87bd168a 0xf0a0bdc77b0f92) (w 0x62620184070142 0x2841e183310d09 0x1992162c403080e 0xfb45c943318722)) (q (w 0x1f32128c2510ba6 0x27d40c44017802e 0x5ee0fb817a8787 0x25aa30fc0fb08d5) (w 0x4a402b807d0166 0x1886095846b08da 0x122a342c1350e6d 0x1582245c6610d3e))))) (q (q (q (q (w 0x29c1df469f875a 0xbb21dfc5590aae 0x55c16385c5038e 0x1f2426387bd04f6) (w 0x1141aa49738ef6 0x13ec27083870706 0x19b433f8973077e 0x143433086650f2a)) (q (w 0x2a442b6859d0a1e 0x177c32d87bf0f92 0x24cc38288b312f6 0x120446b8679157a) (w 0xf2c30f435588fa 0x13ee242875b08e2 0xff43e983550f99 0x1f1400b84fb0fa2))) (q (q (w 0xe401943558a22 0x246c06a807d063a 0xdf4389850902da 0x11b456484d1072a) (w 0x1f342708523068a 0x1f3c54e83c50616 0x1f2c128852b0a6a 0x1c1435a801708e2)) (q (w 0x235c3548abd0d8a 0x14443e283550faa 0x5ec2a640338a9e 0x2edc2858a9d0a6a) (w 0x1f2424586650dd2 0x1f543e284710f7e 0x2a7417f844c8073 0x131c389803907b6)))) (q (q (q (w 0xe2c1c8838d072a 0x16c5be84c10fa6 0xf2c238846b08ce 0x105a01cc7c50fa2) (w 0xe41c1830d0efa 0x119c235834500b6 0xd5401987d10796 0x235c32d88b30cf2)) (q (w 0x5c23885df0e0a 0x113200bc5110f8a 0x105c1f98033866a 0x5a01cc0d10aca) (w 0x2dfa00bc7d3158a 0x1974368417b8796 0x5e00b8b9c84a3 0x13321aac5f70d81))) (q (q (w 0x19762e385118d4a 0x5a336c6850eb5 0x4a200bc7d3158a 0x15ac2b146a58212) (w 0xaac16981b692e7 0x15942e782a493eb 0x16444738aee958b 0xa9c11e82269593)) (q (w 0xc741854aef8556 0x2df617f8ba0965b 0xf5a5bfc65105dd 0x23ca5cec46d016e) (w 0x2e8600b87c70f96 0x2e825d6caa909b1 0x2eb25d0c3d7016e 0xc0400b87c70f96)))))) (q (q (q (q (q (w 0x2ede295854c9763 0x2cf637b839d1679 0x123c3e283b7152d 0x1bdc3e78b3d08e2) (w 0x1f443e180170f8e 0xbfc5d08a9c967b 0x259c3de4ba18602 0x2e8423884930b8e)) (q (w 0x1f1c3e987d10ada 0x24cc3ea8b3d002e 0x11c45d84ba1957a 0x2e843e283b7152e) (w 0x1f443e18b3d0f9e 0x2e8618a8402967b 0x2b2a5d8c3ad0805 0x139c18a8b0f075a))) (q (q (w 0x1f2c38289250f9a 0x5e418087c30fa6 0x2b2e00b87c7167a 0xf5c561c0b91585) (w 0x2eee18a8406967b 0x2ef65d6843509ad 0x2efe18083331755 0x2bce579843911fd)) (q (w 0x2b2a5e0cbbf09b5 0x2b2e00b87c715e6 0x1bdc1ba83051725 0x2a6a5e1ca6109b2) (w 0x102420e8bc5862e 0x3a409480bd080a 0x253c22c845701ca 0xedc3828abd124a)))) (q (q (q (w 0xc843e9877b0f92 0x1f0c21c8bc081d3 0x12443ad87c501d2 0x2f0c23889110946) (w 0x5c3e38acb0f96 0x14d45c940e98fa2 0x2f061ac846c883b 0x2a741eb800d016e)) (q (w 0x2eee05e8bba9787 0x116c07281290f9a 0x1c1455e8925129e 0x10643e187cf0696) (w 0x1f1423888ff15e6 0x3a40bc8a610922 0x5e56580170f8e 0x25ca074c21d04c1))) (q (q (w 0x2734175497389be 0xeb430f4acb917a 0x1214201875b0c3f 0xc543828a93124a) (w 0x2f1e13582ea95e7 0x1cdc03d813f0e25 0x1f0c094812b0efa 0xc7618e84148efb)) (q (w 0xd145e4c5bd0a45 0x3ec33f846d077e 0x130c3ad879515e6 0x1efc3e4848508fa) (w 0x1c144bd84e10f8a 0xe341c88abd0d8a 0x188607d862095e7 0x1f544b38b8d153d))))) (q (q (q (q (w 0x177c32d8abd1266 0x106431087bd0eb6 0xe543898af31526 0x259e00b87d50f8a) (w 0xeb41a28bc90aad 0x1d6c07d846b08da 0x259c2674af3890a 0x25ec36286a915e6)) (q (w 0x13843828abd11ae 0x1f543e787c50f9a 0x25ac06787c292cf 0x62c013807b062a) (w 0x199435f81290256 0xe443df87c908fa 0x2f2e1ca8713071a 0x1ec4b580cf15c1))) (q (q (w 0x25ae094812b004e 0x5c2c98bcb1526 0x1c4c38286b50faa 0xfbc0544ae1872a) (w 0xd140258b3708d2 0x1c4013838500fe 0x3ec094812b12d6 0x1f1c4b387d087df)) (q (w 0x1a14310875a92cf 0x19b2310c3950e26 0x1aa457984cb07de 0x235c4bd86c50cee) (w 0x13843828abd0e0e 0x1f543e786210f9a 0x1886038838687df 0x1f143e883ef12cd)))) (q (q (q (w 0x14d42e943ef8f8e 0xeb42b58a9d12cf 0x26aa4b5c55d0ab2 0x11ac23683ad068a) (w 0x8245c187b89357 0x42448d87bb00fa 0x25ec362896b1356 0x1f342708705157a)) (q (w 0x25ae3e783950e26 0x9a4133823b0451 0x105418a87c295e7 0x9a40b680310a12) (w 0x7f410487b901a6 0xa644e685589707 0x246c20c87bb1706 0x26ac26880e50212))) (q (q (w 0x25ec48186c50d52 0x1c1455e88d70d6a 0x1f444b587cd09c2 0x19b24b5c7c50f9e) (w 0x25ec36289ab01f6 0x1f342708705157a 0x1f1c3e883ef12d6 0x2b8a1f7c7cf0f8a)) (q (w 0x3ec3dd875b1706 0x19b607281091236 0x133c5498ae10832 0x240c38286b50faa) (w 0x246e46b86a9157a 0x3ec3be8bbb0251 0x25ae26486850eb6 0x1df409583150c41))))))))) (q (q (q (q (q (q (q (q (w 0x25ac26584190cda 0x240c33b86a91236 0x1c1c46b89250d6a 0x1f342708705157a) (w 0x188623887cf0faa 0x9ac336c4190b61 0x27361758a931237 0x172c1358b710a99)) (q (w 0x106428a85ad0b66 0x11c42678a930716 0x196c46b86a9002e 0x12643ad86850bbe) (w 0x1f2c1f78621125e 0xfbe3e287c70fa2 0xc2a310cacd0805 0x132a342c43d086e))) (q (q (w 0x289a3adc47d0836 0xdcc4564ae187ee 0x145451348ad87e2 0x2e742334ae38602) (w 0x2e0e1218b4496e3 0xbb25cec2b505d5 0x2f241df4bbb856a 0xefe0c5831506fa)) (q (w 0x2f262c482870b5d 0x2f2e2c482cf0bad 0xcf6180833d144d 0x136a5e6c4d707dd) (w 0x123c37b87cb067a 0x5c1f787c5179a 0x140c2858a3e979b 0x2f4624884d6979f)))) (q (q (q (w 0x2f361f787c5179a 0x2f4e382897b0aad 0x2dc25eac3ad1409 0x287c247843f119e) (w 0x2f3421d87c50f96 0x9a21f7c3ef002e 0xa1c2d848cf8436 0x2f5e16c85d8979b)) (q (w 0x1bda5ecc1990b65 0x197a37bc301060a 0xc6418880470a5a 0x138428185290a46) (w 0x1ad43628aad0f9a 0x2af41d983bd0d36 0x1f2454b88d70e0a 0xd2c3e8877b0f7e))) (q (q (w 0x142c1f784770f9e 0x289c1808ae697b7 0x2a5c1d683b70f86 0x1f3c3e880170f96) (w 0x1f545ed83ef08ee 0xef40024a278f8e 0x19a43dd8aa50362 0x1f2423a84731582)) (q (w 0x14ac294877b0f7e 0x2e4454b4aa58a46 0xc6418887c3154a 0x1384281830d062a) (w 0x1ad44bd86c50f9a 0x235c3828abd0d36 0xfbc3e7834b0fa2 0x2e462858a270f8e))))) (q (q (q (q (w 0xa4439b8ba90f79 0x16cc2b5826b0ab2 0x14ac56087bb0b5a 0x1f3427085230a52) (w 0x2af4328897b0d8a 0xd2c3e888b90e0a 0x289c3e383ef0f9e 0x1a9a513cb91002e)) (q (w 0x15ac2ac81fd052a 0x14a407281a30b5a 0x1a6c4bd86c508b6 0x138446b8705157a) (w 0x5c5c88a270f9a 0xfbc3e7834b0fa2 0xc545d587c28d4f 0x1ad45e78a27861a))) (q (q (w 0x113c3e684e10e0a 0x5c1f787cf0fa2 0x135a560c6a70dee 0x9442994b919222) (w 0xcac1b281c10316 0xe0c28185230a52 0x2af433c86b50d8a 0x138451388d70e0a)) (q (w 0x1bdc56085b70f9a 0x1f243e7834b0d4e 0xfbc22780170b26 0xecc5af41c18fa2) (w 0x10145c2845c84a3 0x1bde5d784cc8d4f 0x1bca513c3b71741 0x106439b87c7175e)))) (q (q (q (w 0x1f1a560c3ef0382 0x1cdc45c86a30dee 0x2a9237bc1c10832 0x13841a583190622) (w 0xe4400e8aa496bf 0x2d7c1c183890a12 0x138456087d50dee 0x25ec36287cf0696)) (q (w 0x2af433c869b0d6a 0x1f1c3e688d70e0a 0x289a37bc7d107de 0x1a6c35347098e12) (w 0x1f3c1a588d70d1e 0x1bdc21d87c3076e 0x1f441f781c10832 0x26142b141c1802e))) (q (q (w 0x1a9e2c08bcc87df 0x29ba37bc3d10ad1 0x7dc2a64985925e 0x2c7a29cc539154b) (w 0x7642eb4ac18a6a 0x116c10e88b0963f 0xab415a86930f76 0x50426689810d46)) (q (w 0x9ac39b87bd084a 0x7042d685b30ad6 0x119a3ddc477002e 0x29ba458c37906e2) (w 0x22c43424b5f892e 0xcdc57348b18796 0xdcc1854ba1881a 0x2f3e10e82a4979b)))))) (q (q (q (q (q (w 0x1a6c55680e50ef9 0x1f3c1a588d70de6 0x1df620c87c707fa 0x11c02086b11769) (w 0xe441c68aa70cca 0x1b142658bb3155a 0x1a8c33c868f0d36 0xd2c45c88d7157a)) (q (w 0x1f0c5cd83af0f9e 0x1efc3e484770efa 0x1f1c0e0854f0ef6 0x2ebc549477d8832) (w 0x10643e3873709f6 0x13ee0e0877d0f8a 0x139c18a8bb10ac1 0x1d6c1624b9b8f9a))) (q (q (w 0x1f1c4b58a92858b 0xf0a3adc8d70d1e 0xe441c6875b08fa 0x1a3c3e68315058a) (w 0x22e446b86a30cf2 0x1df43e284fb0f86 0x1dec3df87c90faa 0x10643e381c10a9e)) (q (w 0xeb45608a968787 0x1f2c34284e70ac2 0xf0c00b857d0f8e 0x1f0a27dc7cf0382) (w 0x235c34784fb1736 0xf0c00b857d0832 0x22c45af44fb8382 0xeb4597475b8d0a)))) (q (q (q (w 0x1f3427383150ac2 0x13ec3e2875b0f86 0x1f2c20c83c30afa 0x2a5a1e1c0170382) (w 0x13ee3e784e70d3e 0x1df612d8ad70f71 0xf0c00b85151731 0x1f543e187c708ee)) (q (w 0xf7419283c09163 0x2e924b5c4cb0706 0xe542a687130332 0x2944b58ac18716) (w 0xd2c54b852d155a 0x16042e1852b0f9e 0x22c42d685b30ad6 0x1a8c37c86790d36))) (q (q (w 0x1efc3e488b911ae 0xf0c00b81c10a9e 0x22c63e387d508ee 0xe34020801d0cbd) (w 0xe241d783b90722 0xd2c54b86f5155a 0x235c34d867908ee 0x141c3e7896b862a)) (q (w 0x1c143e686b5062a 0x1dec3df87c90a16 0x7f41294b2f8f8e 0x1f34273896b0ad2) (w 0x16cc3dd826b0f72 0x1f3c1a58a97075a 0x1efc3e487050bf6 0xf0c00b81c10ef6))))) (q (q (q (q (w 0x22c459787c708ee 0xf2c5d047bb8faa 0x15a40fe877c9163 0x22c42d9826b09ce) (w 0x5c1e58411017a 0x7043dd87c50786 0x15841d686208efb 0x188618a81c10f8e)) (q (w 0x1c4c2a3806b0129 0xe241c5839500e2 0xc2c5a2851d0706 0x15ac2bf85810b86) (w 0x139c18a85030c42 0x1f3c28b85150f9a 0x70400b87cb0a16 0x22e437c87d50f8e))) (q (q (w 0x1ad446b868f0cf2 0x1ae3be87c30e0a 0x170c2958ac11609 0x16b42d9856b0b02) (w 0x1be43be87c300d6 0x5c0e088b90d46 0x1ae3ea83c30f8e 0x1dec3df8b6f0589)) (q (w 0x22e43518acd0a9e 0x1f54238817b0f86 0x1ac46b86790d1e 0x1f1c3dd83c30f8a) (w 0x2dbc0c442c58382 0xe4426182fd0d02 0x12040bd87c3058a 0x1ac347847108fa)))) (q (q (q (w 0x153c3df87c911ae 0x1eec3e287d50f8e 0x1752035c1c10786 0x15f427d417b8a6e) (w 0xb1600b806b0382 0x13ee185853514dd 0x1f1228ec3c9125e 0x139c2b0851d058a)) (q (w 0x15f42d687cb0a2a 0x5c0e083c300d6 0x175c0ec8b82858b 0x16c4162847114de) (w 0xf0c035857d150e 0x2bc2035c0170382 0xccc26d42c5843a 0x70453881788787))) (q (q (w 0x1d6200bc01700d6 0x5c3e0406b857e 0x7061f6830a802f 0x15ea310c51702fd) (w 0x1c4e2ab855d0462 0x1d664978b890615 0x12aa378c6f10999 0x8b4108477b8602)) (q (w 0x19943748576845b 0xdbe1b78a0e8aef 0x1df611c83e30aed 0x1eee1e780d10821) (w 0x170a3e4c57f0ac1 0x10422e1c5c90efa 0x139c512477d879e 0xbfc18284429163))))))) (q (q (q (q (q (q (w 0x25ae11082aa8887 0x1ba2464c8c90b45 0x6c42944ac18cca 0x2b361f483d88363) (w 0x1072371c68f0dc5 0x2b04389441d860a 0x2b061db84048e27 0x22d2582c3b70805)) (q (w 0x3340944b2f8ada 0x2d7e2ff829a968b 0x287c21d848f16e1 0x110448884d896df) (w 0x2e260fe82609707 0x19a25ccc9110839 0x1362107c20f0c66 0x16242d846338922))) (q (q (w 0x174c45685ac9737 0x2ebe2f587bc974b 0x2b3c2d64bb18f8e 0x2e0c26d4acf887e) (w 0x2ed62a485d29707 0x2ac25edc6790d95 0x2dd427085b90b76 0x5e43e187d1076e)) (q (w 0x1f4c20c84410876 0x1f3c26d834b0bc2 0x2e0a2dcc0170f9a 0x16e62dc87d50f96) (w 0x16e43e985e90f79 0x1f143e080171762 0x16ee06b828a8b73 0x1f4c5548545159d)))) (q (q (q (w 0x1ef600b87cb0bc2 0x1ef43ea87cb0dd9 0x2aa424d84d6959f 0x1ef43ea8acf17bb) (w 0x5c3e58bb10b72 0x14d45c0830a8b73 0x2b3e5d780168f7b 0x287c21f848f1759)) (q (w 0x2ec63e585e10fa6 0x1f2c0bc87bd174d 0x18cc3ea47bd8922 0x5c56787c71762) (w 0xdb45b84bdf8b72 0x1ef450f843b087e 0x12445ef833b02f2 0x2b3c3e38bb10faa))) (q (q (w 0x1ef62dc80170f96 0x5c5d784db0f8d 0x123426b4baf8f7a 0x1f542f187c71552) (w 0x1ef42dc80170f96 0x2b3c3e34017975e 0x16e45e880168f97 0x163a00bc7cb0f7a)) (q (w 0x33411445b987e6 0x14923e5c26104ce 0x3b422c47d58346 0xb4059814e959f) (w 0xd9c1f28234975f 0x454089818d038a 0x71609e87388227 0x1ce211ac48515a9))))) (q (q (q (q (w 0x1fba1b3c7ef0852 0x23f45dd43e58506 0x4d439c48fd88ee 0x2ec6099873895ab) (w 0x8425e8c4331525 0xb0c1754bdf8146 0x8dc2e34be184f6 0x17d25f1c2c305d6)) (q (w 0x2eea5f2c1ef03e2 0xc2a5f3c2b511de 0x14ca5f4c4a1093a 0x9e41754beb86ca) (w 0x7c40ab4bed855e 0x3c3c04bef83de 0x2fc600587e70022 0x2fce1f983e90ac1))) (q (q (w 0x175a5fac3e907a9 0xfc45034bf7847a 0x2fe607c812a940f 0x115a59dc3e91675) (w 0x289a480c4cd1202 0x100a385c3150e16 0x11225fdc45d12a2 0x4043c04bfd87e6)) (q (w 0xc042254bff820a 0x1f9c5f84447888e 0x47405581208897 0x67c1a180228157) (w 0x7542ec40238132 0x16042b14bf183a2 0xac20a4c018432 0x3406d4c03825a)))) (q (q (q (w 0x301e2f18a92980b 0x46408d81d700d9 0x302e07689769813 0x16b2606c92f08d5) (w 0x1acc2ab4ae195c2 0x303e12082268d67 0x9ac2ab898304ad 0x260e2d685b30ad6)) (q (w 0x2ebe2068baf0829 0x3046058802702a5 0x1422609c3f108d5 0x79a2fec2570bfa) (w 0xdb41d54c158c5a 0x2814609830a982f 0x304e20b8411066a 0xbb250bc0cf142d))) (q (q (w 0x9cc4ec48ef91de 0x8f416e49d98bba 0xacc4ec4c1983a2 0x306e12e82aa93b3) (w 0x105248fc273123d 0x2c40a94c1d959a 0x11b41f58bcc983f 0x9041114bcd88de)) (q (w 0x1712610c5690ac2 0x41c4f04c238a5e 0x285c096812b01aa 0x252a50bc919131e) (w 0xf2c2b4494b819e 0x15841208568984b 0x6f44c94c278796 0x309c11185689853)))))) (q (q (q (q (q (w 0x177448f4c2b8796 0x41c08189e0923f 0x33c3cc4c2d931e 0x5043a24c2f81aa) (w 0x26b64d6829a9863 0x30ce159813705d9 0x14a24e8c9d10fc5 0x9a44dc4c3589be)) (q (w 0x190c14c81fd0412 0x30cc61bc9b70ca2 0x1c8420b81f30796 0x1f4014802b0566) (w 0x30b409187fd0ed6 0x1774072810901f6 0x247a61cc9190f8e 0x7cc09e89b7138a))) (q (q (w 0x15c02a87211412 0x26e43a389e100f6 0x2f406b80d5019e 0x246450b8c390252) (w 0x1f1e40a87c7131e 0x1fda48cc0cf0251 0x26dc0fe82090556 0x50453b8a09123e)) (q (w 0x1d0403d805700aa 0x9c06b87911372 0x252c0c08129017a 0x1f1c25b84b91076) (w 0xf2c61b491f931e 0xacc53b841705da 0x1f4014802b0276 0x48c61687f70eca)))) (q (q (q (w 0x247c072810901f6 0x263c2ee81811076 0x48e3e384b9096e 0x1f1e3a180cf0e69) (w 0x285a48fc1070255 0x8a413141238246 0x5fc0b08195131f 0x5c44c949b795e6)) (q (w 0xde425549b982ee 0xa844e2c5d70baa 0x13842ab49e18ac6 0x30b64b8888c942f) (w 0x79261bc99b0ab5 0x8241294c398c5a 0x188e31181e49877 0x264e17b84eb1325))) (q (q (w 0x1052323c4e10c8d 0x280261ec33f066e 0x280620b84110056 0x30fe4db802915e5) (w 0x2eea4d2c1ad1349 0x15f42b04c4183e6 0x3ec24c846c9887 0x34c06688f8988b)) (q (w 0x30160038c04988f 0x11b24fac9f50549 0x2c4e58983d707d6 0x22ea624cc47025d) (w 0x279c29348bb8852 0xa5c0b68b889897 0x2e26316860103ca 0x99c13080d3183d))))) (q (q (q (q (w 0x313e1f583d6989b 0xa5a628c17510e9 0x2692629c1ff0572 0x2c6413149a5826e) (w 0x14ec2ec4b19819a 0x6b427085248a77 0x21ac2b6886e98ab 0x276610489d898af)) (q (w 0x2c6e2be8b1b0f65 0x156262cc4e110d1 0x15f43374c5b89c2 0xa86150846c98bb) (w 0x7aa62fc315070d 0x5d449346298c52 0x31863798812924f 0x1ef2628cc510fc5))) (q (q (w 0x3e409447bd93e2 0x318e19d844493e3 0xa9a0ccc1990b5d 0x27b42ef4c658212) (w 0x1a0a633c2b513db 0x31a6444800f0016 0xf62635c105054d 0x1632636c46107d6)) (q (w 0x31be2ec85d507ee 0x2c00780111219 0x28f44734c719032 0x1bc42d048e78ac6) (w 0x404082890c8b43 0x206c18a88108de3 0x31d612182a298e7 0xf5263bc2d316c1)))) (q (q (q (w 0x27cc2c64c7987d6 0x23b647681b693e7 0x118458fcb1f0ba5 0x8ec63a4c7b89ca) (w 0x162e4f9858a98eb 0x27ce23b84790ef1 0x1ff408281010f39 0x1ddc219873098fb)) (q (w 0x21b4219874498ff 0x10442d485609903 0x1ff423c875e9907 0x321e3388384990b) (w 0xe12644c34b0705 0x3d448c4c8b8696 0x13641bb8120991b 0x40448c41218942))) (q (q (w 0x324606b8944991f 0x35c03d807d1289 0xac60e8a009927 0x325606b812c983b) (w 0x6da64bc0d70251 0xac0974c9982ca 0x327611382a49937 0x327264dc0d51935)) (q (w 0x12144374c9d9312 0x21224f9c9f30ed2 0x15415349f993f2 0xaaa64fc1050256) (w 0x29342584ca1844e 0xfac5734ca389ae 0x329e6518301194b 0x30460958c110549)))))))) (q (q (q (q (q (q (q (w 0x2b02654c57d0ba9 0x13843f4468b8d16 0x32b618a87e89957 0x2a9a608cc9f1821) (w 0xa8a1a3c34d068e 0x54c155434d859e 0x32be20c84da993f 0x12c25a3c56b168d)) (q (w 0x25d2658c2ff0602 0x32c4530497593e6 0x2c362388b0c9967 0x32d61cf83a50615) (w 0xdcc488892f0955 0x136a65bc3f7172e 0x6401a4cb98716 0x18140ab4019865e))) (q (q (w 0x21c04481bf0032 0xd618283aa8033 0xe0a043c3150315 0x1532044c4031256) (w 0x32dc2ec41bf8a2a 0x146c2a6432f8baa 0x162416785d48c0b 0x2b7e2f58ade996f)) (q (w 0x135265dc4c10246 0xd2c22d4cbd9552 0x33061d3830a997f 0x140a661c0ff08d5) (w 0x2418f46b38d66 0x175a662c3d91756 0x10414d4cc785ae 0x6b445b864303ce)))) (q (q (q (w 0x332e0d685249993 0x17d2666c62b03d1 0x241c40a462f8c5e 0xb642ed490794fe) (w 0x9cc59c4a7f972e 0x1c1a667c1410bd6 0x2d4a462c4e1118a 0x53c6264b5381da)) (q (w 0x21cc2118c2c99a3 0x234e21188d299a7 0x234c3a9842510f5 0x232e465885099ab) (w 0x9042af80b90451 0x40c083814e99af 0x3354465885c99b3 0x1d04212883a99ab))) (q (q (w 0x3376120826099b7 0xd5e247835708d1 0x337e3a8842510f1 0xedc56086e30ab9) (w 0x41408089448dc7 0x16ca670c0d711c2 0x25d2671c40d066e 0x23ca672c47108d6)) (q (w 0x17e426d4ce78926 0x33ae21c8a0699d3 0x1f9c25f8a430fbe 0x102c59d4ced8246) (w 0x31b605b8c6c9677 0x311a29ec4f70a79 0x234c4654c4781ae 0x234e2c18b149197))))) (q (q (q (q (w 0x14e258ac5e51775 0x443d745398742 0x192e2f0864a8f5f 0x1bd2560c4bb1581) (w 0xcec5df46f5897a 0x289e25e8a269777 0x2f82571c30315c5 0x23846244bbf8bc2)) (q (w 0x264e0a6899297c3 0x338a5d4c5eb1751 0x25bc5874c49887a 0xf0617a83c0961f) (w 0x1c222bbc4f10aed 0x4cc4ec4709897a 0x29fe0b38a7e93b3 0x2eca548c5e11521))) (q (q (w 0x17944c04bb3897e 0x23f625a88fc9303 0x2f8a5fdc4bb17f5 0x51c4dc4be38bca) (w 0x2cc62768b309373 0x2dba044c4bf0111 0x12fc5b14b6f887e 0x2c1625d8b0496c7)) (q (w 0x31025f3c5e517cd 0x12f454b4c418bca 0x23f62f588fc952f 0x2e3a385c4bf0e15) (w 0x17946334b8f8bca 0x2dd625f8b7498cf 0xe1a671c2b30dfd 0x12dc18a839500ea)))) (q (q (q (w 0x28f42c88562896f 0x2606164898099df 0x1412678c47108d5 0x1c5a64cf389c2) (w 0x21341ca872e969b 0x1c3c1ca876499eb 0x33e618a850699ef 0x5fa67dc0b50451)) (q (w 0x2262114c2290012 0x105267ec84d062a 0x9c1334cff863e 0x340e07a8b449a03) (w 0x4bc131824119f5 0x341609a876099f7 0xa12683c0cd02a1 0x1752142c6150c82))) (q (q (w 0x13404846418b1a 0x30fc4704d099482 0x34c4c74d0b81ae 0x1f2c0c9817f0012) (w 0x34361a084da931f 0x1aaa687c2db0bad 0x2234005800f0022 0x218456088509a23)) (q (w 0x117268ac8791a27 0x15b442f4d178696 0xd2c2944d1990b6 0xd0e1a1803c9a37) (w 0xa9268ec0af0549 0x14dc2ec435186a2 0x34862738cee9a3f 0x5ea691c3b70aad)))))) (q (q (q (q (q (w 0x17e22c5c5370b16 0x64c0744d258942 0x15b44484d27858a 0x31a2694c88d1112) (w 0x44355890b0ada 0x34ae694800b001e 0x2c007801102a9 0x8543d74d2d89e6)) (q (w 0x34c6008814e9a5f 0x1932699c3ed0b1d 0x15b43f7464d8c2e 0xd9e1b387de9a6b) (w 0x2b7269bc3cb0ac1 0x3fc2364d398796 0x34f605782aa9a77 0x874074802d04c5))) (q (q (w 0x5f4697826281d3 0xcd4507402d805a 0xf5219ac411082e 0xa46804a0f88c2) (w 0x87410a858e9a03 0x34fe10d82a28b1f 0x33c26a0c3b716c5 0x1bec3254cf1875a)) (q (w 0x2d1c2e346fb8bc2 0x22e434d86f908b2 0x108c5494b4791ae 0x16bc2dc85b29a87) (w 0x95610482548b73 0x19ba6a2c2cf0549 0x1745044b019602 0x136c0914d4780b2)))) (q (q (q (w 0x352e21d84da9a93 0x1d2c247848d1475 0x17e46a48a450246 0x48c3a58a45091e) (w 0x28ee3a084bf0e86 0x1f1e1fe80d50f8d 0x291606680d30e69 0x1d2c00780110e69)) (q (w 0x5426a6c74b0016 0x1e426a7c0110016 0x210c008800f0016 0x21140ba87dc9aa3) (w 0x332c36f85589aa7 0x355610486df89c2 0x1b762ac86dd03c9 0x16ba6abc62d11b9))) (q (q (w 0x2dac2894d598afa 0x20fc1a588609ab7 0x16b426985d29abb 0x13e42c38aa89abf) (w 0x13726afc54d1abe 0x152628a85491222 0x5d466589df04a5 0x2daa4efc20909c2)) (q (w 0x63c289836107c2 0x14a42ae8559064e 0x277c0f285050a12 0x230c48a84e1035a) (w 0x18dc4cd863b0d92 0x18de0ba820904a6 0x21224efc5a702f5 0x6b43f54b6b80ea))))) (q (q (q (q (w 0x179c5e84d618fae 0x48c3fe873b17a3 0x21e45e887509ac7 0x11e43cc4bd18246) (w 0x1e726b2c6a10f3a 0x359e00780110016 0x4e609c81350e19 0x1f726b4c5e71181)) (q (w 0x4a645c7eb1916 0x21cc6b34d6b801e 0x44005866a9acf 0x31a26b6c881001e) (w 0x18ac1c24c698022 0x30e42ef462b83ce 0x1fbc0ba88969873 0x304e1e58c129adf))) (q (q (w 0xcde19b833f114d 0x35c6199833b114d 0x7a40f280431851 0x30a631182e88087) (w 0x238c282856b148d 0x22cc2fd86b50b3e 0x35ce10c8550948f 0x9626bac0270251)) (q (w 0x8dc0ab4d77840e 0x256a6bcc4f1030e 0x12a26bdc9070b12 0x1a608d811700d2) (w 0x213c3b384990bad 0x15ac3364d7d90be 0x13e427a85ac8cdb 0xc541a588929aff)))) (q (q (q (w 0x224a6c0c387070a 0x7a446e87eb02ea 0x227c36b881c9b07 0x2ce613a8b389b0b) (w 0x116a510c1651441 0x196c5d44b5f96be 0x362623e86649b0f 0x2cd26c5c2831751)) (q (w 0x362c3a14b358586 0x4a26c6c5df0cb6 0x363e07c8c119822 0x3646240847d0cd1) (w 0x2ad26c9c3e30aed 0x12046c44ab5885e 0x36562a787ca9b13 0x22f24d7c9af05dd))) (q (q (w 0x2941e04d9799aa 0x366e36485249b33 0x2a4a6cec0f71481 0x127465a4d9f99aa) (w 0x368e26d8da189ae 0x1c746d2c13d0e85 0x1d9c09987429b4f 0x15a451e83d49b53)) (q (w 0x36b648988b89b57 0x26c26d7ccb509b5 0x17942ef865b056a 0xb5c16c86309363) (w 0x36ce23c8ace9b63 0x135a1f0c3e10af5 0x365a6dacbad087e 0x15f42eb4d978246))))))) (q (q (q (q (q (q (w 0x36e610486449b6f 0x17d26ddc5cb0b59 0x11e445f42bb8576 0x269e29589a69b7b) (w 0x7ac28481ad09c5 0x182c065801b0042 0x7fc1038be50c36 0x5d412982571876)) (q (w 0x182e4c589b08197 0x26c62ef865b1399 0x141428483270a25 0x48c3058850939b) (w 0x204442f87df0ff2 0x188e31186d68c17 0x168c2e4852d1661 0x1bbc37c81ff0ae6))) (q (q (w 0x179445c8c67117a 0x76c29e452d856a 0xcfc1a0854d0132 0x14b448981db940e) (w 0x2eb426d84710832 0x7bc38e83a91646 0x5d431181ed03e6 0x217c3c98855104e)) (q (w 0x332a296c859035a 0x17d4358852f02d6 0x82410385ed0be6 0x1b0c664829718a6) (w 0x19440b9816f0c86 0x6b415a86d70c46 0x24b429688568ae7 0x182c3e187df10ba)))) (q (q (q (w 0x188a296c7f91022 0x8c2a646239342 0x136450f837906f6 0x7cc38e83a909b6) (w 0x15ca358c85503da 0x1ac431181751342 0x182c2968859035a 0x1e4c42988271022)) (q (w 0x1fe442f87c30fbe 0x332c4b985c48a5b 0x182e0ba88568ae7 0x2162311c91503d5) (w 0x295c06d4973835a 0x11dc2e34cc9804e 0x27b60d689ec9b7f 0x370609480fb1225))) (q (q (w 0x287a6e1ca1f09b5 0x371626c84db0942 0x371e26d849d1551 0xea426d4dc989ae) (w 0x362c06582e89b97 0x196c316863f0d6a 0x24b42f585df0e0a 0x48c3c9885310ba)) (q (w 0x37363ef881110a2 0x17ac1748ba90195 0x21640fe89ec9b9f 0x142c28284df1292) (w 0x1ad40ba857d0b5e 0x21626e8c7df0e0a 0x374442d820913da 0x18fc35a8dcf04d6))))) (q (q (q (q (w 0x177c382865b0c5a 0x17ac091879310a6 0x1fe46e687df10a2 0x3736408852d0f86) (w 0xf862ac83e10ab9 0x15e26e6cdcd10ad 0x10cc4cc8adf07ce 0x7c42fb86eb0196)) (q (w 0x238c61d829103ca 0x18b431f88b30d6a 0x17ac0ba85df0e0a 0x14ca065c2af0562) (w 0x15e6294852506c2 0x217449680cb10ad 0x48c42888111b9a 0x1f7c3e1852d0b6e))) (q (q (w 0x32e42987930ff2 0x12644ccc4e70f65 0x373e2be8db7094a 0x35f41f183e7155d) (w 0x2842ad856b0af6 0x6ac149801b0be6 0x17dc0f281e90dd6 0x9c417082df02ae)) (q (w 0x216c1048c3b04b2 0x266c316863f1b9e 0x209c0ba8abd0bbe 0x48c2db879310a6) (w 0xac415688510bd6 0x164c1598767055e 0x279e24c89e68527 0x3734065829310ad)))) (q (q (q (w 0x1f0c3ef87f91022 0x24bc2eb40cb8a5a 0x2abe0d281e48527 0x175a6bec0b90445) (w 0x1b542994dcd8b06 0x25c1a089109b9f 0x215403884db09b2 0xa6c5c282569ba3)) (q (w 0x189431389030bf6 0x1c741d48dd1137e 0x6b461481ed03e6 0x26fe0ba85e910b2) (w 0x216c2eb85831759 0x128c15688550412 0x30a64df82b30ece 0x1c746e8c3a909b1))) (q (q (w 0x6b40f28dd383e6 0x238c31d891510b2 0xacc3b384a31852 0x24b442b8175137e) (w 0x14b4065885d1022 0x18ee3fc87df0f86 0x1d9a4dfc4a30bb1 0xab41598db70946)) (q (w 0x37564d087de9853 0xea438e4dd79022 0x376642a813d1706 0x376e0fe84e71291) (w 0x24746ed860b04a5 0x1d0c6ec82e70ca2 0x1f7c3fc8c291bae 0x18ec06586b10a5a)))))) (q (q (q (q (q (w 0x2ea305c7c31022 0xdd405585db0b12 0x287c21f812106ee 0x1d9c2518dc509ae) (w 0x2ae42a82ad0566 0x19443218973052d 0x1ac43a18dd905ce 0x2ac3ef82090f86)) (q (w 0x2044305885b1342 0x32c29687df0ff2 0x48c6c640cb8c76 0x1fe415a88510bd6) (w 0x2fba090c85f10ba 0xa2431842e79b12 0xe84660452d850e 0x16bc4d3854c8c17))) (q (q (w 0x335c22285b08c77 0x1454578830b140a 0x32c42a863b0a2e 0x269e0d6829692e7) (w 0x30a60fc81f70c61 0x7b44d180750e3a 0x375e0918b8e9b1b 0x14ac29c8cc10a99)) (q (w 0x28f42b185730b4e 0x1b0c499829703fa 0xbac32886530c86 0xad442a826b0a5a) (w 0x15ce3fc81ad0196 0x145c5758c630c75 0xa5c0fe8af1147a 0x194432986431266)))) (q (q (q (w 0x4ac03d8c468c77 0xd2c5af80e50252 0x48c3fc884f08ee 0x8b2329c0cb10a2) (w 0x8b614d82970146 0x171c1c8838d1b25 0x17ac26784cd17c6 0xe84028835898c7)) (q (w 0x2a0c4b9846d0152 0x11c4242876701f6 0x190c35486f918c6 0xbac329822d0c92) (w 0x7bc38e85730c76 0x36346eb81f303e2 0x1f0c41d8859035a 0x214c41384e715fa))) (q (q (w 0x21442f581230496 0x164c3fc885f056a 0x262c065854f0242 0x2c2c4d8457390a2) (w 0x362435f463b8bd6 0x231428289cd064e 0x1be431d465389c2 0x18ee15a85eb1172)) (q (w 0x14a432980491371 0x7bc36286b50536 0x834101860103e2 0x177c5c78abd0e0a) (w 0x138431d81ad13da 0x214c413885710b2 0xad442885eb0246 0x1fe43e1885b0b26))))) (q (q (q (q (w 0x20442b9812110be 0x48642888111316 0x15ce12282430ba9 0x2e5a31dc4e10ab9) (w 0x18746ac8db7067e 0x25ce10b85508ca7 0xbaa4d8c4710bad 0x2e8c2994b0b845a)) (q (w 0x14d42c1830a9747 0x1d9c5cb85d90bae 0x318e42a82ad0566 0x15f4329817b0a59) (w 0x5c45d1465390aa 0x332c29481e506c2 0x2af438386c5122a 0x1d9c329885b09c2))) (q (q (w 0xab415882b3055e 0x32c3c988530dfe 0x33063fc81ad0b6e 0x23726c6c3611b9d) (w 0x14a25a7c62d169e 0x364e2708abd0d8a 0x364c2fb8d8d1995 0x1b14585820309c2)) (q (w 0x7c40f786511206 0x27b437f88b9157a 0x92c3c9885310ae 0x1fe40d685eb0196) (w 0xd8c59849038f86 0x2a4c6b485a307ce 0x26bc16f8cd51b2e 0x215c45c86510dde)))) (q (q (q (w 0x17ac0918793104e 0xabc158885d10a2 0x21642db89030ff2 0x188a481c12310a2) (w 0x1c1c0b688c106fe 0x216c3e584191b26 0xa2428b8d5915d6 0x6b40658db105ae)) (q (w 0x106430e46238ff2 0x11c417584cd04d6 0x190c53786a90ca2 0xb6c14b85370c92) (w 0x17ac4a4897303fa 0x1b044e64649855a 0x1ad44dc8d8d8bee 0x1c141a7820d0406))) (q (q (w 0x216c2708d9313da 0x7bc41d86230c92 0x215c27386ff03e2 0x32c3c98853104e) (w 0x6b448185930bd6 0x48442c87f90f86 0xab4408812310a2 0x213c4f38cca8c47)) (q (w 0x364c55e834b0d8a 0x32c329885b09c2 0x3562324c7f9035a 0x32a40bd853f0a5a) (w 0x2e8c66546538afa 0x27b41a486c50406 0x216c2708d93157a 0x19243b382b30ca6)))))))))) (q (q (q (w 0x330441d81f103de 0x32c3c9885310ae 0x21643fc81ad0b6e 0x48c48187c30c46) (w 0x48440888510bd6 0x48640888511316 0x179445c865113d1 0x188e40887f9056a)) (q (w 0x192611e824304c1 0x2552329c5e913d1 0x14d429b8a1f0a5a 0x139c58d452d90aa) (w 0x262e1a589dc9207 0x194a4eec5890f95 0xad42f28dad0ca2 0x194e42e88110ff2))) (q (w 0x268a311c62310b9 0xad42f28be71502 0x13640ed84da93cf 0x279c0f68a750752) (w 0x21543e18859035a 0x194c311885f1022 0x76e42f81210ff2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,770094),(12,203543699398976242476939802418115188018589915515330574),(17,1049453074198962316),(18,11275657353),(22,68915671629080378624761991),(25,1117015867454554311),(26,1008923428546740368),(28,5030639288272559713689123910205587),(33,3367548648892260790728930442054176270729756678),(52,5111721883152100232445456947511441),(53,63145348290971402350547985950191345693),(67,7302553858654304753029742290657352),(68,26599578134329822517215302),(84,990908476791406732),(85,626472923812672080538000400443),(101,117660227911766),(116,1094477526137757831),(133,990912328639144083),(137,212523165492200682788326650029407069528578917757329434),(144,123159665131606),(145,1835103),(146,84672462856331),(156,79171347030045),(162,80273610948643),(167,91819019944070),(168,94018043199622),(169,98416089710726),(170,124804368777350),(171,14905419600110310195234),(172,92918531571846),(173,95117554827398),(174,99515601338502),(181,194621209362531),(188,133605763907630),(189,139104597016749),(191,11275657350),(192,778304),(196,6937420966373282454330931436748870),(197,891425031574011810672575840326),(204,1121530463204548777),(216,13355924648406880313355),(218,12483657899),(219,11544125578),(220,12483649674),(223,1121526063547621552),(224,1103507267192979656),(226,819690869933482001),(237,9298276023517429022752),(263,16617053857906804222975521130776256530),(264,282280554095039643588122443794),(265,11289920815357093109778),(273,837769598330101906),(274,1089973376620331187),(275,1089971177462849682),(276,8929061900174174257319),(278,52174511276858908223245567086349860904),(281,12322848430735546228806),(282,2596457943597154669227092922859549),(291,123708816728209),(296,2332724719933924086383570313297926),(298,11437499272096421175318),(311,101167352135857),(322,2028399433919380983149711151349784),(329,9335151504965135564988),(334,4722789853673566847002),(336,8117553791813956362419),(349,960671695881713977011655163933),(354,1094477526137757864),(371,170157800778040553344717729201773397532706),(382,14794739153262386675778),(393,123709823754443),(398,972895730502123655),(407,9335115476167445512380),(408,1002761658545695085601533558850),(410,8412710711340798935190),(411,1094502817254269129),(414,76171514204266814009647305),(417,128104380047494),(419,2028466291749516073564784185065478),(422,1139513522210095274),(424,846779546229637291),(425,262466865186225991416331452422),(426,13318999609771288756258),(427,8302021236950171861131),(435,1117010367546597430),(439,1026942225639629000),(479,1247046469598402444111371694857564723497525701960879218163743306932296),(480,282280555275775397087943393298),(481,123709555286215),(496,921139219441970303187357696050),(498,9150404751430072582169),(503,75264598406563314047271062),(526,1139547061408727245),(545,1117015867454570701),(547,136354476007638),(549,819754099772031030),(559,63228831621184),(562,134704738697353),(581,2515266406971510306941989988876316),(598,1135030266232520860),(599,1094495120471548054),(601,9298167940976341516444),(603,100949106403997718168330257),(625,194621209395299),(626,136355885244595),(627,227),(637,76473745663674071199154376),(648,115154907121677145612156960),(649,1621361843598065704),(653,136355079848104),(654,76473745663674071132037320),(662,76473745636650823764598870),(664,269902968788159846498022473772),(665,1639378441399271468),(668,127557107556497),(669,1139531665762648237),(670,138554371711148),(676,76473745636655222750978264),(680,1139544311555596466),(697,139104060121269),(699,297140974714950986839901093940),(700,110025605586145804856688682),(701,13724936103172250435636),(709,9335169527058145902765),(710,1117027414004367540),(711,9298262511619103187123),(712,1135043461982617780),(720,2596448045819348736855267885908000),(732,9298280542513306992820),(733,968375636791197847),(737,4237315833064303522959802078134545244209348674),(751,28992077918),(758,14351864145614343323654),(759,14698127502),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,14315123789751604543522),(763,15089887040847405711394),(764,1026944424662982860),(765,3449143),(766,31133455732197912253612054),(767,2842939),(768,3547451),(769,1026944424931451080),(770,9150648024434629542056),(772,3514641),(773,125358554357905),(774,3186971),(775,3318043),(776,3514653),(777,3547421),(778,14499591230488700059682),(779,14794739135668052885538),(780,14499591248083033849922),(781,3187043),(782,1139547611231617208),(783,120960977182803),(784,136904835391622),(788,4722789847075960176654),(789,232756908816962640674497576974),(790,3547439),(791,11326751249810657181730),(792,963869287847886934),(793,139103322202320),(794,1616823056242884630),(795,19940752678828459972228400124432670767),(796,3121473),(797,13651108587333000773682),(799,3547447),(800,76473708765686721662124212),(801,3383611),(802,4722789854223926706202),(803,11621966739224950030378),(804,103916131229862),(805,14020088512500852293692),(806,11695686131284848214050),(807,80273610948675),(811,2089323417430697127716597451071502),(813,3547457),(814,2596457949339663019897467078934560),(815,2028448957264014187361744988487686),(816,14647165200672710262850),(817,3318099),(818,14942313105852063088706),(819,80273610948709),(820,15052993570294320398402),(821,80273610948710),(822,136901546647641),(823,1099011914909311159),(824,3383631),(827,3481935),(828,3514703),(831,3187027),(833,1089951383434608754),(834,1121521666105204940),(835,3383639),(837,21269980649851854681295169527417667606),(839,3514711),(841,3383643),(842,5534599734548390174802),(843,3039579),(845,3514715),(847,134156727894099),(848,702641815480746012),(850,14698373270),(851,1121529912375042229),(852,3514721),(853,1116972981198831736),(855,80273610948714),(856,75263934269661439043444783),(857,35063091988392191936053318),(858,3449191),(859,76473708765686722736128212),(862,136355885326525),(865,3383659),(866,3416427),(868,3481963),(875,11806479192865622130736),(876,139104060407989),(877,113643749955257344492765209),(878,287236849347309189185243791398),(879,287236849716500806075570077743),(881,284755831186615783449415794710),(886,1139536065151574225),(888,102814740168768),(889,563003285842886688),(890,100949254004974105169363023),(891,1094498968963268755),(893,4612231017210527318076),(894,1228939),(895,4722789856972772868128),(896,11585037196439035699226),(897,36574286084320138514137113),(898,28186771550),(899,28455207006),(900,38689869442725882091987023),(901,284757342233196325944452268046),(904,136905573990609),(905,503638508511097500995821946896978467684418),(922,80273610948632),(940,76473745632148873740386504),(941,76473745663674071132086487),(957,8265136760399987286172),(958,1094493471136465043),(960,819735405792378934),(962,837749804301860922),(964,136904768684149),(966,837771247530205330),(968,80273610948686),(970,14315123807345938333762),(972,981864992377716826),(974,1008886590141939808),(976,16376553682),(977,7822338331537795268742),(979,990912328303329419),(981,824256598411174023),(983,1026919683100868776),(985,9003105606939157643476),(987,1135006073687965820),(989,1094493471136735379),(990,93699757370984193409343538),(995,118207634554904),(996,1121529913046376658),(997,8929061902373466046630),(1002,1630397080600928354),(1107,1094495120471548102),(1108,196819561537603),(1109,196819561537571),(1110,125359158403281),(1111,4612109392529710120989),(1112,16309264597),(1113,3449209),(1114,36574286084320138514333728),(1115,3383599),(1116,27717009502),(1117,113643749955257344492838937),(1118,4722911482202540408888),(1119,4722803383716721328160),(1120,4722803383716452892704),(1121,3481959),(1122,38689869460746878073749542),(1123,824256599552082054),(1124,4722911475605470642232),(1125,123159664599129),(1126,100617260548153),(1127,842273746773524627),(1128,11142297321521979711530),(1129,1139544312226996437),(1130,1094478076094898346),(1131,28723642462),(1132,100617260548135),(1133,53330609184785),(1134,11142315338119512449038),(1135,1094477525801844870),(1136,118209782169742),(1137,11437526296992653131814),(1138,15101198429),(1139,9298276039463032791218),(1140,118211527385238),(1141,837771247731761298),(1142,139104596877450),(1143,316932297315501115712523730970),(1144,995363693812990016),(1145,1026944424864342170),(1146,136905573990601),(1147,1139513522008596634),(1148,963850593868234838),(1149,2892097),(1150,309514329630138468605683433504),(1151,15101264073),(1152,2596388618048186549767876863672352),(1153,76473745663678469581258966),(1154,123157785616442),(1155,16913268865),(1156,123159933100122),(1157,1134987379708313724),(1158,80273610948672),(1159,2028448957264014187371642338213922),(1160,1139536065151606984),(1161,14631485535),(1162,3481903),(1163,139103590367388),(1164,14429667475),(1165,136905572950073),(1166,3383607),(1167,14698004619),(1168,16980418780),(1169,9335065931624279081170),(1170,3449175),(1171,38689426680315922522431502),(1172,1544761063621574670),(1173,2810191),(1174,1117010367546572857),(1175,1139536064883155144),(1176,9150593984536427307062),(1177,3416445),(1178,1117015865104793657),(1179,16980418748),(1180,133606032556210),(1181,16309330098),(1182,842270997189091467),(1183,240188780772721979183956623392),(1184,120409073827982),(1185,986407080079573139),(1186,824241204979908742),(1187,102814740168794),(1188,1139547611231699122),(1189,14698602643),(1190,14698340499),(1191,3416411),(1192,2842967),(1193,16644055165),(1194,1139547610023657656),(1195,1117010363989803073),(1196,1139547611231748312),(1197,16644833409),(1198,1089990963436904531),(1199,1134992872366907451),(1200,837755299443515453),(1201,8929061886975671803965),(1202,1089990962430238784),(1203,139104597278925),(1204,1134992875118403645),(1205,1094477525197996179),(1206,1008869545362612320),(1207,16309330130),(1208,16711983288),(1209,1139544311555612853),(1210,1135030266030686301),(1211,94905289007684416478355482),(1212,96718788228417968880746513),(1213,3449203),(1214,120410617364618),(1215,101716705247376),(1216,37783211921949165929889821),(1217,5050894460773731803735194545209366),(1218,76473745663678469782593736),(1219,138554371571884),(1220,102816753819802),(1221,109411771653779054783848495),(1222,102816283836554),(1223,8929061902373466046641),(1224,16616688732438838669006218255830958086),(1225,29922832695026112912244742),(1226,2170465435547780508135207559380998),(1227,842258352066740240),(1228,1099011914372661460),(1229,3416435),(1230,11142315338119445266446),(1231,136346555850807),(1232,963817603619823671),(1233,316932297315451575566866841614),(1234,2535566148339252432687478448726030),(1235,11585037196439035723823),(1236,13651153631026661179442),(1237,7505387898412236316570225952514146),(1238,1364623676401860634),(1239,792346307396904224304205791264),(1240,139104597016669),(1241,136343804387383),(1242,1116994970223206443),(1243,8929061901821495361670),(1244,2089335797133173826439968242941962),(1245,120960977617083),(1246,11437445227251558113302),(1247,1139540463197847709),(1248,13208332681418425950255),(1249,68724711727163),(1250,76473561110659443088392348),(1251,96718788480624496352821280),(1252,139100838338653),(1253,139104597278781),(1254,108816532174561988472799270),(1255,11476877451),(1256,1008906378532102201),(1257,9335079442422691348680),(1258,930969599781064652067789275161),(1259,1117027414004408500),(1260,284754923422195782868470538262),(1261,11585073225236054728730),(1262,626472924550667999259517182118),(1263,9335174025709970989229),(1264,42041784876348427154792627861454028955),(1265,1103514963975757970),(1266,13355960682153647882282),(1267,37781330205425513399664672),(1269,35063092006408789468790858),(1270,38689574254271261716135983),(1271,120409074057386),(1272,12550643862),(1273,1135026963334570077),(1274,1139513522008572042),(1275,13873054995715153657912),(1276,1135040155125456974),(1277,136905573990505),(1278,100617260548230),(1279,1116927895785627673),(1280,118211594076303),(1281,118211594076294),(1282,120410617782426),(1283,8412728729038447386824),(1284,1094495120404332698),(1285,702630265642000443),(1286,118211594215559),(1287,8154424767462272884882),(1288,13208386729563971436582),(1289,7718330432),(1290,1914089222441615402),(1291,13651113095330943262802),(1292,851282596235452572),(1293,747680009636225049),(1294,8412728729038447370444),(1295,1121521666642092236),(1296,16644513965),(1297,837728358858350635),(1298,133605831188693),(1299,103367400792108542938767439),(1300,101717040849064),(1301,118207634554944),(1302,824243954027487366),(1303,101717040857265),(1304,12282126470),(1305,981864992377716831),(1306,15369715807),(1307,990912328303599755),(1308,136354072559711),(1309,14831837208),(1310,133605831123122),(1311,9298280542513307254996),(1312,10335953035),(1313,119858982019126),(1314,100615448510488),(1315,69955552220664109067963232467118645286),(1316,1026944424864325847),(1317,1094477526070509718),(1318,15101264077),(1319,136354543091917),(1320,100617260679225),(1321,15369683039),(1322,986372990924120202),(1323,1794195),(1324,963850593868234847),(1325,7895900098164249673823),(1326,1094477526070542490),(1327,129757943038001),(1328,15101296841),(1329,139104060407869),(1330,139104060383445),(1331,1163291),(1332,14362165343),(1333,117657408626704),(1334,14362075182),(1335,1139547611231781084),(1336,16711950537),(1337,42884913291307),(1338,117657408626737),(1339,79170072223793),(1340,188431),(1341,30239724199960),(1342,1103503417425625244),(1343,9335151509361906786461),(1344,221199),(1345,1094498968963555482),(1346,1139544861244612796),(1347,136905573990569),(1348,118211594494102),(1349,8154384215269987958920),(1350,1094498968359362743),(1351,123709823754385),(1352,4612231017210527285304),(1353,4722803383716721393696),(1354,4722789871818260496410),(1355,4722848418613416312911),(1356,563003285842837578),(1357,2028466290842674116885172300431366),(1358,120960977617100),(1359,11806479192865420607517),(1360,96718788228419618752167965),(1361,120409141239986),(1362,1062977069368320145),(1363,2028466291749516060052333485178886),(1364,125359426797777),(1365,134702725243050),(1366,12765709902292852490266),(1367,11142099159290017587238),(1368,287236849347507371761057022026),(1369,38689205319406831901343773),(1370,871548477747684348346489184288),(1371,871548477747684348347361263641),(1372,14161469587),(1373,38689426680334067081797654),(1374,27918336094),(1375,38690238350587407785787421),(1376,12618090910408166268950),(1377,14161502355),(1378,76473524203656097062863002),(1379,4722929496601989464156),(1380,9298276040561604878514),(1381,53174251825758666165099982740552876064),(1382,1089990971155439762),(1383,104575551798932480008347677),(1384,23287824478),(1385,15975443353523779272733),(1386,819708462119526429),(1387,4722789852024635015190),(1388,13624361099),(1389,21542994014),(1390,118761685926023),(1391,3579091739248066830361),(1392,76171514204269013838307544),(1393,1135044011537137865),(1394,1950088878576943126),(1395,118761685926088),(1396,118211594485849),(1397,1121523865061089449),(1398,1121520017039089872),(1399,8929066404872709161106),(1400,101167352135848),(1401,8929061901822569136274),(1402,130307229089997),(1403,1139541012618371282),(1404,824256049930616982),(1405,950360688727310483),(1406,1121529913046130869),(1407,4722789854223926640666),(1408,73450582312183786861117594),(1409,1121515068766970065),(1410,12618090910408166268998),(1411,114856254871070837541077052),(1412,1261591),(1413,29233534137857743062769256812869539510718724112416),(1414,15100256345),(1415,9298276039463033012434),(1416,1121520016703504584),(1417,599229175598864247485581377675),(1418,11806479192865622065184),(1419,1013428127954256072),(1420,12349530259),(1422,1139544312227045589),(1423,139104597278893),(1424,4650209049288385189583074884517069763633700946),(1425,15101239504),(1426,9335151509363786260680),(1427,103366643826845),(1428,1228827),(1429,1026944424595849416),(1430,8412683688093364576391),(1431,309521584070535900715876286496),(1432,2454431560583041301546289728946210),(1433,117659959246994),(1434,123617277192009961460531234),(1435,120956816359563),(1436,38690090763108074094198816),(1437,119861331779735),(1438,1089988771796639931),(1439,133597307232307),(1440,11544125583),(1441,123616539322239865447612450),(1442,12282183827),(1443,4929066279031579845472555744329754),(1444,134156726722611),(1445,9335043405927614472370),(1446,981886983818403975),(1447,15975555966604409176111),(1448,139103322112205),(1449,38689094629935189449990173),(1450,133603012305043),(1451,100615380738099),(1452,990912328639324365),(1453,1508769654561849426),(1454,4722929496601049923644),(1455,232760536037143348928926007322),(1456,8929070911221921120426),(1457,2170475350252355925755882562535503),(1458,75263749824810178274009292),(1459,4722789856972772933664),(1460,16617195862012337906097615151594356742),(1461,1089933785140699151),(1462,13318846477486608433158),(1463,75264561522086766345658570),(1464,8929215044004330766538),(1465,259998239548003133278107533346),(1466,284758853980834210783664201807),(1467,10067517575),(1468,120960977551547),(1469,120960977428555),(1470,136354476007629),(1471,15200693613226860347424),(1472,990912329109119180),(1473,1139547610225058000),(1474,221207),(1475,309521584107429388863228084249),(1476,1072111691360620170398830813226),(1477,118761685434451),(1478,940909693458729988909940834361),(1479,4612109392530448449568),(1480,1139536065151566024),(1481,9335169527061367455956),(1482,103366642786331),(1483,1139536064882999453),(1484,76473708765682324488167624),(1485,1139547609419415733),(1486,96718788498638895130804256),(1487,10066550799),(1488,128107601912018),(1489,307042076661049923723839471650),(1490,76473745668182069678473425),(1491,9335169527061367455961),(1492,11806353092076122865689),(1493,8929206035155875692742),(1494,125359426863316),(1495,972895730300936330),(1496,819690869933482013),(1497,103375480398456633684475911),(1498,1139544861781491921),(1499,127557308907629),(1500,1139544311555875029),(1501,1089990971021205705),(1502,125359426863319),(1503,11806479223652350337056),(1504,990912328236220554),(1505,8929215044004330766540),(1506,16617195862012337906097615703833329682),(1507,11806749443478283321376),(1508,1139547610493149365),(1509,1139547609687875765),(1510,8412701700842472407194),(1511,1094478076094898330),(1512,8929233004520058617888),(1513,4722888963654916227154),(1514,120410281820243),(1515,1139540462862180509),(1516,1121523865061040297),(1517,2974031),(1518,1139536065151566033),(1519,282280554095039643588122443803),(1520,824243403734728790),(1521,114859759342597481028821024),(1522,117269494144196338226946082),(1524,1026944424931295389),(1525,1639378441399312428),(1526,96718788228419618550841369),(1527,122105197422654854925770786),(1528,139102986313901),(1529,133605831155925),(1530,981904030141407378),(1531,1139544860908757171),(1532,12550643854),(1533,27506309415048039130251290),(1534,1117027412326662344),(1535,842273196279382070),(1536,1121529913046163637),(1537,118761685434503),(1538,117659959222411),(1539,4612122919274464084000),(1540,66498447057536491931697290),(1541,94905289007702009469853725),(1542,9335079442422691332250),(1543,1103514961828012178),(1544,12617998490),(1545,8966144560948835467414),(1546,1950085030084952078),(1547,1008921229120831632),(1548,1135011021960126620),(1549,6899906535768877908119),(1550,73148055835457595490033799),(1551,98416425255046),(1552,8966135548799832473746),(1553,114852675792886373519163437),(1554,1094498968963571890),(1555,1094498968963571893),(1556,963869288183242838),(1557,73450582456316567458594962),(1558,15369437304),(1559,981902926401323098),(1560,981838051121045537),(1561,96718788228419618215272465),(1562,1630427866859126826),(1563,1878064824006098994),(1564,4722789847626051567654),(1565,11437499272096421175334),(1566,128107534688406),(1567,8929061901821495361679),(1568,96718677547955175890878481),(1569,1139547611231699154),(1570,139102919409821),(1571,100615448510550),(1572,1121514518809747640),(1573,109417121718520516639801386),(1574,101167352037514),(1575,1089992620221554834),(1576,1008906378531954727),(1577,11585118260682304167978),(1578,109412029912708484048576559),(1579,9298249004114326233178),(1580,981847947598389338),(1581,13651113095330943262770),(1582,9335174031210079281335),(1583,100949106390486919353589774),(1584,8043343419423005868064),(1585,626471110018051238577845018683),(1586,120409141239978),(1587,4612109392530448465962),(1588,8929251051358054056050),(1589,103366643761291),(1590,133055739748507),(1591,9335169527061367193780),(1592,98967590600768),(1593,117653046353984),(1594,102816753819818),(1595,76473487157030168680571050),(1596,995415378779332754),(1597,76473708662090184122540187),(1598,1008891537675518010),(1599,1116978476005138460),(1600,1117012560865607769),(1601,75264598406562216347639958),(1602,8264979100320718872634),(1603,15237433987234829778958),(1604,100949253964441708053258310),(1605,100952020976052764485795854),(1606,14429692051),(1607,14429937811),(1608,968374534997622918),(1609,968374534997680271),(1610,14429905038),(1611,14429905050),(1612,12148105354),(1613,118210855911559),(1614,73146948904731627220058258),(1615,6899847980176219652230),(1616,73146911988722732079726738),(1617,9298172442927037055132),(1618,995414279334830280),(1619,76170628665970186218299548),(1620,1139547611231781052),(1621,819718361281486902),(1622,819702966239420470),(1623,15101198425),(1624,1135028616763613340),(1625,1135030815786868892),(1626,1026944424327389329),(1627,1139547610761617589),(1628,15101263953),(1629,436899747295928345),(1630,1026944424864317652),(1631,104576031423286146071388186),(1633,990912328639144093),(1634,73148055839996933675049160),(1635,1139544860908757149),(1636,986405978353361039),(1637,13355929156955920621615),(1638,1508732266602610702),(1639,3579091724402445123609),(1640,828762946549137542),(1641,1031447472318914647),(1642,136354475982937),(1643,134704335896755),(1644,120407731691654),(1645,117654254461006),(1646,1103483076057931942),(1647,1089994262777110615),(1648,968376736503939206),(1649,38689094508320405579890717),(1650,9298167934925336166493),(1651,1026944424796725402),(1652,1026944424528707788),(1653,8412728729038447386839),(1654,8154438261760695328822),(1655,9298276039463032750258),(1656,120406858768467),(1657,13208386729564038815782),(1658,1134986279256858705),(1659,702640713217220636),(1660,13208337187767973437478),(1661,74055635513298410416554126),(1662,138546787311687),(1663,972895730435014790),(1664,101167351849095),(1665,12282208403),(1666,702614872478982169),(1667,824252750187544710),(1668,936828446616674440),(1669,8929192507862171205778),(1670,123709018415241),(1671,76473561092627450245251228),(1672,1116991675178483832),(1673,846818694760842776950768074774),(1674,846824135148410040490903928854),(1675,104576031423285595711594522),(1676,9298249001915302977622),(1677,13355924648408021327914),(1678,846779546229465235),(1679,139102986404013),(1680,1135043461848137906),(1681,13651113095330339184727),(1682,8412728729038313152669),(1683,1094477526137757873),(1684,1135043461781430389),(1685,76171477310752275358351477),(1686,124806650757288),(1687,8412557571359201657000),(1688,68915413320611904489603206),(1689,1135041812513841332),(1690,9150404784419448447030),(1691,1099011914909573335),(1692,1094495120471548039),(1693,990912328102273181),(1694,842270998262898835),(1695,846779546565165203),(1696,2332742055024220950795652145274959),(1697,38690090776634818378260512),(1698,1139513522210095258),(1699,1094495120404078731),(1700,14497218655),(1701,136904298914000),(1702,98967590600728),(1703,8412526040113959207050),(1704,98967590600782),(1705,100060793004071),(1706,287236849716500806075570118703),(1707,15975362285431414972430),(1708,1139547611231748280),(1709,297137347420983308888509530152),(1710,1008926170479853643),(1711,9335174027362191548592),(1712,837769589873303595),(1713,8264979081079198007328),(1714,67707889381477186628796509),(1715,1008905284121591904),(1716,4464548966684519170080),(1717,564555065922452710034360025104),(1718,98967590600806),(1719,1116992771199459367),(1720,1094495120404390089),(1721,1139544311555645621),(1722,10335936647),(1723,11437247068317056942099),(1724,14905496164052754554914),(1725,134705208270977),(1726,950361788171845811),(1727,16711983320),(1728,100948774335582793699549198),(1729,11142653108091565236238),(1730,11807051172558286553136),(1731,15975317252734481530905),(1732,122408351372412926619615298),(1733,11806461196059701379097),(1734,59485386955573298366970991795922845730),(1735,12617998493),(1736,123315045737123898500644930),(1737,38689869460746878073782314),(1738,6863017558368784269427),(1740,282280555275775397087943393307),(1741,1914089222441812010),(1742,10537279627),(1743,614085967227230013216363610144),(1744,8412728726288996737169),(1745,1026944424595398801),(1746,963817603619627025),(1747,963849490866380833),(1748,963856087936147489),(1749,8966135553199758000274),(1750,227063782621312),(1751,1026944424595849361),(1753,104575662488404121520398365),(1754,136904500322524),(1755,1139547611231649980),(1756,38689869402176441069002778),(1757,9335174027911947329752),(1758,38689205319406831364472861),(1759,114852675792886372848328764),(1760,117658281492575),(1761,1121521666642018508),(1762,1121521666642018461),(1763,1026944424931426461),(1764,125359426830493),(1765,15101264017),(1766,1139544311153205436),(1768,15101296785),(1769,68010194884532926899691567),(1770,963870381587308601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2532065,get4 s2532065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2532065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21640d686b113cd 0x287c6d046238f86 0x135a329c2471b8a 0xe7e1cf89e7943e) (w 0x1fe442f86230241 0x13620edc1db1022 0x19444d7439f873e 0x21742f48dad0c47)) (q (w 0x299c14d49af9022 0x180446e80710156 0x138429486cd0c5a 0x240c1a581ad10b6) (w 0x14b441d885710b2 0x76c09088110196 0x2442055c7f9109e 0x240e5c1839f074a))) (q (q (w 0x2ae4d780ab0f85 0x2c2c26d833f18c5 0x14ac270854d10b6 0x1804362898b0a52) (w 0x19441a585df157a 0x22e41d4883b10ae 0x7bc42c871d035a 0x17a43e181f303e2)) (q (w 0x32c125885310ba 0x213c0ed81211022 0x26be05581ed0ff2 0x2ac4d786b10f85) (w 0x188a055c1211022 0x204442e85e91172 0x188c6e987c28c47 0x48405584911022)))) (q (q (q (w 0x1b34294462383b6 0x2dc42d483451712 0x216c2c384e1197a 0x29bc2e981ad055a) (w 0x1f0c42b88590bb2 0x32c3fc88550a5a 0x2ac0ed81210922 0x169426a46b18c46)) (q (w 0x14b46af85d30a8a 0x124431186b103da 0x76c09080cb0156 0x17642a084d88157) (w 0x1c7403a89a3055a 0x216424881ad1ba2 0x17743e1883b1226 0x76c09088110ff2))) (q (q (w 0x12446e8452d8156 0x2ac2968a751226 0x3712055c12103b6 0x23720edc49d1552) (w 0x36a2296c1ad135a 0xe7c6d346238926 0x369440846b190aa 0x2cdc6238dc0935b)) (q (w 0x112409983f50ece 0x298426b86b10e86 0x311c5bb88f8935f 0x1c743b38b371a06) (w 0x112409e813307ea 0x298426b86b10e86 0x2ac40881210196 0x216c2738b0e8d63))))) (q (q (q (q (w 0xad46e2885d0df6 0x127442f83d5196a 0x1c743b384a31a06 0x188c3a1813d0266) (w 0x1fe442a86b108e2 0x2ac40881210196 0x26bc311891287ab 0x204409080ab07aa)) (q (w 0x318441140ab8196 0xf5660c82a68243 0x188e452847710d9 0xb72358c1f3138d) (w 0x26be15282ab039a 0x2fbc33283650b91 0x17cc5f749c784da 0xbc417a840893d3))) (q (q (w 0x7d60fa82ee94cf 0x19341654a7584e2 0x193616487648597 0x1c9a585c3151381) (w 0xfdc2c74b1b872a 0x2f9e1ca883c966f 0x306626684d108ee 0x16bc1f8833f0889)) (q (w 0x9cc3864c618b62 0x11dc5ae4c638e2a 0x26cc1f2873896bb 0x26cc4ff873c87cb) (w 0x27fe1ca871e9367 0x1eca660c00f1a9d 0x7e43d74d4f8afa 0x25bc4444d5f83ee)))) (q (q (q (w 0x5d418a88c49b2f 0xd461a882a29b4b 0x268a634c88918d1 0x347a4d1c1f300ea) (w 0x9d438a4d1f85a6 0xbb417581f30e5a 0x298e2388a629b4f 0x36b640780750e31)) (q (w 0x1f043e88a270f99 0x11dc38f4db18f8a 0x19945f74dc18e5e 0x120c23f86689b9f) (w 0x20a454b88329ba7 0xb042fb4dd785ea 0x21442f588109bb3 0x115c05285ec9bb7))) (q (q (w 0x1e403b837f08b6 0x377613585b286ff 0x33360ba8ccd18bd 0x1d926efc1fd0c89) (w 0x6226f0c83d01da 0x13b42ce4de38646 0x9ac1334de589e2 0x379e0f482ef02da)) (q (w 0x37a6295898b0e51 0x35160078d2f1a89 0x35ae00580111ad5 0x7726f5c2410f5d) (w 0x161c2d84ded855a 0x26d64da889c9bdf 0x2b5a6f8c007063d 0x225a6f9c1fd017a)))))) (q (q (q (q (q (w 0x5d467c4df5896e 0x9d421185a29bef 0xc5428445a38bd6 0x37ee45681189bf3) (w 0x34426fec2cd0c61 0x1a826ffc44b04ea 0x3806007800b0022 0x380e21083911181)) (q (w 0x1c6a702c13b0ec9 0x4ec6714e0783ee 0x20a44874e098bd6 0x264a487c8630f2e) (w 0x65c0124e0b80f2 0x227c23b8868804b 0x158c05c88ea832f 0x3c42f94e0d8ac2))) (q (q (w 0x11e43b04e0f81de 0x384e0e58cc09c23 0x36aa70ac17519e5 0x22f270bc7af0022) (w 0x12dc3944e198846 0x12dc38b4e1b9126 0x6b444e4e1d9006 0x6b43944e1f9012)) (q (w 0x388e3d78daa9c43 0x21b2124c2490ac5 0x227445287771816 0x31842eb4c0b9012) (w 0x34b47114e258b12 0x2c3cc4e238022 0x212a008c011001e 0x42713c7410866)))) (q (q (q (w 0x10cc404401190ca 0x1cb4219870c9c53 0x13342678e27072a 0x38b61438b9a9c57) (w 0x1c3a6b5c7251ad5 0x4e609c8731027e 0x2292056c0ad0175 0x1cea717c7550866)) (q (w 0x12143bb4e299c52 0x133423b8cf49c63 0x11dc7174e3389a2 0x217a71bce2b1c6b) (w 0x229271cc755084a 0x38dc7194e319c62 0x38ee212874c9c6f 0x1f2a71ec0f9054d))) (q (q (w 0x37d442e46498c92 0x34642e34df58e5a 0x2ea71fc85f10ba 0x45e08b811d07f2) (w 0x1eca08ec7af1291 0x146422243f997e6 0x14666ac861d17e6 0x280a720c0271495)) (q (w 0x390e13384170062 0x3062722cbf3161d 0x38dc6e0886f1902 0x5846904c199c56) (w 0x202c0d6889e9a43 0x2bcc01889b69b83 0xe546434e2b9572 0x2c4fe4c878d46))))) (q (q (q (q (w 0x2c6984e378f5e 0xcc20b4d31801e 0x32143fd40338822 0x2bc411487ca990b) (w 0x26ae27089aa8453 0x11ba700c76f1c01 0x2f82259c46d0966 0x5fc0038d01021e)) (q (w 0x35c72182670796 0x1fda5aacb5507fa 0x1fe25f0c7f91c3a 0x1d9a70ec73b084a) (w 0x1d12723c731084a 0x1ec48f4e49884a 0x392e0698b76923f 0x211a64acc931929))) (q (q (w 0x14c0874e1b9c36 0x4b2726c129025a 0x1d44254e4f987e 0x2dac3954e518e5a) (w 0xd0e0cf834296d7 0x317a6bcc1471af1 0x12f46444c5f897e 0x36ce25a8db29913)) (q (w 0x2c0268ec0b11a39 0x12e455a4b01842a 0xcf6181833c8973 0x14c22c5c1650b15) (w 0x13bc5d1453189de 0x2e8e25d8d80956b 0x2d724c8c14b1321 0x178c11a4b5d8bc6)))) (q (q (q (w 0x1a2e25a868a846b 0xdfa6c0c4bf1b49 0x52400c437f897a 0x12e62f384b88033) (w 0x32fa6d2c5e31b7d 0xcec19e4cbf897a 0x1ac62f486b0867b 0x2ce225dc4bb0dc5)) (q (w 0x12d45ae46e38bd2 0x8d609d8234896b 0x212a4e3c5e5138d 0xe5462f4b399bea) (w 0x36fe02b8b1296bb 0x153201ac3010069 0x341a6fac37906e6 0xc145e04d0781a6))) (q (q (w 0x2f064be83d707d6 0xbc441a8b05104d 0x36fc6838c9e960b 0x4ac0948b45004e) (w 0x34841624c9f8212 0x3b43b94d21843a 0x2c6468089449ca7 0x35c094812d00a6)) (q (w 0x395e0068dbe9cab 0x2c864a7899b1641 0xe2c72cc50b0a99 0x39762aa85289cb7) (w 0x1e7272fc3151095 0x138425d4e619b3a 0x136c59184488977 0x399607687789cc7))))))) (q (q (q (q (q (q (w 0x4ac234c05708d1 0x34c7274e67820e 0x2b0418a88669cd3 0x299c4134e6b880e) (w 0x1dc4076886694cf 0x39be10d81529cdb 0x1fe63fc84230ff9 0x39c642b84290e99)) (q (w 0x39ce43e842310bd 0x2e2273ac0d704c5 0x31fc3b54b89835a 0x39de27e8c3898ff) (w 0x1a4c14c8b49159d 0x10645c54b498c86 0x39ee0d6829c9cf3 0x21b273ec7f91011))) (q (q (w 0x9ac72a4e7f88f2 0x3a0e1a5862a9d03 0xf3c3dd821f0071 0x1eee06889428073) (w 0x250e48682830e69 0x1cd2742c13f0e31 0x50439d4e878282 0x2c046774e898fe6)) (q (w 0x292a580c21d09ce 0x27f2745c21d118e 0x1bfa746c21b01a2 0x36446c48b3517de) (w 0x9ac1324e8f9526 0x11dc2888da484cb 0xbac15a88068a23 0x233a748c5990ada)))) (q (q (q (w 0x1cf2463c21b118e 0x173c23648cf8866 0x139c02e866f1b56 0x3512749c2a50556) (w 0x1a2a74ac2a705a6 0x874749468b88f2 0x3a5e37881249d27 0x351674a81b31a89)) (q (w 0x363a749c00d1d25 0x86c0a84e9585aa 0x1a8274cc2a7054a 0x1c3274dc10101f2) (w 0x3a760a181411482 0x290474fce850e79 0x10440554e9d9d3a 0x1cf2750c4190846))) (q (q (w 0x3a8e07b8761026a 0x3a960818c471289 0x50409d80f70e61 0x5640ae828c9d4f) (w 0x38444094ea999a2 0x3aae24c846a9c23 0x3a62743ce871219 0x3a9c7514ead85aa)) (q (w 0x204c68b880e9d47 0xac45984d17903a 0xa0c6c58bed1192 0x2f1a753c8b90ca2) (w 0x87c37b4bc7855a 0x2a4c73c84588def 0x2c0273cc8d70d36 0x36743554eaf9d26))))) (q (q (q (q (w 0x203c25b8db09d63 0x3a5c33886870e32 0x1a2c26680bd0d46 0x204c40f881b08f2) (w 0xe541a580888d17 0x20441db880f18e6 0x1d8440e8d9d0e32 0x204c40884230d16)) (q (w 0x13046cf4089903e 0x108c38487648d17 0x11e43b887670eea 0x20f45848e6a9b3f) (w 0x21ac21188d70d1e 0x3abc3458d9f109e 0xfee1fd811e8d17 0xa94120858d009e))) (q (q (w 0x11c416a85d7054e 0x22e43518a931c66 0x3abc3458cd51b3a 0xc54424404f8982) (w 0x2b6e56d89788b1b 0x1d1438f82830f8a 0x2243458d9d009e 0xfa467f404f9d5e)) (q (w 0x2804044c3d90602 0x3447080d71d16 0x2aca027c04f0d17 0x280640887610846) (w 0x2ace0a5814d0ab9 0x15641de8365041d 0x34641618b21158e 0x25ec55e8e3f1ce6)))) (q (q (q (w 0x209c45c86f90e0a 0x1d12590c85b10a6 0x3344634cff8506 0x21642708b20918f) (w 0x108c215842f10ae 0x13044ba8a93117e 0x35946a188f89a33 0x108c42d4d438982)) (q (w 0x27d44ba8d191526 0x92c5008d430436 0x3aa2500c28f0982 0x233c3794d199d1a) (w 0x15c41074d439046 0x26c5e9855d0646 0x242c27083b70806 0x65c42f88a31132))) (q (q (w 0x2c146f2847308ea 0x1a3c5498d690de6 0x1c144bd88b311ae 0x138459088be832f) (w 0x215c42d885908ee 0x108c215842f1ce6 0x13041258d43032e 0x83e1db863a832f)) (q (w 0xa3c5008ead032d 0x20720cbc04f1a32 0x18ee40d881f118a 0x13c0cb821d1319) (w 0xa042868e8e832f 0x15b45488bbf0b3a 0x22e432887051166 0x65c46387989403)))))) (q (q (q (q (q (w 0x163444a404f809e 0x26dc05e8ac1080e 0x235c347800d032f 0x163602780ab0846) (w 0x34463c0d7136d 0x280a2c6c04f0b1a 0xa040fa40898112 0x52c14e878283eb)) (q (w 0x7cc46e4b058292 0xe6c40d88031126 0x2a9c5d9831b003e 0x114430c867d160a) (w 0x101c202832308a6 0x1d521cdc0ab14ce 0x114e3da88391d4e 0x11cc21188231016))) (q (q (w 0x36745f0467d88ea 0x1c62590c4c1190a 0x17625f0c80f096e 0xab40f98a771bd2) (w 0x2f8470d89ed11ba 0x2c84097807100f6 0x3433e8dab03fa 0x1bcc55e86c509ce)) (q (w 0x11d41cd80bd08e2 0x1c144598de508e6 0x177c3168a931ad2 0x108c46b86790d1e) (w 0xe6e01f80170156 0xd2c5d980ef0cbd 0x7f4422829d1c06 0x200c44981ad1b56)))) (q (q (q (w 0x341cd87a51062 0x1a3c33c84e7007e 0x1c144598de511ae 0x108c549847508e6) (w 0x312a1cdc0170156 0x27b414e82ad08aa 0x2fba22ac471035a 0x19f65b386ff04f6)) (q (w 0x12e42eb8665055a 0x27f450187f709ca 0x1fd43c1880b01ae 0x235c35480170fe6) (w 0x1c144598de50de6 0x2a4c23a847308e2 0x11cc22988229643 0x3a9c3a7445388ea))) (q (q (w 0x115440e87a91066 0x114c06b89fd03fa 0x2a4c23984751642 0x5c55e86c50de6) (w 0x130c6444453809e 0x19e440287f7152e 0x319c7174b2191ae 0x1d3c0d68a97101e)) (q (w 0x2a5c3a74be19c6a 0x11543a74c4b8e82 0xc345908be11896 0x27f420a83ad03fa) (w 0x106421980d71d42 0x2af4362858d0736 0x1152590c04f002e 0x35c44c89fd03fa))))) (q (q (q (q (w 0x2a4c22988031126 0x16341cd8b210de6 0x13c00b8abd0d8a 0x114e55c8a028737) (w 0x2d140cb445581a2 0x13c46b868f0156 0x65c22a8ea8832f 0x38ac75041978736)) (q (w 0x108c05580d7082a 0x65e02781970832 0x163610f8ab90ad1 0x299c48681451d4d) (w 0x1a3c05e80cd148a 0x16347544a4591ae 0x65c273839b1643 0x380c332867c832f))) (q (q (w 0x176441e83db055a 0x1384292852b0d6e 0x1b142388363035a 0x2af454988c110d2) (w 0x218c4148a0110de 0x1fec43388650f2e 0x2ac00b842310d6 0x13c0cb839b9026)) (q (w 0x1bec21782e68cfb 0xad45008b8f177e 0x231a35bc8b90ca2 0x1156027867d08aa) (w 0x2fbc74786631bc5 0x2e3c23e8bbf03e2 0x194421188c11526 0x198e46b868f1172)))) (q (q (q (w 0x167466582df1ced 0x17642b5852b1c32 0x1bbc21182ad0bae 0x6b455e86c51172) (w 0xa040f78bde8cfb 0x1bfc4f6829b04f6 0x21a40d6867d16ce 0x1804238866310de)) (q (w 0x218c41485df1526 0x108c2a787fb0f2e 0x243c19185068503 0x243e3cb88291662) (w 0x92c0558281002d 0x243a140c8671026 0x7bc0f8822d03be 0x2e3c5df847d05d6))) (q (q (w 0x22e43288863056a 0x177c30087050d6a 0x243e54988c106c6 0x2b2e45c86511595) (w 0x11c4487886f19fe 0x153c409824b1526 0x36242e3490f90ce 0x2efc1758bef0b32)) (q (w 0x1be432882b5171e 0x243a2ccc42f1172 0x243e3fd80171902 0x13e027819708aa) (w 0x3a6402e800d1625 0x280442f419798ca 0x299c42b879310b6 0x28043414455880a)))))))) (q (q (q (q (q (q (q (w 0x199c33581450c9e 0x2d9e64b8c9e94cf 0x25ec36289ab1039 0x2a4c3828abd08e2) (w 0x27d25efc81b103e 0x2d9c0274be182a6 0xeb422f8bd296cf 0x15b4549847108d6)) (q (w 0x206c40f8823119e 0x115405e89b688bf 0x1bbc6f288d70d1e 0x23841d680171172) (w 0x13c22f800d00ae 0x52c500445596ce 0x364c44f4a019352 0xb9a500ca011b82))) (q (q (w 0x200c44c8b15177e 0x1eb433142e78f4a 0xb9c50088071146 0x2ac20182f10646) (w 0x1a3c32888c11526 0x3794382897b11ae 0x242a500c8b90dde 0x115450083cd14ce)) (q (w 0x11ac23683ad068a 0x5c2278a9308e2 0x11560278b6708be 0x200c4038a171009) (w 0x280674885c7056a 0x11b41d684710eaa 0x22e437c865108de 0x201250bc70512f6)))) (q (q (q (w 0xbdc27584e10d6e 0x1ade4d485570296 0x221c41a87ad0b31 0x13ac1734599900e) (w 0x16642ab86b705ee 0x19442178e911402 0x1c144bd88b90df2 0x37044f2889e8d6f)) (q (w 0x38a24d4c8991146 0x11ac23886fb056a 0x26a42cc86b7075a 0x2af43628a17068a) (w 0x117c00b84550866 0x2bea22ac04f16ce 0x26ac3a7445f8172 0x2fda2ccc74d0ea2))) (q (q (w 0xa0c2cc46b78482 0x2f7c54984711596 0x1b14382897b009e 0x231a22ac455157a) (w 0x108c05584190f76 0x11560278b6708aa 0x2ac18a82e718e5 0x198c3fb42e785e2)) (q (w 0xbc467e880f0f1e 0x3794201832305ce 0x230432886ef0d1e 0x113c45c88d71526) (w 0xb9e00b80ab0846 0xb9a2cccc73101d 0x11ac1d683cb1602 0xb9e02784550a9e))))) (q (q (q (q (w 0xf2c3ddc0d70821 0x2a4c20c84230156 0x13c22a8b011353 0x3a4a173c2e708e2) (w 0x87452e89f51a8e 0x11b402b812e9357 0x1a3c0558405017a 0xeb44d583cb11ae)) (q (w 0x99456549e588d6 0x2794486814f02a6 0x108c3478405017a 0xf441e580ab11ae) (w 0xb9c4d5846b075a 0x26a2132c04f08aa 0xb9c4d5826508e2 0x414027c04f08aa))) (q (q (w 0x9940808ea884cb 0x12143b04265809e 0x41c75242e79046 0xe6a22ac42307a3) (w 0x2221cdc2651b3e 0xe6e549839b01ae 0x13c1cd80f71d51 0x26a61a588448737)) (q (w 0xe6c21188c70155 0x2bc516439b84ca 0x27965f3871e918f 0xe6e02788c70735) (w 0x7f41358cd904bd 0x1944522864505d6 0x22e423f84830566 0x243433586a11526)))) (q (q (q (w 0x39408380fb0f0a 0x6b433e8afe918f 0x1abc3c2890d0cd6 0xe6c463804e8cfb) (w 0xe6c027810304ca 0xf461fe83d0918f 0x206c3f98c55103d 0xf440274a01903a)) (q (w 0x13c22a839b118e 0x3dc4f9439b8736 0x39ec3b944559216 0x231e0fe80f7190a) (w 0x130422a867d1b56 0x11c407286f309ce 0x5c1408a9308f2 0x3862140c0ab0846))) (q (q (w 0x2dc2b3856b119a 0x139c14080b5015e 0x9941cd804f0156 0x2c8446389fc815f) (w 0x5c27380e501ae 0x39406b8e7908f2 0x243c26080af009e 0x15a2057c2650736)) (q (w 0x198a140c0b5016e 0x1e1448686670c9e 0x3940838b051216 0x31ec6874455889e) (w 0x101405e89fd09ca 0x16c07e8467075a 0x2a4c49284710cfa 0x25cc21180e50e0a)))))) (q (q (q (q (q (w 0x13c2a780af08aa 0x119a02dc4e70736 0x2aa07ec3ad08e2 0xf44132801700b6) (w 0xe6c27380af0502 0x504386404f809e 0x3a74743405b8286 0x99602780af968a)) (q (w 0x9947518a311d51 0x138468d404f809e 0x20741cdc80f04cb 0x342a22ac81f1026) (w 0x1c1c33b8b390d16 0x139602787d30d56 0x3a0a327c68b1d5d 0x26d44258e51072a))) (q (q (w 0x7cc272864f113a 0x1f4c355886d0e5a 0x2b7a272c04f1042 0x1ddc3a98cd508f2) (w 0x139403d8d9d11c2 0x1aac43688210982 0x26d40f344e5809e 0x1392327c7d303e6)) (q (w 0x15447044e5968a 0x101a331c19718ca 0x335405e885d1cbe 0x1cb403d812f11c2) (w 0x235c37f868f03e6 0x20843558663055a 0x3944327467d8fa6 0x1a2e3e9864f8e5a)))) (q (q (q (w 0x2f9418d83bb0bd9 0x38245f68407080a 0x1d4c66a80bd10ba 0x367409788e10eee) (w 0x1a3c316868b00f6 0x22e446b85df0ca2 0x1304450867d1012 0x2bc44588370f62)) (q (w 0x2084355803f09ca 0xfe02788970fa6 0x2ce218dc9ab1601 0x1ddc33c8eab0796) (w 0x2e3c70488d7114a 0x1cb40f984e5015e 0x304a057c04f1042 0x2bc404467d81ae))) (q (q (w 0x2aec42540af809e 0x1ec0978cd5017a 0xc6c33e885d015e 0x223426087d3007e) (w 0x13c35584e5112e 0xfc4a684e4807f 0x2be10189b8807f 0x393a18dcb1f1a1d)) (q (w 0x6b453444e58012 0x30cc32886430536 0x1fdc159871b14ee 0x60405584bf0eca) (w 0x3ec07285dd14da 0x1a2e084867d9c96 0xf146bf8cbd0245 0x36421d841108c2))))) (q (q (q (q (w 0x1a2e48981230d16 0x364463c43b1805 0x4a2345c1230d16 0x1a2e34588cd81a6) (w 0x4a2487c1fd134d 0x34c35280d30cfa 0x10d449185908cfb 0xf2c69c8c271a6e)) (q (w 0x248e33e868b0246 0x139c49180d909c9 0x19f406c86a50cfa 0x2cb233ec91309cb) (w 0x17e456e8415078e 0x36409646a58246 0x12f442249238cfa 0x2460e49ab90ce))) (q (q (w 0x153250bc12d1373 0x38dc4bf819d15ea 0x340451082171c96 0xe74491802904d2) (w 0x1a2c09180d90d4a 0x12f462b419d8cfa 0x67450b468b93f2 0x19f406c84e5146a)) (q (w 0x10d459d8b0e833b 0xf3c2b444e58876 0x86c4fa421f843e 0x340868b128cfb) (w 0x11b424683d68d4b 0x35fa491c12308de 0xdc45b849f98876 0x12fc4254371860a)))) (q (q (q (w 0x15c4a24a1790ba 0x280c097846d079a 0x4a2516c0d707a2 0x48a522c0d707a2) (w 0x48a533c9130c66 0x26943fb4abb89b2 0x2ac25f884d0eca 0x15c02a892314ba)) (q (w 0x29040958a6b00e2 0x124c4a68a59020e 0x29a44898123033a 0x1e9a491c18114da) (w 0x248c55d47a7820e 0xb2445a492394ce 0x25347338a58934b 0x244c246819d07d2))) (q (q (w 0x2aa424684d70246 0x48c4898a531246 0x248c0ce8a449247 0x21bc25e884c948b) (w 0x2ae437e8a3294b3 0x248c0ce80d71406 0xf34085419d948a 0x874082893c8217)) (q (w 0x12f43b446fd99c2 0x2d6454e44bd8eca 0x10e4446830a9247 0x1a2c4d2493d8876) (w 0x5d4471468b94b2 0x5e44d581fd134b 0x15ac48e84e70ac6 0xb2454f88b50ca2))))))) (q (q (q (q (q (q (w 0x290c0c0812314b2 0x30420bcc4bd033a 0xb2440589ab8212 0x1c32501c2ad12be) (w 0x3545bb4a33826e 0x1a2e099868a9487 0x29160ce8ced0fb9 0x1dbc16481331169)) (q (w 0x106450388911a52 0x296609184930922 0x281e1e5896f140d 0x9dc5038a590301) (w 0x10d4247893d1476 0x5e43454a078246 0x17e425084bd0266 0x106451a89110302))) (q (q (w 0x28ec5038a3904ee 0x5e655d8a450246 0x1d2a25ec20111c5 0x5e46a4468b8266) (w 0xc141e48a9c82f3 0x28e630184d8940f 0x5e4489812314a6 0x291625f884c82f3)) (q (w 0x1c3a52cc4290e81 0x1df2533c133027a 0x28cc398477d819e 0x29a6602812e9467) (w 0x48c489843909b5 0x291442f4abb82f2 0x2bd60d18c64948b 0x2bee3b384bf0ec9)))) (q (q (q (w 0x24404b81d300dd 0x216c25f88489603 0x1f746a98252960b 0x195c42b4b13833a) (w 0x2c4c25f80750fbe 0x139c536856303fa 0x22cc4fb8181033a 0x25e43288655123a)) (q (w 0x17760c085dd14da 0x118448f8a5b0255 0x177452b8b0f14d6 0x285c091849109ce) (w 0x4cc5018b2f160a 0x28ec50b8afb148a 0x106421c84910926 0x6041f284db14c2))) (q (q (w 0x5e4180819d0246 0x36c09441799576 0x195e09e80128bbb 0x12fc3ee4a038e6a) (w 0x1d0a50bc19d0fbe 0x158a51dc741097e 0x28a62d88a871452 0x5a40b1828b12e1)) (q (w 0x1d744bb87d6948b 0x27643fb49778fd6 0x67406584bf018a 0x10ec48949d9942e) (w 0x285e0bc812309b6 0x13640ce8a450c05 0x5e409184db0882 0x32941854179942e))))) (q (q (q (q (w 0x48c2698a351226 0x48c1d1817906e6 0x2ef40914a1782f2 0x244e50b8a351226) (w 0x159a50bc3c71621 0x220251ac3eb07ee 0x180c5de4a5b89c2 0x29ae0bc81230746)) (q (w 0x244a536c1371301 0x29b43b74abb94d6 0x29b609184710926 0xab457dc9ab1001) (w 0x1d2c09e8b2f170e 0x1c9453684d70832 0x34dc63483a91a52 0x13e40b3888d1bfe))) (q (q (w 0x2aec0b484f302c6 0x244c0bc819d0246 0x29b44488a6a94db 0xccc2064a6b9226) (w 0x29ae535818094db 0x2aee48988f30245 0x248449183c51551 0x5e40918a6b0922)) (q (w 0x35c419e49239226 0x35fc0bc84910c06 0x10ec26b81230876 0xcf648981231246) (w 0xe8c5548603140d 0x294c48981790246 0x124c55d4179867a 0x2c144ec876501f6)))) (q (q (q (w 0x48c5298a3b02f2 0xcf406584bf1226 0x4a2091c181033a 0xcf40ce812b1992) (w 0x48e09189130212 0x28ca0bcc1051481 0x4cc3af418194ce 0x48c45c419d8e76)) (q (w 0x12fe4d987d8867b 0x227c4268cbf10dd 0x248e732886e9227 0x10524eccad1197d) (w 0x2a5a519c02b004e 0x2a5a51dc3ad12a6 0xe5447e4a53875a 0x23f643b881d0e52))) (q (q (w 0x238420a8a33063d 0x2a5c47e4a6b81ae 0x203c0a1871a91fb 0x2a0465f4abb907e) (w 0x2c460918b8e960b 0x2b42589c0e5197d 0x4cc3b44ad18246 0xafc5af4b218e8a)) (q (w 0x2cb61a5812301da 0x204a597c1410e81 0x5043a74b399862 0x307a5b3c81d16b3) (w 0x377c5a34b7781aa 0x371c6534b478246 0x30d46104b879086 0x2e3e55e83ad0d8a)))))) (q (q (q (q (q (w 0x2f7e2738a251945 0x28ea50bca171945 0x2214448896f1afe 0x11c45ef8dc710ca) (w 0xa0c3a04a3b970e 0x2545198790970f 0xdcc1bd8a771b3a 0x12b42738a250952)) (q (w 0x12a2519c1ed0efa 0x2c4253bc2ff0602 0x20fc5978a3b1466 0x1ca2597c80f1476) (w 0x23f647e81f3152e 0x269c2948b3f08ad 0x1a4c321834b035a 0x5a321c1230d86))) (q (q (w 0x1534011812311fa 0x1e62011cb1103da 0x1c7c6ce8c2f1806 0x8c43481ad1346) (w 0xeb41b9837906f6 0x139c5128ae70952 0x1df453b84ad08e2 0x5c5978a3b120e)) (q (w 0x21da011c123056a 0x2b9c1d68a9716b2 0x28ec4838a7708e2 0x2182361c023165e) (w 0x28ec01186c31672 0x1d464384ce8047 0x2a62361c123072a 0x294c61048fd875a)))) (q (q (q (w 0x1b0c38c8c9509ce 0x5c483877d08e2 0x20741a58815051e 0x2a6259fc1231026) (w 0x3254091828f171e 0x6b459f88db0e32 0x204c40e88150696 0x241c3be80170046)) (q (w 0x8e0918b2f1476 0x16c3a3813d0e41 0x236e0a0879c80b7 0x227c4268a5315cd) (w 0x241c4378a7708e2 0x18a2011c0231476 0x15da314c12302ea 0xf8c1c6839117c6))) (q (q (w 0x1bcc45f865b1266 0x48c2ef8abd096a 0x20fc4ec887687c7 0x145c57549d98246) (w 0x32fc15a881c9477 0x48c55e894f168e 0x2cbe03d87a294a7 0x270e5a38a531385)) (q (w 0x136a529cc03063d 0x294c20a43a5874a 0xfac5954a5381ae 0x48c45f4b2b95ce) (w 0x2c3c1e78e4c967f 0x10ec14784e709ca 0x22125a3c02307e2 0x210c4b783ad152e))))) (q (q (q (q (w 0x2d1c692886516b3 0x8c21d847112a6 0x158c300890e968f 0x13342b586ad002e) (w 0x197615a81410cba 0x20fc4078741108e 0x269a356c123120e 0xeb40fe84570bfe)) (q (w 0x171c2b585610ac6 0xad41a586430df2 0x243e091881510ee 0x15ac34fc69f152d) (w 0x48c56f84b50e9e 0x2e3e273890f056a 0x171c2b588fd0ac1 0x190e1a586430df2))) (q (q (w 0x1a42b4823f0159 0x4fc07283ad0e32 0x243c60389c3152e 0x48c40e873d120e) (w 0x2e3c40e8643055a 0x1ab44838017121e 0xfc4256812309ce 0x11c40118419168e)) (q (w 0x218432e886880d3 0x11c403487451026 0x8c5a389070832 0x8b2034c12309ce) (w 0x340c64a40ad84e6 0x190e03a8012847f 0x19545a488b313ed 0xa0c09982eb0ca2)))) (q (q (q (w 0x21bc238895f0bd2 0x208c09189230ef2 0x10ec69288a50eaa 0x1a444880230832) (w 0x208c56f87548cbb 0x1a443e841908e2 0x8e09180230cba 0x1df420880d71841)) (q (w 0x153450c85d480d3 0x126c55484da8cbb 0x8c14784a3122e 0x203c2f4884a8d5b) (w 0x21b42f4881291fb 0x270e1d68068921f 0x35c0878df10829 0x2adc3a7410f94d6))) (q (q (w 0x2a5c3548877113a 0x1d024fbc12311ae 0x20fc4078e2715be 0x27da50cc12308e2) (w 0x320456f49f788e2 0x48c40988610e8a 0x2d1e5b38876956f 0x11c455b89f7152e)) (q (w 0x27de1d68a1912b6 0x1ab414784e700d2 0x3b41598b5e80d3 0x21dc3b58d5d035a) (w 0xa0c3a546ad8246 0x308405885689433 0x1dea5b3c4111693 0x36418e477b85fe))))))))) (q (q (q (q (q (q (q (q (w 0x204c09d876881b3 0x2e3e02d8e9e863b 0x139c2b1825b1451 0x35fc30e8911187a) (w 0x158a5efc57d0b5a 0x1df4273810f11d6 0x1dec087c61d0afa 0x8c0348bdf051e)) (q (w 0x158c1e7878c8efb 0x2e5c61e84e71742 0x35fc30e828f0efa 0x8c034857d0b5a) (w 0x16c74f881480d3 0x1e362738b668efb 0x20525f3c4391221 0x381440746ad8d5a))) (q (q (w 0xfc43bd844c97ef 0x8c034891717ce 0x6b461a444d851e 0xeb42b580170ac2) (w 0x2af454b88bd0d8a 0x48c43b8d5d107e 0x21ec40a87470506 0x256c034841908e2)) (q (w 0x300e011844d0946 0x30764078cbb0e81 0xeb426f8b490669 0x30741a58a970a52) (w 0x2a4c1478b47035a 0x2af436284710832 0x21438c4b498246 0x35c64a8b4f00b6)))) (q (q (q (w 0x132c5a48b470072 0x177c46b8a930d52 0x256c5ac8419002e 0x128c253812308e2) (w 0x113403480231806 0x11c422684a3156e 0x245c5f340398046 0x245e1f282ee889b)) (q (w 0x88c2d5851716a9 0x158411e83cf0cba 0x271414784e71292 0xde41b980230afa) (w 0xe421d83f10956 0x361c34e422380d2 0xd2c15684571032 0x1d2c49b83ad04d6))) (q (q (w 0x210c4b78971110a 0x88c5cb887310ca 0x10f421d802308e2 0x8e09180690072) (w 0x254c45285e91045 0x19bc10e8ac88073 0x329465184ac80d3 0xeb434a42239962)) (q (w 0xfc42738b0f09ca 0xe425684710446 0x5e438642238246 0x5e609981370e6a) (w 0x1a840828a4114cd 0x6020bcc1790e62 0x5e406a812d00fa 0x19344264179991e))))) (q (q (q (q (w 0x16ae1f58b1689cb 0x1f842ef827515a5 0x32c427385ab00d2 0x8c3fd886f0072) (w 0x88c409876910da 0x1d122d5c123095a 0x204c3b485ab0266 0x1d41c442238446)) (q (w 0x203c40e87190696 0x179440945ab8246 0x10ec50b464d90de 0x88e11184ad1962) (w 0x12b639381750e29 0x207438c834b0d85 0x237c4c6465d901e 0x1a7674487fc8d2b))) (q (q (w 0x237e3fb8a971009 0x88c5ac8d251b8d 0x2c3c4fb84710072 0x371a4a9c4e7144a) (w 0x270a4b7c8010876 0x48c6038a990832 0x1fdc402834b09ce 0x202c238869d0ffa)) (q (w 0x254c111802312de 0x10ec6bf8dc692df 0x333c20c8a3293ef 0x203c3ee8741183a) (w 0x285e0918471107e 0x14c2519ca9710ed 0x170c1f1842d0392 0xca444f88830e9e)))) (q (q (q (w 0x22fc6eb8a971266 0x28cc0918abd1526 0xf8e48385930a9e 0x48c4e88adb0e41) (w 0x16942a68d5f1526 0x2b9c2b485610832 0x139c60083e3075a 0x24321f1c123120e)) (q (w 0x36740958c8f00fa 0x285c1f188150cba 0x241c53b8471002e 0xde41b9835b060e) (w 0x139c51289f70952 0x254c4b7822301f2 0x35c1f743e38246 0x1df2298ca53043a))) (q (q (w 0x2d041558c1f1b3a 0x304409482d101aa 0x3e429883e30256 0x254c4b789f714ee) (w 0x1ef21f1c22309ce 0x15a42fd89d103fa 0x28cc1d6870515ce 0x139c40a88750fc6)) (q (w 0x2cec1f745318246 0x143c0e4862e87df 0x167c56385c70426 0x158c677856b0456) (w 0x238c12b81fd013e 0x5d449986ef0bf6 0x2af445c870504ea 0x21b43e280690fc2)))))) (q (q (q (q (q (w 0x218c512854f08e2 0x204c3fd886f0f2e 0x1a6091864d10ce 0x10c42168be31b9d) (w 0x1d1459c8ccf15be 0x204c3cb88631052 0x22e449986510246 0x1532109c123157a)) (q (w 0xb442d382a30396 0xfbc51d8011058a 0x1f8410e8a8d0cde 0xdcc1bc87c50426) (w 0x27dc254886106b6 0x1fec32680691802 0x139c51283e310de 0x1a6111802308e2))) (q (q (w 0x1cd2109cb410255 0x3a246b142239b3a 0x1ff44048471058b 0xb1616287fc87c7) (w 0xfbe1f583f115cd 0xe12254c275148d 0x1c5c00b80751972 0x1a6433b83a50246)) (q (w 0x20141d6834b08ae 0x24443fd84710f1a 0x1fdc091880117ce 0x1a7a317c02300d2) (w 0xf8c2be880509ce 0x1fec0348471120a 0xf8e011862f0fee 0x23fa317c2390595)))) (q (q (q (w 0x2d6232ec91117ce 0x219444688190bd2 0x1a7e09187048d33 0x19723c6c1fd0ad1) (w 0x197603484710d32 0x4a234cc1230dc5 0x32fc0728ac51be6 0x2a5c1d68abd129e)) (q (w 0x12a245cc12308e2 0x1b8c38281ed1cb2 0x1f744228d5317ee 0x256c41f880f1096) (w 0xeb457446e38246 0x1c160918a971526 0x1dc04f842b0cbd 0x95c28684cd00f2))) (q (q (w 0x12a435481e911c6 0x195432c88b7123a 0x9d40ba82ef0ca2 0x67c04c46558246) (w 0x7cc2a686050e52 0xd6c238865503da 0x5c1bd837906e6 0x227409188830f52)) (q (w 0x11c43828893103a 0x19664d988b886f7 0x19643b9813b1039 0x256c238853106f6) (w 0x1ec4b58be086f7 0x2a2c4cb8b4100fa 0x181438f819f02be 0x19540f681f30a9a))))) (q (q (q (q (w 0x204c43388610276 0x218c3cb876910da 0x375c1ad83e306f6 0xde43bd80170dc6) (w 0x139c5dc84ab06e6 0x19744ad847100d2 0x4ec382419f8246 0x1d743f187eb0fb2)) (q (w 0x5c371819f0fc2 0xdcc238877b12b6 0x139c5dc84ab06f2 0x67e091865d00d2) (w 0x20fa1bdc68b0edd 0x3a54034453197ee 0x1a8a0cfc3e3033e 0x48c54a4655867a))) (q (q (w 0x197621d8bde8cb3 0x27845148b3b0251 0x15f427383ef0ac2 0x1a40cf83e30ef6) (w 0x1a2e034819f0cba 0x23d208ecd2d0239 0xb5449b8b970d0a 0x67c2be868b094e)) (q (w 0x237a0cfc06907c6 0xf8e40487f30bd2 0x11341f184e71385 0x17a438243e388e2) (w 0x1fcc09d87f71012 0xf8c3bd87fd08e2 0x20143fd80690ebe 0xb1440443e38046)))) (q (q (q (w 0x8c23883e30946 0x288407442c580d2 0x16475481b707c7 0x19bc35e8bcf11aa) (w 0x235210fc4e7043e 0xb1202ccbcf00b2 0x43a10fc19f043e 0x15841d689010832)) (q (w 0x1d7c3bd813b09ce 0xd2c3f9857d08e2 0x1ff43fb87fb100a 0x1a410f865d120a) (w 0x2522087c1230046 0x16b461e84e704b6 0x129c5cb86850c3a 0x87c2be819f021e))) (q (q (w 0x43e011880100d2 0x3172162cb3b04c5 0x67c10f810f09ce 0x48c2d0410f80d2) (w 0x87e0918402833f 0x1332201c12309a1 0x48c22d444d8246 0x1166091845888b7)) (q (w 0x133a22bc12308ad 0x48c26544cd8246 0x101e09184068997 0x1012204c1230811) (w 0x48c22e44058246 0xe16091838488bb 0xe0a1c3c123070d 0x48c1c443838246))))))) (q (q (q (q (q (q (w 0x133e09188ae8713 0x24fa268c1231525 0x48c54845a18246 0x1a2e0918ad68cbb) (w 0x177a371c1231179 0x48c55e45df8246 0x1e5e09188d68e0b 0x2ac2383c1230e0d)) (q (w 0x48c14e48af8246 0x6260918188853b 0x8ca035c12300d5 0x48c00b42338246) (w 0x22de09188c0802f 0x319a3dec1230f79 0x48c5a948b98246 0x22fe0918ace917b))) (q (q (w 0x2f4a460c1231189 0x48c66748c58246 0x237e0918ce291af 0x18aa49fc1231915) (w 0x48c563462b8246 0x1bee09186fa92a7 0x2d7a322c1230c89 0x48c6b4496f8246)) (q (w 0x270e09189ec932f 0x36f237fc1230dfd 0x48c6c949d18246 0x27b60918c0693c3) (w 0x249a4fbc1231871 0x48c66649278246 0x8d60918234942f 0x3822510c12315fd)))) (q (q (q (w 0x48c6dc4a338246 0x294e0918e6a948f 0x232253bc1231831 0x48c55f48c98246) (w 0x13e091804e9517 0x18ea548c12315b5 0x48c68b463b8246 0x144609185109527)) (q (w 0x240254ac1231595 0x48c01f49018246 0x2e0c3768bdc807f 0x207c2f288a30247) (w 0x248427d4ab19112 0x2ade347840689f7 0x2af642f85e51021 0x2afe3f885e50fb1))) (q (q (w 0x2b1639e85e50ea9 0x2b1e44c85e51035 0x2b262f288911759 0x13ec56488191759) (w 0xb142b34ac98882 0x22442f28818858b 0x5d449484068acf 0x2f5410f4929818a)) (q (w 0x14b449280e51246 0x202c0f3895f0c4e 0x1cba296c89f1b82 0x36b42f2884d00ea) (w 0x2b246bf8aa89597 0x15f447a84fa959f 0x21342f2880e91eb 0x2b2456784d495a7))))) (q (q (q (q (w 0x2b2421f84d49593 0x2b2421f857f0e22 0x28bc2a647119562 0x1fcc15f89a6945f) (w 0x2b26411881d0ec2 0x2afa567c5e5113d 0x2b1c494852d1a4e 0x2b5e2f281ed002e)) (q (w 0x1cbc59d8d5f0ad1 0x2b5c0388075025a 0x5c20c85670bca 0x2b5e5638ad3062a) (w 0x2b6e29c81f91c2d 0x9bc69381fd1591 0x24a433d8abf0c02 0x2b5c56d8dad0b56))) (q (q (w 0x16942d4854d03da 0x1ecc00b83150b02 0x19342b384e715a6 0x19ee5638419157a) (w 0x19ea494c0ed12dd 0x287c5f48ac506f2 0x2ac426d843f0882 0x1c4403485670e22)) (q (w 0x22c455440699562 0x159c3888ab100d2 0x19ee538860280d3 0x1a6388856700d2) (w 0x15f424d84911331 0x16b428a89109163 0x15f4458843b1afe 0x2ac438880691163)))) (q (q (q (w 0x13541828b648e23 0x22fa4b7cd7f197a 0x21622ffc29b0bfe 0x213a4ccc34b1746) (w 0x26e2538c86718be 0x10c433449b9804e 0x1ec0474abf885a 0xd2c0d6862a811f)) (q (w 0x23ee47d84028c57 0x1f2c1438cdd0b61 0x16c428a81c08f97 0x6ec63441c18b66) (w 0xe3423a84cc958b 0x2b6e0a0875095af 0x25e2229c00908a5 0x18b46f348fb91f6))) (q (q (w 0xabc1744adf8cb6 0x6ac2f9815704da 0x79c0b78173034a 0x2ba632d862d03d2) (w 0x2bfe03e807b0d05 0x179c21186550995 0x2b6e56d881e962f 0x261a59dc65b0bbd)) (q (w 0xcfc04c854d00ce 0x371c2518be90682 0x7b404cc3a91ba2 0x2b6c43c82471112) (w 0x4cc3ba813d0e56 0x2625a4c81f0ea2 0x128c6e84099848e 0x1cac56d8879169f)))))) (q (q (q (q (q (w 0x1d440998775027a 0x374443c4b53903e 0x1d4409e872b15b6 0x363c4034b55903e) (w 0xa0c17486d7055a 0x127465a8dc51142 0x179419e865116aa 0x1dd44448b531146)) (q (w 0x1d4409e872b0266 0x2d2456d8879103e 0x2d260f7822c95b7 0x2a525a9c1ad0539) (w 0x2b6c1418b558bd2 0x106421f88a10ea2 0xa0c54a4b5987e2 0x17ac1f884190282))) (q (q (w 0x2a563a88b5910f2 0x141c22881df0a4d 0xc8c195821f0312 0x2f945f7867f0cca) (w 0xd8c1758279112a 0x194446186c90d1e 0x1e5c45b84d10dfe 0x1d440a0833d0e0e)) (q (w 0x2a54450868510b6 0xab45ac88790bd6 0x226c2e985d70a56 0x1eb441a88871112) (w 0xfcc1ed83050832 0x1eac4fe43f387e2 0x2a5656088128f57 0x20825acc21b1a79)))) (q (q (q (w 0x15b44114b5f809e 0x2e8e2a084d496cb 0x54a5e9c3e90ba6 0x734155821b1b7e) (w 0x98a5eac109032e 0x24ac5134bdd8512 0xedc32c492b98be 0xe9c1d0875897bf)) (q (w 0x1f563ea8b6097ef 0x1172600c38b0705 0x13845b14c03876e 0x287c1ce8dc496c7) (w 0x301e48385670072 0xedc5fd8a810e15 0x33f444f864d0696 0x153c2b38b6f1132))) (q (q (w 0x10ec55e841900d2 0x2a0656989070072 0x14b43268b3d1375 0x1cbc56581f30e16) (w 0x1a42a780171ba2 0x208c603843f0832 0x11041b7834515a6 0x287c5408cfd1132)) (q (w 0xe421d8abd0ace 0xd2c407436f920e 0x1c2e2cc821e8a5b 0xedc1b785e50832) (w 0xe4034843b157a 0x14b422b4a81920e 0x23945408689129e 0x20742b38a1f073a))))) (q (q (q (q (w 0x2af41db836f0bca 0x241c01c80690876 0xdbc51c864c86df 0xe450f839d0882) (w 0x20721b7c9070ace 0x2d6c644452d959e 0x15ac326838b076e 0x2b842d6896f09aa)) (q (w 0xc541b7854f0ace 0x2b1c2708abd15a6 0x241c01c80690a5a 0x180c6a0864c91cb) (w 0x142c2a284d508e2 0x2b1c29684e111ca 0x159c55e8ad315c6 0x241c01c80690a9e))) (q (q (w 0x2c0c26a452d86de 0x19365738b2b197a 0x14b4034854f15c6 0x241c2b3803906de) (w 0x31c42f58d668073 0x207c31b87d880d3 0x205c406881b103a 0x21e431b87e286df)) (q (w 0x21c4415887510ee 0x14b42f5836e8a5b 0x58c0b3806886df 0xb4c034452d82d2) (w 0x159e01c8cb70baa 0x18de40f85e91141 0xedc15980ed0bfd 0x17fe2f588790ed6)))) (q (q (q (w 0x206a472c5170acd 0x1d82483c8750bd6 0x20722ffc5ff1252 0x21e2494c8770bd6) (w 0x149450084e10bd6 0x241449481ad120e 0x1f8c2f587d89403 0x2a0616982a69473)) (q (w 0x2af643c85eb103d 0x2b1e44e85e91039 0x2b2e68885e918e1 0xdbc144828700d1) (w 0x2b4e1838b82959f 0x2b8643489a71ca5 0x2042581c9a70532 0x1a6c65f495792ae))) (q (q (w 0x203c22a80ed0d96 0x129c35685eb0ec2 0x256c01c86850046 0x6b423889090a5a) (w 0x17ac41f40239252 0x17ac40b4455901e 0xeec5b64b6f90e2 0x1dc00e814705ea)) (q (w 0x23740f2821f0316 0x1b1c31689250d6a 0x164c0d68a010d9a 0x13841478b6f12b6) (w 0x241c18a8929157a 0x15f41fc418b88aa 0xe44848b75157a 0x376c22a895b0832)))))))) (q (q (q (q (q (q (w 0x1a9602e86a487f3 0x172c5e14a01836e 0xa244754b6d8afa 0x158411d80b900d2) (w 0x23ae4ad80391292 0x2b3a5c1c28900d1 0x164c2d7826b11d6 0x241400b84e712b6)) (q (w 0x1a9635288ec959f 0x1a9463a8b8316c1 0x2db429b8bc30ba2 0x28e2352c03912b6) (w 0x87c348863f0f7a 0x158433781fd075a 0x2b3c13586a51292 0xe429b8b6d0b5e))) (q (q (w 0xc54273895b0832 0x1a9622a89071bb6 0x6664ad81990acd 0x159e0af8a0118c9) (w 0x159c03481cb18c9 0x6642be8bc30b9e 0x1a944ad8039196e 0x1ef60e88ace8acf)) (q (w 0x24140c5857d1952 0x1a942a681ed0ace 0xcfc21e8ddb07f2 0xe417f83010642) (w 0x241c273895b0832 0x2b3a0c5c0171252 0x24bc2e98b1f0a7e 0x259a2b3c52d0072)))) (q (q (q (w 0x159c1fc86850046 0x139c296895b0072 0x241400b8929120e 0x7f41378a388acf) (w 0x14d46aa86df0a9a 0x16942d4830b157a 0x159c2b585870afa 0x14b44ad8039120a)) (q (w 0x62c00b8929120e 0x1e4188865e8acf 0x7940f48509035e 0x1b1c1d9862d0d6a) (w 0xd2c29189eb0d9a 0x4244c6431189c2 0x204c352c92f146e 0x1154296880d0622))) (q (q (w 0x5c494890716de 0x1b360f6803906b6 0x20ac18886a51211 0x52c10586cd0bd6) (w 0x24a45b784550a5a 0x5d40f6803906b6 0x148a188c017120e 0x1b240f485090702)) (q (w 0x1b94370862d1186 0x28e40ba83110ab2 0x138400b845504de 0xc460f68929120e) (w 0x242449782a10bb1 0x1b2429183450696 0xc440fe85590dc2 0x2af429a84e10a9a))))) (q (q (q (q (w 0x15f42d285a90616 0x256c01c856b0b0e 0x24a448384550a5a 0x662150c5670316) (w 0x15320ccc5470a86 0x2e02188c95b11ca 0x1a1418583f907e2 0xa840cc83110a6a)) (q (w 0x256c01c818b0ace 0x24a448384e70a5a 0x376c6a785fe8317 0x24240d680230696) (w 0x11c42538497120a 0x174c188830b055a 0x15342d2833f0baa 0x139c22a852d12b6))) (q (q (w 0x299400b8929120e 0x8e01c818b0a56 0xe40cc87bd0ba9 0x82436e41998a8e) (w 0x263c51c42a182ea 0x5c48281ad0542 0x241c55e84e103da 0x36b42f587208543)) (q (w 0x18b40f3831180ea 0x7f46af85590dca 0xfe60f684550a5a 0xeb46ed843d13a5) (w 0x155c58583451212 0x266c35a85291a36 0x79431286270d8a 0xfe41378a3902ea)))) (q (q (q (w 0x7b400b84550a5a 0x13842d485890ad6 0x8c0cc857d157a 0x256c01c818b0a56) (w 0x376a1fcc929120e 0xd9403c8685142e 0x80455a899506b6 0x155c2ac82f5014e)) (q (w 0x2dbc22a852d0b6e 0x241c55e84e103da 0x28e400b81a70292 0x68c63b80690306) (w 0x15f42d482a107f2 0x6642c489290ad6 0x256c0c5852b0046 0xc440f440a78072))) (q (q (w 0x7e405386e50c5a 0x28e463b817500d2 0x7b400b890708aa 0x16242be85a90542) (w 0x6642b5803912b6 0x24a4011818b0a56 0x1152053c3f90346 0x35c6ed42a18622)) (q (w 0xe240b6831504ce 0x18b433b82a103d2 0x357c2ac86e50dc2 0x147c053826f03fa) (w 0x16a455e84e107f2 0x6642b585890afa 0x62c295802303da 0xe44838929002e)))))) (q (q (q (q (q (w 0x8e22a852d12b6 0x241c55e892b1211 0x256c01c8a6f17ee 0x15041c584550a5a) (w 0x256c30584371bb6 0x8c20c852d115a 0x2de43808904814f 0x13842ab86e50c02)) (q (w 0xeb407282ad0ad6 0x2f3419785d31252 0xdd460b852d08ce 0xd427d8abd0756) (w 0x24a20c5c95b0072 0x2414156829b035a 0xe145ed85288333 0x24a4270834b035a))) (q (q (w 0x28e2137c455120a 0x69c55a82011caa 0x14a429185590292 0xe1433986c51336) (w 0x60c49484e10696 0x174c034856b0b52 0x176413782cf05a6 0x62c484892b1bb6)) (q (w 0xd6c1ba8abd120e 0x29c01a83ab09f6 0x256c20c80390b6e 0x14b4456838b08aa) (w 0x8a01ac0230676 0x8c3058a650a82 0xd415080390a5a 0x287c5634023802e)))) (q (q (q (w 0x287c47e40358046 0x2ac431b40a78046 0x17a450f88968307 0xe2137c0231036) (w 0xe2150c0230dda 0x8c26982a11242 0xc462738bf28543 0xcee39e80c50fb1)) (q (w 0xdd63a980c50fdd 0x9ba1d5c33b0bd2 0x10645d3852b16ea 0xc440c18035014e) (w 0x2a74487843512ae 0xfc418283e90612 0x29e011843f0072 0x2f0a188c3e5097d))) (q (q (w 0x11c422b43f98922 0x1a24295894f174e 0xd2c5138b75076e 0x9bc4ab83f9121e) (w 0x8c20c80390bf2 0x2b2a137cac711fa 0x12fe0b4816302ce 0x9bc269c49f0839)) (q (w 0x60c0538039097e 0x8c50f826f8046 0x115c4a88a2689f7 0x11c41a583b71102) (w 0x248442a888510ca 0xe41fc84fb1086 0x10ec0c180a70832 0xe4569802304de))))) (q (q (q (q (w 0x29e011826f0542 0x206a0c1c1f30e59 0x1362137c8970bd2 0xe22150c0230542) (w 0x1a2433b894f160a 0x23f418a834b0d1a 0x16345468e4c89f7 0x101c1d680bd0756)) (q (w 0x9bc18a84fb043e 0x243c01a895709ce 0x124424f84a317ce 0x23f425f82a108e2) (w 0xe4053854f0e22 0x1362011c0230832 0x128c26b4035996a 0x1bd42708b5a814f))) (q (q (w 0xe945c8426f876e 0xeae2e58a2e8543 0x9cc27081750bf9 0x1d1c51c8929120e) (w 0x35c47f84fb8bd6 0x1044573830d017a 0x147e00b8023081a 0x376c4ab88550245)) (q (w 0xedc1d680390a3e 0x1ad40ba8a108a3f 0x20742d586751036 0x5c01180390542) (w 0x9ac31a45479032 0x5d42708c490a12 0x5c40e881b15ce 0x104405e840d061a)))) (q (q (q (w 0x151c4ad85678046 0x104418680d70fb2 0x8c28f8811081a 0x16b228fc3b7075a) (w 0x23fc5c845479742 0xe44ad84bf0b57 0x169c1d544bf8046 0x35fc4aa8aa9197a)) (q (w 0xe42c385890046 0x5c27d85668757 0x28e405e840d061a 0x104406b85470756) (w 0x15f43d043ab8046 0x103601c8711157a 0x13ee1d6851f097e 0x119c26a836d1539))) (q (q (w 0xe44ad890f0922 0x35fc2d5451f8046 0x13ec28f80390046 0x191c0cc4567875a) (w 0x6b447a85d9157a 0x24a448383050a6a 0x119c1a28023153a 0x241401c846b01ca)) (q (w 0xd622fec9bb002e 0x56a2ffc46315b2 0x11bc08181071cd2 0xdbc51d80690bfe) (w 0x16cc00b858904d6 0x256424b85930b5a 0x14b42fe892f0a2a 0x17fe48280390046)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(7,1026919682631073931),(8,981883686357368922),(9,657604719695413264),(11,46),(12,24846642993039092099235815724867576661325478240270),(17,1777793),(18,1368201),(22,68915671629080378624761991),(25,9150593985088197378198),(26,1026944424864284817),(28,2064513),(31,9150409303963135377505),(33,3367548648892260790728930442054176270729756678),(39,9150409292967616389217),(44,1094478076094898315),(45,123154966519841),(52,1008905284121591937),(53,7708172398800220013494626989596701),(67,7302553858654304753029742290657352),(68,8929206034601757261958),(71,792713258406600840),(76,1026944421911044241),(83,139103322177693),(84,990908476791406732),(85,14362820694),(86,427413596380040555867525794764878065762329),(87,156547004622481810268906287430199360503818),(101,117660227911766),(108,972895730502393991),(116,1094477526137757831),(126,120410079993939),(133,990912328974688403),(135,133605495619799),(137,212523165492200682788326650029407069528578917757329434),(139,6936786505969716838540),(142,76473745663674068514472104),(144,9298140851200600834080),(145,139104932888801),(146,84672462856331),(156,85771571437601),(162,80273610948643),(167,91819019944070),(168,94018043199622),(169,98416089710726),(170,124804368777350),(171,14905419600110310195234),(172,92918531571846),(173,95117554827398),(174,99515601338502),(181,194621209362531),(188,968376734691368993),(189,139104597016749),(191,11275657350),(192,85771571175457),(193,9150233644881339097135),(196,846853145309220565352855535686),(197,4543804511031660006007996779651119),(203,599229175598801197092744413318),(204,94908941832376004905394202),(206,837755296960430113),(207,316949224343182217754622492704),(216,13355924648406880313355),(218,12483657899),(219,11544125578),(220,12483649674),(223,1121526063547621552),(224,9187505488183814619320),(226,819690869933482001),(237,1121521666642124957),(250,96718788480624495413166097),(263,111829881547431942942285874),(264,282280554095039643588122443794),(265,11544125594),(271,1540279456911474758),(273,707145415577878552),(274,1089973376620331187),(275,1089971177462849682),(276,8929061902373466046632),(278,52174511276858908223245567086349860904),(281,1504253408134668358),(282,4612122915974116999197),(287,118209782194321),(291,123708816728209),(292,1094498966950027442),(296,2332724719933924086383570313297926),(298,11437499272096421175318),(306,109412029908202684592807978),(311,287236849679589296934451019855),(320,133605830647955),(322,2028399433919380983149711151349784),(329,9335151504965135564988),(334,576493191252230170),(336,1139536065151565969),(349,960671695881713977011655163933),(354,604188189753717388217981264050),(357,2515266397298923014271456770277404),(371,1134992874514653248),(382,14794739153262386675778),(392,16644489273),(393,123709823754443),(397,9335151500564874297500),(398,981870487184031777),(407,9335115476167445512380),(408,1002761658545695085601533558850),(410,8412710711340798935190),(411,1094502817254269129),(413,100061397123095),(414,3383424),(417,15637487750),(419,2028466291749516073564784185065478),(422,1139513522210095274),(424,103366643826860),(425,262466865186225991416331452422),(426,13318999609771288756258),(427,8302021236950171861131),(435,1117010367546597430),(439,599230685575218345441824800815),(440,8929291605748087439565),(442,1116992771199787031),(445,125904550895649),(447,64640729236572871077548868048787881999),(449,1504246261309063238),(450,1504246261309063182),(451,1504246261309030414),(452,1504245711217672206),(461,109412029908202684592685098),(463,1121521666642116753),(466,123709555286161),(469,1121514518809157747),(479,1247046469598402444111371694857564723497525701960879218163743306932296),(480,282280555275775397087943393298),(481,123709555286215),(488,986406528176316550),(490,76169226524246856866955418),(496,921139219441970303187357696050),(497,9150679538086008168583),(498,136351656190009),(503,121510465020104),(505,76473487292155195501846575),(508,76473487328187297767784652),(509,74054823978158554413744268),(513,12987084341976047943712),(514,1540279456911474710),(515,1540279456911376406),(516,1540278906820018198),(518,136903291576434),(526,1139547061408727245),(545,1117015867454570701),(547,136354476007638),(549,819754099772031030),(550,12987084341976316444704),(553,118209782136979),(554,15033442382),(555,1558296054712647754),(556,1558296054712647706),(557,1558296054712582170),(558,1558295504352788506),(559,116010826260627),(562,134704738697353),(564,8117553796209653702795),(581,2515266406971510306941989988876316),(596,8539496120686536751460355525763110),(598,819734300173066256),(599,1094495120471548054),(601,76170591763467142023053466),(602,563013731606028348),(603,100949106403997718168330257),(604,12987052816778052313120),(605,284758551601751309691830812694),(606,93696215650149293718151206),(607,2031745),(613,12987084341976316444752),(614,12987084341976316379168),(615,562985690770702365),(616,576514084792107040),(617,1139547061408768205),(625,194621209395299),(626,1134992873239355453),(627,227),(637,8657789011),(648,316950433269001831834041417760),(649,1621361843598065704),(652,626472924476808986263375249577),(653,136355079848104),(654,76473745663674071132037320),(655,136353535762522),(662,15369764993),(664,123155771932705),(665,1639378441399271468),(668,127557107556497),(669,1139531665762648237),(670,138554371711148),(675,1121530462131118290),(676,76473745636655222750978264),(680,1139544311555596466),(691,15100551251),(697,139104060121269),(699,297140974714950986839901093940),(700,110025605586145804856688682),(701,13724936103172250435636),(709,1139547061408465069),(710,133605830877331),(711,9298262511619103187123),(712,1135043461982617780),(716,14361878592),(720,29319845722916825407553568),(721,113643491624268673533354039),(725,139103523578072),(732,9298280542513306992820),(733,968375636791197847),(737,4237315833064303522959802078134545244209348674),(750,963870386151374982),(751,3539072),(758,14351864145614343323654),(759,14698127502),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,14315123789751604543522),(763,15089887040847405711394),(764,1026944424662982860),(765,3449143),(766,9187487475984865312897),(767,9187487475434505322625),(768,3547451),(769,1026944424931451080),(770,9150648024434629542056),(772,3514641),(773,125358554357905),(774,3186971),(775,3318043),(776,3514653),(777,3547421),(778,14499591230488700059682),(779,14794739135668052885538),(780,14499591248083033849922),(781,3187043),(782,1139547611231617208),(783,120960977182803),(784,136904835391622),(785,9298276025712023183453),(788,4722830383870988599310),(789,264946674421302480245042307086),(790,3547439),(791,2515308499047396165929477815418908),(792,963869287847886934),(793,139103322202320),(796,3121473),(797,1089941483265982502),(799,3547447),(800,76473708765686721662124212),(801,44131105699797614385815567),(802,576493741612089370),(804,8929075414271926919334),(805,14020088512500852293692),(806,9187505493131952578760),(807,91283049803713766209626159),(809,1121521666641600657),(810,2891904),(811,44131105699797613446176793),(812,576511335945879578),(813,3547457),(814,563016481593032760),(815,2028448957264014187361744988487686),(816,14647165200672710262850),(817,599229174639565999459250823302),(818,14942313105852063088706),(819,80273610948709),(820,15052993570294320398402),(821,80273610948710),(822,136901546647641),(823,1099011914909311159),(824,3383631),(827,3481935),(828,3514703),(829,1121521666642125019),(830,9334894775043001311370),(831,3187027),(833,1089951383434608754),(834,1121521666105204940),(835,3383639),(837,576491542320398358),(839,3514711),(841,3383643),(842,1094477524124123270),(843,3039579),(844,544971292731113504),(845,3514715),(846,123157785034785),(847,3440768),(848,702641815480746012),(851,1121529912375042229),(852,3514721),(853,1116972981198831736),(854,554663029812835907590079078447),(855,80273610948714),(856,96718529974000387191210001),(857,35063091988392191936053318),(858,3449191),(859,139102986346675),(862,136355885326525),(865,316941969902739739749866799121),(866,3416427),(868,3481963),(875,11806479192865622130736),(876,139104060407989),(877,113643749955257344492765209),(881,576527280542253112),(886,1139536065151574225),(888,102814740168768),(889,563003285842886688),(890,100949254004974105169363023),(891,1094498968963309715),(893,563016481593065532),(894,8966085996559346000006),(895,576496490458251296),(896,11585037196439035699226),(897,36574286084320138514137113),(898,3408000),(899,3473536),(900,38689869442725882091987023),(901,12618536765121941356608),(905,503638508511097500995821946896978467684418),(922,80273610948632),(940,76473745632148873740386504),(941,76473745663674071132086487),(957,1008927827197239452),(958,15033565217),(960,819735405792378934),(962,837749804301860922),(964,136904768684149),(966,133605831098419),(968,80273610948686),(970,14315123807345938333762),(971,3506304),(972,981864992377716826),(974,1008886590141939808),(977,7822338331537795268742),(979,120960977576075),(981,100617260548239),(983,1026919683100868776),(985,9003105606939157643476),(987,1135006073687965820),(989,118761685926071),(995,118207634554904),(996,1121529913046376658),(997,75264561468022127991382182),(1002,7342831496327332241447190201720930),(1020,8265105217604838694970),(1107,1094495120471548102),(1108,196819561537603),(1109,196819561537571),(1110,125359158403281),(1111,35063091961364546388115530),(1112,1139547611231690973),(1113,3449209),(1114,36574286084320138514333728),(1115,576514084523606048),(1116,562985691509047338),(1117,113643749955257344492838937),(1118,4722780864068108902429),(1119,12765561280206010277917),(1120,4722884455657577693222),(1121,3481959),(1122,576524531696156754),(1123,1121520016703012999),(1124,576527279736946744),(1125,123159664599129),(1126,12282183815),(1127,66526963769408),(1128,11142297321521979711530),(1129,1139544312226996437),(1130,1094478076094898346),(1131,436884901674221593),(1132,100617260548135),(1133,67705232969259177191153689),(1134,11142315338119512449038),(1135,4722659249284238802973),(1136,118209782169742),(1137,11437526296992653131814),(1139,9298276039463032791218),(1140,118211527385238),(1141,604188189753744392773382275201),(1143,316932297315501115712523730970),(1144,995363693812990016),(1145,1026944424864342170),(1147,1139513522008596634),(1148,963850593868234838),(1149,2596388616234354981376979225542673),(1151,15101264073),(1152,316941969902793790644325793824),(1153,1139547610225057937),(1154,123157785616442),(1155,15033442406),(1156,123159933100122),(1157,1134987379708313724),(1158,80273610948672),(1160,1139536065151606984),(1161,12766281925968196763674),(1162,3481903),(1163,96723215973956399202172960),(1164,14429667475),(1165,136905572950073),(1166,3383607),(1167,14698029195),(1168,16980418780),(1169,9298140883638609731611),(1170,3449175),(1171,4722830383871055749134),(1172,15033442410),(1174,1117010367546572857),(1175,1139536064883155144),(1176,9150593984536427307062),(1177,3416445),(1178,1117015865104793657),(1179,16980418748),(1180,133606032556210),(1181,16309330098),(1182,8302012232500166361208),(1183,12323244746403310125070),(1184,120409073827982),(1185,657601420891988025),(1186,824241204979908742),(1187,102814740168794),(1188,1139547611231699122),(1189,14698602643),(1190,14698340499),(1191,3416411),(1193,576529479565672540),(1194,1139547610023657656),(1196,1139547611231748312),(1197,16644833409),(1198,1089990963436904531),(1199,1134992872366907451),(1200,837755299443515453),(1201,8929061886975671803965),(1202,1089990962430238784),(1203,139104597278925),(1204,1134992875118403645),(1205,1094477525197996179),(1206,1008869545362612320),(1207,1121520017039122648),(1208,16711983288),(1209,1139544311555612853),(1210,1135030266030686301),(1211,777482566437148365988521435162),(1212,96718788228417968880746513),(1213,3449203),(1214,120410617364618),(1215,101716705247376),(1216,37783211921949165929889821),(1217,5050894460773731803735194545209366),(1218,76473745663678469782593736),(1219,138554371571884),(1220,102816753819802),(1221,109411771653779054783848495),(1222,102816283836554),(1224,2028404386284037923462673126735878),(1225,29922832695026112912244742),(1226,2170465435547780508135207559380998),(1227,544988887132012576),(1228,100953201554156635634098190),(1229,3416435),(1230,11142315338119445266446),(1231,136346555850807),(1232,963817603619823671),(1233,316936528740341710701602275345),(1234,93696215596106098189680687),(1235,11585037196439035723823),(1236,58830717935691),(1237,14698381499),(1238,117653515804689),(1239,9298001285247925452954),(1240,139104597016669),(1241,16643465271),(1242,136351925076011),(1243,8929061901821495361670),(1244,1089990971020664967),(1245,120960977617083),(1246,11437445227251558113302),(1247,1139540463197847709),(1248,13208332681418425950255),(1249,4722848401019082522671),(1250,76473561110659443088392348),(1251,2329486767356351424437063343924869841002446768916767563810),(1252,139100838338653),(1253,139104597278781),(1254,108816532174561988472799270),(1255,11476877451),(1256,4722803382066648186909),(1257,9335079442422691348680),(1258,930969599781064652067789275161),(1259,1117027414004408500),(1260,8264717858556915441690),(1261,11585073225236054728730),(1262,626472924550667999259517182118),(1263,9335174025709970989229),(1264,4722884455657577725994),(1265,1103514963975757970),(1266,981863890114265169),(1267,1121521666642116812),(1268,16616688747293212372292601787174699014),(1269,35063092006408789468790858),(1270,563003285909995552),(1271,120409074057386),(1272,12550643862),(1273,1135026963334570077),(1274,1139513522008572042),(1275,576487143736950822),(1276,136904567431383),(1277,136905573990505),(1278,100617260548230),(1279,8043428987816060264527),(1280,8929210537654112059563),(1281,5387097863744825860129),(1282,120410617782426),(1283,133605428519125),(1284,1094495120404332698),(1285,702630265642000443),(1286,118211594215559),(1287,8154424767462272884882),(1289,7718330432),(1290,1914089222441615402),(1291,255041945181199821217651351566),(1292,125902202085433),(1293,747680009636225049),(1294,8412728729038447370444),(1295,1121521666642092236),(1296,576493741612023834),(1297,837728358858350635),(1298,133605831188693),(1299,103367400792108542938767439),(1300,9187577560622266253494),(1301,118207634554944),(1302,990912328974655622),(1304,12282126470),(1305,436884901942657053),(1306,1094498969097773234),(1308,123157517180982),(1309,136903694672041),(1310,133605831123122),(1311,9298280542513307254996),(1312,10335953035),(1313,14429593735),(1314,16711983286),(1315,4722884429816101527578),(1316,1026944424864325847),(1317,1094477526070509718),(1318,15101264077),(1319,136354543091917),(1320,100617260679225),(1321,103371200875429273300230166),(1322,986372990924120202),(1323,1794195),(1324,66526426882126),(1325,125901799776355),(1326,1094477526070542490),(1327,129757943038001),(1328,15101296841),(1329,139104059367485),(1331,702640711069343769),(1332,963870386151342219),(1333,972895730435285146),(1334,972895731106586825),(1335,1139547611231781084),(1336,100953349682057477102362638),(1337,42884913291307),(1338,96718788228417418722279441),(1339,871585959134110359619122241568),(1340,188431),(1341,30239724199960),(1342,1103503417425625244),(1343,9335151509361906786461),(1344,1139513521673158810),(1345,1094498968963555482),(1346,1139544861244612796),(1347,136905573990569),(1348,118211594494102),(1349,4722929486155286315037),(1350,1094498968359362743),(1351,123709823754385),(1352,4722659247634904252433),(1353,1558365323341070362),(1354,103371200875429273300107286),(1355,4722848418613416312911),(1356,563003285842837578),(1357,2028466290842674116885172300431366),(1358,120960977617100),(1359,11806479192865420607517),(1360,96718788228419618752167965),(1361,120409141239986),(1362,1062977069368320145),(1363,2028466291749516060052333485178886),(1364,125359426797777),(1365,134702725243050),(1366,12765709902292852490266),(1367,11142099159290017587238),(1369,203417369329699),(1370,37480722140563735033741346),(1371,1932092624492609558),(1372,14161469587),(1373,123154966626337),(1374,133055940403314),(1375,123314123386405014953541657),(1376,12618090910408166268950),(1377,14161502355),(1378,1089970077145382957),(1380,94909974836516836721705007),(1382,1089990971155439762),(1384,2842752),(1386,819708462119526429),(1387,106390194929469433955590176),(1388,13624361099),(1389,16241279009),(1390,118761685926023),(1391,8782736489774992637541603795533838),(1392,6369216404555770883881873751531547),(1393,1135044011537137865),(1394,1950088878576943126),(1395,118761685926088),(1396,4828285576670432177931104467669742351640838158),(1397,1121523865061089449),(1398,1121520017039089872),(1399,8929066404872709161106),(1400,101167352135848),(1401,8929061901822569136274),(1402,120409141239851),(1403,1139541012618371282),(1404,824256049930616982),(1405,125908779761722),(1406,1121529913046130869),(1407,1089951383904444530),(1408,62871669594184056575180936),(1409,94908720322759058757402671),(1411,114856254871070837541077052),(1412,1261591),(1413,108202661326189092844003375),(1414,15100256345),(1415,9298276039463033012434),(1416,562985691509030944),(1417,12765845015779298992207),(1418,11806479192865622065184),(1419,544988887400505424),(1420,12349530259),(1421,648574427944591439),(1422,1139544312227045589),(1423,139104597278893),(1424,981870486714064929),(1425,15101239504),(1426,9335151509363786260680),(1427,103366643826845),(1428,1228827),(1429,8412728729038246043848),(1430,309517351981630540618521722909),(1431,64080595611957619311370374),(1432,2454431560583041301546289728946210),(1433,117659959246994),(1434,123617277192009961460531234),(1435,9298262516566905512115),(1436,119853277724705),(1437,2629760),(1438,1089988771796639931),(1439,576514084792041504),(1440,11544125583),(1441,123616539322239865447612450),(1442,12282183827),(1443,15033253921),(1444,3501372181545292233666771310758920959759302696),(1445,9335043405927614472370),(1446,981886983818403975),(1447,139103321694353),(1448,139103322112205),(1449,4722848400468722704410),(1450,76472675203001665288863776),(1451,100615380738099),(1452,842273747041968275),(1454,100949106403997718168084494),(1455,9150409292967616192576),(1456,8929070911221921120426),(1457,2332742055024220923773504356761679),(1458,1134973634403524672),(1459,73450582442805770187129014),(1460,16617195862012337906097615151594356742),(1461,1089950282311655439),(1463,15033442405),(1464,8929215044004330766538),(1465,259998239548003133278107533346),(1467,118209513709706),(1468,120960977551547),(1469,120960977428555),(1470,136354476007629),(1471,15200693613226860347424),(1472,990912329109119180),(1474,221207),(1475,66525688504377),(1476,1072111691360831840131811246127),(1477,118761685434451),(1478,940909693458729988909940834361),(1479,123154966781985),(1481,9335169527061367455956),(1482,103366642786331),(1483,1139536064882999453),(1484,76473708765682324488167624),(1485,1139547609419415733),(1486,96718788498638895130804256),(1487,10066550799),(1488,128107601912018),(1489,130307229188312),(1490,76473745668182069678473425),(1492,11806353092076122865689),(1493,8929206035155875692742),(1494,125359426863316),(1495,972895730300936330),(1496,819690869933482013),(1497,103375480398456633684475911),(1498,1139544861781491921),(1499,127557308907629),(1500,1139544311555875029),(1501,1089990971021205705),(1502,125359426863319),(1503,11806479223652350337056),(1504,8929210537651897254026),(1505,8929215044004330766540),(1506,16617195862012337906097615703833329682),(1507,11806767489217102094368),(1508,1139547610493149365),(1509,1139547609687875765),(1511,1094478076094898330),(1512,8929233004520058617888),(1513,9335151503315935338707),(1514,599229175598796691293422608518),(1515,1139540462862180509),(1516,1121523865061040297),(1518,1121496924475957398),(1519,4722884447410435317786),(1520,9334894759099545763974),(1521,114859759342597481028821024),(1522,117269494144196338226946082),(1523,9335079445721964552407),(1524,1026944424931295389),(1525,1639378441399312428),(1526,96718788228419618550841369),(1527,122105197422654854925770786),(1528,139102986313901),(1530,981904030141407378),(1532,12550643854),(1534,1117027412326662344),(1535,842273196279382070),(1536,1504317179809054790),(1537,12765664862997775466522),(1538,117659959222411),(1540,66498447057536491931697290),(1541,777502516148421481818412220463),(1542,9335079442422691332250),(1543,1103514961828012178),(1544,12617998490),(1545,8966144560948835467414),(1546,1950085030084952078),(1549,6899906535768877908119),(1551,98416425255046),(1552,8966135548799832473746),(1553,114852675792886373519163437),(1554,1094498968963571890),(1555,1094498968963571893),(1556,963869288183242838),(1557,73450582456316567458594962),(1558,15369437304),(1563,1878064824006098994),(1565,11437499272096421175334),(1566,128107534688406),(1567,8929061901821495361679),(1568,96718677547955175890878481),(1569,1139547611231699154),(1570,139102919409821),(1571,100615448510550),(1574,101167352037514),(1575,1089992620221554834),(1576,1008906378531954727),(1577,11585118260682304167978),(1580,981847947598389338),(1581,13651113095330943262770),(1582,9335174031210079281335),(1583,12322888959833724805134),(1584,9187577550176570228920),(1585,819734301381173264),(1586,120409141239978),(1588,1089970077414260850),(1589,103366643761291),(1590,133055739748507),(1591,9335169527061367193780),(1592,98967590600768),(1593,117653046353984),(1595,76473487157030168680571050),(1596,995415378779332754),(1598,1008891537675518010),(1599,1117015863359905820),(1601,75264598406562216347639958),(1602,8265123232005697019962),(1604,12322906976431257542726),(1606,14429692051),(1607,14429937811),(1608,968374534997622918),(1609,968374534997680271),(1610,118209782104209),(1611,14429905050),(1612,12148105354),(1613,118210855911559),(1614,73146948904731627220058258),(1616,73146911988722732079726738),(1620,1139547611231781052),(1621,819718361281486902),(1622,819702966239420470),(1623,15101198425),(1624,1135028616763613340),(1625,1135030815786868892),(1626,1026944424327389329),(1629,436899747295928345),(1630,1026944424864317652),(1631,12765628834750780792858),(1632,1026919682631098536),(1633,990912328639144093),(1634,73148055839996933675049160),(1635,1139544860908757149),(1637,13355929156955920621615),(1640,828762946549137542),(1641,1031447472318914647),(1642,136354475982937),(1643,134704335896755),(1645,117654254461006),(1647,1089994262777110615),(1650,9298167934925336166493),(1651,1026944424796725402),(1652,1026944424528707788),(1653,8412728729038447386839),(1655,9298276039463032750258),(1656,120406858768467),(1657,13208386729564038815782),(1658,1134986279256858705),(1659,702640713217220636),(1660,13208337187767973437478),(1661,74055635513298410416554126),(1662,138546787311687),(1665,12282208403),(1666,702614872478982169),(1667,100616790794378),(1668,936828446616674440),(1670,123709018415241),(1673,846818694760842776950768074774),(1674,846824135148410040490903928854),(1677,13355924648408021327914),(1678,103366643605651),(1679,139102986395821),(1680,9298276039460415537335),(1681,13651113095330339184727),(1682,8412728729038313152669),(1684,1135043461781430389),(1685,76171477310752275358351477),(1686,124806650757288),(1687,8412557571359201657000),(1688,1026919682631073959),(1689,1135041812513841332),(1690,9150404784419448447030),(1691,1099011914909573335),(1692,1094495120471548039),(1693,990912328102273181),(1695,846779546565165203),(1698,76472970648196653763477643),(1699,1094495120404078731),(1701,136904298914000),(1702,98967590600728),(1703,76473745663672971553325268),(1704,98967590600782),(1705,100060793004071),(1706,287236849716500806075570118703),(1707,15975362285431414972430),(1708,1139547611231748280),(1709,297137347420983308888509530152),(1710,1008926170479853643),(1711,1026919683100909713),(1712,837769589873303595),(1714,67707889381477186628796509),(1717,810742502202146832),(1718,98967590600806),(1719,1116992771199459367),(1720,1094495120404390089),(1721,1139544311555645621),(1722,10335936647),(1723,11437247068317056942099),(1724,1819518574713471015),(1725,134705208270977),(1726,950361788171845811),(1727,16711983320),(1728,316947410622438421332469669935),(1729,11142653108091565236238),(1730,11807051172558286553136),(1732,122408351372412926619615298),(1733,11806461196059701379097),(1734,59485386955573298366970991795922845730),(1735,12617998493),(1736,123315045737123898500644930),(1738,6863017558368784269427),(1739,15369650290),(1740,282280555275775397087943393307),(1741,1914089222441812010),(1742,10537279627),(1744,8412728726288996737169),(1745,1026944424595398801),(1746,14020088509750865256508),(1747,6490985146439458115534816635379744),(1748,963856087936147489),(1749,8966135553199758000274),(1750,79169132552207),(1751,1026944424595849361),(1753,12765583798204147130397),(1754,136904500322524),(1755,1139547611231649980),(1757,9335174027911947329752),(1760,1135009369000632363),(1761,1121521666642018508),(1762,1121521666642018461),(1763,1026944424931426461),(1764,125359426830493),(1765,15101264017),(1766,1139544311153205436),(1768,15101296785),(1769,123314123386407213708361757),(1770,963870381587308601),(1772,1012665177679282903948303024157),(1773,123159664664662),(1774,136904768684089),(1776,981870485908709403),(1778,1693423836756484184),(1781,1103507265045233832),(1782,8707655931444491026493),(1783,1139547609419653304),(1786,127558181560496),(1787,108202698242195238399959087),(1788,13208332681419566997542),(1789,68916778546300497022845068),(1790,64684505060910222651138134),(1791,74960116241692341310070841),(1792,810742502202245148),(1795,97318389530640),(1797,2008154161005492309167694952914954),(1798,9003105606937009922230),(1799,122407096840672632358789126),(1800,981870487184056384),(1801,1026919682966642856),(1802,108203104088588605979025455),(1806,963872581348958266),(1807,1116994970222714923),(1808,648550785088839696),(1809,73450656238788712510881960),(1810,76473745578097979550007477),(1812,1116994968679555130),(1814,1139547609419407541),(1816,9298275991627162722397),(1820,1135024762163830873),(1821,56081603305559),(1822,103366643761309),(1824,8965959893569615552647),(1825,968389380955103382),(1826,9298276039463033053394),(1827,963856088674541596),(1828,981838051121242199),(1829,12282110087),(1832,1116971880478531599),(1834,14429913271),(1835,73148092724462484783751307),(1836,129756332163177),(1837,129754184097873),(1838,109412029908191688335450154),(1840,8264848490437457002592),(1841,1117016417009008840),(1843,120960977617035),(1846,981870487519322139),(1847,842273747645841542),(1848,117655865180249),(1850,118209849516210),(1854,9150593984536695742522),(1855,9150566911255912357917),(1856,14429904953),(1858,648571676950536217),(1861,1094477526070378630),(1866,16980074653),(1869,842258351731556380),(1876,1116993322700849286),(1877,1139531116342124698),(1880,9150292205975515480184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2532065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe46bd85730b69 0x17fc48445738046 0xeb427d851f0ace 0x319402e897c8c4b) (w 0x189e084846f05a6 0x18d6006805d1941 0x189c0348a3b12fa 0x15cc312810908de)) (q (w 0x17f4497851512b2 0x8c2b389090a5a 0xe41d684fb0a3e 0x17f449785151b76) (w 0x147c2b3852d1212 0x8c01c83ad09f6 0x4242ff895a89f7 0x28ec034451f88de))) (q (q (w 0x14544ac86270c6a 0xe4011852d125e 0x17fc4ad85fd08c6 0x14b449785150ae6) (w 0x256c2fe849706b2 0x14546dd851f0072 0x8c01c85fd125e 0x27aa231c52d12b6)) (q (w 0x16b4483856b09c2 0x256455e89290a56 0xe41a2895b0046 0x256c01185ac8a3f) (w 0x28e46aa80168acf 0x2de451d8905120e 0x15ac2c485cb00d2 0x256455e851f0ace)))) (q (q (q (w 0x14dc295895b0046 0x13ec29f80391252 0x28c02480ae8a3f 0x66414b85050a52) (w 0x1b8430088c30d92 0x155c0d682f10dca 0x6ec48280170d66 0x1a415682d309c2)) (q (w 0x176455e856b1252 0x147448389670db2 0x145428b8759125e 0x2dbc296895b0a16) (w 0x62c00b40af8072 0x17640e889070a9a 0xe417f84970a72 0x10542dd85b28317))) (q (q (w 0x7442a683331786 0x15cc01189590bb2 0x62c3ac830102be 0x666296895b0072) (w 0x1eaa199c5cf0b59 0x2ae41eb88e101ae 0x16cc00b826b06de 0x256c01189590b26)) (q (w 0x175466b836f8072 0xc040cc8c6d0666 0x2564296818b0eb2 0x241401c895b0046) (w 0x1254636836e8317 0x1a451d8225120a 0x15cc01189590316 0xdba199c95b0072))))) (q (q (q (q (w 0x17642c382db01f6 0x28ec11283330ba6 0x15cc482818b00d2 0x118c28f80af12b2) (w 0xe44ad802309f6 0x2b0c607898c8317 0x2de40348a3b0c6a 0x8c4ac85d30332)) (q (w 0x13ec23180af0ae6 0x4244ad80390a3e 0x3640a941998316 0x32741528a3b1a8a) (w 0x16cc5618b3d0b9e 0x24bc24a89590b5a 0x2bc0c581090332 0x8c01c84630a3e))) (q (q (w 0x2be296895b09f6 0x2e41b7898d1209 0xfac63683d9001a 0xe44ad802312b2) (w 0x2b0c1b789048317 0x161c1ec80b9016e 0x256c01189590ba6 0x2e6057818b0072)) (q (w 0x161c0c5ccc507a5 0xe453785d30333 0x2e428a80af0046 0x139c6a7422592b6) (w 0x8941f5818b021e 0x8c01c80b90a2a 0x187205cc0af12b6 0x256c011803911d6)))) (q (q (q (w 0x117418c8e0e8317 0x1ba428188ab1152 0x1b2c2bd86b50d36 0x138429189eb0d8e) (w 0x2f2c482818b157a 0xf6c2c383eb0456 0xc2c034890709ce 0x16dc28585150a2e)) (q (w 0x256c2c9852d0072 0x27aa0c5c9290696 0x2af41a584e10f12 0xe44ad802312b2) (w 0x24a40c58907044b 0x2e429585370a6a 0x2bc48484fb0072 0x74472c86b28173))) (q (q (w 0x376c2b58069062a 0xeac2ec85d30db2 0x24a427084fb0072 0x256c05c840d120e) (w 0x376c2b5826e80d3 0xe2c0c5c3ab0ba6 0x241c484803900d2 0x256c05c840d1252)) (q (w 0x62c01c4069815e 0x103449489071212 0x62e057895b0172 0x62c1c58bd90a99) (w 0x256c01180690a2e 0x15ac4fd8b6280d3 0x11c41d588af1bb6 0x24a41a584e100d2)))))) (q (q (q (q (q (w 0x241c48484fb0046 0x2bc4ad80b9081a 0xc542a38dda80d3 0x15ac36386b50a06) (w 0x8944f585230a16 0x14ac494834b09c2 0x2e4206890700d2 0x8c4ad80af1212)) (q (w 0x13dc2a4406989f6 0x2bc6dd8ba2815f 0x2be01c802300d2 0x3942ad869708b1) (w 0x13e42d540b983fa 0x16b401c802300d2 0x169c4aa418b8046 0x145427a8b24844b))) (q (q (w 0x1a4057818b044a 0x1a625f80390046 0x1532057c5410ba5 0x28040da418b9b76) (w 0x89629b8bd6836b 0x16d2137c38b0709 0x2d40974333976a 0x34004807f13fa)) (q (w 0x16ac22a40b5819a 0xe401180691086 0xe619e8b7e8047 0x1f5a034c1051a89) (w 0xdbe6c18803124e 0x10221d5c3b708b1 0x2a843b543d3876e 0xfae01188150ffa)))) (q (q (q (w 0x2052206cb3b05d5 0x118e09c845580b6 0x12fe00480d315e5 0x353a27dc13d1521) (w 0x261408784e7144a 0x14546a8853714de 0x28ec42189590d4e 0x1fdc07687008a3b)) (q (w 0xab416c82d30eca 0xedc3dd883a8a3f 0x147c6a8452d875a 0x15ac2d885d5050e) (w 0x177c300852d118a 0x174c28a892e8a3f 0x13ec703452d8b5a 0x9ac2d387410a9a))) (q (q (w 0x15646a881fd15e2 0x20f4296856b0b12 0x138434f897b0a3e 0x211442188470f82) (w 0x147628e88491476 0x5ec28fc2ad0819 0x29fc3a087650266 0x16b42d8851504d6)) (q (w 0x28ec7168d510a6e 0x7c40b889f68a5b 0x332c2948361156a 0x1f0438286c5035a) (w 0x13842ac820302e3 0x16dc34f897b108e 0x2bc22a0c1bb0f1e 0x15640c581fd0b4e))))) (q (q (q (q (w 0x1c6c4bd81f70c16 0x211c27084fb0d3e 0x1f0429b85d91086 0x21242a087f705a6) (w 0x14b42b585870afa 0x28ec7168d51108a 0x14dc197851c8a83 0x210c51d8e2d1aa2)) (q (w 0x150413585b30a2a 0x1fda197c023101e 0x138419782d302e2 0x16dc2a08279108e) (w 0x21240dd88450f1e 0x8c407852d0afa 0x5c651d8e2d1aa2 0xcbe2ac897b0d3d))) (q (q (w 0x20ea0b8c1710e81 0xc3405e84010826 0x142c13585030d16 0x1a7c35a85ad0b62) (w 0x15642ae856b075a 0x1a7c4bd88450412 0x100601181710fba 0x104e29585cd0fa9)) (q (w 0x145c1b68a5f0dfd 0x35442338a9d0a62 0xab416982d512de 0x1c1436284130bb2) (w 0xeb42c484010fee 0x5c4011856b118a 0x23021b6c849101e 0x2eac3e0830d1aa6)))) (q (q (q (w 0xedc41d8849108a 0x23142c3836d107a 0x5c442480230ad6 0x7c02289e886db) (w 0x18a429481e51182 0x2d843e081a31aa6 0x82c100836d0b9e 0x21042b585890ab2)) (q (w 0x25ec422878f104a 0x245438286c50d3e 0x203c3ee80230e0e 0x212420087f702e2) (w 0x14146a987c086db 0x21141b685ad0a16 0x8c0b8869f0d6a 0x5c42be8a2886db))) (q (q (w 0x2124270836c82e3 0x211c42284e702e2 0xdb6347840882e3 0xe12200c2d30a75) (w 0x30dc38244139332 0x14b601186fe8a3b 0x1d9a29dc6770e0d 0x50409988510132)) (q (w 0x2663a1881110aa 0x26461482cd1b1d 0x2664088da90156 0x1c72166ca150e0d) (w 0x113204cc099135a 0xb446fe454188ee 0x159e0468dfa8a93 0x15ce04c89a105dd))))))) (q (q (q (q (q (q (w 0xe22bdc6c90e0d 0x16263ef80991342 0x177a2d3c8c30e0d 0x9cc27d45b58c7e) (w 0x94a2ddc71d0e86 0x172e0fe85b58b6a 0x17c22e6c09f0be1 0x2aac2ea45cf845e)) (q (w 0x63c5b945fd859e 0x189612689cc8bff 0x1622313c2770dc5 0x15cc3ef463583da) (w 0x2afc59a8ba88ae7 0x214c240874304e6 0x18de3ef88270f26 0x161c2eb8bc70665))) (q (q (w 0x7c431b885f19aa 0x215430587c30132 0x106423883a910a2 0x2cfc19e86510b12) (w 0x2641d48851116e 0x3852199c8110716 0x162642d88590b4e 0xdc64c3853d06e1)) (q (w 0xdc40b281d916c1 0x148c0d1834b109e 0x20ec065852b0a4a 0x216c42b885909c2) (w 0x20421b8c7070d92 0xdc42a681ed0ae6 0x1f0c42b85890a16 0xdc619e86510fbe)))) (q (q (q (w 0x68c38e85fd1851 0x150c49381e500ea 0x215c0ba883b03da 0x124459f88508a7b) (w 0xdf44278b7908e2 0x14ac29183450696 0x32c1b8853d0a9a 0x2304270883b0132)) (q (w 0x142c42d817510b2 0x1f7c3e188570b12 0x1c1c36485df0c5a 0x7a40f9881086e3) (w 0xdc4199871d00ea 0x20ec0ba85df0c5a 0x8c3e187df10ae 0xb361a582cc8667))) (q (q (w 0x35621b8c92d0819 0xccc135892d0a2e 0x1f7c2e583508a7b 0x14f428f80230196) (w 0x215c6b981750c62 0x1f7c04c87c309ce 0x204401180cb0666 0x15a41408a0e8a3f)) (q (w 0x182c2a6453d854a 0x7b438e850b0a87 0x1bbc17789790b3e 0x7f4129891d0ca2) (w 0x139c42b81750a7a 0x160c3e1885d125a 0x5ec65485d90ad6 0x26428f82d30a6e))))) (q (q (q (q (w 0x32c19988550fbe 0xdc20bdc8110046 0x204401180990a2e 0x26459d8a9e86e3) (w 0x1d9c408885f0046 0x20441b889a10a92 0xab4065817b0fbe 0x7f4593876686e3)) (q (w 0x20446ea8253153e 0xcf42ef86510c7e 0x8c3ef809902ea 0xdc4065817b10be) (w 0x18d21b8c01710ae 0x2cfa28fc8110046 0x9cc2da454988ee 0x1f7c0ba80230e86))) (q (q (w 0x177a2b9c81103fa 0xab459345898046 0x2643a1827305d6 0x196c3ef80cb0046) (w 0x16cc20c89ec8197 0x121454f826b125a 0x26440880cb0ece 0x196c1b8817b10be)) (q (w 0x11c401a40cb8b12 0x28f42b1856b12a6 0xea42a684e70a56 0x214442f802310aa) (w 0xdc428f85730196 0x20442dd833302f6 0xd42065c7df0046 0x8640b284e70492)))) (q (q (q (w 0x1f0c065885682f7 0x8664b28a928197 0x9261db834b08b9 0xcce3f087dd0fd6) (w 0xdc620d84210cd1 0x2cfa28fc53b0de9 0x28822b9c5e3090a 0x14b22d3c0ed0566)) (q (w 0x16ee09b85b58566 0x172e18a8ab70f2d 0x14222fecaa7043d 0x2caa0bbc4e302ee) (w 0x18d657684e38876 0x1dca31bc1ed0071 0x14a2323c89f08f6 0x9d43f9457b8af6))) (q (q (w 0x8c38246739012 0xa76104829c8ceb 0x201c44d81ad13ed 0x1a3616a8e3c8d13) (w 0x177a197c4e1065d 0x83c41d4697982a 0x20f44248847108a 0x1ace4b688748d4b)) (q (w 0x18e617686391b49 0x34cc1eb83e90b61 0x1b2e212870c8d8f 0x24942688cf10809) (w 0xc541e946cd8d3e 0x1b6654a881087a7 0x39ba200c49f0801 0xe842a646dd81a6)))))) (q (q (q (q (q (w 0xd04232803b0a6a 0x316c434403b8342 0x316c3b941a190d6 0x2cdc1fd858e88cb) (w 0xb44031811687f7 0x1ebc36e81050436 0x25c410e85b90a2e 0x134208bc21504b6)) (q (w 0x1a7c4928d150272 0x23c011846b19ca 0xfc463581d1011f 0x1b1c08280bd087e) (w 0x35c00383430436 0x145c3d786dd0366 0x96c10a89710b72 0x4e608b8419043a))) (q (q (w 0x1f3c3e684bb0f89 0x1c7225dc7d10f86 0x10122c7c7270b96 0x133a36fc5cb12ba) (w 0x1d9c04c881103e6 0x1a942c786df10be 0x12ec34f892512f6 0xc2c2228a4106ae)) (q (w 0xa9a222c4190046 0x45c222813903ae 0x1b1c08280bd03fa 0x6cc06b85150436) (w 0x16e428b87af0dba 0x87412d821512e2 0x4e6025812a822f 0x1b740d9810507a9)))) (q (q (q (w 0x25c42dc85170f5e 0xf5612d821d042a 0x1be42e38e3910f9 0xa9c156808f067a) (w 0x4ac5ea897507aa 0x1b1c08280bd0272 0x35c00383430436 0x1ebc36e81b30046)) (q (w 0x8544b885b90a2e 0x16c459b856b043a 0xfea047c25b022e 0x1352031c2d100c6) (w 0x2cdc031808f0a8a 0x145c3d781170b62 0x25c410a821d0b72 0x18e36e810504b6))) (q (q (w 0x1b7c04c82ed1021 0x24944bd86510d4a 0x26ec011869f067a 0xa9c34682ad14fa) (w 0x23e20c80d7017a 0x79c35280750b1d 0x1a7c2ef897b0c5a 0x68c14f81970976)) (q (w 0x278c0f681f9011e 0x8c2d784190076 0x1a40af85171476 0x25c406b810500c6) (w 0x2f410d821d03fa 0x1b74003825d04b6 0x18e01187968077 0xedc0d0408f956e))))) (q (q (q (q (w 0x294c41e41178ab6 0x65e1f683d88273 0x1c3a0d0c43f1bdd 0x179c0cf42158592) (w 0x86e6bf8dae833f 0x96e0ca89891981 0x85c2c082c50d4d 0x3142034217850e)) (q (w 0x99a14fc42504bb 0xbc52542c58076 0xa4720402f8062 0x2d640e68d1c87ab) (w 0x96c696893887f7 0x65410e8a5d039a 0xfec0db425b8486 0x2f3a1fdc00d16b2))) (q (q (w 0x874131826904b6 0x241fd8e8a84b7 0x1116099803887f7 0x204440f820f1025) (w 0x207a25dc81d1036 0x8c40e881b065e 0x27d435b8226865f 0x2de45618aef00ba)) (q (w 0x31da2a2c9bb0212 0x17e465e458182ca 0x161c14946a78922 0x108c22642938602) (w 0xb1616282608d8f 0x150e0f985430e51 0x1b760be82890589 0x3a6a36fc4351279)))) (q (q (q (w 0x125c20e46e1820a 0x1ba624787a68dcb 0x13622f2c5e51739 0x178c2a047018946) (w 0xa4e18482928a83 0x1442027c5e7009d 0x1c37e45118bc6 0x1bf623d8b2c8bcf)) (q (w 0x19f2388c5e113a9 0x17a40fa467d801a 0x1e260048a3083eb 0x2d7a1f7c30107dd) (w 0x13b42ff47a18046 0x1eae2f18a8a8bff 0x1762331c1050cc5 0x28d429e47bb8a6a))) (q (q (w 0x18e62f586388a7b 0x150a356c6ad10c1 0x16940cc454383da 0x12a62f484a88333) (w 0xbb22f4c2df138d 0x164c02747bd8046 0x18ee011863a809f 0x114a3e0c10d1cad)) (q (w 0x22142a140d181a2 0x6662be819888a7 0x34b22a1c0bd0809 0xb3e2eb82d3059e) (w 0x308a3e1c4ed0a09 0xf1435347cd857a 0x1f3e076876a8d4f 0x23ca14dcdc10535)))))))) (q (q (q (q (q (q (q (w 0xe745c047d58212 0x1f7e3198921175a 0x43c2e9485589ae 0x217e27c84f71112) (w 0x22fa209c41314e1 0x1c141db8471129e 0x22be0b682c49157 0x22dc71c85731c8d)) (q (w 0x23ae29d841291cb 0x1c82476c167143d 0x45c4ae48f383e6 0x1d1208bc51d1336) (w 0x13342128e3908ee 0x202247ac3fd0806 0x15a247ec73b0506 0x2baa1e7c3cf0442))) (q (q (w 0x64c57c49058d0a 0x2941ee83c0920f 0x29bc0ec87ae87bb 0x1f5a3d7c9491b6e) (w 0x76453746738ce6 0x9d42f241d99b6e 0x243e0d68d1a9213 0x202a494c4771099)) (q (w 0x24ae4af875f0592 0x20f22c2c585198d 0x2cc42ff49299252 0x24e618a821e925b) (w 0x248465e89670bf1 0x254613f82ee927b 0x255e2368c4f08dd 0x256608381031219)))) (q (q (q (w 0x1d3209fc13f116d 0x24e420287e9018a 0x100c1c88d9092b7 0x9ac73a495d889a) (w 0x44e194811292bf 0x25965cb87bb0615 0x2aa074c0e91d15 0x25b620c84231a72)) (q (w 0x91c67485f91b41 0x152e2a584da848f 0x39407682a71009 0x22f601188bc92df) (w 0x1d424c2c94f0ce9 0x8c2d9826b088a 0x32a43ba81ed103e 0x152c25181d103aa))) (q (q (w 0x299c01c498997e2 0x7b43b087310542 0x8c5f884a302ce 0x263e2a585b304d6) (w 0x22ac3a284451025 0x8c2d9826b131e 0x12444c4854b03da 0x2a443e2444597e2)) (q (w 0x204c09982a10e3e 0x2fc424881670e8a 0x152c2d9826b0046 0x115c1a5896e8f8b) (w 0x1c144a7817108b2 0x72c3e283b70046 0x1f160e88bf108e2 0xa9c15183b70171))))) (q (q (q (q (w 0x72c3e2875f0ed2 0x15ac24884a308e2 0x7440ea8bf10baa 0xe205cc989088a) (w 0x9ac40880230132 0x152c0f680b90b66 0x2eac1e189108173 0x7540b38ca90172)) (q (w 0x2fc4248849b03a2 0x2fc424d86410173 0x43c0b281d503a2 0xe220eacbf10922) (w 0xe121e1c7070cee 0x206448844458696 0x128c3b789108a97 0x1f162be8a868c83))) (q (q (w 0x22ae3b282b3101d 0x8660118ad10431 0x28824b7c1f30b75 0x9cc4094989835a) (w 0x22ec3a2498f8e8a 0x8c427881310da 0x10040b389e69177 0x26644eb84d69333)) (q (w 0x14724cccb1f02ca 0x26861db8bdf172a 0x126c4888aa9037d 0x162c29b88ed0172) (w 0xb4c20081671332 0x54465483e28173 0x235402c83fb039e 0x191205cc2d30172)))) (q (q (q (w 0x22fc15983ad0f1a 0x6fe3cb869b01da 0x1d4a0e7c2830ec1 0x282408743e38266) (w 0x21ec0a1872c8f1b 0x33dc23c89e48287 0x1cc245fc4d1116e 0x153c57141cf839e)) (q (w 0x2f9455785f491ab 0x18a2476c26d04e2 0x35da4ccc1ab00ee 0xeb422b49ad818e) (w 0xd741b285229377 0x6440c38504938f 0x35fc121811c830f 0x4766db861d0f8a))) (q (q (w 0x1d4c41089b31751 0x27562528dcc8487 0x27dc328824d0dad 0xad40d6833d1386) (w 0x279e70685b093cb 0x34124a9c5e312a5 0x4ec39e49e99976 0x38424f5c7310e8e)) (q (w 0x1daa4f4c9e90282 0x27a440a89ed8266 0x317416d49e993d6 0x27ee4b981d91b6e) (w 0x280640284e11005 0x22da507ccab0fd5 0x6b44684a118846 0x28a65f484d8942b)))))) (q (q (q (q (q (w 0x2c2a517c6790711 0x18a434f85210d6a 0x148618a853b0712 0xf0e0118c730785) (w 0xf0a08ec1d90239 0x28c6409881d0696 0x346c02383190cbd 0x271c19183bd0766)) (q (w 0x2a5c2708cbf0712 0x1b2433b834b088a 0xc663cb869b0e0e 0x15f430e8a1f18c1) (w 0xef646789968767 0x17ba09fc395027d 0x1dc232fc0fb1aea 0x214a467c8990592))) (q (q (w 0x13ac43188871a46 0x45c382485389e2 0x1c9c1078728822f 0x109465d4a358e3e) (w 0x28e63478404946f 0xbbc17581ed1bd9 0x2dc059825a94bb 0x2ce10e8a8d1b56)) (q (w 0x2b7205bc8cb0e05 0x34c35047039c8a 0x1c4439848cb819a 0x3dc0924a65839e) (w 0x3dc07a86aa824b 0x29b65368ae694cf 0x19c635186710705 0x21d2538cdb30ee5)))) (q (q (q (w 0x178c2a44a7d9c76 0x178e50e8bbc8a93 0x1a5a341c1050d05 0x9e4206469796d6) (w 0x221c3d685f7166a 0x1a0e341812a943b 0x339a42ac49110a9 0x19ec6da4a8781f6)) (q (w 0x195601186548cf7 0x70c1f3832b1259 0xe437188c90472 0x11342018363081a) (w 0x8c41a87ad0caa 0x10cc40f82830282 0xcac1c6892c9517 0x22dc11c81c307ce))) (q (q (w 0x2f4401c86e31192 0x8c41a87ad081a 0x207c14181410982 0x1d42496c7510866) (w 0x25442fb4a8b9516 0x170c5f1852f17de 0x1f4444388350f5a 0x2b122e1c81f0046)) (q (w 0x16cc5cd85f70a2e 0x1eb4135827f04f2 0x18408f4951910e 0x34ec17f80bb06b2) (w 0x3fc24c89650216 0xa4c11582c10eea 0x103401c82ad17de 0x226c2e188a312a2))))) (q (q (q (q (w 0x19441c68abf0cca 0x106421684311266 0x1344382833d167e 0x221c41a87ad1092) (w 0x50401187d11112 0x2a2c450881f0ea2 0x18451b885a80c3 0x228a030c81f0ea2)) (q (w 0x2fbc2e182ef12a2 0x20d43d68abf0cca 0x50401187d1110e 0x10b420c88a1103e) (w 0xd9429340bb8862 0x226c0d680bb06ba 0x1b24499865117da 0x1c1c382833d167e))) (q (q (w 0x1f44030880709a2 0x207c3a881410046 0x1a3440340619516 0x228c29381a3035a) (w 0x120c24083690eea 0x2dec1c240bb86be 0x47e01187970cf2 0x1fb405e82731379)) (q (w 0x1c408488e1025e 0x207c4248895023e 0x1f4401185df0c7e 0x237c58a848a823f) (w 0x47c4038bed17de 0x130c42d80bb0cca 0x1eb42168cdf0862 0x5042608887106a)))) (q (q (q (w 0x11c4227881f0ea2 0x1b242ef865b00c2 0x8c3e8889b0e0e 0x9ac0b687ca8177) (w 0x235c17786890fda 0x177c32d881f0282 0x8b208fc7d10046 0x894634435d85be)) (q (w 0x17944b188a31c5a 0x1fb451d835d081a 0xa3c40f8023110e 0x264c022852686bf) (w 0x2734103801b156a 0x94c31482570bca 0x1aec1af827302ea 0x7bc0f88615112a))) (q (q (w 0x228444387ad023e 0x1a7c35a86010c7e 0x6b414787070d92 0x177c32d8bed1136) (w 0x8c40f81410fa2 0xab43dd88a28037 0x207c011840d0bca 0x47c139835c823f)) (q (w 0x207c44381ef03e2 0x8c2ef86010cb6 0x47e3e8889b035a 0xab44b189651145) (w 0x10f408f82ed162a 0x207c44484370d0a 0xa3c01185df0cb6 0x228c4ee85d686bf))))))) (q (q (q (q (q (q (w 0x1fb4156826b02da 0xbb41778689162a 0x196c40f814111ae 0xa3c3e880230bbe) (w 0x1f441f98bc286cb 0x2b42f24369903e 0x47c1b488a3056a 0xd7c1b281ef03e2)) (q (w 0x228444381ad0036 0x196c44d881f0282 0x1f4401185df0c02 0x20d450e895c8037) (w 0x207c0a08023110e 0x8c3cb86a91092 0x207c3e881f103de 0x216c4828544815b))) (q (q (w 0x2bdc29a83ad1272 0x347c63485170a9a 0x2b44518bcb1092 0x228444481ed112a) (w 0x6c40387970d1e 0x8c45b838b06c6 0x2b6238881f0282 0xb140b68af513ed)) (q (w 0xbbc3f682ad04d6 0x201c05688d705da 0x2ec45b83630036 0x207c0a0806108e2) (w 0x196c54588a10ea2 0x1863e880230bbe 0x94c42481df0599 0x7bc0f882cb045e)))) (q (q (q (w 0x177c31f88d7081a 0xb542ec852b1136 0x11c444387ad051e 0x11dc45184790eea) (w 0x207c0a087d104e6 0xe4445b40ad8046 0x2fbc2fb8665157e 0x10340f781f1055e)) (q (w 0x2124139814111ae 0x11cc23a80ad100e 0x1f4444388350f5a 0x94a056c023103e) (w 0x22542fb8175045e 0xe340f781f10cd2 0x103421684310bf6 0x134434f8b3f11ae))) (q (q (w 0x9cc44388350f5a 0x207c3a881410fa2 0x21ac05688490046 0x2afa056c0610ea2) (w 0x2ee0a08541166a 0x47e29b89df0a99 0x182c59f85871361 0x2ec451811f0716)) (q (w 0x31a40f681f1055a 0xa1c14482ef1752 0x221c41a87ad04d6 0x207c0a087d11112) (w 0xcf432887970d52 0x10c46cc40bb8046 0x2a5c65f842d19be 0x1764238889b089a))))) (q (q (q (q (w 0x13044438c690a6e 0x1e5c3548ad70d36 0x2124011881f0282 0xbb63a8806110d6) (w 0x216c28981df19f1 0x14ac48286bb059a 0x22542a687bb0c32 0x182c23884730722)) (q (w 0x226c2c384d1116e 0x145c51d85af0832 0x1ad44448887106a 0x1e5c3548ad70d3e) (w 0x7c40f688a10046 0xb2a1afc81f0fa2 0x134444d84791316 0x8ac7168ab50832))) (q (q (w 0x1eb4156835f05da 0x2ec38386c9110e 0x1aa456b892d1142 0x212401181410f2e) (w 0x18443580ad0fda 0x7c40f788a30ea2 0xcc2115c81f0fa2 0x2afc26888b708e6)) (q (w 0xbac13c8bef0bee 0x1eb40f781f10456 0xcf43288887106a 0x1f443cb86a915ae) (w 0x21ac40f87510282 0x8ae011884900c2 0x6f440388af03c9 0xbb640f87d10562)))) (q (q (q (w 0x22dc23983910cd1 0x1aa456b8abf09a2 0xbb437f43318f2e 0x245440f87d103de) (w 0x8aa176c0230e0e 0x9e41778ba9166a 0xcf432887ad0bee 0xbb441a88870662)) (q (w 0x1e5c3548ad70176 0x24b4450886b0046 0x18405687ed1092 0x18640f87510282) (w 0x2b60f8827f0071 0x50401187d100c2 0x22a030c81f0ea2 0x22dc0718abf06d6))) (q (q (w 0x22e3cb8609167e 0x11c4435801b0595 0x1344239847d08fe 0xe5c1cc8abf0cca) (w 0xbb42fb81570116 0xa0c13c87ed1142 0x2a4446b86ff04d6 0x8c44388350f5a)) (q (w 0x207c39581f30282 0x10cc47d401b8fa2 0x1d42045c1410506 0x1caa00dc0610036) (w 0x6c13f81411522 0x207c3e8875100c2 0x194c4b1401b8046 0x6b4116835d0d2e)))))) (q (q (q (q (q (w 0x18044448887100e 0xbb401180ad0bbe 0xa0c45082730fda 0x2b6c13587d11136) (w 0x207c3a8801b10f2 0x34fc725868280c3 0xab40388b6b0346 0x2b6c37f81e903ca)) (q (w 0x1f4401185df0c5a 0x9ac03082c502da 0xa0c45082730fda 0x25a05dc81f0ea2) (w 0xea4012878915fe 0x2ec0f681f30e56 0x1fb44508061058a 0x1f4413582730506))) (q (q (w 0x6c43c8751103e 0x172c067885a804b 0x4a409580bd15fe 0x106465f889501ca) (w 0xea46e884db08e2 0x2b6c01289790e56 0x1a6c2ef865b103e 0x8c3e8889b0f2e)) (q (w 0x21ac424801b10f2 0x26ac249896280c3 0x103439582ad1ba2 0x2b6c030802512f2) (w 0x196c40f801b10f2 0x6e3e880230bbe 0x9618a8423080d 0x15cc20686110225)))) (q (q (q (w 0x18624287970f56 0x644196859b1ab5 0x38e13b82568177 0x9720f2c2830bc9) (w 0x11441c1422b8852 0x9fe09d89d084bb 0xbb6141842916a9 0xcb601185970819)) (q (w 0x11b21aec6f1192d 0x10a4047435f8922 0xd960768760811f 0x198410283b50ab9) (w 0x2ad436786d10bda 0x7c0e3818f0a66 0x7ac4fb8327008a 0x230c2ef862d19e6))) (q (q (w 0xd84382899b0e0e 0x1bea022c4e10af6 0xf7c2e34205857e 0x80c1428b31056a) (w 0x1f340c385590412 0x1be435a897b0b3a 0xcf434f88c50dde 0x1d542f0865d0ada)) (q (w 0x1ccc00d84e11732 0xd6c3a587490e7e 0x5a142c7530e9a 0x9d415a822d035a) (w 0x64439e85e10f9a 0x153c3a486e30b3a 0x10e43a585f9050a 0x1bbc2ef86010832))))) (q (q (q (q (w 0x1cec2f0833d0df2 0xda621d87530e9e 0xdae69b810f1779 0x139c3aa83690ad6) (w 0x17e43a7873b050a 0x106421d84390e96 0xa144888bbc850b 0x3a2142c74b0872)) (q (w 0xf941358a8d0816 0x15ac011873d0dc6 0x10644888b99127a 0x1d4c27385f90872) (w 0xa143a584350876 0x15640fe895e81d3 0x9ac690801b09c2 0x1d3434f86e312f6))) (q (q (w 0x1d4c3aa85e10e9e 0xda418886e286d3 0x10643a987550bc2 0xa1621d80e9050a) (w 0x15ac2b6836b0035 0x139c0748755050a 0x3a63a5843b0ea6 0x15841e3810f1979)) (q (w 0x15ac2b6801b1a6e 0x139c3a980e90e96 0xda60f9870c850b 0x2ef21b5c0e9160d) (w 0xdac16487311b8e 0x3a43a5833d0df2 0x1d4c2f082850e7a 0xf1c53642858eaa)))) (q (q (q (w 0x2caa1b5c4d5197a 0xe8c326438591fe 0xa14074874b15da 0xa16074874b070a) (w 0xa121c2c53b1911 0xa16074874b0b56 0x17921cbcd710c05 0x43a1dac2b5171a)) (q (w 0x14ac4c54397872e 0xfce4c28cbe878f 0x11c4251873101da 0x18cc3a7874509b2) (w 0xd1c1c144378e82 0x172c20484210992 0x1e5c3478679062a 0x13141ff84588707))) (q (q (w 0x1e418b83868a4f 0x106c26284571536 0x1e5218bc4210992 0x149a1c3c47308ea) (w 0x24e418b8409013a 0x1e41c1409d862a 0x27426483ff18be 0x1e5c33c868f0d36)) (q (w 0x97612e84ca813b 0xe241a58177068d 0x131c3ca861b06fe 0x230c12e8391071a) (w 0x18c383869b0d52 0x5de18a83af076e 0x1ccc39b80630cf2 0x1d1c2f587490e7e))))))))) (q (q (q (q (q (q (q (q (w 0x3674646873484bb 0xe0e3a183479486 0x97602d89eb04ba 0x97439b809d0705) (w 0x27ac2f587490e66 0x49212ec05b0e8e 0xb8c5104383980a 0x1dc0d580f115d2)) (q (w 0x97612e874c81e3 0x88e7258d030445 0x1a3c34d83170809 0x1cd43cb809b0cf2) (w 0x4ac3a180bd00fa 0x1d2439983470252 0xdf426543ff8e6e 0xc3c2f6838708ae))) (q (q (w 0xc5c202821f0042 0x1a8c33c868f0d36 0x177c19e879701e2 0x17ac1ff40f18bd6) (w 0x150c3a143179b3a 0x1a3c2628347025a 0x1f42f587970cb2 0x39407b80f50e6a)) (q (w 0x1d1c4f5825d062e 0x3bc32c40f580b6 0x1d02078c5eb01e2 0x77c14b40f581ea) (w 0x1cd212ec2091876 0x88c1c1865f14aa 0x27ac07d812900b6 0x27ac1a380f50e8a)))) (q (q (q (w 0x309400d422380b6 0x1d14214886c862f 0xe0e2038409076e 0xffe3a380c51a29) (w 0x13162d58be71779 0x131e2d584910fbd 0x1fda264c02700fd 0x13e46f544cb9616)) (q (w 0x14ce248846a8a4f 0x6a29dca7904ad 0x346c008454391ce 0x15a400d40119aa2) (w 0x15a62a78c6e8a8b 0x15122b9c991052d 0x15161d684df0aaa 0x155608783370c05))) (q (q (w 0x6a2cdc10f14dd 0x18fc2c445c393ce 0x2a5c2de88c48bbf 0xd2c38386c90a46) (w 0x25ac00d45238046 0x17862388b128b7b 0x17ae06282230675 0x2312111c2230e79)) (q (w 0x182601183b70ada 0x1a2a30ac6430f21 0x354a30cc023017a 0x1342319c4ad00ea) (w 0x8c21986271392 0xf2e1e5801a8c87 0x6a2b1c5630035 0x159400d45618ac2))))) (q (q (q (q (w 0xbbe01182ee8acb 0x89a174c02305d1 0x153c1ec42278a9e 0x100e011840287b3) (w 0x6a226c0230899 0x160c00d457d8afa 0x1676011859c8b07 0x6a2cfc0230b3d)) (q (w 0x153c1eb43c98792 0x157e2af801a87af 0x17122e4c0230b91 0x8c26645c58046) (w 0x171e01185c6899b 0x6a10ec21d0035 0x88400d457f8afe 0xbae01182ea8443))) (q (q (w 0x278a330ca090035 0x153c4eb46838a9e 0x1a5e2a78a3e8d13 0x6a268c02309a1) (w 0x2a0c00d46bb951a 0x1bfe587801a8da3 0x6a345c0230d15 0x2c7400d47059496)) (q (w 0x1cc62a78b928e57 0x6a39bc54f1755 0x8c19e47519772 0x1b8e01186e2867b) (w 0x1c1a34fc0230d3d 0x8c54b47078046 0x1e5e512801a8eeb 0x6a3d6ca3d0035)))) (q (q (q (w 0x8c03547bb91a6 0x1f2e453801a80d7 0x6a3e8c54f1785 0x153c5b8475b8eb6) (w 0x1fb62a78bba8fbf 0x1c223d9c7b30035 0x153c20e47098046 0x201e0118bec883b)) (q (w 0x26da40fcc2b0035 0x309c00d48358a9e 0x216e2a78af29093 0x22da435cc5d0035) (w 0x153c61f48798046 0x2226641801a910f 0x230244ac54f18d9 0x8c462489b8046))) (q (q (w 0x228e4a4801a9143 0x6a453ccef0035 0x34dc00d48af9a72 0x23060118b3e916f) (w 0x162a462c54f1a51 0x153c695458b8a9e 0x19be337801a91a7 0x33ea46fcca90035)) (q (w 0x154400d48e78a9e 0x1b6e01186da8aa3 0x6a47dcd590035 0x351c00d48ff9842) (w 0x19160118644920b 0x6a48acd710035 0xcdc00d492d9826 0x24ce01189c2866f)))))) (q (q (q (q (q (w 0x6a49ecdb70035 0x25cc00d461d8c3a 0x254657e801a9293 0x27824b1cdab0035) (w 0x8c4fb496b8046 0x26160118de492e7 0x249a4bcc02312f1 0x8c51049278046)) (q (w 0x26c60118a749337 0x36024d1c0231345 0x153c5b049b78046 0x270e0118a46937b) (w 0x1922114c54f0451 0x8c53b46498a9e 0x146628c801a9393 0x1f02464c0231191))) (q (q (w 0x8c54847c18a9e 0x18ee2a7863a939b 0x6a4e8ce8b0035 0x1bdc00d458d8b1a) (w 0x1b962a786e48def 0x2224dcc54f1371 0x8c48040898a9e 0xfe011803e9203)) (q (w 0x6a331c54f0cc5 0xa0400d45e78bce 0x1b0e01186c28503 0x18a2087c10f0035) (w 0x8c48b46298046 0x275e5b3801a922f 0x6a4eeca070035 0x12a400d405980b2)))) (q (q (q (w 0x196601186588953 0x12fa34ac6950035 0x153c26944bf8a9e 0x277e0118bde89a7) (w 0x2f020dac54f0369 0x153c1fc49e18a9e 0x278e711801a87f3 0x2b7a01cc0230071)) (q (w 0x8c57449e78046 0xdbe011836e93d7 0x6a4fbcd4f0035 0x22c400d4a079886) (w 0x13ee01184fa9163 0xa72504c54f181d 0x8c550429d8046 0x28860118da6943b))) (q (q (w 0x15ea2e5c0230b95 0x14f400d457b8046 0xb3601182cc8a7b 0x147a0bdc17b0035) (w 0x8c363451f8046 0x1b3601186cc8d8f 0x23d22c7c0230b1d 0x153c25d48f58046)) (q (w 0x16e62a785b88977 0xcba352c54f0d49 0x8c472432f8a9e 0x96e12d801a91cb) (w 0x2b32512c54f15dd 0xfec00d4a378a9e 0x1476011851c87f7 0x6a1eac3d50035))))) (q (q (q (q (w 0x153c0cb493b9276 0x1f3601187cc832f 0x6a10bc2170035 0x153c2c0402f805e) (w 0x1f263e4801a8b03 0x6a4abc54f12ad 0x8c47541d983b2 0x22fe01188be91d7)) (q (w 0x6a10cc54f0431 0x161400d478d8f1a 0x1ebe3d7801a8b0b 0x10322d3c0230b4d) (w 0x8c5a9440d8046 0x189e0118626947b 0x25723e2c7c50035 0x25b400d495d8046))) (q (q (w 0xf3e1e7801a92db 0x6a4d0c0231341 0x26620dfc023037e 0x8c31b49998046) (w 0x27564ea801a8c6f 0x6a056c0230159 0x8c4c443b38766 0x22e011808a9313)) (q (w 0xc624ecc02313b1 0x8c29043198046 0x153c01181168a43 0x214e2a78852822f) (w 0x6a198c0230661 0x12bc00d411d823a 0x28fe0118a5c895f 0x2792381c7030035)))) (q (q (q (w 0x27ec00d49e58046 0x4fe011813e93f7 0x6a030c02300c1 0x8c47740b38166) (w 0x9fe011827e91df 0x112508c0231421 0xdac00d40458046 0xe16011838486d7)) (q (w 0x6a1dac0230769 0x8c04e4397872e 0x8e0118176813b 0x6a0bbc54f07fd) (w 0x166c00d43ff8aaa 0x153e0a08e848037 0x21ea2aac2b30819 0xe6c409459b9cfe))) (q (q (w 0x384465f439b9036 0xfce23d83f2948f 0x10324bec3cb12f9 0x32443c04a4b84e6) (w 0x203c1ca88c094ab 0x29b6139873a94bb 0x366a537c2cd0fb9 0x1d8253ac70709c2)) (q (w 0x1bf640e880f0dfa 0x85a537ca6f0fd5 0xcf4328421789ce 0x1dcc44d877094ef) (w 0x201444d88029507 0x21ec6d987769517 0x1da4329871e951b 0x2ce4099813d10c2))))))) (q (q (q (q (q (q (w 0x2a463a2881310ca 0x20144018e150fad 0x2a5e23884d0952b 0x2a863ec8209065d) (w 0x3982553ca430f39 0x38543ec4aab9486 0x1ff464284d0955f 0x2ade37383e09563)) (q (w 0x2abe40d8aaf1039 0x1b8a55ec2091479 0x13422b2c5650ad6 0x127c2214ac395aa) (w 0x2b1e07689de958b 0x2b2e21d8ac30fc5 0x4d4566c7ab0fe1 0x1f8c20c875d0e72))) (q (q (w 0x10642388aca959f 0x106454b4acb8eba 0x1f9c5f387e315a3 0x1f9c5f387e315aa) (w 0x2b5e09a87aa95a7 0x1fc437d82c90fb1 0x11c456587ef15a6 0xf9432e4acb8eba)) (q (w 0x2d2a569c7ef0832 0x1a145e5810b044e 0xe2c52f410b8fce 0x169443c852d14bf) (w 0x42c15685350ba6 0x10ec3f184190fb2 0x1342085c7e70d0a 0x106408587e108f2)))) (q (q (q (w 0x10ec3f181351596 0x4d4566875d0e72 0x106421d87390fc6 0x26e4096410b8eba) (w 0x2b2c3f38a48826b 0x10641888b549493 0x2b4c3f887d90fde 0x29243f187d90276)) (q (w 0x42e3ae8acb0216 0x1f5c2d386e50fc1 0x9e40f78ab49493 0x103451980ad14ea) (w 0x1f5c159877f0fd2 0x358409d87eb06b6 0x42c3ae8739002e 0x1f8c21d8a489597))) (q (q (w 0x42c3ae8d611596 0x1032524c0170fe2 0x1a143f183110276 0x1d7415987e70bf2) (w 0x1eaa085c10b0fae 0x29243ae84190276 0x10ec5694acb8216 0x42c5248acb0fc6)) (q (w 0xfa43e8410b8fb2 0x13040858443153a 0x1d7423c87e108e2 0x1fa450780868887) (w 0x32c3f2869f0d6a 0x1afc3ee85930216 0x1f943ee83910cca 0x110c23f84830fb6))))) (q (q (q (q (w 0x19543ae84190806 0x2b0a043c75d15aa 0x21e043875d0832 0x1f62221c13b09a1) (w 0x7cc00b44839762 0x195619e8651122e 0x259c507856b1141 0x1f9c32a8a1f093e)) (q (w 0x21c3f18483076e 0x42c06587e10eba 0x29262388dd08cab 0x1f45ff4ac3958e) (w 0x2b0c3eb812d0252 0x2b0405e86550e2a 0x32c20c80630d1e 0x42c04387e30fc2))) (q (q (w 0x2da43ee46558eba 0x195632a87d89587 0x119e23383e90fbd 0x1f8c32a87e7098d) (w 0xc4c2334087810e 0x1f843f38a1f091e 0x1064031868f1582 0x1ce2189c10b0196)) (q (w 0x106418987e315ae 0xc4e04387f10eba 0x1f540728977002d 0x180424787e70252) (w 0x2ca44ef448f8b12 0x123c3f0847b0cab 0xc4c05e8acf143e 0x21c3f8875d0fce)))) (q (q (q (w 0x1972085c10b0196 0x42c189c7ef0622 0x21e20c80870fe2 0x42e18583770151) (w 0xfd460285671811 0x4a40858305086a 0x124c53084d90256 0x234036437781f6)) (q (w 0x46c09381d70096 0x2b0c601404b8232 0x2f4060804b01ca 0x1a6c10f84050042) (w 0x32c03183b70d1e 0xc141ed843507ea 0x1ce420c877f0fca 0x13643f383770fc2))) (q (q (w 0x249434f404b810e 0x2eb2046cac100db 0x1fc2025c7e70096 0x22b42518dc50626) (w 0x21c20c87e70096 0xac45a180388097 0x15c419685970cd2 0xdf429441198ade)) (q (w 0x142c00b85031ac2 0x15343f487eb141e 0x1c1c364869f0d6a 0x12c3f188790716) (w 0x5043ec411b8832 0x1d7409987d883af 0x1ce40eb87e30946 0x5046e887e28627)))))) (q (q (q (q (q (w 0xc4e39c83130fb2 0xc4c38a81c50fb1 0xc4e241875c838b 0xea453087e71451) (w 0xab46c7432d8626 0x1fc436b82e90fae 0x17221bec313038a 0xdf40f682e3176e)) (q (w 0x7143f887d90622 0x110419e86510df2 0x11c45f488ad067e 0x71618987e7065a) (w 0x71438a813d0fb1 0x1f9c6e441c58e72 0x7160e28313065b 0x1f8a189c3ad0ac1))) (q (q (w 0x71639c81c503ae 0x2a6c1c48b9f08b5 0xebc1dc80bd0186 0x1f944ad83150b96) (w 0x1a3c33c87390efe 0x1f743f480630d36 0x124c3f080cb06ce 0x13642388e630642)) (q (w 0x1f9c12386530752 0x75e03a862a8187 0x13646928cad0195 0x19e449f83890716) (w 0x1f843f5834b00c6 0x1f9c1bb87dd0fce 0x91c03a87b8848f 0xcb43ee80c30e2a)))) (q (q (q (w 0x91e249810e8187 0xdc43de89b11bb1 0x1ec43bb88210e5a 0x194421188371116) (w 0x1304231833d09a2 0xd9e34c8814865b 0xd9e1b3842309a1 0x20842da8c651011)) (q (w 0x74423183670eee 0x5940f681f71c26 0x1264238816702be 0x7cc50b43678922) (w 0x212c3968e51072a 0x1a3c14f875286fb 0x15342858df70d72 0xc54410837d074e))) (q (q (w 0x21ec3e988971096 0xa7e29b824b0196 0x142c39083a70a99 0x1a7c29084a900ea) (w 0x21dc41f8c5110ea 0x141a1bec24b102a 0x2c5c35a838b1cb2 0x5d423883150d3e)) (q (w 0x13421d7c537002e 0x206a1edc4230a62 0xf6c1d787710886 0xa7c00b837d0846) (w 0x14dc12580cb06ce 0x24bc248849908e2 0x384c632429f82ce 0x2c42a686bd11fe))))) (q (q (q (q (w 0xcdc48a88b7062e 0x139c14f83cb066a 0x57c0b2824b125e 0xa7e24b853702ce) (w 0xcd647f828108d5 0x32c37182750e15 0xcde34f89250496 0x2c2c0ff81f11c15)) (q (w 0xba44ce89ad1332 0x20fc62888751266 0x1fe440a893510ee 0x92c06583370846) (w 0x162431f862d0cb6 0x17b21b3c69f0d6a 0xf8c17588ed00f2 0x20244ce8999135a))) (q (q (w 0x212c44b8d6f1042 0x222c3d88777113a 0x18b432d824b106e 0x32f21d7c5890c7e) (w 0xebc19b83670832 0x5c0dd81670196 0xcd41d683cb0496 0xab411287bb09ce)) (q (w 0x92c68f8b1f0ad6 0xa7e29b829f0bb2 0x1d6428a8ba50a99 0x15f446f849703a2) (w 0x14dc0b3829f03b2 0x1c641358a3e853f 0x7dc70981d30b66 0x23041c583950a9a)))) (q (q (q (w 0x14540b3815f02ca 0x18da0e9c5890cb6 0x145429b854d1bba 0xcde03a8926866b) (w 0x25e21b3c1ed002e 0x1c842d9801704d6 0x74c40a83350c16 0x24bc28a849502e2)) (q (w 0x14dc0b384710922 0x18da1d7c5890cb6 0x15343a3881504e6 0xebc20c88ad089a) (w 0x11c4248892f0a2a 0xcf435181670a6e 0xe9e1d38aa4875f 0x14541d38463075d))) (q (q (w 0x124429b8167125e 0xeb460643af8932 0x8244e1855b01ca 0x142c28a8017152a) (w 0x1ad42b581670496 0xab458f869f12f6 0xebc68f85370bb2 0x24cc22943db853e)) (q (w 0x92c1048aa10f7a 0x110e0f9852c87eb 0x5c1fa87f30e2e 0x15343058aa908c6) (w 0x161c2c4865b07b6 0x2c7c15681d10ad6 0xebc2ec82251a3e 0xebe14f853702ce)))))))) (q (q (q (q (q (q (w 0x103409d84c70ff9 0xf6e3f9875f0ce6 0x26d440e89a51125 0xf6c10482971266) (w 0x5c2c4863f0c02 0xb4c15681670496 0xa7c1d7858b05b2 0x1bbc56088ba853f)) (q (w 0x95431e891d0d1e 0x32c34e8cd50bd6 0xb643bd43af8496 0x16ac14f83ae87b7) (w 0xf6c39843af82ce 0xf6e18085370b16 0xf8e41083e30eed 0x5c58b86ad0ff9))) (q (q (w 0x18141c58b1f08e2 0x29fc23183e303ee 0x92c065853702be 0x15ac0b385ab053e) (w 0x59c2d583db075e 0xb642c543af853e 0x15340e8858a87b7 0xfc4562830b067e)) (q (w 0x2c7c29b8167115a 0xebe0b283af0d12 0xfd60b282d30ad1 0x27a21d7c537075e) (w 0x50c410448399aa 0x123e21186e28287 0x108c390836710e9 0x32c0a186e31576)))) (q (q (q (w 0x14dc2ea856b0496 0x160c1be830a892b 0x5c0b385370baa 0x12540a1848f06fb) (w 0x17542b5824b0196 0xebc29b85d9094e 0x363c0dc414388c6 0x19e03381dd1b3a)) (q (w 0x12ac3bd83a10c09 0x7dc29b80668373 0x17542c181f70372 0x57c29b829f0bb2) (w 0x136a033c3af0286 0x50e302854d067e 0x2aa426d84190dc5 0x160c03384a307c6))) (q (q (w 0x59c2ec85d50ad6 0x50a033c3af0a6e 0x59c0af872b1552 0xb640e884830a6e) (w 0x19e14f83af00ce 0x31fc21981331029 0xb641f1822313d2 0x50e14f8167098a)) (q (w 0x17620eec6410bb5 0x14dc2c583a1821e 0x26cc14f80670286 0x37412a861c80cf) (w 0xa2c34e89e90832 0x162431f824b0446 0x1d7c09d87fc8287 0x27401143af8fe6))))) (q (q (q (q (w 0x1d8c3b880f10047 0x27609d87570eda 0x1d8440d80231b65 0x27440b880d0f0e) (w 0x137c5854023863a 0x21843b58875037e 0x11c40658023102a 0x1ad412581d90036)) (q (w 0x253c38386770d3e 0x2b8200dc5310cea 0x6c10489c31266 0x5c2c48601075e) (w 0xb64156829f0a6e 0x59c091806705a6 0x1784608401b80ce 0x2d1c07081430bb2))) (q (q (w 0x253c1118a9113d2 0x19c00d85310cea 0x5940af8537053e 0x8e28a83a68037) (w 0x59c0118b970449 0x504111409d8a6e 0x6c04e8b8e81c3 0x6c04e845500ce)) (q (w 0x59c033812300ce 0xb6429b89be8037 0xcd40e9881480cf 0x59c5cb81710a6e) (w 0x89423880670036 0xc3439b80ca813b 0x21dc43a83850dea 0x1c1c460867710c2)))) (q (q (q (w 0x11c416c853711be 0x2741c58171094a 0x19c00d829f0496 0x24940bb409d844a) (w 0x1a14065869f09a2 0x11c4253809d0832 0x92c46f8067044a 0x6c14f853702ce)) (q (w 0x285444b406785b2 0x285440d409d9012 0x48e03383da81e3 0x1cf2078c69901e1) (w 0x176425188150c86 0x50e00d82d90a6e 0xe84266837d0195 0x18dc285854d0716))) (q (q (w 0x1a8c0a182750b3e 0xa7c34f833d1166 0x129c25184710036 0x48c2ea856b0bb2) (w 0x50e125853705b2 0x43c2858df70195 0x5c612583a71096 0x26c41368a150595)) (q (w 0x2884396897903e6 0x196c31686b502e2 0x225c4b285890d3e 0x222c3d88821113a) (w 0x92c2db80170286 0x6c14f81bb02ce 0x17644ea80670222 0x19e16c85370246)))))) (q (q (q (q (q (w 0x2052091c8c30e0d 0x21b20a1c039065a 0x166c3bb4177951a 0x1fda0dfc8c11422) (w 0x74e40787650aaa 0x1b9c360862507c1 0x9b413886170bee 0x346c0f0831885b3)) (q (w 0x176423887f7002e 0xb6401c840d055a 0x1fd43c188050ff6 0x14dc0dd85b70ffe) (w 0x1a7c4bd86b50036 0xc7614f87070d92 0x5d419ac1f11b19 0xe400b81750f86))) (q (q (w 0xdf634f86b50376 0xdf416c824d0f85 0x15ac2ac814b0402 0x16dc18e82d30baa) (w 0x1ad400d85370376 0x2e8218ec69f12f6 0x14540ccc5a50332 0x68c065897308a6)) (q (w 0x5c0ba85811342 0x1754238856b0b0e 0x280443482d30bb2 0x14dc125831d09c2) (w 0x26f218ec29f0b26 0x203c40e8d1b0346 0x1fcc40e82d309c2 0x594125831d1026)))) (q (q (q (w 0xc7614f87070d92 0xab41bec40d0fe5 0x14dc2c583f50ce6 0x15340cc80ca8743) (w 0x1c9c011860b1342 0x219c0b38637139a 0x161c2b585d908e2 0x8e16985370baa)) (q (w 0x8c0ccc2730e99 0xc74401881b002e 0xa7c00d824b0742 0xc7615989c28047) (w 0xe8673687711036 0x5244318c5905b1 0x276c14b827501da 0x6ec2db82b3143a))) (q (q (w 0x180432d82090036 0x1a7c4bd86b50b12 0xa7c03380230742 0x17542b58aa08293) (w 0x204c07689c3055a 0xa7c29b824b0292 0x13843b941498046 0x17542b58464875f)) (q (w 0xebc16c43db8a6e 0xf6c156840d04ea 0x5243ab87610eda 0x1a7c35a897b0742) (w 0x6ec2db80230412 0x8e14f80670036 0x21820a4c3651025 0x3b443643658f9e))))) (q (q (q (q (w 0x10642e143a18eee 0x15f41d7c4e709a2 0x10321edc1d908e2 0xf6c1d083f584ea) (w 0xa7c125814906ca 0xa3c01180670036 0x20744cf840c88a7 0x115600d80171312)) (q (w 0x262400b446388a6 0xa3c1d7887708cb 0x118c0ec84710afa 0x8c00d824b08a6) (w 0x1e5c0fb81b8875f 0x297416985d90e32 0x57c3f988151c22 0x14b20dcc4e70a6e))) (q (q (w 0x146c2558df503da 0x1032229c77b0f2e 0x6e42298d1f0ce6 0xa7c0af824b09ce) (w 0xebc01180670036 0xcb619680ca8373 0x237c16983db0ff9 0x14dc12583af0372)) (q (w 0x7620dcc0230036 0x37dc73641d99162 0x115435a80cb1bc2 0x5c34f850b07fe) (w 0x59c1258aa90a9a 0x14dc3958067053e 0xebe01181b903b2 0x17c103807306a5)))) (q (q (w 0x116c49383670356 0x3c446881150532 0x20840a4881b0e32 0x253c3c388130ec2) (w 0x14b431686130c02 0x6c14f85890cea 0x8c0dc81d900ce 0x5c0fb81ed08e2)) (q (w 0xcfc2a6405f875e 0x7445548cbd0c0a 0x59c0af805f0bb2 0x6e40ec85370e56) (w 0x106445a405f8046 0x19cc3f9856b197a 0x59c68f85d31012 0x1ce0ec85370e56))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(7,1026919682631073931),(8,896334481541386894354491916330),(9,657604719695413264),(11,46),(12,24846642993039092099235815724867576661325478240270),(13,139099831197729),(17,139099831689271),(18,103367622153040725921095702),(22,68915671629080378624761991),(23,896319142465953906),(25,9150593985088197378198),(26,1026944424864284817),(28,35737886392352),(29,1121499123834839191),(31,1116993323237687393),(33,3367548648892260790728930442054176270729756678),(34,1382802750310584181911351040286974821047517218),(37,1013429225384730678),(39,100614307520609),(44,846779546564911218),(45,123154966519841),(47,1139505817507553335),(48,170157800777973702466754701344952490893338),(49,428),(51,139099832033335),(52,9335079424828693086347),(53,940939013525403965817992208413),(54,343),(57,5132006769239186511215205791776800),(67,977381185167450166),(68,8043748772530420236403),(69,36573585072016539659739153),(70,517963990832963606),(71,544983388365463574),(76,14362001441),(78,747790743991915079250703941679),(83,139103322177693),(84,990908476791406732),(85,14362820694),(86,292759817054060569),(87,139104597278929),(89,8338910223695779127410),(90,12282126480),(91,554661819595834264948295598105),(92,1139534413333717165),(93,31737992514565309171515449),(97,123707273224246),(101,14362787926),(104,14429905043),(108,972895730502393991),(112,123151812403233),(113,11437526291493953937430),(116,123709622509592),(122,1008856348672401432),(126,120410079993939),(133,68916889240304328551669914),(135,121510666362994),(137,25942769225122153660669548427196984680334556897306),(139,981848498159411250),(140,1349354355768604039291341017475397753363513376),(141,4787185988660610094710706061885472),(142,1139547609688113266),(143,76473745506026091659526317),(144,9298140851200600834080),(145,359),(146,86321730297995),(154,981902926334189683),(156,103371200875430372879032342),(159,436897547668365329),(161,2765597323541425243009741780865861559475601440),(162,80273610948643),(164,981870484969185307),(167,91819019944070),(168,94018043199622),(169,98416089710726),(170,124804368777350),(171,14905419600110310195234),(172,92918531571846),(173,95117554827398),(174,99515601338502),(181,194621209362531),(184,32703864748946849310889464154755907946989832560687),(187,856729468851422472749632340027),(188,968376734691368993),(189,12550840434),(191,11275657350),(192,85771571175457),(193,9150233644881339097135),(195,1612345298024603689),(196,846853145309220565352855535686),(197,76473745614130626738913456),(203,1103501769634365555),(204,56079455559735),(206,837755296960430113),(207,36574286124867380446691360),(208,1139547610023633080),(216,13355924648406880313355),(218,986405977682436211),(219,11544125578),(220,1139533862637371447),(223,614085967374930066595136536608),(224,9187505488183814619320),(226,12214255649),(231,85770027606044),(233,837755297832828960),(234,9335065929974877135021),(235,264946674421302480245042307089),(236,1139547610023305330),(237,1121521666642124957),(238,76473561164706486102229020),(242,96718677800160054363815961),(250,11806461178465904492561),(258,4612231017210392829981),(263,111829881547431942942285874),(264,282280554095039643588122443794),(265,11544125594),(266,5756032738067560767504),(267,1121516166265086066),(268,981847946524360730),(269,1121520016770629777),(270,102816619585650),(271,1540279456911474758),(272,102816350888050),(273,15032655896),(274,139102986281117),(275,819754100241612915),(276,6863017558368784285811),(277,12618117929805699014681),(278,52174511276858908223245567086349860904),(281,1504253408134668358),(282,4612122915974116999197),(287,118209782194321),(289,11807033165858908635191),(291,1013431426622922866),(292,104576326629737570555781146),(296,2332724719933924086383570313297926),(298,11437499272096421175318),(301,842273745968218226),(302,6369444173129812637842476311650351),(306,109412029908202684592807978),(311,1504317179809054734),(319,436899197003243549),(320,124255217016946),(322,15101255704),(329,1139547609620979900),(333,777502513860601809037712285722),(334,517946396431958042),(335,139102919172151),(336,1139536065151565969),(349,960671695881713977011655163933),(354,1121499123901980838),(357,2515266397298923014271456770277404),(358,486447589735653418),(359,9335151504415446753448),(364,33801217365467661710456948560858443338369357676578),(371,1134992874514653248),(372,1441187618913452080),(373,1441187618913452064),(374,76472675203001115532853273),(375,1441187618644951072),(382,14794739153262386675778),(392,16644489273),(393,134155586125907),(395,1017933926738837618),(396,19109822912281631034617071769791774734),(397,9335151500564874297500),(398,4243043903368260198426),(406,337595668526243030937037432065245619552300),(407,63779392454706),(408,1010189298781438891347935494169),(409,104580126996799920915529754),(410,3991996743188942522144407684479892077878231074),(411,3800385093794521276433),(413,100061397123095),(414,413),(417,15637487750),(419,118208037265432),(422,1139513522210095274),(424,103366643826860),(426,13318999609771288756258),(427,8302021236950171861131),(430,968376736503873600),(431,1139534415481356442),(434,8265123215508995792923),(436,648554083757973528),(437,8412728728488490229874),(438,1932092074401251350),(439,11142671190110039826446),(440,123314123386405015691821122),(442,1116992771199787031),(443,8412728727938801254557),(445,125904550895649),(446,837702519932518432),(447,64640729236572871077548868048787881999),(449,103372308143959300899389462),(450,481935193277063238),(451,117269494288334069109948482),(452,1504245711217672206),(459,8412728729038178885746),(461,13356424557313581908010),(463,1121521666642116753),(464,9150566931048664883227),(466,123709555286161),(467,1062977068898558097),(469,12765664863547799822362),(473,626472923923384140555722621042),(474,7708108006276379231926934898696224),(478,544988886595010592),(479,1247046469598402444111371694857564723497525701960879218163743306932296),(480,282280555275775397087943393298),(481,963813755933163534),(483,109416530913750071848165423),(484,120410819158130),(485,120410953375858),(487,1017931725836279922),(488,986406528176316550),(489,103367400792108542871592982),(490,842273745229897842),(491,963886882650996851),(492,981901281160478835),(494,282280555386464868729455443995),(496,921139219441970303187357696050),(497,136349911810081),(498,136351656190009),(501,96722330548270654896406560),(503,14832820437),(505,4612167953620597448730),(506,544971293066715168),(508,76472860111864444965453939),(509,102816619323506),(512,1139534414541709485),(513,1585320401054597152),(514,1540279456911474710),(515,1540279456911376406),(516,1540278906820018198),(518,35738154893344),(521,12323406943609860775950),(526,1139547059932209267),(539,1139534414741987352),(545,292766964282294289),(546,12322906976431257542670),(547,136354476007638),(549,819754099772031030),(550,1585320401323098144),(555,1558296054712647754),(556,1558296054712647706),(557,1558296054712582170),(558,1558295504352788506),(559,116010826260627),(562,58827899101210),(563,8117553800061971415155),(564,8117553796209653702795),(581,2515266406971510306941989988876316),(596,1042382087290659613793833115686),(598,819734300173066256),(599,986407080079573106),(601,76170591763467142023053466),(602,563013731606028348),(603,100949106403997718168330257),(604,12987052816778052313120),(605,13651572516919297179698),(606,93696215650149293718151206),(607,837770147146031219),(610,139103523578071),(612,83022792745098),(613,886421286979415036864695296047),(614,1585320401323032608),(615,562985690770702365),(616,53332488683552),(617,1139547060267753587),(625,9187505493132288123080),(626,1134992873239355453),(627,227),(637,292764765258981393),(648,37783211944481459865616416),(649,1621361843598065704),(652,626472923849610675058424225906),(654,63779392602162),(655,3948067152569081397327),(656,32342566095827116572925966),(657,37783175096033157212422223),(659,134702188298408),(662,35738154827808),(665,1139534415481421978),(668,127557107556497),(669,1396146674501730319),(670,68312463232980814893826162),(672,12987070831177367224352),(673,9298276030114432434290),(674,97863179329587),(675,1121530462131118290),(676,563003285842821152),(677,1139534415615557696),(679,79171347030041),(680,1139534962686836850),(687,134704335839346),(689,134155586650226),(690,7748434218219788238904),(697,427411269541433626037819477481425268195334),(699,297140974714950986839901093940),(700,110025605586145804856688682),(701,58830449360938),(702,139104933027954),(703,136905641074802),(706,1139531664151781490),(708,432),(710,124257096065138),(711,7895855030277842845712),(712,1135043461982617780),(716,14361878592),(718,1693419988130267224),(719,1693419988130267192),(720,29319845722916825407553568),(721,113643491624268673533354039),(723,409863304178384925),(725,139103523578072),(730,292766414593589277),(732,9298280537012527595635),(733,292766414593564689),(734,842266599142613106),(737,75264635300050911911919730),(738,1711436585663037500),(739,1711436585662906428),(741,463919145969901590),(742,2312442300355490579888528234397719),(743,2312442301262406305528384630046738),(750,963870386151374982),(751,311),(753,1026944424797200588),(754,11806479192865622130720),(755,968376736503914610),(756,284361177655804617240852458975203837999482091549876258),(757,8264961047986507620375),(758,14351864145614343323654),(759,14698127502),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,14315123789751604543522),(763,15089887040847405711394),(764,1026944424662982860),(765,3449143),(766,465522895143708307142464802077541291606022),(767,31738066224962816346259490),(768,3547451),(769,1026944424931451080),(770,9150648024434629542056),(772,4612231017210795745367),(773,125358554357905),(774,3186971),(775,3318043),(776,3514653),(778,5387097863744825712655),(779,14794739135668052885538),(780,83016886444082),(781,3187043),(783,120960977182803),(784,136904835391622),(785,9298276025712023183453),(787,544999332492271641),(788,463901001343385614),(790,3547439),(791,2515308499047396165929477815418908),(792,963869287847886934),(793,819734300173066255),(794,9187505493131885412552),(795,97311141593120),(796,309520072249192106574746091552),(797,63226616741926),(799,3547447),(802,32989308665882),(803,1134992875118633051),(804,6973707030560253460595),(805,14020088512500852293692),(806,9187505493131952578760),(807,91283049803713766209626159),(809,1121521666641600657),(810,675603172198932567),(811,44131105699797613446176793),(812,50583642456090),(813,3547457),(814,563016481593032760),(815,14698127495),(816,986406529451376754),(817,66195625441946407068024947),(818,14942313105852063088706),(819,80273610948709),(820,15052993570294320398402),(821,80273610948710),(822,136901546647641),(823,1099002566443196530),(824,1589814654229102662),(825,1116994974383554617),(826,416),(827,3481935),(828,3514703),(829,136904500322523),(830,1139513522344116371),(831,3187027),(833,1103499570611110003),(834,1121521666105204940),(835,3383639),(836,1117027412326383731),(837,30790016974870),(838,139100771664029),(839,3514711),(841,3383643),(842,842257801975742578),(843,9298280537014675341427),(844,544971292731113504),(845,3514715),(846,123157785034785),(847,420),(848,702641815480746012),(850,13651572516919297294386),(851,76472970819353233967440076),(852,3514721),(853,1116972981198831736),(855,80273610948714),(856,96718529974000387191210001),(857,123153020641376),(858,3449191),(859,139102986346675),(861,1017928977057505394),(862,136355885326525),(865,29319845682389375690997777),(866,3416427),(867,12987052816778924843040),(868,3481963),(869,648571678628700176),(870,66194370657973198062354454),(872,1017933926604423282),(875,11806479192865622130736),(876,103371201321300479883870230),(877,13872496542762007986201),(878,1121499123834757255),(879,1013429227600052344),(880,102814740168732),(881,66528238829624),(882,1139547059865100403),(884,123709756645515),(886,1139536065151574225),(888,102814740168768),(889,563003285842886688),(891,1017933924591100018),(893,563016481593065532),(894,5755947150982875930666),(895,9298276030116244635762),(896,139103322112157),(897,76171477238713925323776114),(898,842273746773524594),(899,424),(900,4243215057748501389391),(904,113643639274792352479641625),(905,503638508511097500995821946896978467684418),(917,1139540463198052466),(922,80273610948632),(936,1139534964968824946),(941,76473745596115128784969842),(954,481935743771099215),(957,1008927827197239452),(958,15033565217),(960,819735405792378934),(962,837749804301860922),(964,1499283),(966,995413728706117746),(968,80273610948686),(970,14315123807345938333762),(971,124259646742642),(972,981864992377716826),(974,1008886590141939808),(976,1116993321895206976),(977,7822338331537795268742),(979,120960977576075),(981,563003285641101341),(982,124259109585010),(983,626472923923406661850783613042),(985,9003029041347177382002),(987,1135006073687965820),(990,1441187618913386528),(992,8080637777418975797363),(994,1139547609419292786),(995,118207634554904),(996,1121520566325100658),(997,986407080079966322),(998,14020088509751536082989),(1000,8117553798412569772147),(1014,981902930294153331),(1027,11806208973589042167833),(1039,68312389450507019835555954),(1050,6863013036624933077107),(1060,1017933926738862194),(1065,1666451723256750181),(1066,16980386011),(1069,6863013045421294633075),(1071,1139536614437609586),(1077,9335174021861613166706),(1084,53332220182560),(1091,6863013036624933150835),(1092,75263971167721363864731762),(1098,121510196109427),(1101,517972787932479526),(1104,63779392733266),(1105,1139547610090455154),(1107,9298276030114096889970),(1108,196819561537603),(1109,85767141957691),(1111,986407080079450226),(1112,1139547610023698546),(1113,3449209),(1115,1099002568590942322),(1116,562985691509047338),(1118,414381198463688733),(1119,8043483056850581782560),(1120,53332488618016),(1121,3481959),(1122,1135043460908097651),(1123,1121520016703012999),(1124,66527433523256),(1125,824244503850336284),(1126,12282183815),(1127,1134992874849968189),(1128,11142297321521979711530),(1129,76171477031524700146016371),(1130,1135044009792184435),(1131,436884901674221593),(1132,100617260548135),(1133,67705232969259177191153689),(1134,11142315338119512449038),(1135,1139547610761625714),(1136,118209782169742),(1137,11437526296992653131814),(1138,9298122869238288482336),(1139,74053569468954403721560179),(1140,118211527385238),(1141,981902371880296462),(1142,64473683330876377718920003313610309666),(1143,19647258443765338347929626),(1144,995363693812990016),(1145,8264789916149141086255),(1146,106394770266938567907999776),(1147,1139513522008596634),(1148,963850593868234838),(1149,1139547610493157490),(1150,1116994966531817529),(1152,29319845736440270149992480),(1153,1139547610225057937),(1154,986406527370879090),(1155,100617193595030),(1156,96718677800160054364004384),(1157,1134987379708313724),(1158,80273610948672),(1159,109411734719758510718410799),(1160,1139536065151606984),(1161,12766281925968196763674),(1162,986406529921523826),(1163,11807033199941621514272),(1164,14429667475),(1165,136905572950073),(1167,14698029195),(1168,16980418780),(1169,9298140883638609731611),(1170,3449175),(1171,463901001410535438),(1172,1135026959375114318),(1173,1135009371148263485),(1174,8412701704137785655410),(1175,1139536064883155144),(1176,9150593984536427307062),(1177,481918149437308975),(1178,1117015865104793657),(1179,16980418748),(1180,12618036865563303231567),(1181,15369388146),(1182,1139547609687883890),(1184,120409073827982),(1185,657601420891988025),(1186,824241204979908742),(1187,102814740168794),(1188,1139534962821079154),(1189,14698602643),(1190,14698340499),(1191,3416411),(1192,1121520564311597170),(1193,563013732344275036),(1194,1139547610023657656),(1195,8080637785666051260531),(1196,120406926213184),(1197,12618392649933865500751),(1198,8276094665860160089353458796740640),(1199,118209782366265),(1200,837755299443515453),(1201,8338910223695174844530),(1202,9335079438573729448093),(1203,139104597278925),(1204,1134992875118403645),(1205,517972787932512298),(1206,66195551420748845068066905),(1207,292766414526455825),(1208,16711983288),(1209,26391433527334),(1210,1135030266030686301),(1212,11806208971939372072977),(1213,3449203),(1214,986406526230020210),(1215,101716705247376),(1216,37783211921949165929889821),(1217,5050894460773731803735194545209366),(1218,206716307021912),(1219,138554371571884),(1220,481918149437284378),(1221,109411771653779054783848495),(1222,102816283836554),(1223,119852807692343),(1224,2028404386284037923462673126735878),(1225,29922832695026112912244742),(1226,2170465435547780508135207559380998),(1227,544988887132012576),(1228,3800385095994014294027),(1229,32989308600346),(1230,11142315338119445266446),(1233,23878683284360327426474001),(1235,11585037196439035723823),(1236,58830717935691),(1237,14698381499),(1238,11437373171306787553299),(1239,9298001285247925452954),(1241,16643465271),(1243,34760565381070958293868591),(1244,981902925864427635),(1245,1558361475721683018),(1248,13208332681418425950255),(1249,517946946456313882),(1250,76473561110659443088392348),(1251,1630361895557537869),(1252,106394770402113081007939616),(1253,139104597278781),(1254,292764765259038737),(1255,11476877451),(1256,842273745699651698),(1257,9335079442422691348680),(1259,68312278770055771986509938),(1260,1008859099263885338),(1262,120960977641586),(1263,517964540790104090),(1264,8080637759277235257459),(1265,68916815462319288170643570),(1266,37782879758955350617096239),(1267,1072111387911702669827462397966),(1269,589385676195812714046778662438842814054414),(1270,8264843959344669401113),(1271,120409074057386),(1272,12550643862),(1273,1135026963334570077),(1274,1139513522008572042),(1275,76473745587107379573063794),(1276,136904567431383),(1277,76473745587108477003858034),(1278,100617260548230),(1279,8043428987816060264527),(1280,102262299713594),(1281,5387097863744825860129),(1282,120410617782426),(1283,1139547610090717298),(1284,1103481976277581939),(1285,702630265642000443),(1286,118211594215559),(1287,100063276458038),(1288,544988887064903712),(1289,7718330432),(1290,91277847448039477437923375),(1292,125902202085433),(1293,747680009636225049),(1294,11806208973589243494429),(1295,1121521666642092236),(1296,792356585258722879859044245536),(1297,837728358858350635),(1298,6899902032168378056819),(1299,103367400792108542938767439),(1300,1026944424058880157),(1301,118207634554944),(1302,990912328974655622),(1303,1932087675817869326),(1304,981902371813064718),(1305,436884901942657053),(1306,111833681743350910123655184),(1307,981904029939548275),(1308,1932092624492707862),(1309,136903694672041),(1310,481917599077490714),(1312,10335953035),(1313,14429593735),(1314,16711983286),(1315,7018253511872661397587113556836378),(1316,15100682333),(1317,292766964819165209),(1318,15101264077),(1319,136354543091917),(1320,100617260679225),(1321,103371200875429273300230166),(1322,968354193495605302),(1323,1794195),(1324,66526426882126),(1325,125901799776355),(1327,129757941997617),(1328,15101296841),(1329,139104059367485),(1330,113644782990942621395509276),(1331,1116979029653635192),(1332,963870386151342219),(1333,972895730435285146),(1334,837705268711596087),(1335,819714511916679210),(1336,104577839258251313914986555),(1337,42884913291307),(1338,517973337956999210),(1339,321),(1340,188431),(1341,30239724199960),(1342,123152148144215),(1344,1139513521673158810),(1345,702624768486326300),(1346,1139544861244612796),(1347,125359426855069),(1348,118211594494102),(1349,837732757307605030),(1351,123709823754385),(1353,1558365323341070362),(1354,108205723864023092169228335),(1355,121502545149984),(1356,563003285842837578),(1357,2028466290842674116885172300431366),(1358,120960977617100),(1359,11806479192865420607517),(1361,120409141239986),(1363,8265109699215844524128),(1364,125359426797777),(1365,8265109705263225643104),(1366,12765709902292852490266),(1367,13208688475137118830639),(1368,67707889516590669651984416),(1369,203417369329699),(1370,37480722140563735033741346),(1371,990463861641951598581708652594),(1372,14161469587),(1374,4243233054552609906714),(1375,123314123386405014953541657),(1376,12618090910408166268950),(1380,94909974836516836721705007),(1384,121510598287392),(1388,13624361099),(1390,118761685926023),(1394,1950088878576943126),(1395,118761685926088),(1398,1121520017039089872),(1400,101167352135848),(1405,125908779761722),(1408,62871669594184056575180936),(1409,94908720322759058757402671),(1412,1261591),(1413,108202661326189092844003375),(1414,15100256345),(1416,562985691509030944),(1417,12765845015779298992207),(1420,12349530259),(1421,648574427944591439),(1424,981870486714064929),(1425,15101239504),(1428,1228827),(1431,64080595611957619311370374),(1432,2454431560583041301546289728946210),(1433,117659959246994),(1434,123617277192009961460531234),(1436,119853277724705),(1440,11544125583),(1442,12282183827),(1443,15033253921),(1444,3501372181545292233666771310758920959759302696),(1446,981886983818403975),(1447,139103321694353),(1448,139103322112205),(1450,76472675203001665288863776),(1451,100615380738099),(1454,100949106403997718168084494),(1458,1134973634403524672),(1467,118209513709706),(1470,136354476007629),(1474,221207),(1475,66525688504377),(1476,1072111691360831840131811246127),(1477,118761685434451),(1488,128107601912018),(1494,125359426863316),(1495,972895730300936330),(1497,103375480398456633684475911),(1502,125359426863319),(1503,11806479223652350337056),(1506,16617195862012337906097615703833329682),(1508,1139547610493149365),(1513,9335151503315935338707),(1518,1121496924475957398),(1520,9334894759099545763974),(1521,114859759342597481028821024),(1522,117269494144196338226946082),(1523,9335079445721964552407),(1524,1026944424931295389),(1525,1639378441399312428),(1527,122105197422654854925770786),(1530,981904030141407378),(1532,12550643854),(1534,1117027412326662344),(1536,1504317179809054790),(1537,12765664862997775466522),(1538,117659959222411),(1541,777502516148421481818412220463),(1542,9335079442422691332250),(1544,12617998490),(1546,1950085030084952078),(1549,6899906535768877908119),(1551,98416425255046),(1558,15369437304),(1565,11437499272096421175334),(1566,128107534688406),(1568,96718677547955175890878481),(1570,139102919409821),(1571,100615448510550),(1574,101167352037514),(1576,1008906378531954727),(1577,11585118260682304167978),(1583,12322888959833724805134),(1584,9187577550176570228920),(1585,819734301381173264),(1586,120409141239978),(1592,98967590600768),(1596,995415378779332754),(1598,1008891537675518010),(1606,14429692051),(1607,14429937811),(1608,968374534997622918),(1609,968374534997680271),(1610,118209782104209),(1611,14429905050),(1612,12148105354),(1613,118210855911559),(1623,15101198425),(1624,1135028616763613340),(1625,1135030815786868892),(1626,1026944424327389329),(1629,436899747295928345),(1630,1026944424864317652),(1631,12765628834750780792858),(1633,990912328639144093),(1637,13355929156955920621615),(1640,828762946549137542),(1641,1031447472318914647),(1642,136354475982937),(1645,117654254461006),(1652,1026944424528707788),(1653,8412728729038447386839),(1656,120406858768467),(1657,13208386729564038815782),(1658,1134986279256858705),(1660,13208337187767973437478),(1662,138546787311687),(1665,12282208403),(1666,702614872478982169),(1667,100616790794378),(1668,936828446616674440),(1670,123709018415241),(1673,846818694760842776950768074774),(1679,139102986395821),(1682,8412728729038313152669),(1687,8412557571359201657000),(1688,1026919682631073959),(1690,9150404784419448447030),(1698,76472970648196653763477643),(1701,136904298914000),(1702,98967590600728),(1705,100060793004071),(1707,15975362285431414972430),(1710,1008926170479853643),(1711,1026919683100909713),(1712,837769589873303595),(1714,67707889381477186628796509),(1717,810742502202146832),(1718,98967590600806),(1719,1116992771199459367),(1724,1819518574713471015),(1726,950361788171845811),(1727,16711983320),(1730,11807051172558286553136),(1732,122408351372412926619615298),(1733,11806461196059701379097),(1734,59485386955573298366970991795922845730),(1735,12617998493),(1736,123315045737123898500644930),(1738,6863017558368784269427),(1739,15369650290),(1742,10537279627),(1745,1026944424595398801),(1750,79169132552207),(1754,136904500322524),(1760,1135009369000632363),(1761,1121521666642018508),(1762,1121521666642018461),(1765,15101264017),(1768,15101296785),(1769,123314123386407213708361757),(1776,981870485908709403),(1787,108202698242195238399959087),(1788,13208332681419566997542),(1791,74960116241692341310070841),(1792,810742502202245148),(1799,122407096840672632358789126),(1802,108203104088588605979025455),(1806,963872581348958266),(1807,1116994970222714923),(1808,648550785088839696),(1810,76473745578097979550007477),(1812,1116994968679555130),(1816,9298275991627162722397),(1820,1135024762163830873),(1825,968389380955103382),(1827,963856088674541596),(1828,981838051121242199),(1829,12282110087),(1834,14429913271),(1837,129754184097873),(1838,109412029908191688335450154),(1841,1117016417009008840),(1843,120960977617035),(1846,981870487519322139),(1847,842273747645841542),(1848,117655865180249),(1854,9150593984536695742522),(1856,14429904953),(1866,16980074653),(1876,1116993322700849286),(1877,1139531116342124698),(1880,9150292205975515480184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2532065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f2078c67306f9 0x7f4285854d03aa 0x22cc20c82530b3e 0x162434f86e30c7e) (w 0xfd440d817509ce 0x3c416985d50ad6 0x6c02f8073002e 0x59c29b872b1552)) (q (w 0x92c01181b903b2 0x6e401181d91366 0x20844d9840c80bf 0x8c0dc81d900be) (w 0x2734396405f8036 0x1ad4410889702e2 0x36b451840738d3e 0x75431b80f1901e))) (q (q (w 0x106428583a70a9a 0x22cc03986e30b3e 0x15ac00d829f0d3e 0xfdc5548911002e) (w 0x237c0b385d90baa 0x8c29b805f055a 0xab401188df1366 0xcb2039c53700be)) (q (w 0xd6c23881bb021e 0x7dc125893503da 0xfdc25583730c0a 0x1cc3bd815f0baa) (w 0x237c03385d9053e 0x8c29b805f055a 0x43c0a180ca822b 0x18140f681f7022a)))) (q (q (q (w 0x1dec255835b06e6 0x237c23883f700e6 0x17c15685d90baa 0xa7c00d80670046) (w 0x92c0af81bb0a6e 0x9c40f882e88037 0x82c1518995055a 0x8e0d181fd0402)) (q (w 0x344a02fc08111b9 0x20fa033c6d90282 0x116422b80ef178a 0x1e6c347869b0812) (w 0x21841db806310e2 0x88c2128427083e 0x128c23884990132 0x1cc036806680e7))) (q (q (w 0x19e25184990446 0x2ce440787751039 0x1ce0a08b39076e 0x218441f870910e9) (w 0x1a7403380dd00e6 0x11c424c80990446 0x2432033ce950946 0x1ce6468d9d1486)) (q (w 0x128c11188150a9e 0x186409240dd80ce 0x3bc6468aa681df 0x3be0a082730412) (w 0x1a74077823f0389 0x88c06e805b1d2a 0x27b202dc4a300ce 0x341440a40678282))))) (q (q (q (q (w 0x206a033c22300ce 0x17e404c880f0e12 0x4c438c83a50832 0x1d8439e854b11e2) (w 0x127c26085b71032 0x1d0206ec05b00ce 0x15bc22b87331536 0x31c06480c509da)) (q (w 0x23446486e30d36 0x398c19083b700c6 0xf8c26d84190b26 0xdec0338dc307ca) (w 0x277a077c24b0132 0x232c32a411581ca 0x3424580414380f6 0x1cd408a8b4482bf))) (q (q (w 0x57c03d81430266 0x26407781c51c96 0xdec1508341196a 0xa842fc818100ce) (w 0x6041bd89111642 0x126c248849f01ba 0x16e02d847100ce 0x31c46b581371c01)) (q (w 0xa04058892c81bb 0x67a077c81f062e 0x17e43f787e30622 0x15ac0e284190d0a) (w 0x281427387e7116e 0x4de1e5846b08e2 0xe5438a8d5f0125 0x19c426641438fce)))) (q (q (q (w 0x1bfa0a1c1c50286 0x50c3f184911b86 0xce43ee805700a2 0x22bc3e58781061a) (w 0x11c41a28915026e 0x11ac3308a050616 0x88442483cb0da2 0x1f9c27380ef062e)) (q (w 0x1f9c08480ee80a3 0x256a028c4e700a2 0x1bcc3f087dd0c3e 0x7142688471010e) (w 0x249402587e30832 0x1f9c34280cb0d3e 0x289c1d8848a826f 0x1f6c3f287e912b6))) (q (q (w 0x21c08884190722 0x32c1b1804b0fc6 0x4dc3ee87e70d0a 0x10640e2887909a2) (w 0x1a7c492804b0fc6 0xcac08c862e826f 0x2324371818f0386 0x1ce418889171b16)) (q (w 0x11d432887ef0fb2 0xcf443c81370de6 0x1f9420c87e109a2 0x4440e287db0efe) (w 0x46602587e3010e 0x197c205846914a9 0x111c64685ef0252 0x134409b847101f6)))))) (q (q (q (q (q (w 0x1f8c04381c50832 0x155a08cc1190096 0x122c1f383df141e 0xd6c08887db0fca) (w 0x13442278119010e 0x71420c804b0fc6 0x1f7209bc69f12f6 0x106443c81370722)) (q (w 0x4de02587e3038a 0x50e08c804b16f9 0x11cc4bd84510e25 0x134434f857b0732) (w 0x1f6c3f28a0f10f2 0x1ee46b087eb038a 0x46a0afc59306b6 0x176416b844b03f2))) (q (q (w 0x129c0e282250a6a 0x1c543ee8119010e 0x1f840a1841902be 0x1f8c08c87f1026e) (w 0xb544b2411b8096 0x21c3f8811b060a 0x21e3f3811905fe 0x164c3f583bf0fd1)) (q (w 0x1a7c4bd86b50286 0x1afc50786750d8a 0xe4417e86811b12 0x1f9443c86f30fba) (w 0x71420c84d108fa 0xd6c043804b0fc6 0x1a22025c7db0232 0x25ec34f40878b52)))) (q (q (q (w 0x46e66d883e8233 0x273209bc6cb0e41 0x188c43d41438506 0x1abc1a5879082bf) (w 0x9d417541719806 0x6e61b68062833f 0x1e120e8ca7705d1 0x208a081c103020e)) (q (w 0x21920eac92b1416 0x124449041d9811a 0x8866c7876e83ef 0x1e8a140cd9d0f45) (w 0x148c421429f923e 0xedc3db8d6d09c2 0x5a40b3863110ca 0x13cc27c866f02c6))) (q (q (w 0x1a5a174c88505af 0xc24183888d0dbe 0x11ec16486fb09ea 0xba406b89f10ede) (w 0x5a40b18c710f6e 0x13e4337886502ce 0xa0c61642e989e6 0x1d2c02d840d04d6)) (q (w 0xba449085d5055a 0x13dc27c84f30cde 0x59c0b4816318e2 0x35ac03e8b2e85d3) (w 0xdec09e812d1a06 0xc0c0ec840d017a 0x58c6388309060e 0x7663a5816702d2))))) (q (q (q (q (w 0x4f468182811ad5 0x58c181816906f6 0x1d2c184830702ce 0x59c0ec86308503) (w 0x35fc20c816302d2 0x22420ecc97104d6 0xab415a82b303ba 0x77627b84f90606)) (q (w 0x13e427981d90f65 0xba440081dd0612 0x58c0b4816718e2 0x13e427987b283b3) (w 0x128c16d42fd8612 0x13e40b485d51242 0x1822186c4f702ce 0x219418687b714b6))) (q (q (w 0x58c0b382fd0c62 0xba40ec888d02d2 0x9ac0e841d9910a 0x15341d48d6a861b) (w 0x58c0b481ed03e6 0xcae27b84f502ce 0x31c41958e8103a1 0x5c0b3816902c6)) (q (w 0x58c638880103ba 0xba40ec816702d2 0xba6195801683b3 0x59c0b4816318e2) (w 0x9ac4b88dfe865b 0xce60b3816302d2 0x24dc156805b0819 0x2e1412a433f9242)))) (q (q (q (w 0x31c419c81dd1386 0x18fc0b3816902c6 0xd4e0ec87e70b12 0x22421b3c7110e95) (w 0x31c419c8367067e 0x2914446869f1166 0x59c31882fd03b2 0x200217ec16302d2)) (q (w 0x26e43d1433f86a6 0x3e45fc8d6b1482 0x323c3a58179027a 0xcfc00b832b0d32) (w 0x31c418483070606 0x1f9c0b3816902c6 0xbf40ec8a45111a 0x36745bb893a867f))) (q (q (w 0xba40e8435393e2 0xce41a9880103ba 0x59c0b4816318e2 0xba619f82fd03b2) (w 0x4f417ec32d0071 0xce417487250e96 0x5a40b1816718e2 0x24dc44842e983b2)) (q (w 0xce42068a9f055a 0x59c0b4816318e2 0x1dbc0ec85890cb6 0x31c4174837b05d2) (w 0x7660b4816302ce 0x27e44468a190819 0x58c638880103ba 0x14b2174c16902ce))))))) (q (q (q (q (q (q (w 0x5a4638832d865a 0x147219fc16702c6 0x330c15283ad03fa 0xb243b7849301fe) (w 0x1edc469833f055a 0x58c63882e903ee 0x22dc4fc816702d2 0xa9627981d909f2)) (q (w 0xce440081dd0819 0x5a40b18c710496 0x103463842e982ce 0xcfe0b4816702c6) (w 0xcfc15682c90441 0xce417481f70f6e 0x59c0ec8c710496 0x31c2110c16302d2))) (q (q (w 0x59c0b1816905fa 0xc2422f83d685d3 0xcfe2498cc285fb 0xcfc3b782c90659) (w 0x1edc174826b05fa 0x13e4279866f03ee 0x59c15281d918e2 0x8843f3816302d2)) (q (w 0x20040ee832c83ef 0x58c0b4816718e2 0x10642ce41f783ee 0xab40ee8afa8443) (w 0xcac0ec833903a2 0x5a40b18c71002e 0x7f432241dd82ce 0x2534725829e854b)))) (q (q (q (w 0x58c181816901ba 0x764184830702ce 0x197c3d140dd83ee 0xc241838303129a) (w 0x3760ec81dd01ba 0x7dc63880070501 0x3740b4816702c6 0x9ac66940dd83ba)) (q (w 0x24940ba893904a6 0x5c6b688430bf6 0xeb43f386310d3e 0x365c33788b703fa) (w 0x58c27981691276 0x76606e816709f2 0x3fc1558b410bdd 0x59c0b4835105ba))) (q (q (w 0x106465d874a81ff 0x231454e869708e2 0x7f42ae8559075a 0x138434f897b01fe) (w 0xc2418388851ada 0x3744398c7109ea 0x5a40b3816303b2 0x1c407288e081ff)) (q (w 0xb5c4218319197e 0x11dc417879f09d2 0x37443980ff10ca 0x5a40b381630f6e) (w 0x7664428675129e 0x226c01080230021 0x94c12b888509c2 0x13a40ec87e702ea))))) (q (q (q (q (w 0x59c0b18c71105e 0x17ec00b80ff02d2 0x194433a86c50d3e 0x2202011c881067a) (w 0x9ac4b88dff03b2 0x59c0b18c710046 0x9ac616402382d2 0x1a7c2fd825311c6)) (q (w 0x31c400b8d6d02ea 0x1f9c0b3816902c6 0x8c49d866f03fa 0x8a2011c4f909e6) (w 0x58c0b38c71061a 0x7f445c40ff82d2 0x1f9c07f81d99276 0x58c63882b513ca))) (q (q (w 0x20040d6816702d2 0x76463840ff802e 0x6b40b3816902c6 0x44407941d99002) (w 0x445f784b30c1e 0x3941a280490696 0x15ec36280a30406 0x138433a89331312)) (q (w 0x210c0d680ff03b2 0xad400b88851ada 0xc1c3db80231002 0x58c638879f09d2) (w 0x8e06e816702d2 0x126433a86c50021 0x24846b682db09c2 0x59c0b18169126e)))) (q (q (q (w 0x5c44281ad0046 0x217c3d94011851e 0x174c49b82db0932 0x13cc0b4828f0022) (w 0x13dc184816709f2 0x297c46040118046 0xab427b84f50a5a 0x1dbc09d892108e2)) (q (w 0x44400893705aa 0x31c406e88730046 0x460b3816902c6 0x8e40a8a111041) (w 0x3760ea892b0fe5 0x3fe39e808f1041 0x43a0b1c1771011 0x18cc60a416787b2))) (q (q (w 0xc2a0b4c9730b12 0x4448841778022 0x766008892e83ab 0x17e20eec0110dd9) (w 0x4455441f78022 0xa7e0088a1e8503 0x2a007c011001d 0x44342400b8022)) (q (w 0xb5e0088bbc85ab 0x2eb216dc0110eb5 0x444e942e98022 0xc0e0088c0c85fb) (w 0x32f2183c0111969 0x4469743098022 0xb6008802c8617 0x3712186c0111259)))))) (q (q (q (q (q (w 0x446a2432b8022 0xce60088be6865b 0x180a19fc0111abd 0x4469243538022) (w 0xdb60088be886cf 0x278a1b9c0110c15 0x44150437b8022 0xdf60088da28543)) (q (w 0x16aa01ac0110069 0x4432643a78022 0x1a60088068875f 0x33a20e0c0110381) (w 0x4431a43bf8022 0xf660088d3087af 0x1eba1edc0110d4d 0x444b243f58022))) (q (q (w 0xffe00884e287ef 0xeca204c0110ca5 0x4451443b38022 0x109e008867a883f) (w 0xe7a223c0110bc5 0x446da439f8022 0x114e00884c48897 0xdaa22ac0111205)) (q (w 0x446e1436b8022 0xe5e008839688b3 0x42a0edc01103b5 0x441bb410b8022) (w 0x117e0088a8686ef 0x33aa077c01101dd 0xdb417440118022 0xaea174c30505fe)))) (q (q (q (w 0x39c49985ed056e 0x5cc55e820901d6 0x31407140e782de 0x3ae24b83b281c7) (w 0x594143802d0589 0x5c0d6857a82cb 0xade3fa82f705e6 0x142215dc4250e7d)) (q (w 0x20c43df81750246 0x1572182c2f705e2 0x68c4f741198232 0xbcc15b821d0af6) (w 0x20cc18287db05ee 0xbd41798a9888c7 0xaee15d85fc88d3 0x11c426a8c011049))) (q (q (w 0x1a6c2fe84570832 0xbc403186790d1e 0x1e2c41682fb05e6 0xbe417a80030002) (w 0x120e2318829104e 0x20ac031868f0575 0xbec17888270906 0xc000878b105a)) (q (w 0x6231882905f2 0x23da001c2b71065 0x3943b18003043a 0x1a6c22b845d08f2) (w 0x20a417a82f300c6 0xade18287db08c6 0x15f408e896705a9 0xade15b882a8577))))) (q (q (q (q (w 0x20e2179c4190769 0x118c41482b708d2 0x422982b79056 0x229c1408aec85f3) (w 0x139c0bd87ad021e 0xadc17c8003043a 0x118c18287db0002 0xbd417b81188003)) (q (w 0x35c46c40038002 0x1a7c0fe86b50a12 0x20c417b82f10006 0x20da001c3050fb6) (w 0x10642ca850b0b5a 0x15ac35a821f1152 0x18c450869f0d1e 0x417a82f705e2))) (q (q (w 0x600188271062 0x15ea001c56b1235 0x367448641199426 0x298c4c442b79c96) (w 0x113c3b08149117a 0xe24280899c85e3 0xbc415b82f59b5a 0xb3433c862d0a56)) (q (w 0x206c03185890af6 0x6b408c84e70b1a 0x43c15d42f78696 0xade68182b68577) (w 0x15ec33c862d05ea 0x208c37e80630b12 0xd2c0d6881b05ee 0xbde0c7899285eb)))) (q (q (q (w 0x1cc4088df7135a 0x15ec4cc86fd18a6 0x18a403c8dad0696 0x1ad42c486010c7e) (w 0x25cc16681c70d3e 0xbd43ec81ad02ea 0x396c6fb42f99036 0x36b403988110a3e)) (q (w 0x14ac34f86b50c52 0x5d44b981ed059a 0x6b440d82f50fb2 0x14ac17c882305e2) (w 0xbd60d6834b059a 0x1bf4411834b05e1 0x14ac16642f1835a 0x2a166c1ad05e2))) (q (q (w 0x86440842f18dba 0xbe614187548433 0x5da17dc38d0999 0x1f40974305878a) (w 0x354067890a88a7 0x117635b8226819f 0xfc620883f10065 0x2ad2231c4e70a31)) (q (w 0x17da0e3c1c703e2 0x103405681ef045e 0x9cc46b83310d16 0x7da198c0010282) (w 0x4cc50e4469951e 0x123e09e89788907 0x12567258d9d1215 0x403c80770bd9)))))))) (q (q (q (q (q (q (q (w 0x140c192859c893f 0x59417843258a1a 0x7f42b5856285e3 0x20404182ee894b) (w 0x19dc1a583850712 0x2062c4865b0e0e 0x51c0a68df90f49 0x53653e88568107)) (q (w 0xe54177c4250805 0x2c185834c870b 0xbac0c6822c869b 0x129e32d86010f7a) (w 0x120a247c273091d 0x154414644ab84e6 0x5d4071428d9146 0x13165a883be8967))) (q (q (w 0x17ca263c0011329 0x400244e38002 0x122e000848a800b 0x1e52274c0010cc9) (w 0x433444f38002 0x13de00085ec89eb 0x2cc227cc0010aed 0x46c445018002)) (q (w 0x10e00080428a13 0x264228dc0011b21 0x46e9451d8002 0xdfe000837e8a47) (w 0x383a298c0010bd1 0x455f45378002 0x152e00089ea8a7b 0x44a1b8c00106e1)))) (q (q (q (w 0x44ae41138002 0xc6600083188a9f 0x18205dc0010175 0x402240618002) (w 0x15460008572808b 0x39a1c3c001070d 0x18fc12b40018002 0x91404340e78b12)) (q (w 0x2ee27680ba810f 0x1620b3c16718f1 0x76c22540598cc6 0x2014484889c83b7) (w 0x91644f87eb103a 0x13ca225c3cb08d5 0xf3c077455589ee 0x7cc03a81e6879f))) (q (q (w 0x48e0918cf28ab7 0x21e22b0c2ad0819 0x28e22b3c3951c72 0x189c34580630aa6) (w 0x1cba13bc277018a 0xa0c45245538bca 0x150c13045698eaa 0xc4e2b583128ae3)) (q (w 0xa620d8c34f0361 0x20721a7c297008e 0xb8414b45739446 0x16242fd860104aa) (w 0x9622bbc2090d3e 0x11453a4581817a 0x161e20d8a9a8b07 0x18616480610a59))))) (q (q (q (q (w 0x162e18a8a2f00c5 0x18ea2c6c47116a9 0x139c453459782da 0x167e6468aaa8b37) (w 0x323c63e8a410f39 0x11a22d5ca43051e 0x2a219cc2a10672 0xdb2054c43506ce)) (q (w 0x6ac28e436d8fda 0x180414c899b034a 0xba40fb41ab8b12 0x136c24e82808533) (w 0x162214cc29909ae 0x95a174cc5115ca 0x355c2c44469817a 0x229a24ec8770ffa))) (q (q (w 0x105a0aac15502a6 0x4a220bc415146e 0x35420784d7112a 0x10e41a982d6881f) (w 0x1f43be802b081e 0x4c43b0440f9372 0x4b221cc1810e32 0xb5a207c0d5081e)) (q (w 0x290c3be840f072e 0x16b608782d6872f 0x1726521877d081e 0x10ec21a84e70dfd) (w 0x13142e484af0796 0x103c521877d072e 0xddc26b439781aa 0x293422343778926)))) (q (q (q (w 0xd5c0c0890c881f 0x10d40fb8011006a 0xddc4a58397081e 0xa12008c12901ae) (w 0x3ec4ac86a10266 0x252c1cb8011020e 0x1a8418e81c48023 0x3ec1e889590206)) (q (w 0x252c1cb80e5020e 0x353201ac0110796 0x5740ad81590266 0x41e4a583970d42) (w 0x41e083891f0301 0xa14098891f0e31 0xe5c0838761121a 0x42c20f41079296))) (q (q (w 0xd4083849314c2 0x2432008c011078a 0x252c1cb879d01c2 0x247c3be40358022) (w 0x2072008c011006a 0x167c0334035859a 0x50407a8798820f 0x441cb8073191a)) (q (w 0x19c6ce810700ce 0x2540cd803c81eb 0x2a240bb403d8122 0x3d607a877c812b) (w 0x7dc26b836d021d 0x42e21c8284820f 0x4f43f94107820e 0x19405441318e2e)))))) (q (q (q (q (q (w 0x195c486406581ee 0x323426e80e900ca 0x42c1df83970942 0xb5c250810680cb) (w 0x3d4008810b00ca 0x2a608784d880cb 0x1d8441082051045 0x1bec3bc40e98fe6)) (q (w 0x37407481330eee 0x131426c847106ce 0xa1426d80a90876 0x19407a80110752) (w 0x323c501890c8023 0x33a032c3970022 0x1aac18889f10cba 0x5e425182470832))) (q (q (w 0xea46e884db1a96 0xe5c4868c9100ca 0x1e32032c011191e 0x15c02a80d7144a) (w 0x41416b812b0252 0x460088c8f00ca 0x504039406580ce 0x194111877d0b3e)) (q (w 0xcc43cc40118022 0x514333801700cb 0x2ddc4f740a9991e 0xd1c05e80a8819f) (w 0x33c3c8823f0f02 0x27c406a8c8f02a2 0x2a62d580731b3a 0x5d4067c27301cd)))) (q (q (q (w 0x1f1a073c0bd0f8e 0x4b42f780bd00ca 0x19664681450cce 0x19ac31481ad0d5d) (w 0x3d4038806481eb 0x5c64687910f0a 0x32346ce80730f02 0x2a42cf823f1486)) (q (w 0x1ce139825680cb 0xdc420383230805 0x226a054c4810a36 0x15ea00fc01d003e) (w 0xdea023c0470092 0x434196404983f2 0x3de15a8a4a81eb 0x2c2c12c81fd0a89))) (q (q (w 0x1c243f4410782ea 0x1342085c7dd0fc2 0x172c40d410d8b1a 0x5de1e487c8828b) (w 0xe440c4867f09e5 0x249433b823308fa 0x1a7c38384d110f2 0x4e6046813882f3)) (q (w 0x42c34f80c5124a 0x62638489fe8217 0x5e20cdc4990b09 0x129a102c7dd0fca) (w 0x6b42c4823383de 0x222a11fc2b51622 0xa0c2414247930a 0x19cc32e880a859b))))) (q (q (q (q (w 0x39f42a042d79012 0x8cc588431d8ffa 0x11cc27443238b12 0x17dc1b8432d82ae) (w 0xd1e115873c8663 0xd5e1c684810999 0x17dc1b3c53d0a9d 0x1bea1b6c35704f2)) (q (w 0x202c3af80dd090a 0xacc1f2840c86ef 0x192a1bdc0c30eba 0x124c24888f101ba) (w 0xe5e260844f08e2 0x153a1dfc3710a9d 0xd5c25c84f50856 0xd1472e8a3c878b))) (q (q (w 0x6b418182fd01ca 0x137c2b142fd875a 0x14bc2b5852507a3 0x21821f2c1a90f9a) (w 0x29c443b440393b2 0x3574601440790d2 0x924425440f90c2 0xfc02780e510da)) (q (w 0x107e20788768493 0x17dc274852305f5 0x1cba0abc2c102ae 0xa442bc42fb8ace) (w 0x17dc36a86eb07c2 0x1a7c4bd82af0562 0x63c0c281228523 0x138420680390522)))) (q (q (q (w 0x13542858220830b 0x13a436942218a9a 0x271c1948beb0856 0x12194c8c109a2) (w 0x139c077420d841a 0x111e20c8b54886b 0x25b436380fd1271 0x13bc2e240fd809e)) (q (w 0x108c49c447389e2 0x3aac22583ad0156 0xf4c436447d8932 0xd2c2c54481912e) (w 0x16840d2832c8907 0x14540c541a591de 0x258414983f6865b 0x10f446a4293855a))) (q (q (w 0xdc41da888e87ef 0x1be432884d10832 0xb6c2a34371867a 0x2e8216dc3cb0afa) (w 0x22621dac5b30382 0xe941a9443d9172 0x38c39d43a589ae 0x296442544a19012)) (q (w 0xe7c22083528983 0x13ac282439f874a 0xae449943a589da 0xf4c3fb42b98406) (w 0x1282262c8030ff6 0x1144e044a182ea 0x1fec18e880a808b 0x1160228cca863b))))))) (q (q (q (q (q (q (w 0x1336348863f0965 0x135e42589290d8d 0x5e226cce291561 0x137618a81798de6) (w 0xafc3d5866d0b8d 0xafe19e86f9090a 0x13d64518d7d140d 0x4fa282ca650eed)) (q (w 0x1cec38b87f71c52 0x38c27f88c8827f 0x10a413b40e38456 0x2294035886c8457) (w 0x4404c406b9012 0xf940fe89328133 0x21402f4277857a 0x2160088b3280bf))) (q (q (w 0x1c9a15ec0651cf9 0x1c431443e580ca 0x49e0728295024e 0x17c416381ef03a1) (w 0x15d44718257013e 0x1974371863f0a1e 0x200c0ba85891192 0xa5613a87830ffe)) (q (w 0x3240d5c1270355 0x5d44718257017a 0x7440f885890c7e 0x7c40d544ff84ea) (w 0x74412980bd0192 0x6ae2c4863f04ae 0x111e05384a3088d 0xd1a252c4a504a5)))) (q (q (q (w 0xcec06543478b32 0x1304071451b8532 0x1a3c2c4863f0e82 0xab449e40e380c6) (w 0x13ac2ac452588e2 0x19438b44eb89e2 0x218415f80f28a5f 0x11dc17986f28a7b)) (q (w 0xbce19e86f90ca2 0x26b40648005077d 0x132c401400586ae 0x132e4e68552877f) (w 0x152a2a2c6a91391 0x191414e82e303c6 0x13ac0a3812901ca 0x25ec05e80c71876))) (q (q (w 0x162434f868b0c7e 0x1b5a2a5c2090132 0x196c31f860104ba 0x5cc12c425d856a) (w 0x106c298454f8192 0x2c4420686f90842 0xad419e86f30a92 0x1b8c31f84a48a63)) (q (w 0x38443d44a58b12 0x4c6098873a81c3 0x12ae3a784ab0ee5 0x154e3f982090975) (w 0x131c30b820b156d 0x285416f8c3a8ab3 0xb7e104893302ea 0x6b455e8b850aed))))) (q (q (q (q (w 0x6b416f843c8acf 0x52410c443d8412 0xcae195819c8aef 0x90e3bb82b30485) (w 0x87a063c0c7093d 0x15942ff83ad061e 0x7bc4d381fd03fe 0x1804464809905c6)) (q (w 0x31c34541ff8b12 0x1d52063c51d0bea 0x2a72187c72f027a 0xf6e24886e507b6) (w 0xc4461d81751035 0x162431f87f30496 0xbd44074565802e 0x1636409881d0af3))) (q (q (w 0x139c40d81750949 0x1cf42cfc433094b 0x92c40a85650622 0x1d822b2c0171042) (w 0x95461d851b0002 0x18fc40b87870496 0x10d42c640018b12 0x208440d84b30196)) (q (w 0x439e85890c7e 0x5c2b2824b0622 0x12f2000c7f3103a 0x1ffc40182cb02ea) (w 0x2ca414e44bd8f06 0x95461d80bd03be 0x9d420685b7097a 0x7c40f785890c7e)))) (q (q (q (w 0x44400080170d32 0x131c1948a74897b 0x17dc28680210a46 0x2a54545809f0402) (w 0x1ffc4028a010ebe 0x30ec12b88e30f06 0x1034125896102ea 0x1ad42c4863f04ea)) (q (w 0x7bc33a86c50d3e 0x1d7a194c69903e2 0x55e3c187ff02ae 0x16dc25e832907d5) (w 0x5c19e865104ea 0xaf408643298002 0x176215ec7fd0e2e 0x1ca438d871f078e))) (q (q (w 0x92c03280ef021e 0x108c08643c7802e 0x26744d6849e897b 0x21dc628883f17ca) (w 0x32c25e879b10e2 0x1a6412584e7078e 0x1b142c4863f0c5a 0xaf415782ad0cea)) (q (w 0x103400b89cd0652 0x267215ec00104ea 0x8bc5f283c7893e 0x55c203809f0296) (w 0xeb412b88e309da 0x275c0ba84a903a6 0x1a7c2738961086a 0x18c354869b081a)))))) (q (q (q (q (q (w 0x7bc2c4863f0c5a 0x106400b869903e2 0x32c086842f0856 0x194415e83eb097a) (w 0x92c0008275067a 0xabc2a841578652 0x127c4cc807917ca 0x19406589ad1096)) (q (w 0x92c6b787b11116 0x1cb40f881ef112e 0x35bc4ce824303e6 0x2024000824b013a) (w 0x5c70f887b113a 0x18fc316833d0ca2 0x55e0ab85890c02 0x2f94103824d078d))) (q (q (w 0x1624316852d1266 0x28041df422f84da 0xaf604c854b0487 0x17c426381ef12e5) (w 0x95c118809f0192 0x5d4371850f11c6 0x1ff44018e7d0b46 0x1bbc13a87830ffe)) (q (w 0x27e2c4863f067a 0x91c27f81ff1089 0x74419e86ef0132 0x7fe499814b04ea) (w 0x108c43884ff10e9 0xca65a3809903fe 0x7403b816f018d 0x25cc3d2887f108a)))) (q (q (q (w 0xac41578a1511ba 0x9d404c832905c6 0x2d1c0d685890c5a 0xb8c50a8960803b) (w 0xaf400e809e818f 0x18c34f868f0d6a 0x55c5a380990022 0x760008275002e)) (q (w 0x24cc66581fd07a1 0x175c2e982ad0a56 0x55c00e80e0813f 0xce4065401d8002) (w 0x200c39d87170966 0x38600e80170496 0x38c03c80770a39 0xce431488e30196))) (q (q (w 0x1db438781ad02ea 0x2874223877312c2 0x9d420689cd01c2 0x162431f833d0ca2) (w 0x7434c81f103de 0x38600080170496 0xa8404b834103a9 0x1cb40388dd10752)) (q (w 0x35bc0f681f3133a 0x18b44048001013a 0x7400b889d0b12 0x200a04ec0e10496) (w 0x26400b80e18942 0x38e2c4863f013a 0x1064371856b015d 0x9d42518701014e))))) (q (q (q (q (w 0x5d42348126815f 0x31c49989891cda 0x5c07180af0956 0x413a809d10aa) (w 0x18fc316833d0ca2 0x4c2057c01d0b12 0x31e0ce84a31ba2 0x128c5308bfd013d)) (q (w 0x22741f18567074e 0x31c33a80af0d8a 0x5c00e809d0022 0x66c27a40018002) (w 0x27610082ca803b 0x272057c3550a25 0xe412981c303e2 0x2762c4863f081a))) (q (q (w 0x38e0d381ef11a1 0xe404e82c10669 0x16dc50082d9081a 0x5d43ff87830b26) (w 0x38c34f897b0d6a 0x200c00085890c5a 0x1ada04ec8050fe6 0x228c27a85c315a2)) (q (w 0x92c273809d0afa 0xb6c15d41278002 0x1ff4093801682af 0x6b40ba8044824f) (w 0x1e1c40e881b1426 0x13ac33a86c50d6a 0x11634f897b0412 0xa4c62282ff06b1)))) (q (q (q (w 0xa7429b8867024a 0x1dc415781df17de 0x5d40b980bd0e4e 0x28742068039028e) (w 0x194461d8255139a 0x13ac2c4863f067a 0x11434f897b0412 0x16dc0008127002e)) (q (w 0x18b416f874e824b 0x51e13985890c7e 0x494139816f8e9a 0x5c09385b7008a) (w 0x237c29f88fa824b 0x228c27a823d0476 0x412584e7024a 0x205454b809e824b))) (q (q (w 0x49e33a86c5103a 0x258204ec09d002d 0x5d42068727169e 0x30ec00b804512f2) (w 0xcf432881250b6e 0x5ce04e85890c7e 0x6a453a81c9052d 0xf840c386e70c2e)) (q (w 0xcbc40d8a13046e 0x16243008787103a 0x1a7c4bd84eb0d6a 0x66e21d8954830f) (w 0x61c139816f002d 0x16dc04e820902e6 0x13d204ec0010b26 0x27445888a30d6e))))))))) (q (q (q (q (q (q (q (q (w 0x494000824b09ce 0x1a2a092c69d013b 0x494104824b0bd6 0x5a0b7c09d0132) (w 0x5bc0c382e11266 0x164c2db81250412 0x49604e8b470002 0x154c063854b002d)) (q (w 0x2154008869f12f6 0xdba0b7c09d024a 0x2c2412c801703c6 0xb844e1829701ca) (w 0x31c104816f05ca 0x18fc300897b0aa6 0x92c2c4869f0c5a 0x27409288550022))) (q (q (w 0x1adc07589f6818f 0x13d42e183e90476 0x31c2be8a071146 0x44000824b09ce) (w 0x2d941974001813a 0x14bc1bb409d9042 0xb5c3fe86b11cfa 0x412587f31012)) (q (w 0x82421e809c818f 0x92c1228017018e 0x18fc316833d0ca2 0xcd2063c0010b12) (w 0x194417580390586 0x3ae34f86b5067a 0x3ac13682711b19 0x200c405817501c6)))) (q (q (q (w 0x1ffc40287f31402 0x1ad42c4862d0f06 0x332a075c0010d3e 0x284c02289330b7e) (w 0x19d4362881d065e 0x51c12e40458412 0x11421e889f1126 0x164c00b80eb024b)) (q (w 0x1624316863f018e 0x51e34e80c78002 0x51c00b843d0089 0x42c4862d0c7e) (w 0x372063c0c7168e 0x67c20c871706fa 0x202c07582950d62 0xcf432880c70fe6))) (q (q (w 0x18b409280170002 0x5c00085890c7e 0x1a7c35a8242818f 0x3ae0638099002e) (w 0x23b41a789ad09ed 0x224c12e82b502ea 0x153c21e87a9113e 0x3ac104804509d6)) (q (w 0x25ec00b80c70132 0x1a7c316863f0c02 0x147a022c0010b12 0x7c42e640c78716) (w 0xe412982570586 0x18fc19e865105d6 0x38c53680eb8b12 0x200c405801702ea))))) (q (q (q (q (w 0x1e0c3ff88050fe6 0x42c4862d008a 0x2c2c03c82f6824b 0x26b440789991bee) (w 0x92c07782770196 0x18fc19e86f909ce 0x19d4362869f0d6a 0x314c0ba862d142a)) (q (w 0x18a441185890c02 0x206c092881d035a 0x51e02280170002 0x20740a385791025) (w 0x25a0a3c017024a 0x374440983531a1a 0x203c6d682f50752 0x5244c4416f80e2))) (q (q (w 0x12cc3aa417381ba 0x162431f8899114a 0x3bc06580170002 0x61e125804509ce) (w 0x67648480f70ea5 0xcf43288147030e 0x9d429d4187824a 0x226445281750c52)) (q (w 0x6b40a385890c7e 0x419e8651048a 0x6a600b81250496 0x21b403285310195) (w 0x21ec3d88c0b02be 0xad423989091442 0x194412581870352 0x1624300833d0df2)))) (q (q (q (w 0x51c00b81250002 0x14744768252830f 0x21344cc8079093e 0x92c07780cb135a) (w 0x1ed431f804509ce 0x7c40718175111e 0x18b4092889f142a 0x226431481470b12)) (q (w 0x6a600b80011b82 0x147c24f86cf17d5 0x32c42689ad1316 0x21bc2d3877900ca) (w 0x18a40f9872f0352 0x226450a817501c6 0x92c44f87b51b82 0x1b142c4863f0c5a))) (q (q (w 0x5c09280010cea 0x2a41b841c3828e 0x5d41ab8999000a 0x21dc44988470bee) (w 0x162431f86a30f52 0xad423980630d1e 0x2c440f881ef0df2 0xcf432885e504da)) (q (w 0x15ac05485c6800b 0x17dc1178563107e 0x24cc0a581fd049e 0x92c07780cb000a) (w 0x18c34786a309ce 0xad42398045030e 0x2c440f881ef0df2 0x70c2f2826d002e)))))) (q (q (q (q (q (w 0x494000833d0ca2 0xbcc3a34005828e 0x267430680410a7a 0x52c103824d17ca) (w 0x18b43a789891266 0x1be415a84730b12 0x9b41358b1101ee 0x10619e86510bca)) (q (w 0x2a643b82f310d1 0x3be41f82f31079 0x61c0e180050081 0x160a38017024a) (w 0x81c5f2849f1099 0x18a40cf88e3055e 0x22644528a1502ea 0x6740d687b5111e))) (q (q (w 0xcf4328824b048a 0x42c4863f0c5a 0x1060a38017024a 0x76c43785a70ef1) (w 0x4940008dc10352 0x1040028147002e 0x8bc0ed8de0830f 0x1d3c4c489330296)) (q (w 0x11cc07b85e5084e 0x140208187056a 0x19440928017028e 0x264a002c33d0df2) (w 0x2c2c03c818f04ee 0x26b440789991bee 0x28540ba8c530c52 0x206c4118017035a)))) (q (q (q (w 0xcf437c80450fe6 0x1624300863f0c5a 0x19d4362869f0d6a 0x145a380990002) (w 0x1e634e80048083 0x3de04c81750355 0x5d417182e50355 0x2644478899142a)) (q (w 0x15ec4d480f2824b 0x21d40b5813b008e 0x2f9407b861b0c1a 0x2624172814b040e) (w 0x11cc4f288b918a6 0x5c0d68125056a 0x1145a3804100f2 0x1804316833d0df2))) (q (q (w 0x10600280010b12 0x1fdc19580c70ff5 0x11e04c88051006 0x285431481ed02dd) (w 0x1fcc40e881b035a 0x5c02085890c5a 0x162431f80e080f3 0x31e00b80050132)) (q (w 0x227c44e82b509fd 0x11cc0d540e19106 0x49450a82b505ca 0x38604c817501c2) (w 0x1c9c1d48caf03fd 0x225c4f282b503e6 0x1be407088931132 0x1a3c2c4862d067a))))) (q (q (q (q (w 0x403c80c700c6 0x5c0208005008a 0x76c2138172808b 0x1e600087f3103a) (w 0x3da063c1db0955 0x27942398e6d05ca 0x11c06381251312 0x19440ed842701ba)) (q (w 0x1624316833d0df2 0x5c02280790002 0x32fa000c0050082 0x163ba83c1014a) (w 0x106394813d0e9d 0x1da2022c3c908d5 0x5b425f4079859a 0x1e746ce876a814b))) (q (q (w 0x44c22640c78efa 0x287423c80ed04fe 0x1aa430882b31466 0x38619e865100c6) (w 0x1ec44368a670eee 0x3ce027803f1116 0x1c3a07bc8f30939 0x194414182cd139a)) (q (w 0x2dc3a34113867a 0x31e408e40b78ada 0x2a444f412597ea 0x4ee15a83228153) (w 0x29520a3c1f313cd 0xc0c23683cd00ae 0x29cc3fb416b83b2 0x5ce24f84f282df)))) (q (q (q (w 0x61e3b582cd0e8d 0x6763ec837b0fad 0x67e42582ed0e81 0x2b020d4c5bb0eed) (w 0x294a0d5c83d0982 0x6ac18a84811ce2 0xf4c3c841c38706 0x40ce41c98f32)) (q (w 0x25e1a08096833b 0x3aa20cac1950519 0x78e4a6891f1c96 0x197c236805700fd) (w 0x7fe24980fb0bde 0x105c044803110b5 0x3612103c0d701a2 0x82644e874f0506))) (q (q (w 0x8be6818d9d1d51 0x19441358b890411 0x74619e858903a2 0xadc063c141018d) (w 0x88c03381111a06 0x40e2877d1c96 0x23458689de8283 0x10fc1838090811b)) (q (w 0x2462d785b10686 0x15f41838cb30079 0x290402680910afe 0xe7c58c8cd100f6) (w 0x86a01ece4b0812 0x232026c57f0b52 0x290409680e5017a 0x10e439e408d80f6))))))) (q (q (q (q (q (q (w 0x14245f740918302 0x2c445df82b50c96 0x86e2fb85228413 0x200a11bc10f06d5) (w 0xdb211dc7f719f2 0x90e58885e503de 0x1b32122c35706cd 0x7943a3424d9612)) (q (w 0x205443d81e590fa 0x194435189c90ffa 0x284212ac33d049f 0x22744238729072a) (w 0x97613d81c684b3 0x31143ae8a1d1466 0x9941b083450fc2 0x1fac6b08ccb0a52))) (q (q (w 0x12e410487f1141e 0x194435186f90d92 0x1fa43f7833d0e0e 0x1dfc3f287e30fba) (w 0x82600087d90fae 0x1d4c45280ad0485 0x222c41087b11096 0x221c09742719012)) (q (w 0x1dcc166874e84ef 0x38a4086427f900a 0x392c027429391fa 0xd240e387bc852b) (w 0x2b440385290522 0x227470f84e114ea 0x1ec442588970ea6 0xa54404888b1042)))) (q (q (q (w 0x1b2419e86510b6e 0xa54138429d8e0e 0x194403186a9053a 0x9742da4271867a) (w 0x16dc622876b07d6 0x97640a879b0ffa 0xc945f783df09d1 0x2c4415a85c70aae)) (q (w 0x97443e82b90ada 0x6b429483450692 0x21d435988771996 0x1e6c40a883f10f6) (w 0x1bbc32887fd10e2 0x1b24461833d0df2 0x97634f897b0e0e 0x36b440e80a51339))) (q (q (w 0x25bc3b940a58fe6 0x25bc3b242958e52 0x2d5c14b429d8e36 0x156c38782b3143a) (w 0x194414a81ad053a 0x1624300862d067a 0x3114052813f052f 0x13c00380d306b2)) (q (w 0x97413885890c5a 0x2082052c6e50412 0x6c410642b18c9e 0x284c04e881d078a) (w 0x1e1c40b880f1046 0x27638386c90fe6 0x4fc14b80fb04ed 0x2400a80d3013a))))) (q (q (q (q (w 0x9c4158804f014a 0x1624354862d04ba 0x27600b820900c6 0x2ac02782491139) (w 0x392c031869b040e 0x243c43b40a58412 0x1ff441f88610d66 0x1c6a09fc7070d92)) (q (w 0x2c6a0d8c7410286 0x284407881b10312 0x4fc05282b10846 0x81c05585890c5a) (w 0x27600b8209013a 0xef2052c4e917dd 0x266a09fc719072a 0x6260b78de11156))) (q (q (w 0x86207bc07501ed 0xadc07481490672 0x12c6e884710fe6 0x52600083a909b6) (w 0x1dd2104ce4b045d 0xce4055827f076e 0x202a106cdd108e2 0x1fec10680dd0c96)) (q (w 0x5246e884710fee 0x10dc1068078845f 0x5241d480170312 0xcf432886f9045e) (w 0x103432582f880f3 0x1be4238807901ba 0x78c0a4833d0412 0xea426d804b1ba2)))) (q (q (q (w 0x2aa03cc09d0002 0x1ddc1d5806b0672 0x1e4404886d0742 0x1be4300869b0412) (w 0x11c419e858900c6 0xea426d804b03c6 0x1ae04e8dd10002 0x24e203cc6e51539)) (q (w 0xf6c1d680ab0852 0x2084407881b00f2 0x267440e41498e7a 0x1fcc06b885b02da) (w 0x5f40dd81fa841b 0x20d428585010a9a 0x16741c5827d1436 0x10a462f8711017a))) (q (q (w 0x834055859901fe 0x1cf43c3881b016a 0x1624316833d0dde 0x203c03a87070cee) (w 0x14ac410856d0e32 0x15b424484870b8a 0x52441180e901ba 0xe5c22f8761002e)) (q (w 0xcf403186f90d1e 0x2740ce806b1042 0xab40d689a2816b 0xbb4542873b0e1a) (w 0xf6c3e880ab07da 0x1b94248807904fe 0x1ac05a81b108be 0xcf43288017013a)))))) (q (q (q (q (q (w 0x14b4141836880f3 0x1ac03c80dd081a 0x27400b845f016a 0x117c0f981a880f3) (w 0x1e4404872d002e 0x1e604e806b016a 0x1c2205acb8703a5 0x204c40d873d0852)) (q (w 0x23f44bc40e9901e 0x194426540ff8e2e 0x31043864149867a 0x19440a482830eaa) (w 0x29e45294149867a 0x29c1c5841911d6 0x6c407f81490e02 0xcf4328806b01d2))) (q (q (w 0x81c05580630d1e 0x1e400b809d033a 0x201403a84828353 0x1fdc38b87fb1006) (w 0x6b42ad870c8363 0xa7414a81138226 0x2ac0d480f10362 0x67400b806b040e)) (q (w 0x1e42c4862d013a 0x1c7c2d3870e80f3 0x2762c4862d0ab6 0x1ac2c4862d0561) (w 0x1df2035c01700f2 0x40e282b708be 0x26441080e900f3 0x31c11140e980d6)))) (q (q (q (w 0x236a063c1110cbe 0x1df41118e4b1b3a 0x1ac0e28d03033b 0x1b8a0d4c0e90002) (w 0x56c0ac815d11a6 0x367402d84191286 0x7146818dd106fa 0x5660d4800100d6)) (q (w 0xe0c52983151ce1 0x56403f41ab8356 0x2f4094812d00a6 0x117c031868f0356) (w 0x1ac00880990352 0x2374171898880a7 0x14c03e81310082 0x4b4094807101ca))) (q (q (w 0x1a3c31681ab017a 0x4404c80630b12 0x1ac0d4845f01d2 0x392c7584053802e) (w 0x14c3a9813d0e5a 0x1ac0e28d0301d2 0x19c03540538002 0x247c485407f80a6)) (q (w 0x37465986fb129a 0xea4238805b1cc6 0x40e280111ba2 0x1fc029806b0122) (w 0x714725809080b7 0x16c1f1407f8002 0x14e035805300fe 0x205439e83850e31))))) (q (q (q (q (w 0x2d743a6405b901e 0x1d32035c7410e1a 0x3a63a0874507a6 0x4e6031868f0271) (w 0x14a41b081c70a59 0x1fac6b08ccb0522 0x2b44038243141e 0x194435186c90e72)) (q (w 0x5042c9833d0e0e 0x1f943bf87d70fb2 0x1f7402981db0fc6 0x20d209ec0170002) (w 0x172a0accd0301ae 0x1e4439a866b084a 0xd8c1d8848a8353 0x2b0420283991882))) (q (q (w 0x46c38d84d110f2 0x1a3c32887f71082 0xcf4351805b00c6 0x4dc2c741ab8156) (w 0xe54177806a8377 0x36740d581bb00ea 0xcf435181110352 0x1ae05587070cee)) (q (w 0x172c6ce80f7026d 0x205441f88750f3a 0x340c41a80bd00d6 0x76c0a081590156) (w 0x1ae00b813d00a6 0x30423a80430349 0x2b440381f30732 0x6ac41e84d110f2)))) (q (q (q (w 0x1e3c08d87410e36 0x162431686510fee 0x2ac19e86a300b6 0x10e34f897b10a6) (w 0x1c9c09b87090e3d 0x30403a81468183 0x4dc021883e826f 0x162405586a300b6)) (q (w 0x39407d8207067a 0x12fc443816d025e 0x1ac00a80d31c96 0x50400b813d1a06) (w 0x10e029811103b6 0x202035c5770fe5 0x2014384831501be 0x1fec40184c50e76))) (q (q (w 0x206031868f0e2e 0x155a06fc1850ee5 0x1fc450787eb05fa 0x16cc15f856b0a2a) (w 0x1dfc07087e10b62 0x1c1c364804b0fca 0x1034135869f12f6 0x1f5c021875d0566)) (q (w 0x1f6400b81c500a6 0x372c3f141118002 0x14b40f987150222 0x714025875d0566) (w 0x10c00087d90fae 0x38441e4111802e 0x1fdc41f878f0eca 0x2bc41208228827b)))))))) (q (q (q (q (q (q (w 0x165a0a3ca3b0b62 0x344106885b0702 0x255a0acc80f01ae 0x25640c2c46f1572) (w 0x166431d816d097e 0x4641cd834502b2 0x16243168573103a 0x239a08cc7070d92)) (q (w 0x28042ae4087810e 0x9ac13181fd0c8a 0x21c4b380dd081a 0x10541d6846105aa) (w 0x23840188a0d01ca 0x344443883510b6 0x25ec088804301ae 0x71a018c0530d3e))) (q (q (w 0x24cc4b583610406 0x5bc51984e11996 0x21143b288ab108e 0x1b243fb883f0f1e) (w 0x77c4b540878e0e 0x61413583450072 0x12fc5e481031b2a 0x2a2c281816d0a16)) (q (w 0x200c5008805062a 0x40e05587071186 0x5666ca86491c49 0x28743b680df0ee1) (w 0x1c1c364833d0ca2 0x1dc441855481bf 0x162c44d83bb07be 0x17da03bc3151272)))) (q (q (q (w 0x24cc0f881ef0406 0x1dc444985230a5a 0x2ecc03b887f12c2 0xd8c1c88467068a) (w 0x19dc268887908e2 0x230c04180630d1e 0x1de20c80ab0e0e 0x61643a86b31bf1)) (q (w 0x51c0ac816d00ee 0x20c08180df04d6 0x230c2c985b7010e 0x1de05581190e0e) (w 0x20fc3b287ab1099 0x22641b68874810f 0x7f42e5874d09d6 0x9ac1338261017a))) (q (q (w 0x227c67e889a8207 0xc5454141599132 0x1eac0c241a58ee2 0x40c0b68159034a) (w 0x51c20c80870106 0x10340f881ef04d6 0x2ac03b80dd0a5a 0x230c19e86a30062)) (q (w 0x46434f897b0e0e 0x14c02180170222 0x106405e81388063 0xfaa03bc14704ce) (w 0x9ac06f8ab11c3a 0x20c19e86510b26 0x1a7c4bd8853027a 0x40e05587071186))))) (q (q (q (q (w 0xacc13181fd1605 0x2ac409c81a5017a 0x51c03b841902da 0x3720acc5890c02) (w 0x9ac081840d0b6e 0x214c055813d02b2 0x25ec08c8031040e 0x14c00b80430d3e)) (q (w 0x109c02940318222 0x6243fb41038062 0x374414b80808233 0x110409c81d5017a) (w 0x1ac05580310832 0x40c08c8111040e 0x4f60298043002e 0xa8413580df0101))) (q (q (w 0x464041813d028e 0x230c01885930b6e 0x81c03580ab0e0e 0x10c00b81030222) (w 0x392c14b403180a6 0x16bc28586210476 0x98c0fe81170ad6 0x10640b68139017a)) (q (w 0x1034135814700ee 0x2ac035803101ba 0x1c1c4618103040e 0x44402980170086) (w 0x4cc04686a08063 0x1ac07481811642 0x18c41a868f017a 0x504213878900fe)))) (q (q (q (w 0x44401880110132 0x11f2018c04300a6 0x43ee80fb00da 0x644cb40438062) (w 0x156c15781e90116 0x1d40f981f5072a 0x1fbc3f287151442 0x18b419e86070ca2)) (q (w 0x127c1c440198b12 0x87c1c383b908a2 0x2ac49883150d8e 0x1a3c25c801900ca) (w 0x1c1c03186a30cee 0x1f5c3ec87e1067a 0x1fbc3ee87e50efe 0x81200cc0010fc6))) (q (q (w 0x2ac49887f1062a 0x6422780510086 0x1f8c00b87dd0062 0x86a00cc0010fde) (w 0x13440f881ef04f6 0x10e1598a33081a 0x14449888790722 0x5c3ee87e50efe)) (q (w 0x643ae87ef0fc6 0xc400087d70fb2 0x1f6407087e080a3 0x43f2877f0fae) (w 0x1f8c00c875d00a2 0x1f643f4837b0002 0x101200cc0010fae 0x2ac031868f1612)))))) (q (q (w 0x3aac22583ad19aa 0x14607d80310932 0x1ff2029c0d70619 0x16a035c87b03ca) (w 0x934055405b856e 0x1ac01880fb00a6 0xcf432886a300b6 0xc40298cd50156)) (w 0x146028801901f6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,136897050124345),(2,470969739487984211891736693267150813102152),(5,98967590600839),(7,98967590600843),(8,1761313),(9,657604719695413264),(11,46),(12,136351925583904),(13,16979959863),(14,626472923849588141666990268530),(15,517972787932028935),(17,9150593914710593634336),(18,103367622153040725921095702),(22,6899911046515666509959),(23,896319142465953906),(24,1523827),(25,9150593985088197378198),(26,5755794021998475567151),(28,35737886392352),(29,1121499123834839191),(30,9187491959790866931826),(31,1116993323237687393),(32,79171951271969),(33,164713282907293158528873961167621145755677),(34,990912328840200306),(35,75263934287730813134389281),(36,65894353186206088959238258),(37,119309226369078),(38,9187582054323536928882),(39,100614307520609),(40,9150593987285475368992),(41,986406528176308338),(44,8080520683831348519046),(47,91277847348960285098778641),(48,309515236545796537423426199578),(49,428),(50,123159732002961),(51,15033663521),(52,1139513522344231051),(57,11437274089914821189654),(60,986390583512137761),(65,196818420490275),(66,100065894088737),(67,9298167905233958191136),(68,8043748772530420236403),(71,544983388365463574),(72,10470162465),(74,968390482211733654),(75,8006823787225169404046),(76,704545),(78,539789010548408883730832547882),(79,896345062003707906889892716591),(82,2028448957264014182868043046445090),(83,139103322177693),(84,623997043697225857234408792096),(85,14362820694),(86,292759817054060569),(87,297137347420929252496962289698),(89,8338910223695779127410),(90,6862891423487511502880),(91,4543789627338184810711578602602528),(92,1139534413333717165),(93,472926894779105337),(96,67707889327416945247117328),(97,123707273224246),(99,8265127719661734469665),(101,14362787926),(103,292764214899187734),(104,14429905043),(108,972895730502393991),(110,138550948626493),(113,91277847448042775972798509),(115,64985334342549956213530671),(116,12618554794363857338390),(117,1393951760284148341838979008668914484353712160),(119,616561847453361205109649268768),(120,981902376175140911),(121,614084152694829480298427146272),(122,9335038892432046751883),(123,554653357963557125639081680913),(126,32156849746829733139655240955091339490982974054432),(127,792356585406296832448586440736),(131,7261870192064704909931283600498710),(133,8043600134497370824729),(134,76469022639588679740751904),(135,121510666362994),(137,50181521253342049130896765882760290336),(138,698121170335785047),(139,981848498159411250),(140,981886983817773103),(141,123159664336974),(142,1139547609688113266),(143,76473745506026091659526317),(144,9298140851200600834080),(145,517972787999858726),(146,76473745551076383328977010),(147,5132053812167096035252800449798176),(152,102264245534753),(154,981902926334189683),(155,4828416264707816008527709340256156545863508000),(156,981847946591658006),(157,2535583481010959702533463003709472),(159,5313207282114878767136),(160,15033909281),(161,4464404825654161514513),(162,396364601266536470),(164,76167639842986159356895264),(166,123159664443481),(167,91819019944070),(168,94018043199622),(169,98416089710726),(170,76171477031510404481728626),(171,139104932782194),(173,95117554827398),(174,99515601338502),(175,9298276029017134923869),(177,856729468851422489244722987090),(178,1121499123834855559),(179,995415378645115026),(180,819734300240240682),(181,626463856500027076338846318646),(183,102259816259627),(184,856698638069803994117000847386),(185,2028448958170856153054052209541135),(187,1121520566727778418),(188,2535583481012140424776713698328608),(189,12550840434),(191,11275657350),(192,85771571175457),(193,9150233644881339097135),(195,96722330413143424621879355),(197,76473745614130626738913456),(202,9335070416529591165042),(203,1103501769634365555),(204,56079455559735),(205,1139547610023649464),(206,8264965590075149131809),(207,76473708666525607250108448),(208,1139547610023633080),(212,5387070839945555533846),(216,8043618164838731563055),(218,986405977682436211),(219,11544125578),(220,47834259308566),(223,614085967374930066595136536608),(224,1121515068632694968),(225,103372308144013728604151830),(226,12214255649),(228,6937123870436884031633703570169878),(231,85770027606044),(232,623996739952448863500774015023),(234,139103322218696),(235,264946674421302480245042307089),(236,139103053766856),(237,16711950493),(238,139103322185937),(241,136354140184721),(251,123709622509772),(255,123709756252304),(260,136351724052625),(263,111829881547431942942285874),(264,282280554095039643588122443794),(265,11544125594),(266,5756032738067560767504),(267,1121516166265086066),(268,981902374228983834),(270,102816619585650),(271,1540279456911474758),(272,931002244467988969293790257268),(274,139102986281117),(275,819754100241612915),(277,544998782669348889),(278,52174511276858908223245567086349860904),(281,589388003034407264476092094394349966934048),(282,4612122915974116999197),(283,1013429777423065202),(287,2535583483127871185968570741153824),(290,1010265462141132823406800273433),(291,206724829847640),(295,1020138763848383054890604298272),(296,2332724719933924086383570313297926),(298,76171477229708373725937696),(300,9150233637186905497632),(301,842273745968218226),(306,109412029908202684592807978),(311,1504317179809054734),(319,11806753962474831953985),(320,15101231313),(322,15101255704),(326,9335070416529591173234),(329,626472620141952310413330169888),(330,5756032727622200287279),(332,15101255837),(333,777502513860601809037712285722),(335,136904298930380),(336,139103322177681),(338,98410317701146),(344,11142950415492403101743),(347,100615851221056),(351,75262421235833074935398429),(354,1121499123901980838),(359,9335151504415446753448),(371,1134992874514653248),(372,67706560945637868213493782),(373,1441187618913452064),(374,76472675203001115532853273),(376,1121499123834781831),(377,75260244393928289509924896),(378,3948013102774939508783),(381,76170222490771708267061280),(386,986406530055766216),(388,123709823844564),(389,842273747646120104),(390,986406526230118514),(391,1134986279256596513),(392,16644489273),(393,124252666609747),(395,1017933926738837618),(396,2332742054721878788405404268511246),(397,9335151500564874297500),(398,7140032177226853760242391315857440),(406,76473745564588281521840304),(408,2028481147634597968364542093492258),(409,104580126996799920915529754),(411,3800385093794521276433),(412,139103322169489),(413,100061397123095),(414,413),(415,98968060436625),(419,12618536783263883067447),(422,76471457997162163891142791),(424,103366643826860),(425,123709890977992),(427,12987070831176561827872),(430,968376736503873600),(431,1139534415481356442),(434,8265123215508995792923),(437,1013430876934692978),(438,3925101312742167678799194081404364583195639833),(441,14228791441),(442,1116992771199787031),(447,7890714018136336801458600781561871),(461,13356424557313581908010),(463,136904298946705),(466,196819494412326),(467,16980386008),(469,12765664863547799822362),(471,1121520016770654408),(473,76473745564587181741637746),(474,1121515068901130424),(481,963813755933163534),(485,120410953375858),(487,8338914727844826472562),(490,842273745229897842),(491,1121520016703488200),(492,98967590600871),(493,9335169517714377728115),(494,282280555386464868729455443995),(497,136349911810081),(498,1008924524567904272),(501,96722330548270654896406560),(503,14832820437),(504,9150593988386933588118),(505,4612167953620597448730),(506,76473745587108476802629746),(507,1135044009725075571),(508,76472860111864444965453939),(509,102816619323506),(511,1121520017106198728),(512,1139534414541709485),(513,1008926169741623322),(518,35738154893344),(519,856722215074679958388804870170),(521,12323406943609860775950),(523,8043748798918967836787),(526,1139547059932209267),(527,104580348519858392619737114),(531,16711950555),(545,292766964282294289),(546,12322906976431257542670),(550,1585320401323098144),(553,84672462856327),(554,139104932864145),(555,1558296054712647754),(556,136904298856652),(557,1558296054712582170),(558,9335043393282626437235),(559,15101288605),(561,76473745578097979281449074),(562,58827899101210),(569,208915598712892),(583,11806208971389616201745),(586,9297983258202884677756),(594,36574212297343293651869743),(595,71946777714161043026866710741162213408),(598,819734300173066256),(599,986407080079573106),(602,563013731606028348),(603,100949106403997718168330257),(604,12987052816778052313120),(605,13651572516919297179698),(606,76469022639588129984938016),(612,83022792745098),(614,103669853607938883508887577),(615,562985690770702365),(616,53332488683552),(617,1139547060267753587),(619,871585959134110333777847369760),(620,614085967375065207020221579296),(622,2535583481918945510485074775760928),(625,1823976541990764550),(626,1134992873239355453),(627,227),(628,1824012830304206920),(634,76473745587089785239273586),(636,36272091640008665385730100),(637,292764765258981393),(640,299613227610234533879222730786),(642,113648177331465971424747548),(648,37783211944481459865616416),(652,626472923849610675058424225906),(655,3948067152569081397327),(656,32342566095827116572925966),(658,1139547602573566013),(659,134702188298408),(662,35738154827808),(665,1139534415481421978),(668,127557107556497),(672,12987070831177367224352),(673,9298276030114432434290),(674,129666592429694692621033504),(675,1121530462131118290),(676,563003285842821152),(684,2268186199260011093222982293004695722995455806136694095878),(685,11142189240628413808657),(687,134704335839346),(688,103908211359776),(692,1135043453861240889),(696,76171477238696330990502002),(697,102258876735531),(701,58830449360938),(702,139104933027954),(704,1396198901304148006),(705,20605366676720917908702815054700265506),(706,1139531664151781490),(707,136129065503743931046655107892832507150342),(708,432),(709,463918595677175822),(712,1135043461982617780),(716,14361878592),(717,1135043457620263026),(718,1693419988130267224),(719,299615947471877654922888863769),(726,123709689618546),(730,292766414593589277),(732,9298280537012527595635),(734,842266599142613106),(739,1711436585662906428),(741,463919145969901590),(743,2312442301262406305528384630046738),(750,963870386151374982),(751,311),(755,968376736503914610),(768,3547451),(778,5387097863744825712655),(784,136904835391622),(788,463901001343385614),(790,3547439),(796,309520072249192106574746091552),(799,3547447),(803,1134992875118633051),(812,50583642456090),(813,3547457),(816,986406529451376754),(821,80273610948710),(823,1099002566443196530),(826,416),(827,3481935),(828,3514703),(830,1139513522344116371),(833,1103499570611110003),(835,3383639),(837,30790016974870),(838,139100771664029),(839,3514711),(841,3383643),(842,842257801975742578),(844,544971292731113504),(845,3514715),(847,420),(850,13651572516919297294386),(852,3514721),(855,80273610948714),(858,3449191),(861,1017928977057505394),(862,136355885326525),(865,29319845682389375690997777),(866,3416427),(867,12987052816778924843040),(868,3481963),(870,66194370657973198062354454),(877,13872496542762007986201),(880,102814740168732),(881,66528238829624),(884,123709756645515),(888,102814740168768),(891,1017933924591100018),(896,139103322112157),(897,76171477238713925323776114),(898,842273746773524594),(899,424),(900,4243215057748501389391),(922,80273610948632),(936,1139534964968824946),(958,15033565217),(960,819735405792378934),(962,837749804301860922),(964,1499283),(968,80273610948686),(971,124259646742642),(976,1116993321895206976),(979,120960977576075),(981,563003285641101341),(982,124259109585010),(985,9003029041347177382002),(990,1441187618913386528),(992,8080637777418975797363),(994,1139547609419292786),(1014,981902930294153331),(1060,1017933926738862194),(1065,1666451723256750181),(1077,9335174021861613166706),(1084,53332220182560),(1092,75263971167721363864731762),(1101,517972787932479526),(1104,63779392733266),(1105,1139547610090455154),(1112,1139547610023698546),(1115,1099002568590942322),(1116,562985691509047338),(1119,8043483056850581782560),(1121,3481959),(1123,1121520016703012999),(1124,66527433523256),(1126,12282183815),(1127,1134992874849968189),(1130,1135044009792184435),(1131,436884901674221593),(1135,1139547610761625714),(1136,118209782169742),(1137,11437526296992653131814),(1138,9298122869238288482336),(1140,118211527385238),(1146,106394770266938567907999776),(1148,963850593868234838),(1150,1116994966531817529),(1152,29319845736440270149992480),(1154,986406527370879090),(1155,100617193595030),(1157,1134987379708313724),(1158,80273610948672),(1161,12766281925968196763674),(1164,14429667475),(1169,9298140883638609731611),(1171,463901001410535438),(1180,12618036865563303231567),(1184,120409073827982),(1186,824241204979908742),(1187,102814740168794),(1188,1139534962821079154),(1190,14698340499),(1192,1121520564311597170),(1193,563013732344275036),(1194,1139547610023657656),(1195,8080637785666051260531),(1197,12618392649933865500751),(1199,118209782366265),(1201,8338910223695174844530),(1203,139104597278925),(1204,1134992875118403645),(1210,1135030266030686301),(1212,11806208971939372072977),(1213,3449203),(1214,986406526230020210),(1215,101716705247376),(1216,37783211921949165929889821),(1217,5050894460773731803735194545209366),(1219,138554371571884),(1220,481918149437284378),(1222,102816283836554),(1223,119852807692343),(1237,14698381499),(1239,9298001285247925452954),(1243,34760565381070958293868591),(1245,1558361475721683018),(1250,76473561110659443088392348),(1253,139104597278781),(1254,292764765259038737),(1255,11476877451),(1256,842273745699651698),(1262,120960977641586),(1263,517964540790104090),(1264,8080637759277235257459),(1267,1072111387911702669827462397966),(1271,120409074057386),(1272,12550643862),(1273,1135026963334570077),(1274,1139513522008572042),(1275,76473745587107379573063794),(1277,76473745587108477003858034),(1278,100617260548230),(1283,1139547610090717298),(1284,1103481976277581939),(1287,100063276458038),(1288,544988887064903712),(1289,7718330432),(1294,11806208973589243494429),(1298,6899902032168378056819),(1301,118207634554944),(1302,990912328974655622),(1304,981902371813064718),(1305,436884901942657053),(1306,111833681743350910123655184),(1309,136903694672041),(1312,10335953035),(1313,14429593735),(1315,7018253511872661397587113556836378),(1316,15100682333),(1317,292766964819165209),(1319,136354543091917),(1320,100617260679225),(1322,968354193495605302),(1323,1794195),(1332,963870386151342219),(1333,972895730435285146),(1335,819714511916679210),(1339,321),(1341,30239724199960),(1344,1139513521673158810),(1353,1558365323341070362),(1356,563003285842837578),(1358,120960977617100),(1359,11806479192865420607517),(1361,120409141239986),(1366,12765709902292852490266),(1367,13208688475137118830639),(1368,67707889516590669651984416),(1369,203417369329699),(1380,94909974836516836721705007),(1388,13624361099),(1390,118761685926023),(1395,118761685926088),(1398,1121520017039089872),(1417,12765845015779298992207),(1424,981870486714064929),(1425,15101239504),(1434,123617277192009961460531234),(1440,11544125583),(1442,12282183827),(1443,15033253921),(1444,3501372181545292233666771310758920959759302696),(1446,981886983818403975),(1450,76472675203001665288863776),(1470,136354476007629),(1477,118761685434451),(1495,972895730300936330),(1513,9335151503315935338707),(1518,1121496924475957398),(1520,9334894759099545763974),(1521,114859759342597481028821024),(1522,117269494144196338226946082),(1527,122105197422654854925770786),(1532,12550643854),(1537,12765664862997775466522),(1538,117659959222411),(1544,12617998490),(1549,6899906535768877908119),(1551,98416425255046),(1566,128107534688406),(1568,96718677547955175890878481),(1571,100615448510550),(1574,101167352037514),(1576,1008906378531954727),(1584,9187577550176570228920),(1585,819734301381173264),(1586,120409141239978),(1607,14429937811),(1608,968374534997622918),(1609,968374534997680271),(1610,118209782104209),(1611,14429905050),(1612,12148105354),(1613,118210855911559),(1624,1135028616763613340),(1625,1135030815786868892),(1629,436899747295928345),(1631,12765628834750780792858),(1637,13355929156955920621615),(1642,136354475982937),(1656,120406858768467),(1658,1134986279256858705),(1662,138546787311687),(1665,12282208403),(1667,100616790794378),(1679,139102986395821),(1690,9150404784419448447030),(1705,100060793004071),(1712,837769589873303595),(1714,67707889381477186628796509),(1724,1819518574713471015),(1735,12617998493),(1742,10537279627),(1750,79169132552207),(1760,1135009369000632363),(1768,15101296785),(1802,108203104088588605979025455),(1806,963872581348958266),(1807,1116994970222714923),(1808,648550785088839696),(1816,9298275991627162722397),(1825,968389380955103382),(1827,963856088674541596),(1828,981838051121242199),(1829,12282110087),(1834,14429913271),(1841,1117016417009008840),(1843,120960977617035),(1847,842273747645841542),(1866,16980074653),(1876,1116993322700849286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2532065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf2c1f88b7d1539 0xc400c80d7095e 0x2840b983c280b7 0x87c1c6834508fe) (w 0x3f421186c7004a 0x206c2cc80230972 0x203c4108761102a 0x1a8c0558787102e)) (q (w 0x8e031868f067a 0x434012c043039d 0xcf437782470526 0x16d41598b488087) (w 0x387c3bb8a1d015a 0xe4402188090ea6 0x21e4238819f0106 0x466a824709a2))) (q (q (w 0xcf437786510156 0x1c1c46185890c02 0x14402d80170046 0x16d2021c0310032) (w 0x21dc15981ad0466 0x10c43887fd0ed6 0x14400080170046 0xc400c858900b6)) (q (w 0x20c0128e308087 0x21c12384d10722 0x2ac66a88fd11ca 0x1c1c461833d0dde) (w 0x1ff2012c0dd081a 0x8c012887b030e 0xcf43288043002e 0x16c02880310032)))) (q (q (q (w 0x13c725813e8047 0x644078821102a 0x27c4bc8728804b 0x99c134855f04d6) (w 0x13c005817d0066 0x139c15880ff0ea2 0x19442c28017044a 0x1b242c4862d067a)) (q (w 0xc4011810f0e0e 0x19400c80d7004a 0xce03282548017 0x20fc39081ad0ab5) (w 0x2c00b88770ffa 0x18b401180650066 0x1362005c0250b12 0x326a019ce4b01e6))) (q (q (w 0xeb40b1804f169a 0x22fc20c8411082a 0x35c031869b0066 0xacc152895e8087) (w 0x1ff43b583eb06ca 0x8c012800b0086 0x2e00c833d0ca2 0x313404f817d0a4d)) (q (w 0x9ac12c81b1044a 0x12f40038e4b08e2 0xcf4351804f0d8e 0x9405587070d92) (w 0x5c68184e712c6 0x2c01880190046 0xac472580f28087 0x8c00b80431012))))) (q (q (q (q (w 0x9400c85890c5a 0x3cc725824e8087 0x1a8c0118043063a 0x940058019067a) (w 0x108c15880168087 0x8c0218033117e 0x2ac00c85890c5a 0x5a005c0250016)) (q (w 0x64104872101ee 0x61c005883f004a 0x94005887b0ffa 0x332a005c33d0ca2) (w 0x10642ce852b09fa 0xa04184856b0442 0xc424889dd013e 0x2b240fe85708047))) (q (q (w 0x79c0b681ed0046 0x36b42b9881d03d6 0x139c22f87f31036 0x1b24300833d0dde) (w 0x162431682b10e0e 0x8e018801703c6 0x3fc05a811304fd 0x194431682b10046)) (q (w 0x78c22f833d0b12 0x8e0058019002e 0x9638081dd014d 0x3c415880ff0292) (w 0x194400b82090b5a 0x2c2c4862d067a 0xce00c80310046 0x204c40e82f5002d)))) (q (q (q (w 0x25a021c7f3101e 0x258c0ea807b067e 0x37441d482a11d52 0xc44a48e4b192a) (w 0xa540d6809c80a3 0x46419e865101fe 0x144658844880b7 0x43c3c484db1646)) (q (w 0x5c02d8dd10752 0x139c01180330086 0x2e01880190016 0x1b0a00cc1f303ad) (w 0x202c38b834b08ee 0x62011c7fb100a 0x21bc44f872f19ea 0x374491829a8033))) (q (q (w 0x253406380788067 0x19c0058001038a 0x78c04840438016 0x2c0e2804308be) (w 0x8243be40438002 0x19c0058001038a 0x17c222405b8016 0x18c2c486790c5a)) (q (w 0x204c40e87191b5a 0x15d436d405f901e 0x7bc0f982110e1a 0x74405182e503e2) (w 0xac445c84731312 0x162437786f90c5a 0x40e28099067a 0xc3c15a8041035a)))))) (q (q (q (q (q (w 0x4c402f80250262 0x16c02180170412 0xc4000800b038a 0x203c01a8812804b) (w 0x1440c040358fe6 0x5c01a84e70f12 0x2c0e2805b004a 0x398a020c0430002)) (q (w 0x10465980110752 0x16c021800b004a 0x9400b80350302 0x1fc2005c00b0086) (w 0x3584273813b003a 0x7143f287d70fb2 0xc400580170002 0x237c11e84f4803b))) (q (q (w 0x1fc429584df1146 0x2c1798a6f0af6 0x7143eb87d90062 0x43ee87eb0696) (w 0xbac292844c804b 0x5c6b080248083 0x43f1801d0fc2 0x16241198a32803b)) (q (w 0xc400b8d610566 0x7143f287d70fb2 0x400e875d0fc6 0x5c2218714803b) (w 0x1d7415981c5073e 0x1f64005801d03b6 0x1192012c0010fae 0x1f8407687d90566)))) (q (q (q (w 0x76c3ae87d7004a 0x43f5800b003a 0x14c25b80aa803b 0x203c15b80fb0e32) (w 0x9600e80311036 0x35c1e588891c85 0xcfc20c832c8087 0x27ec451812703b2)) (q (w 0x944a887f30afa 0x2ac25b871906e6 0x50440a80170086 0x206c3838677101e) (w 0xc400e84e702ee 0x8c427c40518016 0xd5c2e384210836 0xb9c06e8ac90f56))) (q (q (w 0x943b080511046 0x1a8c37c86010cee 0x164c19e85890e0e 0x50440a8017101e) (w 0x7427380430156 0x204a012c0310016 0x207400b802505ea 0x24e2012c7f3101e)) (q (w 0x38744018cbb19e2 0x2ac3fe87f70e76 0x1462028c0630d1e 0x254424c83f50512) (w 0x21340b7813a80a7 0x5c0a080011082 0x3ec029802500a2 0x2c00e84e70086))))) (q (q (q (q (w 0x2f40d4405b8062 0x17e7258d9d0252 0x31042398e210275 0x402f82fb056a) (w 0x2ac37b80170282 0x14419e86f90ca2 0x10c07d8053004a 0xc4005801d09ce)) (q (w 0x8fc43b405b80b6 0x14c02d887d10e2 0x50400080fb00a2 0x139c0218017004a) (w 0x14e018800b003a 0x27ec503846100a1 0x742738043004a 0x14602980310016))) (q (q (w 0x6340f78be30661 0x14b424287ab06ae 0x14406e880b081a 0x1ffc3fe87f70ebe) (w 0x5c01281410f06 0x194427380430156 0x7419e86f90d46 0x146029800b0062)) (q (w 0xfac50e8e4709a1 0x11c424b83b304d6 0x10c012814113f6 0x7419e865109ce) (w 0x144029800b0062 0x223c6e084a68087 0x940a080310002 0x21dc15f877280b7)))) (q (q (q (w 0x16c239813b035a 0x1034296826b03de 0x14c028804301ba 0x419e85890df2) (w 0xc400b80250282 0x3bc42640438016 0x55c032802280a3 0xc400580430282)) (q (w 0x1e12011c7f70ffa 0x2ac0d88e4b1b3a 0x7468180430046 0x1c84179872e8047) (w 0x1440d6855b0e3e 0x5040ab80650152 0x16243168043004a 0x14e0058031002e))) (q (q (w 0x6202dc125140d 0x340c0218025092a 0x11cc09d4019803a 0x17e19e86f9056a) (w 0x6b402f801910f9 0x14c02d80a900a2 0x50400084e70046 0xc40058043004a)) (q (w 0x6600e80171a06 0x202c20680030969 0x5043fe87fb1562 0x37402180250016) (w 0x55c70e40038032 0x5043fe8ab10006 0xc400580190086 0x139c3cb89f68007))))))) (q (q (q (q (q (q (w 0x85c0ab857d0636 0x8e00e800b0062 0xcc0548473047d 0x1804001802301ba) (w 0x5c19e85890df2 0x50401880010032 0xe02180250016 0x18040d687230459)) (q (w 0xa540c681ef03e6 0x66206852d0b12 0x9600584270005 0x9ac0f9803d0e2d) (w 0xd4023840d0a5a 0x3740188017003a 0xc0ed80250046 0x9ac01e40338016))) (q (q (w 0x1eca00cc40d0032 0xea401e8b23009a 0xcc00c80110302 0x7401a800109ce) (w 0x8c06e8031002e 0x2c00181db004a 0x2001c28f0003 0x414000400b8212)) (q (w 0x7607c80008033 0x2011c1010001 0xa9c00040258546 0xce15480008063) (w 0x201ac2ab0001 0x6cc000403d843a 0x11e16980008087 0x2026c2d10001)))) (q (q (q (w 0x1aec0004051928e 0x16e382800080a7 0x202fcbf90001 0x16f4000406b9282) (w 0x1de435800080db 0x203cc9f50001 0x3044000407f98ca 0x21e37880008103)) (q (w 0x2045cc8f0001 0xb4000408d8616 0x25e3378000805b 0x204ec7c10001) (w 0x2f84000409f93a2 0x28e37080008143 0x2053cd8f0001 0x263400040a9935e))) (q (q (w 0x2d634a80008157 0x2063c9f10001 0x1a400040dd8cfa 0x37e4d5800080d3) (w 0x2070c68d0001 0x5ec00040ed86a2 0x3ce200800081df 0x207bc2c50001)) (q (w 0x96c000403b8076 0x3ee512800081f3 0x207ecaa30001 0xf5400040ff87f6) (w 0xbe01780008203 0x205cc0b90001 0x347c0004103859e 0x2ce0598000820b))))) (q (q (q (q (w 0x2084c5e70001 0x3a54000410d86ba 0x44e4f780008223 0x202cc0590001) (w 0x39bc000411982ca 0x49e1788000824b 0x2098cc1b0001 0xd3400041339502)) (q (w 0x607a80008277 0x3aa07ac0030b9d 0x1c0c0aa40038006 0x3ae1e583cf1092) (w 0x3ac2c887971ccd 0x3ae42488b70796 0x283c3f88d350aad 0x1f8413287dc827b))) (q (q (w 0x13bc4a9413f8fd2 0x96442c414189e2 0x52623c89de828f 0x1e420aac479197d) (w 0x394051805107e6 0x1d9a051c0230032 0x2164427883b02aa 0x20f40a4876482b3)) (q (w 0x140c2ca88a08293 0x138446183b70e12 0x139c43b87070166 0x214443a831510c2) (w 0x5960ce806682c7 0x203a085c4250215 0x724335416f9462 0x3a608580e882e7)))) (q (q (q (w 0x3940288d650755 0x23e40118019003a 0x116246804482ef 0x1ef20bdc39b1039) (w 0x30c3ae87f10592 0x4fc3f541858fb2 0x61e53b8184827f 0x1d020c4c3471041)) (q (w 0x191a0c6c4e51496 0x6764ef8c030696 0x21bc3b4898f153d 0x1a6c0c6819d033f) (w 0x6362c4865b00c6 0x204c3b083f31045 0x9420d2c81d101e 0x1964190883b0f26))) (q (q (w 0x11c40ea83ab08b6 0x23e20d4c0630d36 0x311a0b8c05102e2 0x5ce05e80d302e6) (w 0x6ae100826d04a5 0x18a40c781a7015d 0x160c44d40af924e 0xe40c88558831f)) (q (w 0x25ec00f81e10d32 0x69c34f86b51c2a 0x18fc0ba81ab031e 0x84271401f8b12) (w 0x9d447182570416 0x7c0f48bef015e 0x162431f862d0356 0x3854193818f035e)))))) (q (q (q (q (q (w 0x5d444d869f0d6a 0x860168266803f 0xb613d82c105d5 0xd4c73387a70609) (w 0x64629a854c815f 0x7c41b68b3505d5 0x13520d3c24503de 0x255c1f4834504de)) (q (w 0xf6c299849107f2 0x272c17541ab89a6 0x364135819703aa 0x7dc04480210822) (w 0x5842dc40218172 0x36607b862102fe 0x21ec43685411149 0x5fe3d0881482c3))) (q (q (w 0x57c4368115007d 0x3ea08ac85d10f6 0x1324094415f82a2 0x4d464841978256) (w 0x29a209ac0190016 0x326411341ad80f6 0x4aa0d7c0ab01f6 0x26dc43b41b180fa)) (q (w 0x6ee1e1880e8367 0x260a0e3c01d00cd 0x284c55781750a16 0x57a0e4c7d91036) (w 0x2220afc0fb139e 0x2954486866b01ce 0x354c039874081cf 0x73e52b815e80e7)))) (q (q (q (w 0xedc23b858708ad 0x1d5406483910e12 0x1ce43a0874d0e8a 0x42c07488f50e66) (w 0x18c354869b0d1e 0x1d344db874e8193 0x31417440e98e72 0x1a94074810b0fc6)) (q (w 0x746065869f12f6 0x20fc3f181b310e9 0x7440fe80790192 0x73c34f897b10a6) (w 0x3404d89190196 0x6ba03cc01702be 0x1e603c8009000e 0x17444748c3d0a99))) (q (q (w 0x2384516816b120e 0x217204dc24b01ae 0x21ea027c04f0d9a 0x13c3a3840d0506) (w 0x2f401d8cd502fe 0x2740da812f0226 0x415680470136 0x233452b80a100b2)) (q (w 0x2dc43e400180f2 0x3354027881510f6 0xab408980bd0076 0x27402c805d025e) (w 0x295c64b89e112ae 0x603c8001119a 0x215a027c0d70111 0x68c3c98859031e))))) (q (q (q (q (w 0x214c05e81310272 0x1660b6869f12f6 0x38408b88bf10a1 0x2f7403d805503fa) (w 0x16bc2b58059025e 0x28ec144841901ee 0x16603485b70a2e 0x20fc044c16310f5)) (q (w 0x13c02c803f0137 0x16600b80dd0142 0x11c09981cb023d 0x1c72023c12701ee) (w 0xe54393871f041e 0x1a7c4bd86a5028e 0x104c1c580470112 0x1a7c33c897b0d4a))) (q (q (w 0xac014841700c6 0x2ac09781fd00e2 0x16400380d308a6 0x344027404781ba) (w 0xd202cc0790002 0xec0b9800f0086 0x3e031868f019a 0x1a9409b89cd0e39)) (q (w 0x7f4092807b0976 0x25ec00789fd025e 0xa1c14485890d3e 0x11c00b80d904d6) (w 0x3e02c80790002 0xfc08a8163107d 0x40238059001e 0x30438e400f80f2)))) (q (q (q (w 0x9ac01c81f30e36 0x18a01dc0f702de 0x105c01d809b0a8a 0x4bc038802b0052) (w 0x3c00480d308a6 0x5c03c8001008e 0x3e05880aa8003 0x1aba014c1f31469)) (q (w 0x3594031869b197e 0x6407280510f22 0xae0058023003a 0x207201dc0610ed1) (w 0x20544078813148e 0x1ccc270801e807f 0x7e3a4874f0e9a 0x282422e83ef1389))) (q (q (w 0x7c52582ad01da 0x1faa023c5b70036 0x1f743ae87e102aa 0x8c02340518fc6) (w 0x18c34d8051007e 0x11e072800b003a 0x25ec55986590075 0x2b7201dc1410d3e)) (q (w 0x134420c803b075a 0x11c4ba89130806 0x18c34d803f0056 0xae072800b003a) (w 0x107c0a4810b01d1 0xac031869b0196 0x2c00e80e5002e 0x8c09a402b8002)))))))) (q (q (q (q (q (q (q (w 0xee015800101ae 0x2c011801902ed 0x5644ef8e48807f 0x1aa434d8403089a) (w 0x7e4049404780c6 0x130c45f807d006e 0x1a6c0ac81bf0716 0x103c428403780c6)) (q (w 0x1bc01b405190ee 0x49c0db813b083a 0x11c402889f3020a 0x18c34d803f008e) (w 0x64072802b0076 0x6000800b003a 0xae52b809d13c1 0x46a01bc05501f5))) (q (q (w 0x440e2814d136e 0x2d140b2403b8132 0xac0b781390076 0x4ac05e8071168e) (w 0x26400880170252 0x600081c70002 0x1e0430a85210cd5 0xdc0d7403b8f22)) (q (w 0x25fc0c58308806f 0x66c18087ed0a2a 0x419c843b075e 0x11e2568256807f) (w 0x1b1409f817b091e 0x162433a865b0c7e 0x2f41af803f0622 0x4bc0d1804300ba)))) (q (q (q (w 0x28419c803701f6 0xfe0008285002e 0x5440ae82dd0061 0x1cba028ca4102b6) (w 0x1664e6840d042a 0x1ad405e81c904d6 0xe7420a83ad0382 0xf5c18f8ae70d3e)) (q (w 0x5c000843b11aa 0x12b2030c03f00a2 0x142c12b8aaf139a 0x7b41d6854d027a) (w 0xe8c0b4898708de 0x68c021805d017a 0x3ec09786e9015e 0x162431f8037035e))) (q (q (w 0x5c34f897b0d6a 0xc6440d40438002 0x36b440e881308f6 0x205c40787611046) (w 0xc4402180590f0e 0xfc00b805100c2 0x66201fc0010532 0x318c0f98185124e)) (q (w 0x162432d816f00b2 0x36c01b812e8087 0x3c0944037807e 0x13a006c037001a) (w 0x35c4a2805706be 0x29aa007c8e10116 0x60a01bc43b07ee 0x162402c89e70506))))) (q (q (q (q (w 0x1c4649800f006e 0x2384086808b018e 0xca007c28501ae 0x53c4868a510ac2) (w 0xce006812502a2 0x64c1408191053d 0x3dc0d089550a2e 0x6ac07840378512)) (q (w 0x18c33c880f1b5a 0xfe43418bd2807f 0x1d0a027c5330922 0x14642e871d0286) (w 0xab40fe80290a59 0x4bc02a8031006a 0x13c02881c3017a 0x1a3c4bd84d3007e))) (q (q (w 0x1a401b80630d3e 0xa60008a41002e 0x6ec078834512ad 0x9ac02c80319b5a) (w 0x5c00081db01b2 0x1c34141872c806b 0x141402c84cf03e6 0x23a01fc33d0dde)) (q (w 0x2f43aa88a519fa 0xac0ff812f007e 0xfc2b4404f80a2 0x2f40638059007f) (w 0xc4028804f0386 0xa401a80630d1e 0x3400780331482 0x345a280170002)))) (q (q (q (w 0x3e0288810801b 0x340d88007032d 0x1d14115886c800f 0x307c055400d8fc2) (w 0x4a409580271482 0x76c0c0816e804f 0x4ac01580710002 0x70c0038011004e)) (q (w 0x4a4008802b017a 0x264031868f0256 0xb740124007800e 0x54c0ad815102ba) (w 0x96011801d0032 0x2c8c2584027800e 0xa66e883a9149e 0xeac3b2847b1099))) (q (q (w 0xae04c8b21033a 0x136c065818d0095 0xac6e883a907fe 0x3940d280630d36) (w 0xc600e800b1966 0x392c35780a31215 0x6400084550062 0x2b72018c0070046)) (q (w 0x2a4c1d682190876 0xec47c4033921a 0x231a01ac6af01ce 0x11a01dc00101aa) (w 0x7c2478273018a 0xd401d80cb0666 0x7401880910b6e 0xcc2c4863f0cb6)))))) (q (q (q (q (q (w 0x2c01180630d36 0x400380e50032 0xa14065401f802e 0x7cc0c3818d091e) (w 0xcc00f805918c6 0x18c2c4869b0cb6 0x8c00c80e50002 0xc404880170016)) (q (w 0x13ea00fc007003a 0x53c39a801314a2 0x2e40468127010e 0x8c00c8001006e) (w 0x7c0188017000e 0x9600380250067 0xd642c812310ad 0x674434812310cd))) (q (q (w 0x7f428586a5006a 0x395413185b902da 0x1a6c4bd826b01ee 0x34c031869f00b2) (w 0x2c07281a50232 0x7c0198025003a 0x1c00e80310122 0x29244ef401f802e)) (q (w 0x5c2006c0cb001a 0x18c34d800d1c96 0x8c00c80e50672 0x400f80070016) (w 0x244c52180a2801b 0x25a465984711cc6 0xac2068dd10752 0xc440d280630d36)))) (q (q (q (w 0x96005801d01ca 0x340128e4b004d 0x3600f80070002 0x2a4c51581f71715) (w 0x6407280010432 0x1172012c0070016 0x32fc00d80ed08e2 0x1c6c38f8715055a)) (q (w 0x944e6840d0e52 0xc44031869b09a6 0x5c005802301ca 0x740068091003e) (w 0x2732013c001000e 0x54c0a7801314a2 0x8c00c8017010e 0x4e003801d0122))) (q (q (w 0x1cb438f81a905d9 0x214c00080e50e1a 0x1c005869f12f6 0x13a42b7886c8057) (w 0x35e41c9838f0352 0x7a420981bd0bae 0x45c03a855b0ad6 0xab412f81fd0d4a)) (q (w 0x7cc4e687bd04d6 0x8400788530056 0x196c316897b004a 0x162434f86790d36) (w 0x4ec0be84d300c6 0x6dc009801501a6 0x39400080270172 0x5c00580230032))))) (q (q (q (q (w 0x740068091003e 0x1640d24001800e 0x3a009c0910622 0x1641358e55007e) (w 0x740098091034a 0x3400080e50016 0x60038017003e 0x1e3a082730fb9)) (q (w 0x3643f81a71131 0x1f8c39c81a70fe1 0x2a7c3ae400f8fca 0x622009c7f10186) (w 0x5639e881b099a 0x118c630810307e9 0xb1c00140198afa 0x5f41ec401f9496))) (q (q (w 0x166c079805b013e 0xdac57681f70816 0xc5c3d681670502 0x3fc27380ef00a6) (w 0x1602010c001007a 0x2c18b830d03fa 0x10b42188004804b 0x94409812108ee)) (q (w 0x1a6c354863f06ae 0x206c0ba80630b12 0x20740ab882309ce 0x5c40788170002) (w 0x2082002c01107fa 0x400283110b3e 0x20543ec873d002e 0x21400480b4800b)))) (q (q (q (w 0x19c3be801d035a 0x51440740098002 0x1406584250676 0x92002c73d102a) (w 0x206c65881750bbe 0x55c27383af06d6 0x400b843b03b6 0x259c14f811c804b)) (q (w 0x9e000857d1162 0x6e431f86b5020d 0x206c2cc85890d3e 0x203c01280cb0676) (w 0x9600287d9002e 0x14ca00ac0150195 0x1292015c00b0796 0xa0408784d50832))) (q (q (w 0x139c00b87510056 0x10641b540318002 0xc4075810f094a 0x139c41087d9002e) (w 0xc4441080150002 0x5c3ec8005004a 0x434080812c800b 0x56000800501ae)) (q (w 0x2c0898d0701f1 0x3e2012c001007a 0x172c05980bd0016 0x2044212881b09ce) (w 0x1cf44078001002a 0x150a00ac815000a 0x98c0be84e7051a 0xf406b810d00b6))))))) (q (q (q (q (q (q (w 0x2cc00580a88063 0x76c01384e701de 0x86000803d0042 0x139c49c83ad00a5) (w 0x10a4031868f1036 0x8441080311022 0x203c39e8005002a 0x2b644be40058002)) (q (w 0x233a00ac00b0cc2 0xe9407a402187ca 0x95c12980bf0296 0x292c0f7802102ea) (w 0x9cc46b84fb015a 0x18fc0088001002e 0x8634f86b50b12 0x2a64556839107b9))) (q (q (w 0xd5c1a585490a82 0x1d243aa874f0e8a 0x18c351869b0042 0x441fe8001067a) (w 0x1a4c4dd85468063 0x260432884190ad6 0x11dc0088a9f046a 0xd6c05286388067)) (q (w 0x10c42d883b50ad6 0xd60088419085a 0xd448083130a21 0xb24019826b04f2) (w 0x1b0c38a80650eba 0x1fc43f0834b08ee 0x1dfc3f287eb0e72 0x4427380170062)))) (q (q (q (w 0x560008157002a 0x314443e8273003d 0x1e6c43887470fc6 0x1f7200fc001002e) (w 0x7c00a87410042 0x56000801102ae 0x1a1c32d86a30081 0x1f1420c895b0d22)) (q (w 0x281c135828b075a 0x3200cc0cb0032 0x172c32886a30296 0x9cc19e88d70d16) (w 0xa006c425018a 0xd5c071841b0176 0x18b435a81790a0e 0x1a7c18a81750d52))) (q (q (w 0x1d3c3a680630b12 0x343a487330eaa 0x1372001c0170002 0x1ce43f487f1084a) (w 0x139c00c80030fca 0x5400480cb01de 0x1ca001c001000a 0x1d043ee80c50bbe)) (q (w 0x5406580170006 0x3140674003800a 0xc3a387e318a2 0x1400b80150196) (w 0x1fc482897c8007 0x2f404a400d8016 0x14d40fe855f0d16 0x1d442ec85d701da))))) (q (q (q (q (w 0x1d0200ac0010036 0x139c00a80310042 0x1034156800d021e 0x2d5200cc0010022) (w 0x1ce43f7800f0866 0xe400c877f0fba 0x43c19e86a30ca2 0x4420682ad001a)) (q (w 0x7a007c001002e 0x43c00787e3002a 0x139c20682ad001a 0xc4400280010022) (w 0x140444c400d8006 0xf9c2e082390106 0x1b1c0f784d706c6 0x7c50886e31192))) (q (q (w 0x1a8c0b0840d0072 0x5c34f86b5067a 0x103415680de801f 0xc188800d0012) (w 0x12f46284019800a 0x7f4345825306ea 0x103431f82ad01da 0x3c00b801b0b12)) (q (w 0x1fbc25e800e803f 0x2400c801f0fc6 0xc4400680cb19aa 0x1772001c0050006) (w 0x7cc19b40098362 0x1c1398c630e9a 0x214002802700b2 0xe7c005801714ae)))) (q (q (q (w 0x1fc2006c00308be 0x1c540f98027099e 0xe7c22f800d0eba 0x295c0428003000a) (w 0x1aa006c00b002e 0xbfc1ac8c0500ae 0x12441af83090892 0x400580450056)) (q (w 0x3ac0048058801f 0xc4422f84e7001e 0x2c52b8085001a 0x5c00180050002) (w 0x25a458980808013 0x122006c2ad09ca 0xde42d2854d0a72 0x1e5c22c84db0f66))) (q (q (w 0x139c6e883a90b5a 0x8da007c00101de 0x318a00cc0010876 0x10c02c800700ea) (w 0x9c00780190122 0xc002801703b6 0xab400a40078012 0xce427d840d0e2a)) (q (w 0x5c0028285021e 0x139c00383110012 0x29ea007c0030002 0x7f43458253018a) (w 0x18fc00b801b01da 0xdfc5f240158b12 0xb42c5851f08e2 0x1f843f4834b05da)))))) (q (q (q (q (w 0x1fac39c87ef0eba 0x543bf87e50fba 0x194434d82ad014e 0xcf40318039081a) (w 0x5c002800f0196 0x3e00383110012 0x1646e884710019 0xab400980a7033e)) (q (w 0x18c20686510d36 0x5c002800f067a 0x1c00183110012 0x15ac24d87b2801b) (w 0xf8c0c086e31ba2 0x141d381110832 0x139c00383110012 0x3400880030002))) (q (q (w 0x440148180801f 0x2145a0806c8023 0x7402f80a7009a 0x1c006800f0022) (w 0x1400080030012 0x160e682128007 0x16c13184e70329 0x4001803d01ae)) (q (w 0x17435e846c800f 0x2c012811301fa 0x139c04b80b300ee 0x4001803d000e) (w 0x150c2d48bae800f 0x53c273802f012e 0x2ac02d82630046 0x401e810901ae)))) (w 0x44c00280fc8013 0xc000803d0016 0x1427380b2800b 0x400180070012)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h31 h55 h56 h59 h61 h76 h79 h80 h95 h96 h97 h111 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2532065 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4058,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1239,Z2185,Z3339⟩,⟨⟨Z362,(R Z4142 u115 115),Z362,Z362⟩,Z1412,Z2343,Z3703⟩,⟨(R u79 Z656 79),(R u98 Z1736 98),Z2610,Z3881⟩,⟨(R (R Z969 u87 87) u115 115),Z1971,Z2995,Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4077 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1280,Z2228,Z3503⟩,⟨⟨(R u1 Z421 1),Z4165,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1479,Z2370,Z3756⟩,⟨(R Z723 u80 80),Z1799,Z2719,Z3909⟩,⟨Z1021,(R u120 Z2053 120),(R Z3094 u59 59),Z4003⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4106 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1323 82),Z2266,Z3582⟩,⟨Z516,Z1512,Z2435,Z3800⟩,⟨Z796,(R u98 Z1840 98),(R u120 (R u119 Z2888 119) 120),(R (R Z3928 u76 76) u103 103)⟩,⟨(R u18 Z1083 18),Z2088,Z3196,(R (R Z4022 u87 87) u103 103)⟩⟩,⟨⟨⟨Z275,Z4124,Z275,Z275⟩,(R (R Z1389 u95 95) u123 123),Z2309,Z3633⟩,⟨Z584,Z1618,Z2499,Z3839⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),(R Z3946 u96 96)⟩,⟨Z1132,(R u34 Z2125 34),(R u63 Z3265 63),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1248,(R Z2196 u59 59),Z3397⟩,⟨⟨Z378,Z4148,Z378,Z378⟩,Z1429,Z2349,Z3718⟩,⟨(R u79 Z660 79),(R u98 Z1742 98),(R (R Z2620 u55 55) u59 59),Z3885⟩,⟨(R u18 Z973 18),(R Z1984 u55 55),Z3004,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1286,Z2233,Z3540⟩,⟨(R u65 Z434 65),(R Z1498 u125 125),Z2376,Z3762⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),(R Z3913 u117 117)⟩,⟨Z1032,(R u120 Z2057 120),Z3113,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4111 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1332 82),(R Z2273 u76 76),Z3595⟩,⟨Z532,Z1516,Z2453,Z3806⟩,⟨(R u18 (R u1 Z836 1) 18),Z1855,(R u120 Z2897 120),(R Z3932 u76 76)⟩,⟨(R u18 Z1094 18),Z2096,(R Z3201 u61 61),(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z288,(R Z4128 u117 117),Z288,Z288⟩,(R (R Z1393 u95 95) u123 123),(R Z2324 u111 111),Z3641⟩,⟨Z625,(R Z1628 u31 31),Z2541,Z3848⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125),Z3951⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),(R u63 Z3271 63),(R Z4044 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4068 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1259,(R (R Z2219 u111 111) u123 123),Z3456⟩,⟨⟨(R Z401 u80 80),Z4152,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1452,Z2358,Z3724⟩,⟨Z671,Z1752,(R Z2670 u56 56),Z3899⟩,⟨(R u18 Z985 18),Z2016,Z3017,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4091 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1297 18),Z2241,Z3559⟩,⟨(R u65 Z446 65),Z1502,Z2380,Z3773⟩,⟨Z788,Z1824,(R Z2776 u56 56),(R Z3918 u76 76)⟩,⟨Z1043,Z2067,(R (R Z3120 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4115,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1349,Z2281,Z3614⟩,⟨Z554,Z1534,Z2460,Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,Z2920,(R Z3937 u76 76)⟩,⟨(R u82 Z1113 82),Z2109,Z3223,(R Z4031 u87 87)⟩⟩,⟨⟨⟨Z300,Z4133,Z300,Z300⟩,Z1399,Z2329,Z3680⟩,⟨Z638,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z924,(R u98 Z1937 98),Z2969,(R Z3955 u115 115)⟩,⟨Z1187,(R u98 Z2154 98),Z3324,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4072 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1268,Z2223,Z3493⟩,⟨⟨(R Z405 u80 80),(R Z4157 u115 115),(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1470 u31 31) u61 61),Z2365,Z3738⟩,⟨(R Z719 u80 80),Z1765,Z2693,(R Z3903 u96 96)⟩,⟨(R u82 Z1007 82),Z2029,Z3087,Z3998⟩⟩,⟨⟨⟨Z174,Z4101,Z174,Z174⟩,(R u18 Z1306 18),Z2254,Z3575⟩,⟨(R u65 Z452 65),Z1507,(R u63 Z2390 63),Z3791⟩,⟨Z792,(R u98 Z1829 98),(R u120 Z2795 120),(R Z3923 u76 76)⟩,⟨(R (R Z1075 u87 87) u117 117),Z2077,Z3188,(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4119 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3618⟩,⟨Z558,Z1546,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3830⟩,⟨(R u82 Z901 82),(R (R (R Z1901 u97 97) u103 103) u117 117),(R (R Z2934 u59 59) u61 61),Z3942⟩,⟨(R u82 Z1120 82),(R Z2115 u97 97),(R (R Z3227 u125 125) u128 128),(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z319,Z4138,Z319,Z319⟩,Z1406,Z2333,Z3686⟩,⟨(R u79 Z647 79),(R u34 Z1714 34),(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨Z937,(R u98 Z1948 98),Z2990,Z3960⟩,⟨(R u120 Z1227 120),(R u98 Z2161 98),Z3331,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4059 u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1242,(R Z2191 u59 59),Z3341⟩,⟨⟨Z363,(R Z4143 u117 117),Z363,Z363⟩,Z1413,Z2344,Z3704⟩,⟨(R u79 Z657 79),(R u98 Z1737 98),(R (R Z2615 u55 55) u59 59),Z3882⟩,⟨Z970,(R Z1979 u55 55),Z2997,Z3985⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4078 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1282,Z2229,Z3536⟩,⟨⟨(R u1 Z423 1),Z4166,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1495 u95 95) u125 125),Z2371,Z3758⟩,⟨(R u79 Z761 79),(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3910⟩,⟨Z1023,(R u120 Z2054 120),(R Z3096 u59 59),Z4004⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4107 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1325 82),Z2270,Z3589⟩,⟨Z521,Z1513,Z2446,Z3801⟩,⟨Z797,(R u98 Z1841 98),(R u120 (R u119 Z2889 119) 120),(R Z3929 u76 76)⟩,⟨(R u18 Z1087 18),Z2089,(R Z3198 u61 61),(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z281,Z4125,Z281,Z281⟩,(R (R Z1390 u95 95) u123 123),Z2311,Z3635⟩,⟨Z585,Z1620,Z2512,Z3840⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),Z3947⟩,⟨Z1141,(R u34 Z2131 34),(R u63 Z3267 63),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1251,Z2200,Z3422⟩,⟨⟨Z379,Z4149,Z379,Z379⟩,(R (R Z1441 u76 76) u96 96),Z2354,Z3719⟩,⟨Z663,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3886⟩,⟨(R u18 Z974 18),Z2011,Z3013,Z3989⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,Z2235,Z3542⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),Z2377,Z3763⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z1811 34),Z2753,Z3915⟩,⟨Z1037,(R Z2059 u103 103),Z3117,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4112 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1341,(R Z2274 u76 76),Z3596⟩,⟨(R Z534 u15 15),Z1525,Z2456,Z3808⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,(R u120 Z2904 120),(R Z3933 u76 76)⟩,⟨(R u82 Z1103 82),Z2102,Z3220,(R Z4027 u87 87)⟩⟩,⟨⟨⟨Z289,Z4130,Z289,Z289⟩,Z1394,(R (R Z2325 u111 111) u125 125),Z3654⟩,⟨Z626,(R Z1629 u31 31),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1923 34),Z2965,Z3952⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),(R u63 Z3274 63),(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4069 u96 96),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1260,(R Z2220 u123 123),Z3458⟩,⟨⟨Z402,(R (R Z4153 u115 115) u117 117),Z402,Z402⟩,Z1455,Z2359,Z3733⟩,⟨Z694,Z1754,(R Z2673 u56 56),(R Z3900 u87 87)⟩,⟨(R u82 Z997 82),Z2018,Z3071,Z3995⟩⟩,⟨⟨⟨Z139,(R Z4093 u117 117),Z139,Z139⟩,(R u18 Z1299 18),Z2242,Z3561⟩,⟨(R u65 Z447 65),Z1503,Z2381,Z3786⟩,⟨Z789,(R u98 Z1826 98),(R Z2779 u56 56),(R Z3920 u76 76)⟩,⟨Z1057,Z2070,(R (R Z3122 u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4116,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1363 u31 31) u59 59),Z2283,Z3615⟩,⟨(R u79 Z555 79),Z1535,Z2472,Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),Z1875,Z2922,(R Z3938 u76 76)⟩,⟨(R u82 Z1114 82),(R Z2111 u97 97),(R (R Z3224 u125 125) u128 128),(R Z4032 u87 87)⟩⟩,⟨⟨⟨Z306,Z4134,Z306,Z306⟩,Z1400,Z2330,Z3682⟩,⟨(R Z640 u15 15),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨Z934,(R u98 Z1942 98),Z2977,(R Z3956 u117 117)⟩,⟨Z1190,(R u98 Z2157 98),Z3325,(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4073 u96 96) u115 115),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1273,Z2224,Z3495⟩,⟨⟨Z406,(R Z4159 u117 117),Z406,Z406⟩,(R (R Z1471 u31 31) u61 61),Z2367,Z3739⟩,⟨(R Z720 u80 80),Z1766,(R Z2697 u115 115),(R Z3906 u103 103)⟩,⟨(R u82 Z1008 82),(R Z2034 u56 56),Z3091,Z3999⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z4103 u103 103),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R u82 Z1316 82),Z2255,Z3577⟩,⟨(R (R Z509 u66 66) u76 76),Z1508,(R u63 Z2394 63),Z3794⟩,⟨Z793,(R u98 Z1836 98),Z2799,(R Z3924 u76 76)⟩,⟨Z1076,Z2080,Z3191,(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4121,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1370,(R Z2300 u61 61),Z3619⟩,⟨(R Z562 u76 76),(R Z1547 u96 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3833⟩,⟨(R u82 Z902 82),Z1905,(R (R Z2935 u59 59) u61 61),(R Z3943 u87 87)⟩,⟨(R u82 Z1121 82),Z2117,(R Z3229 u128 128),Z4036⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4139,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1407,Z2339,Z3688⟩,⟨(R u79 Z648 79),(R u34 Z1715 34),Z2597,Z3874⟩,⟨Z938,(R u98 Z1949 98),Z2991,(R Z3981 u87 87)⟩,⟨(R (R Z1229 u87 87) u96 96),(R u98 Z2163 98),Z3333,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4060 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1245,(R Z2193 u59 59),Z3357⟩,⟨⟨Z373,(R Z4144 u117 117),Z373,Z373⟩,Z1415,Z2345,Z3706⟩,⟨(R u79 Z658 79),(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3883⟩,⟨(R u18 Z971 18),(R Z1982 u55 55),Z2998,Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4079 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1283,Z2230,Z3538⟩,⟨⟨(R u1 Z424 1),Z4167,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1496 u95 95) u125 125),Z2374,Z3759⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨Z1025,Z2055,Z3111,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4108 u103 103) u115 115),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1329 82),(R Z2271 u76 76),Z3591⟩,⟨Z522,Z1514,Z2448,Z3803⟩,⟨Z830,Z1852,(R u120 (R u119 Z2891 119) 120),(R Z3930 u76 76)⟩,⟨(R u18 Z1088 18),Z2091,(R Z3199 u61 61),(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z282,Z4126,Z282,Z282⟩,(R Z1391 u123 123),Z2320,Z3637⟩,⟨Z618,Z1623,Z2513,Z3841⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125),(R Z3949 u103 103)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2132 34),(R u63 Z3268 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4065 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1254,(R (R Z2217 u111 111) u123 123),Z3441⟩,⟨⟨Z383,Z4150,Z383,Z383⟩,(R (R Z1446 u76 76) u96 96),Z2356,Z3721⟩,⟨Z664,Z1746,Z2655,(R Z3895 u76 76)⟩,⟨(R u18 Z981 18),Z2013,Z3015,Z3991⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4087,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1290 18),Z2236,Z3543⟩,⟨(R u65 Z440 65),Z1500,Z2378,Z3764⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z1813 34),Z2761,Z3916⟩,⟨Z1038,Z2064,(R (R Z3118 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4113 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1343,(R Z2275 u76 76),Z3602⟩,⟨(R u79 Z550 79),Z1532,Z2458,Z3809⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,(R (R u120 Z2911 120) u128 128),(R (R Z3934 u76 76) u115 115)⟩,⟨(R u82 Z1107 82),Z2103,Z3221,(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4131,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1395,(R (R Z2326 u111 111) u125 125),Z3665⟩,⟨Z628,(R Z1630 u31 31),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z917,(R u98 Z1932 98),Z2966,Z3953⟩,⟨Z1182,(R u98 Z2151 98),Z3317,Z4047⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4070 u96 96),Z88,Z88⟩,Z1262,(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨⟨(R Z403 u80 80),(R Z4155 u115 115),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1464,Z2361,Z3735⟩,⟨Z695,Z1763,(R u120 Z2690 120),Z3901⟩,⟨(R u82 Z998 82),Z2020,Z3085,Z3996⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4097,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1302 18),Z2250,Z3572⟩,⟨(R u65 Z449 65),Z1504,(R u63 Z2385 63),Z3787⟩,⟨Z790,(R u98 Z1827 98),(R u120 Z2793 120),(R Z3921 u76 76)⟩,⟨(R (R Z1071 u87 87) u117 117),Z2074,(R Z3123 u128 128),Z4015⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4117,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1364 u31 31) u59 59),Z2285,Z3616⟩,⟨(R u79 Z556 79),Z1536,(R (R Z2482 u111 111) u128 128),Z3817⟩,⟨(R u82 (R u65 Z866 65) 82),Z1877,Z2932,(R Z3939 u76 76)⟩,⟨(R u82 Z1115 82),(R Z2112 u97 97),(R (R Z3225 u125 125) u128 128),(R Z4033 u87 87)⟩⟩,⟨⟨⟨Z310,(R Z4135 u115 115),Z310,Z310⟩,Z1401,Z2331,Z3683⟩,⟨(R u79 Z645 79),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨Z935,(R u98 Z1943 98),Z2978,Z3958⟩,⟨Z1199,(R u98 Z2158 98),Z3327,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4074 u96 96) u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1274,Z2226,Z3496⟩,⟨⟨(R u1 Z417 1),(R Z4160 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1473 u31 31) u61 61),Z2368,Z3741⟩,⟨(R Z721 u80 80),Z1781,Z2706,Z3907⟩,⟨(R u82 Z1011 82),(R u120 Z2051 120),(R Z3092 u59 59),Z4000⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4104 u103 103),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1319 82),Z2257,Z3578⟩,⟨Z512,Z1509,(R u63 Z2396 63),Z3795⟩,⟨Z794,(R u98 Z1837 98),(R Z2804 u117 117),(R (R Z3925 u76 76) u96 96)⟩,⟨(R u18 Z1081 18),Z2083,Z3194,(R (R Z4019 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1381,(R Z2302 u61 61),Z3620⟩,⟨Z572,(R Z1552 u96 96),(R (R Z2487 u80 80) u128 128),Z3835⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z3944⟩,⟨Z1126,(R u34 Z2119 34),(R u63 Z3235 63),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4140,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1410,Z2341,Z3690⟩,⟨Z653,(R u34 (R Z1729 u2 2) 34),Z2598,Z3875⟩,⟨Z951,Z1959,Z2992,(R Z3982 u87 87)⟩,⟨Z1235,Z2170,Z3335,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1247,(R Z2195 u59 59),Z3392⟩,⟨⟨Z377,Z4147,Z377,Z377⟩,Z1424,Z2348,Z3716⟩,⟨(R u79 Z659 79),(R u98 Z1740 98),(R (R Z2619 u55 55) u59 59),Z3884⟩,⟨(R u18 Z972 18),(R Z1983 u55 55),Z3003,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1285,Z2232,Z3539⟩,⟨(R u1 Z426 1),(R (R Z1497 u95 95) u125 125),Z2375,Z3760⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),(R Z3912 u115 115)⟩,⟨Z1027,(R u120 Z2056 120),Z3112,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4109 u103 103) u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1331 82),(R Z2272 u76 76),Z3594⟩,⟨Z528,Z1515,Z2450,Z3805⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,(R u120 (R u119 Z2892 119) 120),(R Z3931 u76 76)⟩,⟨(R u18 Z1089 18),Z2093,(R Z3200 u61 61),(R Z4025 u87 87)⟩⟩,⟨⟨⟨Z287,(R Z4127 u115 115),Z287,Z287⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨Z624,(R Z1627 u31 31),(R (R (R Z2537 u97 97) u115 115) u117 117),Z3847⟩,⟨(R u82 Z912 82),(R u34 Z1918 34),(R Z2962 u123 123),Z3950⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),(R u63 Z3270 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4067 u96 96) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1256,(R Z2218 u111 111),Z3447⟩,⟨⟨(R Z400 u80 80),Z4151,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1447,Z2357,Z3722⟩,⟨Z669,Z1751,Z2656,Z3896⟩,⟨(R u18 Z983 18),Z2015,Z3016,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1293 18),Z2240,Z3553⟩,⟨(R u65 Z443 65),Z1501,Z2379,Z3765⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1814 34),Z2762,Z3917⟩,⟨Z1039,Z2065,(R (R Z3119 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4114,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1344,Z2276,Z3613⟩,⟨(R u79 Z551 79),Z1533,Z2459,Z3810⟩,⟨(R u82 (R u65 Z859 65) 82),Z1868,Z2912,(R (R Z3935 u76 76) u117 117)⟩,⟨(R u82 Z1109 82),Z2106,Z3222,(R (R Z4029 u87 87) u117 117)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4132,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1397,(R (R Z2328 u111 111) u125 125),Z3670⟩,⟨Z637,(R Z1631 u31 31),(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨Z922,(R u98 Z1936 98),Z2968,Z3954⟩,⟨Z1184,(R u98 Z2152 98),Z3318,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4071 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1265,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨⟨(R Z404 u80 80),(R Z4156 u115 115),(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1469 u31 31) u61 61),Z2363,Z3737⟩,⟨(R Z718 u80 80),Z1764,(R u120 Z2691 120),Z3902⟩,⟨(R u82 Z999 82),Z2026,Z3086,Z3997⟩⟩,⟨⟨⟨Z173,Z4099,Z173,Z173⟩,(R u18 Z1303 18),Z2252,Z3574⟩,⟨(R u65 Z450 65),Z1506,(R u63 Z2388 63),Z3789⟩,⟨Z791,(R u98 Z1828 98),(R u120 Z2794 120),(R (R Z3922 u76 76) u87 87)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2076,Z3177,Z4016⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4118 u115 115),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1366 u31 31) u59 59),(R Z2297 u61 61),Z3617⟩,⟨(R u79 Z557 79),Z1545,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3823⟩,⟨(R u18 (R Z900 u2 2) 18),Z1887,(R (R Z2933 u59 59) u61 61),Z3941⟩,⟨(R u82 Z1119 82),(R Z2114 u97 97),(R (R Z3226 u125 125) u128 128),Z4034⟩⟩,⟨⟨⟨Z316,(R Z4136 u117 117),Z316,Z316⟩,Z1404,Z2332,Z3684⟩,⟨(R u79 Z646 79),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨Z936,(R u98 Z1944 98),Z2989,Z3959⟩,⟨(R u120 Z1224 120),(R u98 Z2160 98),Z3328,(R Z4053 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4076 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1277,Z2227,Z3500⟩,⟨⟨(R u1 Z420 1),(R Z4161 u117 117),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1478,Z2369,Z3745⟩,⟨Z722,(R (R (R Z1795 u97 97) u103 103) u115 115),Z2710,Z3908⟩,⟨(R u82 Z1012 82),Z2052,(R Z3093 u59 59),Z4002⟩⟩,⟨⟨⟨Z194,(R Z4105 u103 103),Z194,Z194⟩,(R u82 Z1322 82),Z2261,Z3579⟩,⟨Z515,Z1510,(R u63 Z2399 63),Z3799⟩,⟨Z795,(R u98 Z1839 98),(R u120 (R u119 Z2886 119) 120),(R Z3926 u76 76)⟩,⟨(R u18 Z1082 18),Z2086,Z3195,(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z262,Z4123,Z262,Z262⟩,(R Z1388 u95 95),Z2307,Z3632⟩,⟨Z575,Z1617,Z2488,Z3837⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z2948,Z3945⟩,⟨Z1130,(R u34 Z2122 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4039⟩⟩,⟨⟨⟨(R (R Z349 u87 87) u103 103),(R Z4141 u115 115),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,Z1411,Z2342,Z3697⟩,⟨Z654,(R u98 Z1735 98),Z2604,Z3880⟩,⟨(R (R Z966 u87 87) u115 115),Z1962,Z2994,Z3983⟩,⟨Z1236,Z2174,Z3337,Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
