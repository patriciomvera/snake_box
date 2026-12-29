import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2082588 : Store4 := (node (node (node (node (node (lf 286739) (lf 66524816023607) (lf 133606435250403) (lf 3424615)) (node (lf 47830433718291) (lf 869298094524989600) (lf 139104127639757) (lf 100065759117336)) (node (lf 157232310468630) (lf 14832738445) (lf 136905574121656) (lf 12214640694)) (node (lf 1548429) (lf 119311441748167) (lf 3244337) (lf 16912449637))) (node (node (lf 110511187435657) (lf 1531963) (lf 127008828350631) (lf 3375473)) (node (lf 819738705199775878) (lf 1745097) (lf 132506990739664) (lf 100066027552796)) (node (lf 105563922038928) (lf 132505178546321) (lf 3129472) (lf 136351925076026)) (node (lf 132504104607919) (lf 8120901705) (lf 3350935) (lf 132504104607919))) (node (node (lf 792721505079361672) (lf 35738222026781) (lf 136905372803303) (lf 3391869)) (node (lf 1269787) (lf 5973352521) (lf 134156727763122) (lf 12482723875)) (node (lf 127005875298439) (lf 133605092925651) (lf 3326211) (lf 14631329882)) (node (lf 133603213631667) (lf 190221619118106) (lf 3293515) (lf 133603213631667))) (node (node (lf 12013707411) (lf 16980123837) (lf 129207851638955) (lf 12483428410)) (node (lf 981886983751221386) (lf 7181279307) (lf 138555110105330) (lf 1597614)) (node (lf 15772016811) (lf 14832804051) (lf 3440927) (lf 128657222615126)) (node (lf 1396146674501828630) (lf 1135028616763703500) (lf 3391835) (lf 1396146674501828630)))) (node (node (node (lf 1597575) (lf 66524816023605) (lf 827491) (lf 3211625)) (node (lf 3691175955) (lf 811075) (lf 16980517101) (lf 13087473688)) (node (lf 270365) (lf 663623) (lf 68727329366077) (lf 136351656640566)) (node (lf 96768768688294) (lf 14430134423) (lf 3277107) (lf 136354877866086))) (node (node (lf 13624254603) (lf 32439015923739) (lf 127008761233574) (lf 3506545)) (node (lf 84628054252200188107210772) (lf 5839069255) (lf 1085497268139327664) (lf 13087506460)) (node (lf 811043) (lf 131955422724240) (lf 8658067521) (lf 117660629778496)) (node (lf 16174686353) (lf 136903762043093) (lf 3506497) (lf 16174686353))) (node (node (lf 936845490254913672) (lf 35738221977629) (lf 136355549880550) (lf 3359103)) (node (lf 50031738724379) (lf 14564270279) (lf 66528306159669) (lf 14630469667)) (node (lf 126456052375686) (lf 133605361377491) (lf 3514795) (lf 15705071722)) (node (lf 133053122240658) (lf 14832853147) (lf 3490127) (lf 133053122240658))) (node (node (lf 12013756563) (lf 35738222010417) (lf 129207784521898) (lf 14362476630)) (node (lf 121506840682651) (lf 129206375243915) (lf 2039929) (lf 15436464230)) (node (lf 102816082649227) (lf 16443449557) (lf 3195173) (lf 138552827412566)) (node (lf 101717107957911) (lf 1794263) (lf 3318163) (lf 101717107957911)))) (node (node (node (lf 106662426919046) (lf 106115288719513) (lf 1892455) (lf 3391851)) (node (lf 10256777044238889312274) (lf 1859779) (lf 62129722695761) (lf 126454038577176)) (node (lf 4362346525) (lf 663629) (lf 1711438235534458940) (lf 13087752250)) (node (lf 1450033) (lf 5973401685) (lf 3506487) (lf 136355146301546))) (node (node (lf 909820593553113227) (lf 1414162721943142426) (lf 62129454243881) (lf 3252619)) (node (lf 101715094462601) (lf 127008023060679) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 827433) (lf 63228026200147) (lf 1056881) (lf 128655746220096)) (node (lf 63225878454323) (lf 136903762043033) (lf 3195205) (lf 63225878454323))) (node (node (lf 1812111379) (lf 11658900734477227950108) (lf 1925227) (lf 3473791)) (node (lf 102814874558611) (lf 15638077641) (lf 68727597867061) (lf 16107044899)) (node (lf 3288670217) (lf 8929206032956583854226) (lf 3211543) (lf 16241942642)) (node (lf 3825639445) (lf 990912328639266970) (lf 3359063) (lf 3825639445))) (node (node (lf 1220629) (lf 11806492703664571351072) (lf 68726792478797) (lf 15704653930)) (node (lf 8117414157133615939732) (lf 1679437) (lf 13872528070710125199448) (lf 16644423800)) (node (lf 1053944579064422538) (lf 48934106587207) (lf 3326245) (lf 131956025983066)) (node (lf 101167352135830) (lf 193522637144096) (lf 3473761) (lf 101167352135830)))) (node (node (node (lf 891803995751907463) (lf 105565532897432) (lf 1612345298024710182) (lf 3178861)) (node (lf 118207768879239) (lf 1646787) (lf 13577380161131920359472) (lf 136349643374616)) (node (lf 106113677893777) (lf 925777) (lf 139104597409980) (lf 126456320278586)) (node (lf 12953460911) (lf 66526426882121) (lf 3506491) (lf 138554572243056))) (node (node (lf 10537279629) (lf 103366643761306) (lf 66528037642281) (lf 3506553)) (node (lf 7969822190145161576596) (lf 1035937878814244998) (lf 134706483585203) (lf 136349911810076)) (node (lf 1324087979945549858) (lf 63228026183699) (lf 3187075) (lf 138551351017536)) (node (lf 63225878437907) (lf 1794139) (lf 3342661) (lf 63225878437907))) (node (node (lf 3422773267) (lf 12685107357) (lf 1630362445917274154) (lf 10470162460)) (node (lf 120409073885339) (lf 15638012041) (lf 139104933028083) (lf 12215238710)) (node (lf 163831125205026) (lf 7852466261) (lf 3391773) (lf 16913031292)) (node (lf 1499191) (lf 121510733389981) (lf 3490135) (lf 1499191))) (node (node (lf 116558434312338) (lf 106115490054320) (lf 13429788193594314358860) (lf 16912613500)) (node (lf 2214813719) (lf 14832738507) (lf 136905641238745) (lf 12214362166)) (node (lf 1941675) (lf 1540279456911474710) (lf 3309867) (lf 15435874405)) (node (lf 35737953558581) (lf 63229100089443) (lf 3162467) (lf 35737953558581))))) (node (node (node (node (lf 141841429446674) (lf 66524279136297) (lf 128658297348290) (lf 3457383)) (node (lf 3691192343) (lf 581699) (lf 16980484331) (lf 102264782405656)) (node (lf 1318945) (lf 8707854109071898132620) (lf 136905573990584) (lf 126456051843126)) (node (lf 1941693) (lf 119311441748119) (lf 3309873) (lf 128658296356966))) (node (node (lf 109960827576454) (lf 33539064487979) (lf 127558852821190) (lf 3408241)) (node (lf 1253401) (lf 1745101) (lf 132506990739632) (lf 102265050841116)) (node (lf 319523) (lf 131955422757064) (lf 8658067577) (lf 138550948364346)) (node (lf 132503030849681) (lf 5973286937) (lf 3375425) (lf 132503030849681))) (node (node (lf 936836693155217544) (lf 68723839311931) (lf 132506789404873) (lf 3416479)) (node (lf 1946378259) (lf 7047094345) (lf 133605831098546) (lf 12885426211)) (node (lf 100067236438150) (lf 118211795902611) (lf 3350935) (lf 1597541)) (node (lf 133602945163411) (lf 1558295504352788506) (lf 3342667) (lf 133602945163411))) (node (node (lf 10403111059) (lf 139101174472861) (lf 129758144512202) (lf 12886081600)) (node (lf 1286173) (lf 7181393995) (lf 136355885498580) (lf 14362722390)) (node (lf 12550758539) (lf 16443416787) (lf 3490079) (lf 131955757547606)) (node (lf 1396146674501730326) (lf 995415378645057692) (lf 3473755) (lf 1396146674501730326)))) (node (node (node (lf 1204363) (lf 35737953443865) (lf 860261) (lf 3309929)) (node (lf 5838659603) (lf 1630403) (lf 16175177933) (lf 117657945423896)) (node (lf 270361) (lf 614471) (lf 1711438235534524524) (lf 138550679928886)) (node (lf 11812593834) (lf 14430036119) (lf 3359031) (lf 138553901154406))) (node (node (lf 11476885643) (lf 1414163272303001642) (lf 1908841) (lf 3391859)) (node (lf 84628054252200188107210760) (lf 6912811079) (lf 1990771) (lf 117658213859356)) (node (lf 335907) (lf 1728595) (lf 8658034801) (lf 119859653066816)) (node (lf 132504104607889) (lf 119311441764505) (lf 3522881) (lf 132504104607889))) (node (node (lf 7674638256168252833928) (lf 68723839311925) (lf 131957033582792) (lf 3383707)) (node (lf 3959644179) (lf 15638012103) (lf 68727329415253) (lf 827427)) (node (lf 3288670247) (lf 133605092909203) (lf 3547567) (lf 16107044931)) (node (lf 133053390676114) (lf 14698569931) (lf 3162451) (lf 133053390676114))) (node (node (lf 14161240211) (lf 35738222010401) (lf 1941613) (lf 14630912090)) (node (lf 121508719763613) (lf 129207314768011) (lf 66528306077785) (lf 15704899690)) (node (lf 129205167055019) (lf 16443482325) (lf 3227941) (lf 14630559834)) (node (lf 101717107859607) (lf 1786070) (lf 3375457) (lf 101717107859607)))) (node (node (node (lf 11208302727) (lf 136902151184567) (lf 1612345848116297798) (lf 3457387)) (node (lf 100615582834835) (lf 630857) (lf 62129454063665) (lf 128653061865496)) (node (lf 4362346521) (lf 7583965261) (lf 139104664527069) (lf 117660227125306)) (node (lf 62126769446953) (lf 5973401673) (lf 3522871) (lf 138554169589866))) (node (node (lf 86321394720907) (lf 103916399648923) (lf 66527500755017) (lf 3375481)) (node (lf 119309428072601) (lf 118210990497927) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 827445) (lf 63228026216531) (lf 8657969217) (lf 131954281152576)) (node (lf 32439284424723) (lf 136903762026649) (lf 3227973) (lf 32439284424723))) (node (node (lf 1812127763) (lf 12953559227) (lf 59930565173323) (lf 3506559)) (node (lf 120407060603027) (lf 14027399305) (lf 112434528969722038816768052) (lf 16241279011)) (node (lf 7046832169) (lf 1744981) (lf 3375385) (lf 16643981379)) (node (lf 7852204085) (lf 139103053766869) (lf 3408215) (lf 7852204085))) (node (node (lf 10182981059645553156114) (lf 11806492703664571285536) (lf 68727060930637) (lf 16107307120)) (node (lf 8117414157133615939724) (lf 5436448843) (lf 13872528070710125199416) (lf 16912859260)) (node (lf 1450155) (lf 48934106587159) (lf 3211559) (lf 133055537627226)) (node (lf 101167352037526) (lf 193522637078560) (lf 3490145) (lf 101167352037526)))) (node (node (node (lf 1122313) (lf 136352328261814) (lf 128108608643271) (lf 3244397)) (node (lf 118209782161559) (lf 1679555) (lf 132507057856721) (lf 138548666662936)) (node (lf 106113677861009) (lf 7583965261) (lf 139104597278908) (lf 128655343566906)) (node (lf 11879702673) (lf 66526426882073) (lf 3522875) (lf 136355683172466))) (node (node (lf 13758505101) (lf 102816283967642) (lf 108807456308923179341512744) (lf 3187075)) (node (lf 7969822186296669536392) (lf 1646665) (lf 133605898215603) (lf 138548935098396)) (node (lf 100617059360903) (lf 102157552558725185994768402) (lf 3195139) (lf 14362001475)) (node (lf 92484965266054652776169490) (lf 190221619183690) (lf 3342663) (lf 92484965266054652776169490))) (node (node (lf 5570256915) (lf 16980091067) (lf 1630361895557480490) (lf 1179683)) (node (lf 120409073868947) (lf 8560262142083443769480) (lf 136905641320661) (lf 12483674170)) (node (lf 163834346430498) (lf 5973385237) (lf 3490077) (lf 119861129461846)) (node (lf 31339772796967) (lf 139103053766813) (lf 3211609) (lf 31339772796967))) (node (node (lf 116558702747794) (lf 106115490054304) (lf 139104396091627) (lf 85772107743256)) (node (lf 270363) (lf 15906480331) (lf 136905641238713) (lf 13087719478)) (node (lf 1548465) (lf 1540279456911376406) (lf 3326251) (lf 15704342629)) (node (lf 66524279136309) (lf 106993846205060452603936802) (lf 3309923) (lf 66524279136309))))) (node (node (node (node (lf 1138823) (lf 66524279136281) (lf 133056343859394) (lf 3506535)) (node (lf 5838675991) (lf 614467) (lf 15906726093) (lf 105563317338136)) (node (lf 2214830105) (lf 5436432455) (lf 136904768684216) (lf 128655075131446)) (node (lf 1941645) (lf 14564384967) (lf 3326257) (lf 131956831289446))) (node (node (lf 109961364447366) (lf 33539064487963) (lf 127558852821158) (lf 3457393)) (node (lf 48932092846103) (lf 116561924391106) (lf 132506990543024) (lf 105563585773596)) (node (lf 352291) (lf 114912656949392) (lf 8658067569) (lf 12885450816)) (node (lf 12953460881) (lf 8120901657) (lf 3408193) (lf 12953460881))) (node (node (lf 936845489248239752) (lf 68723570860085) (lf 136904835915977) (lf 3473789)) (node (lf 3959660571) (lf 7047159881) (lf 2007157) (lf 1597475)) (node (lf 126456052433063) (lf 133605361361107) (lf 3449251) (lf 15436636262)) (node (lf 133603213598867) (lf 14832853203) (lf 3359055) (lf 133603213598867))) (node (node (lf 12013723795) (lf 16980091037) (lf 129758144512170) (lf 1179715)) (node (lf 10478020867438799962132) (lf 12175328519691929477186) (lf 138554908754132) (lf 14631157850)) (node (lf 15772115115) (lf 14295916693) (lf 3522847) (lf 133055269191766)) (node (lf 1396146124410372118) (lf 1135028616763703452) (lf 3490139) (lf 1396146124410372118)))) (node (node (node (lf 1597579) (lf 66524816023593) (lf 893029) (lf 3342697)) (node (lf 47832446984211) (lf 1663171) (lf 16980484301) (lf 119856968712216)) (node (lf 532513) (lf 183623811153990) (lf 14020102025498824900668) (lf 105565599039546)) (node (lf 11812593830) (lf 972895731106496662) (lf 3424567) (lf 131957099724906))) (node (node (lf 13624369291) (lf 1414163272303001626) (lf 66528037642343) (lf 3424627)) (node (lf 88520954929289) (lf 6912925767) (lf 64329148555347) (lf 119857237147676)) (node (lf 434211) (lf 50033618231379) (lf 1056889) (lf 12885729344)) (node (lf 1466419) (lf 136903762043081) (lf 3547567) (lf 1466419))) (node (node (lf 1204243) (lf 68723839311901) (lf 136355080093896) (lf 3408255)) (node (lf 6107127827) (lf 13490512009) (lf 68727329415221) (lf 15435874339)) (node (lf 7046766631) (lf 133605361344659) (lf 3383707) (lf 16107724912)) (node (lf 4094074931) (lf 14698569883) (lf 3277139) (lf 4094074931))) (node (node (lf 14161436819) (lf 35738221944865) (lf 68727060930667) (lf 1179749)) (node (lf 6936696433977169445004) (lf 981896882577490058) (lf 66528305946681) (lf 16107552880)) (node (lf 129204361715851) (lf 16443416725) (lf 3260709) (lf 126458467762266)) (node (lf 100617327796375) (lf 5973352481) (lf 3408225) (lf 100617327796375)))) (node (node (node (lf 11208417415) (lf 136901614297241) (lf 1612345848116297766) (lf 3506539)) (node (lf 118207768879251) (lf 696397) (lf 13577380161132188991568) (lf 131951596797976)) (node (lf 88521223381137) (lf 663625) (lf 139104664395965) (lf 119859250413626)) (node (lf 167130062790696) (lf 8120901719) (lf 3359035) (lf 133057014022256))) (node (node (lf 9731940491) (lf 103366643826858) (lf 66527500754985) (lf 3424633)) (node (lf 6789122479188201341064) (lf 127008023044231) (lf 134706483716307) (lf 131951865233436)) (node (lf 1315106070263562274) (lf 50033618214931) (lf 1056833) (lf 133053792796736)) (node (lf 63225878470707) (lf 136903761928345) (lf 3260741) (lf 63225878470707))) (node (node (lf 3422740499) (lf 106115557187741) (lf 1630362445917470794) (lf 3539327)) (node (lf 102814874558603) (lf 15638143177) (lf 112434676543674628493180980) (lf 16643981347)) (node (lf 7046897705) (lf 5973385299) (lf 3490073) (lf 16644595832)) (node (lf 4094074901) (lf 121510733455517) (lf 3424599) (lf 4094074901))) (node (node (lf 86321931657363) (lf 11806492703664302850080) (lf 13429734148749317144652) (lf 16241524850)) (node (lf 8117414155484147122316) (lf 5436448781) (lf 13872528070710125068344) (lf 102266795671606)) (node (lf 1548459) (lf 48934106488855) (lf 3309863) (lf 136354072559706)) (node (lf 100617260679318) (lf 1585337443484827680) (lf 3514795) (lf 100617260679318)))) (node (node (node (lf 84122371432583) (lf 136351858475160) (lf 128108608643239) (lf 3309933)) (node (lf 118209782145171) (lf 1745091) (lf 132507057856689) (lf 10469269532)) (node (lf 105563922071704) (lf 7583965257) (lf 139104060407996) (lf 131953878499386)) (node (lf 16174686383) (lf 8120901717) (lf 3277117) (lf 138554706460786))) (node (node (lf 13758603405) (lf 1548349) (lf 108807751456828358694338600) (lf 3219847)) (node (lf 7969822190145161576584) (lf 5973286983) (lf 134156727894226) (lf 1425443)) (node (lf 127005875364007) (lf 102158438002440724053245970) (lf 3260675) (lf 14362894422)) (node (lf 92487031319405306755432466) (lf 1558295504352788506) (lf 3162443) (lf 92487031319405306755432466))) (node (node (lf 5570453523) (lf 139100906021021) (lf 130307900334283) (lf 1425552)) (node (lf 120409073868939) (lf 1663051) (lf 139104664576213) (lf 12886327360)) (node (lf 12550791339) (lf 7852433429) (lf 3359007) (lf 14362124374)) (node (lf 11437233557518980268054) (lf 139103053717661) (lf 3293529) (lf 11437233557518980268054))) (node (node (lf 1237015) (lf 106115489988768) (lf 132507057873101) (lf 10200834072)) (node (lf 270359) (lf 14832771277) (lf 136905641107641) (lf 117659958689846)) (node (lf 1450125) (lf 1540278906820018198) (lf 3178801) (lf 16107044965)) (node (lf 35737953558569) (lf 106994141352965631956762658) (lf 3342691) (lf 35737953558569))))) (node (node (node (node (lf 1204359) (lf 35737953542169) (lf 133056612294850) (lf 3178857)) (node (lf 47832447000599) (lf 680003) (lf 139104396091597) (lf 10201096216)) (node (lf 4362346525) (lf 663627) (lf 2072701) (lf 131953610063926)) (node (lf 96768768688294) (lf 14430134471) (lf 3162419) (lf 133056342933606))) (node (node (lf 11476770955) (lf 33539064422427) (lf 127558852591782) (lf 3482023)) (node (lf 84626873552489231146975240) (lf 1630279) (lf 132506722107568) (lf 10469531676)) (node (lf 417827) (lf 131955422757008) (lf 1056893) (lf 13087801408)) (node (lf 16174817457) (lf 103972048106303450790821912) (lf 3440961) (lf 16174817457))) (node (node (lf 936845490254913676) (lf 68723570860061) (lf 136905372803273) (lf 3506557)) (node (lf 6107144219) (lf 14027399367) (lf 68727597867123) (lf 14362001443)) (node (lf 126455515504774) (lf 133604958691475) (lf 3482023) (lf 15704342595)) (node (lf 102266796662930) (lf 14832853195) (lf 3457359) (lf 102266796662930))) (node (node (lf 14161207443) (lf 1581121) (lf 129758144315562) (lf 1597584)) (node (lf 10478020867438799962124) (lf 129207314784459) (lf 138555110105300) (lf 1425509)) (node (lf 15771984011) (lf 14832836821) (lf 3178789) (lf 136353804124246)) (node (lf 101717107957927) (lf 1135028616763637916) (lf 3539291) (lf 101717107957927)))) (node (node (node (lf 1597587) (lf 66524816023577) (lf 958565) (lf 3359083)) (node (lf 5838921751) (lf 1728707) (lf 1974385) (lf 10201374744)) (node (lf 2214830105) (lf 1712209) (lf 1711438235534524476) (lf 12482797626)) (node (lf 11745444006) (lf 1777753) (lf 3473719) (lf 133056611369066))) (node (node (lf 13624500363) (lf 1414163272302936090) (lf 62129454243913) (lf 3309941)) (node (lf 101715631349911) (lf 12027736550504451858498) (lf 1666395641519816786) (lf 10469810204)) (node (lf 434217) (lf 63227757764691) (lf 8658034753) (lf 126456722931776)) (node (lf 32439284441139) (lf 119311441666201) (lf 3178821) (lf 32439284441139))) (node (node (lf 1543675923) (lf 11658630518499585720348) (lf 136355549880520) (lf 3441023)) (node (lf 6107389979) (lf 14564335817) (lf 68727597867093) (lf 15704342563)) (node (lf 3825606697) (lf 8043744303020015894674) (lf 3178773) (lf 16241279043)) (node (lf 4094107701) (lf 14698504347) (lf 3342675) (lf 4094107701))) (node (node (lf 7748434236364146507923) (lf 11806492703664571351088) (lf 62129722712141) (lf 15436218470)) (node (lf 8117288054694580748428) (lf 1053962173196812426) (lf 66527500640313) (lf 16241770610)) (node (lf 129205167022219) (lf 1761367) (lf 3309861) (lf 128657491050586)) (node (lf 101167352135846) (lf 193522637144144) (lf 3440993) (lf 101167352135846)))) (node (node (node (lf 13356032135) (lf 136902151184537) (lf 1612345848116068390) (lf 3539307)) (node (lf 100615582834823) (lf 11953940565911115726914) (lf 13577380161132188794928) (lf 133051108442136)) (node (lf 106113677893785) (lf 7583965257) (lf 139104597410012) (lf 12483076154)) (node (lf 167133284016168) (lf 5973401625) (lf 3391803) (lf 136355548954736))) (node (node (lf 10537246859) (lf 103366643826842) (lf 66528037642313) (lf 3449251)) (node (lf 7969714099905612644488) (lf 963880284776317062) (lf 134706483716275) (lf 133051376877596)) (node (lf 1368103) (lf 63227757748243) (lf 3162371) (lf 136352327729216)) (node (lf 63225610002451) (lf 1117012018828214424) (lf 3293509) (lf 63225610002451))) (node (node (lf 5570224147) (lf 139101174472891) (lf 1630362445917470762) (lf 10201727000)) (node (lf 120407060603019) (lf 14564270217) (lf 112434676557187076642734132) (lf 16912449571)) (node (lf 1400875) (lf 7852433491) (lf 3375389) (lf 16912449603)) (node (lf 7852236853) (lf 139103053766861) (lf 3473751) (lf 7852236853))) (node (node (lf 117108525703317) (lf 106115288670369) (lf 13429788191944845590604) (lf 16644178040)) (node (lf 8117414157133615890572) (lf 14027432139) (lf 13872528070709319761976) (lf 105565330604086)) (node (lf 1400973) (lf 1540279456911474758) (lf 3244331) (lf 138553095848026)) (node (lf 1515577) (lf 1859683) (lf 3539297) (lf 1515577)))) (node (node (node (lf 110511187370119) (lf 136352328261784) (lf 128108608413863) (lf 3285391)) (node (lf 118209782145159) (lf 1679561) (lf 132507057660081) (lf 11678220316)) (node (lf 105563922071696) (lf 132505178579089) (lf 1139544861982818492) (lf 133053390143546)) (node (lf 106114751783057) (lf 5973385241) (lf 3326269) (lf 138555109113976))) (node (node (lf 97317584773257) (lf 35738222026805) (lf 108807751488355205353373736) (lf 3375485)) (node (lf 7969822190145161560200) (lf 7047028807) (lf 134156727894194) (lf 12214255651)) (node (lf 127005338427527) (lf 102158438020455122562727954) (lf 3293443) (lf 14630469699)) (node (lf 102816619585683) (lf 190221619183642) (lf 3244363) (lf 102816619585683))) (node (node (lf 10403094675) (lf 12953559197) (lf 130307900334251) (lf 12214992950)) (node (lf 981870491076804746) (lf 6107537483) (lf 139104933028053) (lf 1425475)) (node (lf 11745452171) (lf 14564368595) (lf 3408159) (lf 126458199326806)) (node (lf 1396146674501828646) (lf 139103053652125) (lf 3359067) (lf 1396146674501828646))) (node (node (lf 1677910035) (lf 106115221553312) (lf 16175177963) (lf 11678187544)) (node (lf 221207) (lf 15906611405) (lf 136905574121688) (lf 119858981978166)) (node (lf 1941681) (lf 14564384979) (lf 3211569) (lf 16643981413)) (node (lf 35737953558553) (lf 106994141370980030466244642) (lf 3359079) (lf 35737953558553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa923d0c3190619 0x192c2ff47a3859e 0x1e9e325855c8f4b 0x1ea621683a50d21) (w 0x1a523d5c64b0b45 0x4023d6c797074a 0x152c2d547af819e 0x1ec631b86348b57)) (q (w 0x100421145a78b4e 0x1ed61d782a48f67 0x18d43dbc6370bdd 0x1eee08683f48f73) (w 0x17aa3dec42d09e1 0x192429047bf8f4e 0x192c31947c18a9a 0x1f1632586488f87))) (q (q (w 0x1f2629087c78bd6 0x192c2ca47cb87ea 0x16dc2f4856e8b2b 0x1f3e14b87cd826a) (w 0x10643e8c5470c05 0x1f163e286328fa7 0x1f0c2c547d58a42 0x1f5e17b87a28f87)) (q (w 0x15923ecc3030549 0x18c430d47db8a96 0x11de14b84770b66 0x7ca3eec16b031d) (w 0x14823efc0970276 0x152c32a47e18ca6 0x1f962b287e38a42 0x1f2a3f3c2410d69)))) (q (q (q (w 0x13bc24c47e9872a 0x1fae0e2801089df 0x77a2c3c63b0b0d 0x90c13747ed8402) (w 0x1fc60ce84a28fdf 0x1fce235846d0ee2 0x5843fac19d0315 0x5d40bc85188fef)) (q (w 0x1fee2ca85a28ff3 0x14123fec47b0941 0x136426047ff8762 0x1ce412a87229003) (w 0x98c12e870c9007 0x111c27f48039006 0x201e39e8010900b 0x16a4404c5f50be5))) (q (q (w 0x171a406c3f31017 0x17d42e445c78c4e 0x15162a2858c8b93 0x16922c6c7bf07e5) (w 0x42407c6410c86 0x177a408c0d301ae 0x20562f588138c96 0x165a40bc5490b31)) (q (w 0x205c2f245978c86 0x206629a870c902f 0x4240dc5350e55 0x204c31f481d8e82) (w 0x20863ac8010903f 0x42411c7270021 0x5ec13f48258e22 0x20a63278520904f))))) (q (q (q (q (w 0x9f23f1c7e30b25 0x98428e882b82fe 0x1ed61d587b4905b 0x162a417c13d0311) (w 0x6b411648318c96 0x78c2a485909067 0x18dc2ea48358ac6 0x20e61bd8561106f)) (q (w 0x158241dc64b0ba1 0x1bec008483d8a8a 0x21060af818a907f 0x210e130819904f9) (w 0x1ca437e82010ecd 0x211e09e81f4908b 0x1c22424c3d70549 0x17aa425c6fd072a))) (q (q (w 0x190c320484d9076 0x15262a48562909f 0xa5a2b1c21503e1 0x98413e48518b5e) (w 0x4d42a1857090a7 0xa5c0e887cc8a87 0x15c60b4818e83a3 0x57411a81e7031d)) (q (w 0x215626c85028f9b 0x94c13c81730469 0x8dc015823490af 0x202e405827290b3) (w 0x119a42dc16b0311 0x20dc1bd485d82d6 0x21860d0827890bf 0x1192431c4d9097d)))) (q (q (q (w 0x4f40c648658802 0x21a632585c490cf 0x1cda435c6430bc1 0x1e62436c5290a46) (w 0x13fa437c78b0882 0x14b439b487189b2 0x14b438448738a6a 0x21de0d3827c90eb)) (q (w 0x4f4213487984c2 0x21f609e818e90f7 0x21fe12182410d75 0x148413987ab0c91) (w 0x10a2440c24d0f57 0x42441c28b0522 0xb4422648858dc2 0x1ac2443c4a50946))) (q (q (w 0x194a444c719018a 0x14b43cb46538bea 0x6fc0f8488b8a62 0xb54253488d8126) (w 0x151c312488f859e 0x1b8c1ca86f08a8f 0x5d40c184669123 0x2256325860e9127)) (q (w 0x18b244bc1910319 0x9c020462d8c6e 0x22660ae818a804f 0x8b244dc5a304e1) (w 0x227613887fb8ff6 0x159c44fc63b0a6d 0x13d2450c1350006 0x190c31548a3874a)))))) (q (q (q (q (q (w 0x14e429b80028c57 0x153430784568a6f 0x153642786228a73 0x183e0f187c309ed) (w 0x188e0ff82010d31 0x1f0e36c82010db9 0x143a2a5c54b0b35 0x814451459b898e)) (q (w 0x22962ca863e9147 0x229e015802d08d1 0x128c25282d10649 0x22ae0b5818a9153) (w 0x22b6262823d0a35 0x1d52457c47b0a2d 0x2122458c7270402 0x189c309484987a6))) (q (q (w 0x22ce0bf818a8c27 0x5d445ac17b0315 0x145a45cc51d116f 0x6d411648bb89c6) (w 0x18463218610917b 0x128245fc54b0455 0xdac28e48c188d6 0x172e31d85ca9187)) (q (w 0x10ac20948c58b5e 0x16f631d85bc918f 0x1cda464c46d0a21 0x11b424b48cb840a) (w 0x233e31b8600919b 0xa92468c2470d49 0xac0c548d386ce 0x235e22684a091ab)))) (q (q (q (w 0x13fa46cc3610549 0xfe439848db89ca 0x131427f48dd8e5e 0x238622584fe91bf) (w 0x7d2471c61308b1 0x64413f48e5828e 0xc44f85ae91cf 0x6cc45045af852e)) (q (w 0x139a0d7c1af0367 0x87413d489f8a2a 0x23ae1fb84be91d3 0x8ea476c1c103e9) (w 0xda428b48ef8382 0x149c29a873891e3 0x23d616482b691e7 0xf9a405c80b07e1))) (q (q (w 0x18a21f2c3e50546 0x59411d43e78bea 0xdac25e48f78382 0x23ee3fd827291f3) (w 0x23f604e809f0021 0x40247fc7bf07e1 0x7042614901810a 0x2416321855e9207)) (q (w 0x1f1629087c509e9 0x1f241f84907898e 0x242e435864c9213 0x149c486c5210776) (w 0x244616f85ae921f 0x145a489c4010979 0x93413849158306 0x11b422a49178a52))))) (q (q (q (q (w 0x246e22084a69233 0x24761bd884d07e9 0x178248fc11704f5 0xf043d78905920a) (w 0xcb42d74921819e 0x19442904923866a 0x180c492c6270ca3 0xb8c06383c08c07)) (q (w 0x129c0bf84a0924f 0xfc413584f49253 0x178e31385e29257 0x4fc313c15f0021) (w 0x1efe3df83f4925b 0x20e2497c0c50201 0x24c64808085072e 0xe54263892b0a1d))) (q (q (w 0x24ce40a83f09257 0x12fa1f3c3e70be5 0xc7424a49358382 0x120c2734937885e) (w 0x50c0f385051273 0xd3c21284bd0986 0xadc47a82a10596 0x113a47ac40108ca)) (q (w 0x24f626d893b88fe 0xd7c0f385031275 0xa9449e84bd097e 0x18942f183c29277) (w 0xc6436d8495019e 0x178e372832b11ee 0x14ac2f189390979 0x110c22286ed0de2)))) (q (q (q (w 0x10ac0a1893b0542 0x100437084230852 0x40c13845e388d6 0x3bc11e86dd0f86) (w 0x1a7c47b823904aa 0xf0406780c70db6 0x190c32585a50bbe 0x14b428586410c7e)) (q (w 0xdb41b586f10de6 0xa9426284db09ba 0x23d41c382b1097a 0xb423586e50bc6) (w 0xb7417582e90052 0x1004370846908ca 0x5bc0e340298016 0x2c20080290986))) (q (q (w 0xe341d5867e85d3 0x7822f1c07d0106 0x13042fa81ad0b22 0xe3405583690aaa) (w 0x19fc05083a5040a 0x13022aac6d90bc6 0x224c13d48f5835a 0x117c01a803091ef)) (q (w 0x1f8c0f040358986 0x1f0c01a81ad0fc7 0x2b436c865d11ee 0x2c2aa83ab071a) (w 0xba415c85e30036 0x1b7200dc6d90dc2 0x6c081810d11ee 0x224c415401b87d6))))))) (q (q (q (q (q (q (w 0x192c2f583f0806b 0x13040d681e10b16 0xe341c783690216 0x131447a40ad8106) (w 0x18cc2c884f503c2 0x17442ec864b0bea 0x1b8c156839b06f6 0x2c0508083015a)) (q (w 0x19fc10282e90dd2 0x155c07240ad8db2 0x8e42ae823d0c96 0x31c22f81c70202) (w 0xdb434f84bd0982 0x1a7a038c07100ee 0x40c08480bf00ee 0x155e3f281008aab))) (q (q (w 0x4542aec69f018e 0x1c62aa8071017e 0x104021849f0645 0x157415183238066) (w 0x2bc01a86dd021a 0x1c632e800b00e2 0xeac1c680b10035 0x1b8417482b9015a)) (q (w 0xeac1c685e300e2 0xae437280ad0db2 0x78200dc6e105d2 0x11ec3794071907a) (w 0x6e00d83ea815b 0xe32058c1ab0db9 0x11fc470449f8752 0x14040fb81e08aab)))) (q (q (q (w 0x164430284130856 0x15761bd85d90bea 0x19fa2c5c1ad0db2 0xab42c583b3010e) (w 0x15541c783a90dc6 0x136c25e84c107ee 0x1bb22c5c6e90db2 0x14ac29180ad815a)) (q (w 0x17543db83f08f87 0x23c34f837b0212 0x1b8c1ea82ad1122 0x1f0c00d83e907a2) (w 0xba4374858b0de2 0x8ec36d401b8db2 0x14c429380ac8b17 0x1ede3df8100815b))) (q (q (w 0x1efe26d83a90aa9 0x1b72415c3190929 0xd6081810d006a 0x20f62f187e50202) (w 0xecc33f80870ab9 0x13040d68555071e 0x157636c86e909b6 0x23c41cc8390201)) (q (w 0x1a7a47bc0c111eb 0x1b8408483eb1022 0x1b8c44888f71273 0x20f437182ad0aba) (w 0x11a41fb80c10db2 0x1b8415c801b0056 0x157241ec2e90dd2 0x1bc43df86e3055a))))) (q (q (q (q (w 0x11a41fb883d0f86 0xba4374801b0056 0x136c48987be8037 0x5be0b788ee85d3) (w 0x1f41c6838f1211 0x1b6c06781010abb 0xfa4372816f0fca 0x26c1d5838c82df)) (q (w 0x5bc3dfc10b0cfe 0x5be00d86e10572 0xfd2014c1670051 0xe941f84167862a) (w 0x3042ae8556907b 0x1b8415c816f0f7e 0x1bb20b7c01b0052 0x1a7a2aec3f50632))) (q (q (w 0x40c087865d0646 0xecc33f80251212 0xa8c26d8555071e 0xee41f543238052) (w 0x23de44889088f7f 0xf441ea81090d3d 0x23de47b87bf0dca 0x24c2191c16f0646)) (q (w 0x15541d9867f0216 0x1ba415680c109b6 0x53409c49318052 0x17d430284190826) (w 0x173c19f83770bb2 0x15042f485a10aea 0x1b7c04580030a7e 0xfac1dc88390d7a)))) (q (q (q (w 0x224437182ad0182 0xfdc0ec83530956 0xa4374802b08d2 0x1b8c19189311272) (w 0x6e056801b02de 0x190c014c64d0a41 0x18fc285416f8c82 0xc8e29086490c96)) (q (w 0x137437886f30f86 0x117425e84c509b6 0x176200dc46b0036 0xdec329c5210ca6) (w 0x21c498c2ad1073 0x1ba41c783b30cfe 0x12f437184010aaa 0x8ea174c4db05d2))) (q (q (w 0x117e3f584c308be 0x24e61d580950719 0x40436d80c108bd 0x24e433f810b0f5e) (w 0xae437285e30fca 0x1b8400d801107d2 0x178e3f287ae88bf 0x242249cc5ed07e1)) (q (w 0x1b94408869f0212 0x23dc37088910f7e 0x11a2174c2e908be 0xae41c6481182f2) (w 0x17641bd48f791fa 0x1f8433f85f50736 0x70c037807d0126 0x239247ec6e10022)))))) (q (q (q (q (q (w 0x1b8c15688fd00c6 0x136c1b686f111ee 0x1b640e184c106d2 0x100437480ad05d2) (w 0x1b8400d80111022 0x2244047885e80c7 0x1b8c15685210c9e 0x70c36c86e908be)) (q (w 0x136c37887c30022 0x1b8422e84bd0986 0x108a174c01b00c6 0xba41f482b7127a) (w 0x18c22e84bd05da 0x6e15186e10036 0x1932031c25d0d3d 0x1bb2174c6410c86))) (q (q (w 0xfcc18c845f88fe 0xd43f085f50be6 0x19062dc8296806b 0x192c31987bd08bd) (w 0x117e26285210c92 0xbb242fc08f1071 0x1bc2472c2a30dc2 0x224425e84db08be)) (q (w 0x12f426d88e507d2 0x14374803508ba 0x5c21240358036 0x12f449e842308bf) (w 0x2b401a48e58802 0x104a00dc01b11ca 0xd6376842d0c06 0x1762056c80f0a21)))) (q (q (q (w 0xba428846038bea 0xc3c18642e98a42 0x23962a58654901f 0x164a47bc5210462) (w 0x7dc27945938b5a 0x12541f383ee91fb 0x24f611a86da9277 0x17cc2fa86470a21)) (q (w 0x250629386f2927f 0x189624a89250c49 0x10ac32788cf0825 0x121415249258a42) (w 0x6e370801b1287 0x24f24a2c81507e5 0x19fa49ec23d0486 0xd8c4704947842a))) (q (q (w 0x1b8424282a506be 0xc6431249498036 0x1bc4216846b0a62 0x252637486ed1292) (w 0x4024a5c3451285 0x1f5427b494d811e 0x43413e86dc8fab 0x10b4209494f8206)) (q (w 0x254e329837692a3 0x22c48880ff0785 0x18dc2f085d506fa 0x1484326864f0c86) (w 0x155437889530732 0x1b9c35e86df055a 0xd8c1af83530656 0xd0437183450dca))))) (q (q (q (q (w 0x1b844a4847d054a 0x1bc21ccc6e90036 0xd8c1cc87c30aaa 0x252423e82a506be) (w 0x7c21ccc01b0dc2 0xd8c4a1455580ce 0x146a2f0c5030bab 0xa941b0864d922a)) (q (w 0x1b6248ac48109b2 0x16cc14b4943928e 0x1b842ea801a8b67 0x17ac4a783f08bab) (w 0xb741dd85df0c96 0x5fc0bc818308d2 0x6c1cc84010656 0x1b6404781e08bbf))) (q (q (w 0x17d433f8591042a 0xeec37185e5072e 0x11a415282dd0682 0x7dc0d68179090a) (w 0xe3c2ea85e1097e 0xe64200832b0bbe 0x1b92242c6e10036 0x6c37084851296)) (q (w 0x12542a6850a890b 0x109400b82b68a9b 0x113c21145918846 0x177e21584948bab) (w 0x192c31085910632 0x1b8c44883770ba2 0xcac23586e1070e 0x175415386ed0036)))) (q (q (q (w 0xe661cc8401090a 0xe62242c44109fd 0x24544a0439988fe 0x1b841cc87c30de2) (w 0x1f241f7401b8036 0x178626c85168733 0xe623e1c2dd08cd 0x247a48ac319071e)) (q (w 0x1a7c36e8217104e 0x42c084810d0cfe 0x192c2f583f30206 0xc64413c5210c92) (w 0x7402149418dda 0x1bb429889408087 0x25262258504928f 0x104a4a5c4c50a1d))) (q (q (w 0x33c1e0495587ee 0xdec42683ee92af 0x25662db8296909b 0x15bc20985e90556) (w 0x53c25e813507ee 0x126426284cf09a2 0x181431487bd09ee 0xfbc2f985f50c72)) (q (w 0x18a618c842d0a56 0x12f231cc3f70979 0x17ac1f7495b89ce 0x104c2ff864b12bb) (w 0xc64374842d0a56 0x14ac4ae45ff8dda 0x4340a5819492bb 0x18041f98499082a)))))))) (q (q (q (q (q (q (q (w 0x192c31b85eb0c42 0x14840cac6490c9e 0xa5c2db85e90b06 0x18a41fb83a1073a) (w 0x1af436f850712b6 0x1bc4216852b0dce 0xe7423b45838632 0x18844ae84950742)) (q (w 0x10b429586e70dbe 0x192429585208b6f 0x1bb418c85b70c96 0x160c22886e905e2) (w 0x1ba437686f105e2 0x160e37082a5128e 0x104c20c814d087d 0x180617c8892887f))) (q (q (w 0x193e26c85e10a32 0x12944a3c1a90cb9 0x257e413895d861e 0x160c32786f30a4e) (w 0x193e00d86e1054a 0x33c06380630db5 0xcd4196891080c7 0x104c18683770866)) (q (w 0x192c30285c50ba2 0xfbc2f985eb0bea 0x19722e8c2ad0a5a 0x193c46b8961863e) (w 0x160c37082a50036 0x193e46282968b07 0x231636e81ab0cb9 0x17d42f24963821a)))) (q (q (q (w 0x239647285208bcb 0xea4470801b12bd 0x127a4afc58309b6 0x2484002807d0572) (w 0xb7417686dd0222 0x224c130869f0db6 0x178428c83dd04b6 0xee4151801b0dc2)) (q (w 0x257a24fc58309b6 0x127e24f86f30a4e 0x1efa4afc10b1211 0x98436e449f893e) (w 0x149c37985190a6a 0x42c48e47bf89b6 0xe3c1d9867f010a 0xab437688e10632))) (q (q (w 0x181446349658dd2 0x176418785f50942 0x214085837b123a 0x17661c783b30cfe) (w 0x25942ec892509fd 0x1b941f486e3055a 0x12f41fb87bf093e 0x160c374801b09b6)) (q (w 0xd601a86e8893f 0x10b431484731275 0xf4c28b45d98632 0x118c01782ec87a7) (w 0x2394116462988ca 0x1ba44a886ec8f7f 0x12f41fb85fe924b 0x17422ffc6e9055a))))) (q (q (q (q (w 0x174637386bd0dbe 0x235c19281a9110d 0xa8c44885ff1277 0x160c24f86e30de2) (w 0x24ec37645ff8036 0x1b9c35e86df0bb2 0x137437988910dd2 0xa8c378852d0bfe)) (q (w 0x17fe24f801b0b06 0x12542dc8473052d 0x192c2c286210b42 0x17643248195057a) (w 0x1af436f8521006a 0xc64374842d0dce 0x1f41c640358dda 0x15944928101054e))) (q (q (w 0x17dc2fa85ad0c0a 0x1a7c08483f30be6 0x145c1ee806306ce 0xc6401a86f30a32) (w 0x65629683530dda 0xfca2b2c963110d 0x15942c2c5210f8e 0x6542b2c8d7061e)) (q (w 0x9e20cac6f10a5a 0x159401a45ad847a 0xfdc0ca84dd0de6 0x17fc1f486e50c52) (w 0xd4c24f86f10a5a 0x6c37085830546 0x148448583be806b 0x127e21584a2832b)))) (q (q (q (w 0x1e822b2c2ad0619 0x10ac2784583855a 0x1bc437085911122 0x176603280108b73) (w 0x192c31983e90b71 0x1b8417687a10b8a 0x175415386ed05ba 0xc3c1fa45c5805e)) (q (w 0x5cc2f7894f094a 0x22442dc86350c6e 0x5d437082ed07d2 0xa8c26d85c5005e) (w 0x118c43284bd098a 0x16e601a801b0802 0x90c11588a50a1d 0x59413c86db0dba))) (q (q (w 0x13140ab84fb02e6 0x70c0a145c5835a 0x108c21280170022 0x1474379895b0b8a) (w 0x130c0178175097a 0x16e415282f910ca 0x6c20084630dc2 0x110425045b9806a)) (q (w 0x1bc426c86f28b8b 0x12f42dc852d0a4e 0x7ba01ac0350802 0x140a2dcc1f1002a) (w 0xa4420245f38426 0x17fe030807a880b 0xada1a7c28f069d 0xa3c1a842b78516)))))) (q (q (q (q (q (w 0xbb614682ec86a3 0xbba15cc28b0571 0xa343eb42ef851a 0x18d61b5889e8c0b) (w 0x1ef20adc12502b5 0x102c21d46378a56 0x135620784d48877 0xaba324c5350f75)) (q (w 0xa1417242af8506 0x10f6205843c85cb 0x134a26bc40f09ad 0x49c0de44d3881e) (w 0x6ee09381ba837b 0x11e209cc1230271 0x103423a4479881a 0xcfe143833e88eb))) (q (q (w 0xcf219dc2870675 0x4940ac433d850e 0xff609483fc82b3 0xffa1fdc12907f5) (w 0x14b445143ff8252 0x1eee14289108c97 0x248a3dec5351015 0x14a444047c7850e)) (q (w 0x14fe29f80028faf 0xa2a0c5410005 0x14f4001453b8a76 0x14f62b381348007) (w 0x4d22b3c5690269 0x15b409a45698ad6 0x4d62b781348ad7 0xa5a2b6c5b1052d)))) (q (q (q (w 0x195429042978b6a 0x156632185588a43 0x17e22adc5f50ab5 0x18f429d456f8c76) (w 0x159e31e85668a77 0x15a22b6c63d0ad9 0x18c42d945698c62 0xe30f80028b63)) (q (w 0xa5a2b5c61f0ad5 0x17a42e042978c3e 0x16d62f485dc8b67 0x256229fc5e90a7d) (w 0x16842bd45c18bd2 0x167e2d0859e8af7 0xff22a0c5a10a81 0xa241fd43fd8512))) (q (q (w 0xffe14483fe87f7 0xfea1fec40907f9 0x10241ff43fb8812 0x1686148840287ff) (w 0x422eec2910021 0x1d0c00845e98d8a 0x17e63a280108beb 0x4230fc74d0021)) (q (w 0x1d5400846318d52 0x18f63a480108c77 0x1fba321c6670021 0x149c48446558a52) (w 0x1b1629385848d53 0x8b22b2c2e30ac9 0x113425347438b2e 0x71a3f7c8d702fe))))) (q (q (q (q (w 0x32434f480b83d2 0x227e43580289103 0x1292451c2e31219 0x1b425f48a585fe) (w 0x10d43e7490b869e 0xac06f44338866 0x8da491c2371223 0x24ee11d892582ea)) (q (w 0x157a4a8c7c10b45 0x121c46b47438e86 0x23e61b088f892b3 0x259625f83630985) (w 0x1bb448c86130ca1 0x60c28d49678dd6 0x25ae045854092d3 0x324288881f0781))) (q (q (w 0x136c242496d848e 0x25c612f827c92df 0x18e24b9c89f124d 0xfdc22a49758656) (w 0x2b6056827292ef 0x1302033c067069d 0x5040f9497989ce 0x25f64a8827492f7)) (q (w 0x10ac13a85a709ed 0x169e25284a10322 0x13024bfc5410b9d 0x260e0d689818656) (w 0x7c24c2c48d0a39 0x6b44754987843e 0xba623682e891d7 0x2b24c4c4411251)))) (q (q (q (w 0x1284253846b0322 0x7dc2d640ad8882 0x70449288ee8b5b 0x262e19c87ba924b) (w 0x143a4c6c3bf0782 0x11ac285498f82de 0x245e4a889169323 0x12924c9c95104e1)) (q (w 0xccc0ca499588fe 0x1a7c1b680f0832b 0x30403180c70a36 0x239e4738496932f) (w 0x10ea4ccc5c10c15 0x1f3a4cdc5670c12 0x64424c499d88e6 0x2686129827c933f))) (q (q (w 0x145a4d1c46d0929 0x19324d2c4df0906 0x25344a149a789be 0x26a626285029287) (w 0x1eaa4d5c50f03ee 0x31c1df49ad8486 0x247e108891e935f 0x1bb44d8c3190731)) (q (w 0x26d640483ee9367 0x9ea4dbc2650a39 0x1b7433f82630422 0xf024dcc10d0216) (w 0xbe423149bb80c6 0x26fe4b184a8937b 0x121c1f78909061e 0x10ea4e0c7e11012))))))) (q (q (q (q (q (q (w 0x12f430484030822 0xb0c188832b0ada 0xd4c26e83ef0776 0x10ac0aa89c1054a) (w 0x1ec4435880909e2 0x20a401487e10f8a 0x1b9c37086eb05c6 0x123c37786e50dbe)) (q (w 0x243616e890c8587 0x1ba446b830f0ba1 0x6c37883f70802 0x243648684628ba3) (w 0x6c01a832b0ba2 0x1bbc37286f10586 0x11e422a42c38dc6 0x16c41fb861b08f3))) (q (q (w 0xcb418a8311097a 0x20241dd83ef0656 0xa43f0886b0c22 0x123c36f86e705c6) (w 0x26f431449c1898a 0x1bac00d85d1115e 0x1b8c16184c51382 0x1bbc37986e50dc2)) (q (w 0xfdc26e84bc8587 0x11ac2438455054a 0xfbc195830f0942 0x2024278842b0776) (w 0x1f843d8886b0c22 0xb8c37088290052 0x26f60bd84a48ba3 0x121c28b851905fa)))) (q (q (q (w 0x17ac40989ba9383 0xc3c4de49c387de 0xcf24e1c5191386 0xc5418889c58c9e) (w 0xeec1e083ef00b6 0x115430a85e51012 0x174437749c788d6 0x235c17e88ae8ba3)) (q (w 0xa944868401096a 0x6c01a832b0682 0x1bc437085d10dd6 0x271c4e145d18dde) (w 0x12f437583f705c6 0xa941a98341006a 0xdbc2e884c51382 0x1b9c37089b30586))) (q (q (w 0x1bbc37986e50dbe 0xeec18283ee8587 0x20dc435880906ee 0x174641480290fc2) (w 0x10ea457c2af0f41 0x24363e284f102aa 0x20a43d883f9095a 0x16c4304861b08f2)) (q (w 0xb8c45183310ada 0x12924e1c0290c22 0x270c375847b12c6 0xfbc18783150622) (w 0x1b9c3f089091012 0x26c437686f30dbe 0xccc2e849c78de2 0x1b944e382c29393))))) (q (q (q (q (w 0xce42a085ba8587 0xb8c45188af915e 0xeea4e3c7e10b92 0x262c25748af915e) (w 0xb7c2e085fb07f6 0x13ac21689c7115e 0x1af436f86e7092a 0x18b41ce83950742)) (q (w 0x1724014886b1052 0xc643e086210fc2 0xf741ef82a4938f 0x98c4e6c51d1397) (w 0x424086869f0dba 0x271c23589cf8dc2 0x1f84404831907e6 0x265c1ee869e93a3))) (q (q (w 0xb8c4cbc3c1124e 0x121c23d82a50dd6 0x25741f949d38dc2 0x275e19588a293ab) (w 0x1bb44e989cf13a9 0x2024014886b13a2 0x214c36e49d18fc2 0x18c4e6869e90a7)) (q (w 0x18e1e086e1018e 0x273637889d10dc9 0x20241e080fb07e5 0xb8c01487e110d6) (w 0xc6400d86eb13a3 0x20244e783f293a7 0xb741dd49d98fc2 0x100419589db88c6)))) (q (q (q (w 0x274c4ec49dd806a 0x265a4efc6e50632 0xfdc22a86150bca 0xb8c26e8341097a) (w 0x6c24386eb054a 0x27524cbc6e108d6 0x1f844ec880907da 0x1b944ef86ed132e)) (q (w 0x1bcc4e686ef1122 0x6a425242c38586 0x20244ae83ee87db 0xd9c47849978fc2) (w 0x184431c845491e3 0x235a31cc2e30052 0x273c48449cd93ba 0xc5418889c2939f))) (q (q (w 0x44c13849c387de 0x277e263832293b3 0x2786235801b0dde 0x10e424c814f09e5) (w 0x13cc21683fa93c7 0x4d40e681cf0962 0x11cc2e085fb13c6 0xe841ce850b0a1e)) (q (w 0x18b43d8884f0a8e 0x20a401486511362 0x7824f2c319098e 0x4d4029805903f6) (w 0x10540a581390f76 0x17ec21683ff0932 0x15b42e086e90ae6 0xe7416f89dd077e)))))) (q (q (q (q (q (w 0x233c43585470742 0x19444d8890f0b26 0xc6429088290052 0x1bbc01a832b13c2) (w 0x1b7c35e86ed13ca 0x16637886eb0dce 0x27944f0c46d0a15 0x2796014884f098e)) (q (w 0x1bc44f283b90585 0x279e37386df0d7a 0x14624f4c10307e5 0x43436e826309c6) (w 0xee44f5c8bb07c6 0xa8414f86f30956 0x1b7c35e89e508d6 0xfcc4f489e70dce))) (q (q (w 0x271c18c87e11012 0x27aa4e3c6f11362 0xb0c23d829f0542 0x10ac47e49e58de6) (w 0x258c36e84a30502 0x143c235823d021a 0x12ac4f284c70a16 0xa442788290f62)) (q (w 0x11ec4ea48fd8de2 0x279e23a850a93cb 0x186c4f286f3098e 0x23f41f983110b62) (w 0x213c37686df0dce 0x1bc41ce83a10052 0x31c4c648fd8dd6 0x1b9c32e81150d3e)))) (q (q (q (w 0x186c23a498d8d7a 0x186e221842288eb 0x1b7c2a049e58562 0x190445183390d7a) (w 0x263447e89d10622 0xe841ce83a50cfe 0x271c1dc86df0dce 0x1bc43f088090bca)) (q (w 0x1bcc23d899691fb 0x142c21588c0931b 0x1ec44c684c709e2 0xc3c014884f1052) (w 0x26363f0880907de 0x143c0e781550269 0x131c48385c109e2 0x1bac45189c30662))) (q (q (w 0xfbc18a8311131a 0x20243d8884f11fa 0x1b9c3f088290052 0x1bb437886bd0dbe) (w 0x6ac13e48fd938e 0x197434f8263131b 0x40c089810f0dba 0x270e1588422932f)) (q (w 0x10ac21686e90802 0x27442a386eb092a 0x1a7a4e3c3190ca2 0x26e608181091372) (w 0x274e23589c713a5 0x16dc4a782df1375 0x1ba421684990322 0x21ac3e086f30802))))) (q (q (q (q (w 0x1bac32885470052 0x1f8440483f313a2 0xa7c31486ed0632 0x20244f486eb0586) (w 0xee437087e113a2 0x224437689d30632 0xb0e37888fd0dde 0x4d426881fb09e5)) (q (w 0x105424c814b0272 0x1af437386e9085a 0x151c41487b1119e 0x18a22dbc6ed0ca2) (w 0x17ec1ff85b70802 0x11cc2b685c10ae6 0x16414f89c708d6 0x1b9c37089d10dd6))) (q (q (w 0xe741d083b90dbe 0x1bc447e86ef1122 0x16616186ed0632 0xcf2161c29f0c51) (w 0xf0414b80cd0b9a 0xa44e8886b0622 0x1b7c37382e31146 0x16de20089e48ae7)) (q (w 0x1baa19ec05b0679 0xe541ce857308fe 0xb1c25049bb8742 0x258415249c78596) (w 0x1b8401a89cd0682 0x129416884a292c3 0x27544b0896313a3 0xa43f0886b1012)))) (q (q (q (w 0xe742b986eb0dde 0x1644dd83a1072a 0x16637888fd1122 0x1b722b9c5b70035) (w 0x16de0c881ab04ea 0xcf61e0833d0775 0x9d2157c2af0619 0xb0c4ee49618322)) (q (w 0x26ee1dc86e10802 0x129a4e9c0591361 0x10d409a49d58356 0xcf41ff83050826) (w 0xa5c2e085cd0bf6 0xfbc26884cf0622 0x21ac42788090a16 0x20a401487e1119e))) (q (q (w 0x6c37986e90576 0x1b9c228847b0ae6 0xdbc37786bd0dbe 0x121c379429788d6) (w 0xd4c1ab82a50a16 0xf0219ec46b0dc2 0xa4484886b01f6 0x3ee14b86eb05c6)) (q (w 0x273214bc10d0db9 0x21ac40483ef061e 0x16407d80290fc2 0x1bb447e86ef0de2) (w 0x6a44e8443593a6 0x1bb407d84350cba 0x1bc447e805913a6 0x10ac0d484a8886b))))))))) (q (q (q (q (q (q (q (q (w 0x271432e835709e2 0x16c18783150622 0x21ac40483c107de 0x20a401487e10f62) (w 0x10d437582e31146 0x1b7c373836f01f6 0x1bb402c88fd0de2 0xc442d740fb93a6)) (q (w 0x1f8440483ef086b 0xaec2e8832d066a 0xc5418887c68ae7 0x1b9c3f0880907de) (w 0x1f1e37185d10d7a 0xd202cc05901f6 0x1af436f86e70ae6 0x15ce18a843481f7))) (q (q (w 0x135247ec40108c5 0x12f24e6c4f703a6 0x13c24e9c4dd0682 0x21433f49cd939a) (w 0x128c0d4832493bb 0xa8415189e98942 0x1314278842b1176 0x1f1245dc6f10a2e)) (q (w 0x10ec097815509aa 0x1704304862f139a 0x4be41487b10ada 0xa9c18289770845) (w 0x110c494443b8886 0xdec02b833e89ab 0x25fc19f460986ee 0xddc1bd80571253)))) (q (q (q (w 0x6c22187b292ef 0x25fc22a86ea92ff 0xff430482a7060a 0x170442885fb0b96) (w 0x1ba436f86e7062a 0x24322e5c6ef08d6 0xdea486c8290f62 0x5d4432497f81fa)) (q (w 0x18224e6c47b0a3a 0xd1401a46098c9e 0x128a327c6e1054a 0x46413e49eb82f6) (w 0x119c0b9894e93db 0x118a4a7c46702ea 0x9fa4f7c47d05ce 0xb9418649f18356))) (q (q (w 0x22ee24488ba85cb 0x27ce28e817508c9 0x6ac14049f588f6 0x7dc4fbc23d0dba) (w 0x241c263850f1256 0x24ac45d86f29257 0x213c40481030cba 0xa43f089090f62)) (q (w 0x1bb437186f11052 0x214a45dc4ab1362 0xf6c34f81110352 0x40c32e892b0de6) (w 0x24243d8884f1012 0x22ec41480290fc2 0x1b8c02c86e50de2 0x193a429c9b10dda))))) (q (q (q (q (w 0x73c2a148bb85ce 0x143c27881550c1a 0x20a43d887c5121a 0x1b720aac029109e) (w 0x10ac0d584f7041a 0x170409a84a1094a 0x55426884cf0b96 0x1bc435e86df0dce)) (q (w 0x26c437686e300b2 0x20a43d8883710a6 0xc5418780290c22 0x20241f7865d0622) (w 0x9ac4fb41558fc2 0x213c3e2850f03ee 0x1822135c1030052 0x554156826b099e))) (q (q (w 0x16437886df0dce 0x214c4d886ed0dc6 0xc5441488371212 0x20241f7865d0622) (w 0x122425041558fc2 0x20a43d884f10856 0xa94235843a84d7 0xd5c4e0851706ee)) (q (w 0xd4c375826b098a 0x1b84374812f139a 0x20dc37786df0dce 0xc3c01486111052) (w 0x20241f78311062a 0x26c437686f30fc2 0x4bc156897e825f 0x4be41488371212)))) (q (q (q (w 0x1a7c08888790db9 0x554379812f07b6 0x1bb442989090206 0x1b9437886e31362) (w 0x16437283e900b2 0x170430e89e6825f 0x9ae4a384a882ab 0x224221dc4c713c1)) (q (w 0x4bc02c86e507d2 0x4be2ff80ba80b3 0x1826200881111f9 0x183621482cb0849) (w 0x100447e82f90c51 0x214e0e4823a8c3b 0x1ff22c6c58d0201 0x78243cc2cf05aa))) (q (q (w 0x35411c4891835a 0x1be03a806e921b 0x24ae0c9820d0ca9 0xdda4bfc2ad06ed) (w 0x13b428749cd8656 0x27863d986e889db 0x2674106819304dd 0x144428784d1099e)) (q (w 0x94c0b2823884df 0xc4c239849493cf 0x1f1445682708627 0x125c0a9843c915b) (w 0xf641ea82a493ef 0x2046408846287b3 0x143c0fb84c50a01 0x17b42d5884f04e2)))))) (q (q (q (q (q (w 0x2b418783f30bee 0xc642c240ad8882 0xb942de885093f3 0x1bb422387fc8b7b) (w 0x10f24fdc30f0632 0x84c13c443d9332 0x91c49f83f29333 0x27f60d584a4927f)) (q (w 0x109421180170285 0x28060e581f493ff 0xc3c18c89890dd9 0x281610b867e9407) (w 0x44408785050dba 0x20244d883f3071e 0x281e18c80590fc2 0x24240fb838f0a05))) (q (q (w 0x16dc2544a0984e2 0x13fc282851303ee 0x282e0fb82748b6f 0x1bb432e84470b6d) (w 0x24241878319071e 0x1f84404805907e6 0x1b622dbc5210b56 0x22142598141036e)) (q (w 0x14dc1fd804d066e 0xdf2506c8510ade 0xa92507c3370116 0xcbc2b94a11888e) (w 0xab45078377061a 0xeb41d482a4865f 0x284e08689f88753 0x27a24e1c4451385)))) (q (q (q (w 0x236c15082a308fe 0xd4c5064a158882 0x10ac2228313054a 0x1b9c37084230852) (w 0x283620886bd0dbe 0x12cc0d681b90b15 0x27dc1894337866e 0xe441f749f788e6)) (q (w 0x182c4fb8850942f 0x118419b853f0a6e 0xa9c1548a0d07ee 0xf3c17382eb0f42) (w 0x1af436f86e705ba 0x1b8c208845109d2 0x9fa154c31907d2 0x1614081810b140a))) (q (q (w 0x19442a384990322 0x19fc085894c866f 0x141410982170db2 0x1f842a483370856) (w 0x279c0da86da866f 0x26a4109c2130db2 0xf4419584af0966 0x20441fb83370182)) (q (w 0x151c4048a170552 0x1f8436e862d0b8e 0xc6450988290ca2 0x1643798a150dda) (w 0x1bbc37283e90dc6 0x108c16485908553 0x1b742d58a0a866f 0xda40d585f70a02))))) (q (q (q (q (w 0xb3c302832507ea 0x12840c88963061e 0x164173845d0946 0xecc152445d871e) (w 0x2143db4461876a 0xf4433f80c10216 0x18161c7835f0766 0x1b6410a84e50a01)) (q (w 0x27de042808f0cfe 0x3043db847f129d 0x84c28047b787a2 0x12cc32484c50dba) (w 0x20dc31585ef095e 0xcac1e683790ba6 0x1b8c30289f70f6e 0x11041c786ef07d2))) (q (q (w 0xc3c4a3891a86f3 0xcdc1fb845d06f2 0xfa402c86e10882 0x1b94154838f1366) (w 0xde610b827e8553 0x16ba1e6c67f0dba 0xab4507832f0722 0xc1c197c311062a)) (q (w 0x1b8c35e86df0dce 0x118a22ec6e507d2 0x117418682dd08fe 0x1b941f486e3055a) (w 0x160c16e881088bb 0xfa4371845d0dda 0x20a432888370b8e 0x1bbc15486e9080a)))) (q (q (q (w 0xdac46d42a98dca 0x1e8a22ec441090a 0x12822c1c36705fa 0x110422e858308fe) (w 0x236a2e9c0590dc2 0x236a302c2a1088e 0x1a7c1ea83d9088a 0x20241f986e10212)) (q (w 0xc644d887e1071e 0x174e02c85d30dda 0xf1c2e984051021 0x1472154c6e50552) (w 0x174e23d844113d6 0x84c1b886490db9 0x13141fb84b1095e 0x111427f85050846))) (q (q (w 0xb9c18682a5054e 0x1b8c37082dd079e 0x224c28e421387d2 0x85c13d47a38906) (w 0x1a7c33f86dd04c6 0x40c084810b021a 0x202410987a28f6f 0x19443f0862d0b8e)) (q (w 0xc644d286ef1052 0x84e02c85d30dda 0xecc28e84810549 0x1a7c33f8263076a) (w 0xfd436e81090216 0xc643f088090c92 0x1bb41c780590dc2 0x84e02c82130ba6))))))) (q (q (q (q (q (q (w 0x1edc2e3c31907e5 0x1e8e37687e11012 0x14123dbc05913ea 0x1b742158947842e) (w 0x42c08684950cfe 0x84c20287b6929f 0x2312109c2a90dca 0x7dc4e8819104ea)) (q (w 0x1a7c08485b68f6f 0x84c2dbc84907b6 0x84e37286e10552 0x110430283e90b21) (w 0x1614310894e8553 0x90c13848c58f82 0x10f60a9843c929f 0xaa437683191189))) (q (q (w 0x1bb423680590dc2 0x16437986e10552 0x231612182728553 0xcdc1d8895f0cfd) (w 0xaa41c780590882 0xaa637586e1080e 0x85c3e0862111cd 0x42c086867f0dba)) (q (w 0x239e18c80590206 0x1bb418c846d0b0a 0xaa637986eb0552 0x60c11a82230db5) (w 0x11ac0bc84570a1a 0x131425889e9035a 0x1bbc46d84ff0546 0x257e30286f30dd6)))) (q (q (q (w 0xab44d2c3e90dc5 0x1644af842b0826 0x233c3e0863f07f2 0xa430888290c5a) (w 0x1bac37782a90dd2 0x13340d884b092bf 0x1b9c2bd854302b2 0x132c28541b18d7a)) (q (w 0x125421881b10c82 0x11b4170893708ae 0x1b9c37689670632 0x18fc31083f90dbe) (w 0x1844414862d0f82 0xf320d8c6eb0052 0x40c085810d12c6 0x6c44af838f1212))) (q (q (w 0x16437982a90dd2 0x84c37282a98dde 0xfa43db859085c3 0x14144ff89b90912) (w 0xc321e6c6e10882 0xab430185c9065e 0x3044808942865f 0xcac19782dd07a2)) (q (w 0x141427f84c5095e 0x1b9c15684130856 0x26942a486bd0dbe 0x18b446787e100b2) (w 0xa02197c3f91052 0x19fc36e8263042e 0x42c08689630d3e 0x1ba419781030212))))) (q (q (q (q (w 0x1f042d18059079a 0xcbc4fc86ec865f 0x1bac370840705c2 0xf3637786e50426) (w 0x1474282846b0bbd 0x19fc36e8263042e 0x424085810d0d3e 0x1f043108059079a)) (q (w 0xb8419786ed0632 0x84c37586e1080e 0xcda197c6ef0dca 0x14721e6c44107d2) (w 0x1b7434f846b04c6 0xfd4324810911ce 0x1bb43e48319071e 0xf3602c86e1079a))) (q (q (w 0x53409c853f0ae9 0x104c20c8a0f10be 0xfe435e86df055a 0x121c2ae41398c06) (w 0xec433f89cf0216 0x4e437183a9075a 0x1f8441485eb119e 0xe3c1e686e90f82)) (q (w 0x1bbc02c82e1065e 0x1bac37084070dca 0x280c1cc41398426 0xaa20a6c38f00b2) (w 0x1b8410981390b6e 0x1a40e441398dca 0x12ba0e4c2350472 0x108a109c8290c5a)))) (q (q (q (w 0x26444f442a98856 0x121446d84c50546 0x7d2170c6f30882 0x5bc170432f837e) (w 0x1644a080590c0a 0xa8c23f862885c3 0x1bb409c83b90dc2 0x7dc4d48154879b)) (q (w 0x1b7448782750662 0x118c0c881ab05ba 0xf34152847d094a 0x114436f86e70dc2) (w 0x168c1888315061e 0x1bb437787c10c7e 0x164413865d0632 0x258c4ca41558272))) (q (q (w 0xc64376860502aa 0xb842028827061e 0x1f0a0aac6f300b2 0x120c4db42e182e6) (w 0x27a4190865c879b 0x174c22084a105fa 0x5543d1805908f6 0x14c3dd43d180b2)) (q (w 0xeec1be83930722 0x5cc2524053877e 0x18a423282f7095f 0x1336370847b08c6) (w 0xb0e20282c30895 0x1a7c1e683df0c51 0x120c37082c3140e 0xee420284cd0dda)))))) (q (q (q (q (q (w 0x5560aa83d10272 0xc6423684ad0a99 0x228c17186ed12ce 0xb0e37586ef0272) (w 0x115415584710b5d 0x110437483f90826 0xce446786110586 0x228c41480290662)) (q (w 0x16435e86df0dce 0x4e437582e30dde 0x27a437642c38856 0x1314285846b08da) (w 0x236c27f82a10546 0x1bac02c87c10c7e 0xf460aa86f30586 0x26c419982bd115d))) (q (q (w 0x110437687a11146 0x16435e86df0822 0x1f842f285c905c6 0x1bbc09c81550dd6) (w 0x15e40678158895b 0x228c1e083390a7e 0x12b437483f908b6 0x1f8401485e50c22)) (q (w 0xb8c37786bd0dbe 0x12b609c81550dd6 0x125c24a82bf0879 0x122437683190f42) (w 0x13a436f86e708d6 0xa9417880630822 0xccc19886e31386 0x228c31085c90bca)))) (q (q (q (w 0x101c37787c10fc2 0x55437582e30dc2 0x12b427f84df0272 0x162a031c3d100b2) (w 0x131425881ad0452 0x116c060815709fe 0x179431686110782 0xfe43f088290052)) (q (w 0x16425680630dd2 0x55437582e30dde 0xcc44c540638272 0x197418f89d482ab) (w 0x19fc35481130dba 0x1b8c22083a90762 0x1b844d889c90dda 0x18c1c786ef00b2))) (q (q (w 0x20541e042298272 0xf46132851e857f 0x10f61c784411365 0x18a24bc05900c6) (w 0x160c2e944ad922a 0x1b8425686ed0ffa 0x1bcc24b806300b2 0x1ff437642298452)) (q (w 0x108a256c30f0632 0x8a42038337070a 0x8a603186e1092e 0x19fc25281130161) (w 0xea41d8865d08fa 0xfbc37686e3061e 0x1b8435489b11392 0x17ac031838f00b2))))) (q (q (q (q (w 0x2c637781390f82 0xfc44d889970dd9 0xe3c1d8867f092f 0x2c437987c10bd6) (w 0x25fa266c05900c6 0x125c379451f8666 0x1f042f584cd0586 0x147c37183b10cfe)) (q (w 0x8a437487e10c06 0x1643778139071e 0x12b41f742c380c6 0x1f042f580b10de6) (w 0x2c61618063071e 0x1b7432e81ab0951 0x1aa41f78113061e 0x19fc3e085eb0362))) (q (q (w 0x180c28f86e30762 0x18c02c838f0fc2 0xfe422a846b0586 0x1ba437780290c22) (w 0x2c437582e30452 0x17ac24b40b18272 0x1b8c1d8867f0f82 0x1ba43f086030a3e)) (q (w 0x1bbc09c838f0452 0x16405886f300c6 0x2c6329851e80c7 0xb2419b83810069) (w 0x4e637087b30802 0x8d20d8c30f0949 0x1822114c1c102ca 0x130a161c4451176)))) (q (q (q (w 0x21242f04381869a 0x12a6370801b092f 0x1352056c2430159 0x44436e42cf859e) (w 0x12b6132869f04c2 0x25ea266c0830201 0x70411b451f812e 0x19fc08586a88abb)) (q (w 0x15d61c780590762 0x18a2c5c38f0f8e 0xe3c2e8832b01f6 0x104c1fb846281f7) (w 0xab41bb85d70fa2 0xcac17388fd0dd2 0x1b9401a801b0c9e 0x174618c89a28b6f))) (q (q (w 0x100c15689cd0979 0x1bb422085d38dd2 0x1f8431086030ba2 0x13e42db86eb0f82) (w 0x164370842b05aa 0x1b8c031858b071e 0xed44ee45b78aea 0xddc1bd832b006a)) (q (w 0x1ba41568653071e 0x1b8c03180590272 0xfba2efc5b70aea 0xcf41bb4605871e) (w 0x11ac2e58455060a 0x181418783110942 0x1ba4167833707ee 0x1b8c1c784ab0dc2)))))))) (q (q (q (q (q (q (q (w 0x285c4bb42cf8dd6 0x142c23589be866f 0xc3c3e0863f1212 0xcac25e84c5066e) (w 0x1044156840306ee 0x18444d886ed059e 0xa42f5863f0c06 0x16dc2ef87c10fc2)) (q (w 0x1bcc2c585750dc6 0x12ac35e86df0dc2 0x2422167c38f00c6 0x17841ef869f021e) (w 0xea41d884810cfe 0xb3c02c838f0dc2 0x3ec371433780c6 0xa5417240fb866e))) (q (q (w 0x20ec2a089770b86 0x21342f5808110d2 0x4e437482ad07de 0xed416a89fb0cfe) (w 0x1b8c07d86e50952 0x1af436f8451066e 0xb3c02c838f0956 0x10f402c408180c6)) (q (w 0x26c44e086ec81f7 0xb3c02c84d9071e 0x275c25e413980c6 0xea219bc403052b) (w 0x4e602c86e10272 0xc3c37688c10c71 0x228c1f789b10656 0xb3c02c84d9071e)))) (q (q (q (w 0x1bac3e085eb00c6 0x1b8c2e980fb0102 0x1b843f086030272 0xb3c02c84d9071e) (w 0x178207dc08100c6 0xcac4a9413992d2 0x1ba420182ad097a 0x1b941f486e3029a)) (q (w 0xb3c26c808101f6 0x16403186e1071e 0x142c18788c08103 0x3ee2f5863f07de) (w 0x110424284c50f82 0x20402c89b10dda 0x1bac23589ba829b 0x179418c85d1092a))) (q (q (w 0x1f043f086ed0c42 0x18c02c842b0882 0xc5415e830c859f 0xf041aa805b138a) (w 0x1bac17188a308e2 0x1314285846b1376 0x18fc2e485e509fe 0x1b7c37387c10fc2)) (q (w 0x20402c80630956 0x25720a6c2cf029a 0xcf61f780630036 0xcf419bc3370dd5) (w 0x1f042f580630dc2 0xcf64d886ed029a 0xa9401d81a9008d 0x111c32e833d09b6))))) (q (q (q (q (w 0xfbc3768103061e 0x16437089b10d52 0xee3e085eb00c6 0x5dc36d80f31101) (w 0x304233889302ca 0x10f64a08058867b 0xcf40b982fd0949 0x104c18283f30206)) (q (w 0xb74231846707ee 0xd041df83bb054a 0x1b8401a801b0656 0x1b8421e8447066e) (w 0x17ac371805900c6 0x233c3f085e50f82 0x1bcc0a686e91052 0xa0436e401b8856))) (q (q (w 0xfcc0c8826d0206 0x53611e83190932 0xd419584b513b5 0x271418a8826806b) (w 0x228c1e0835500b6 0xbc401a86eb05c6 0x5343768447054a 0x13ec285850f08d6)) (q (w 0x1b8400d84c509b6 0x18c25586df0dce 0x18fc31085eb00b2 0x10ac3f085e50f82) (w 0x16200dc6f30076 0x1b7201dc319104e 0x5cc0d384b7127a 0xd414f89d10c52)))) (q (q (q (w 0xa0603183b90dc2 0xc341aa82bd1389 0xc3c13542bd87de 0xf0402d82bd04d7) (w 0x1bac17188a308e2 0x11ac01d86ed0502 0x13fc262850b0a1e 0x18fc2e485e50036)) (q (w 0x1b9c3e087e10bd6 0x16403184ab0dbe 0x170200dc6f30102 0xeec1c9839105be) (w 0x12f42fd832b06ee 0xfdc255845107fe 0xcb419a8572857b 0x1f842e488a30aca))) (q (q (w 0xd62238034865b 0x11ac01a814d0dd9 0x131427d850b0a1e 0x104c19686eb057a) (w 0x180c2f288cf055a 0x1ba42f586210c7e 0xb3c3e087e11052 0x1af436f86e70856)) (q (w 0x16201ac05900c6 0x26720a6c08109fe 0x1b74209824b0862 0x19fc2fd821707fe) (w 0x285c1c983970b82 0x1bb418c89b108e6 0x1b7c37385050502 0x20402c84ab0d7a)))))) (q (q (q (q (q (w 0x143c41488cf0bd6 0x26ec37482ad08a2 0x1314285846b00c6 0x1f0431f8035029a) (w 0x203a140c7e10bca 0x11ac07d84a106e2 0x11b4376863f0a16 0xa0437582e31146)) (q (w 0x17240a684c50a16 0xd43e087e10c7e 0x1b9200dc6f30036 0x27ba01ac01b07d2) (w 0x1ba432782ad12aa 0x3ee2158441088e 0xb9415682c30dd1 0x285c1c985b10b7e))) (q (q (w 0x1bb418c89b10626 0x1b7c373845101f6 0x6c37286f300b2 0x1f0431085eb00c6) (w 0x20a446787e10b92 0x3ee21580350dc6 0x85436c808d0a81 0xe5c17886410cfe)) (q (w 0xdf415283930722 0x12f4195834506ee 0x1b7c37386e10a06 0x1b9404080590d7a) (w 0x23615680630036 0x11ac229895d0619 0x104c04684c50a16 0x111c3748403055a)))) (q (q (q (w 0x1bac2e886ed0882 0x164370842b01f6 0x1f0431f86210de6 0x233c3f086030b92) (w 0x23601a86e31052 0x3ee15382ad13c1 0x131428584730b79 0x26c450b839309fe)) (q (w 0x16436f86e70632 0x17ac00d86f30102 0x1f842e487c10c7e 0x1b8c04680fb08a2) (w 0xc3200dc063006a 0x1284251830f05c2 0x13fc262850b08d6 0x16407d801b0dda))) (q (q (w 0x18fc03186f30102 0x1b8c3f085c90f82 0x142a00dc08d006a 0x20402c846d11be) (w 0x2343e0863f0de6 0xa5a00dc01b0dd6 0xfcc1cb867f042e 0x142c235826b07de)) (q (w 0x1bb427f8505098a 0xd4371808d0036 0x1643e085eb0c7e 0x10200dc6f30102) (w 0x122428c40358072 0xcda07dc4ad011b 0xec37684410dc2 0x18c04084d909fe))))) (q (q (q (q (w 0x25720a6c0590036 0x121c2f0426b88f6 0xa061a28849054a 0x12f4140814d0dc9) (w 0x1f241f9826b0806 0x1bb4220844701f6 0x136427f86e10076 0x16403180810036)) (q (w 0xee48584bc8037 0x11202cc25304f1 0x52c3e7406382fe 0x65c2b3857e8103) (w 0x53626f82a481f7 0x3b2135c4830a31 0x11fc1f642978072 0xb0e4d382a4857b))) (q (q (w 0xf8a167c7b907e1 0x64c2a142e18542 0x9ee08c827a865b 0xcd62e0862f09a5) (w 0x9f219bc2f911a5 0x1f6c3d7433d834a 0x75c1ac833486e3 0x10c626d84bc8807)) (q (w 0x100c285443d8682 0x23c415244038a22 0x9f2229c47b10f2 0x11c60d384a50306) (w 0x6ea240c2f911b1 0x111427f41bb8b12 0x12a61af8350892b 0x12b621182d50ba9)))) (q (q (q (w 0x9d2269c63309e1 0x168c1fa84f70926 0x20a43e088090f62 0x75c27944938fc2) (w 0x159e1f384988acb 0x8ba2b9c7eb046d 0x121c0a64575902e 0x111c130851d0a36)) (q (w 0x69c252414d8dc2 0x14d436e84890aff 0x149c37985310dda 0x14641b582a48b13) (w 0x126c0a6826105fa 0x128a0a6c6e105a2 0x16240a68489034e 0x14b437885350dba))) (q (q (w 0x149c37985310dda 0x126e2a5822e829b 0x146200dc14d0035 0x133c4ce414d82fe) (w 0x3241df458989a2 0x16c60b482388b17 0x53c17a835b03a1 0x1c220e8c0e701ca)) (q (w 0x2034462420f841e 0x16f64a886548b6f 0x8bc2dfc1570315 0x172e45586d88b87) (w 0x10de21b84391339 0x143a2e9c0cb0a81 0x74e125827103a6 0xef61f988150779))))))) (q (q (q (q (w 0x177e11f820704e1 0x12f2154c3f70551 0x62a2f0c36906be 0xafc1f746058346) (w 0x10042f04629819e 0x6340b9818e8c73 0x194e0d1818c8c9f 0x19a0d8c46b0361)) (q (w 0xbec176406786be 0x1956234835f88ca 0x1f8232ec1a512e1 0x17c07b467f8a6a) (w 0x5fc28e405f81e6 0x1af64ba89188d3f 0x1b6e11c80690469 0x606077818101e1))) (q (q (w 0x221a370c1790315 0x71c26146e7833a 0x1bae0b488528dd3 0x10a2376c13d03e5) (w 0xbfc1f146f38286 0x13fa3d1c51b0a32 0x22823dbc4c5071e 0x13fa3dcc2890812)) (q (w 0xfe425847bb918e 0x1f1e26c89348f87 0x71c241825b0a31 0x136425f84bd00da) (w 0x119417d84688ffb 0x203e16a844a85f7 0x205638e80c50d69 0xbb240bc47f08c9)))) (w 0x11a4413c239005a 0xa941a284650306 0x1b40e3816505f6 0x213625e828f097e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220456510832658),(13,174),(19,6494024117452704669832),(20,3408000),(26,792721505884709000),(29,9003105606939157643476),(33,7674566194725924208775),(41,7018560504076852365449125547261986),(44,106115422945456),(47,8117414157133615882380),(49,1067467470628028552),(51,981904030141407383),(55,63475173277808086433841299),(56,1292563883072307222),(64,2028448957264014187371642673750050),(70,139104597450940),(86,616566985867723449837495476256),(88,4722884453457749278807),(125,4132521061064267595810),(151,534854176828931903333271257224),(154,1819509228529057826),(156,1139547611298947292),(166,139104597016753),(170,34760307072608531540148258),(172,19998916651),(173,19999309867),(179,1585337443484770336),(183,3121280),(192,990879889489084564),(202,576523980329639962),(215,30225580726326077035970594),(216,132502963200081),(217,247607957310063223629165166626),(221,14757656497436332810258),(222,11289920815357093109778),(228,1089974476467519658),(232,25942769221037435847080815516898551768567796441114),(233,114859759356126421852790816),(263,9150404751430072582169),(265,576524531696156754),(276,1094503914685292727),(309,139104597401788),(311,4237577170420660731499775367703857723444002850),(317,869298094524833937),(320,626472924476876537508805542082),(330,9003105606933116969051),(331,6936696433977169445009),(340,127006881423459),(343,100957333674372041076719688),(347,117661167575174),(348,126457260597382),(350,132506923434129),(351,194069909815322),(353,9335174018564219273410),(359,207266532491296),(368,995415378108162204),(370,100957481266341228285886534),(372,576529479364337724),(374,119860459298954),(375,128657491845258),(381,129207784546474),(393,13577380167729594302541),(401,70377133736044),(406,123616834470152191827386402),(407,842273746773524627),(410,2434178864865468816033824912195636),(411,995414828285231298),(413,12470404365078758055954),(414,106115489857681),(415,12470512453668838203410),(423,981902380739747986),(424,1089990970819895442),(431,8670987648019666911370),(440,1950108670390173718),(444,1121502421899804825),(448,1094498968963268755),(460,8590655568),(468,1121515618656944322),(478,38688983904428703604801562),(486,139103993299101),(488,1139544861982818461),(489,1139544861982810325),(492,995415927595483293),(498,138553297944732),(499,3023201),(502,132506990542993),(509,194620672491619),(510,194621209362531),(511,194621209395299),(513,517250467903357363642553964614383215116354),(514,16242229475),(536,1121529913046376658),(537,2454431560583631633390943951290402),(538,30226244908201269237399570),(539,20771641885508748347590385332159676450),(541,114852675792889122835538027),(542,1121529913046393045),(543,7302553858654636807934968194465862),(553,9335137998014409965762),(558,76171514204273961841959128),(559,1044962122311196807),(560,1121515617918664857),(568,132505111371936),(570,1783487032405606476),(571,307042076882518956593744773186),(572,901329760961728956335557017674),(576,995411529750347970),(578,1121530463808970968),(585,38690090848689112069111840),(586,1121530463137759433),(587,76473745663678469178458306),(589,1950091627960025114),(591,132506990280809),(596,1089990971155439762),(598,9150666051479267909830),(599,132506990543019),(614,1288059732145422361),(617,15200693644017212915800),(618,132506654998729),(619,13724936103172250435636),(630,114852675792889121090273337),(631,911162559004888571988586995760),(655,1040432681274515591),(656,3539072),(667,213859441066002),(668,1860046026913366058),(669,216058464321554),(670,1747451634491129890),(671,222655534088210),(672,224854557343762),(673,1842027226665910306),(674,3449143),(675,3481969),(676,3514655),(677,3547451),(678,38690238436166247409057872),(682,950360688727310483),(683,70370891874326),(684,3416349),(685,3514653),(686,1094478076094898330),(689,1121496924475826326),(690,113643749955250745678168117),(691,13023977838920633810992),(692,1787984031137464354),(693,1805998429646946338),(694,14499591248083033849922),(695,3187043),(696,102816082608267),(697,73449401725068866288173190),(698,1562782060006162458),(701,3350827),(703,132506990543041),(705,121510599205058),(706,8590589984),(707,3186995),(708,20771641895413477735266988153133924386),(709,1558295504352665629),(710,576504734916231190),(712,8560329705974331408578),(713,3547447),(714,3383611),(715,3416379),(717,14020102025499160502332),(719,3350845),(720,15705358563),(723,4888645085047460803088564462485536),(725,3547457),(726,106114683740217),(727,30226244885683271100547090),(728,846779546028163211),(729,3318091),(730,3318105),(731,38690238274010269255860256),(732,101167352135815),(734,4722929468561154310192),(735,11812593707),(736,14942313105852063088706),(737,11585348008035310067738),(738,1121528814205984976),(739,193522637348896),(740,3514703),(741,1058448728984518710),(744,13577380167729594327144),(745,1842008535437951003),(746,9150666051479267770566),(748,873796744135131270),(750,124804368777350),(751,96718788228419618550841369),(752,133605831155925),(753,576510784042172438),(754,3514715),(756,80273610948643),(761,1121530462130938039),(762,80273610948709),(764,1035908187906162790),(767,116560246309013),(768,129207449002173),(769,3514711),(770,132502896590993),(772,133606435250378),(774,127008761258150),(775,316949223900419807795522879510),(776,3416427),(777,3481963),(781,1085494518957547718),(782,73450951463264434129682626),(783,1080944184179867760),(785,1116976274834137143),(786,576522881959002192),(787,873794546454118534),(788,4722776358819616866363),(789,3416435),(790,3449203),(792,702641815480746012),(794,136355885326525),(795,13872496542763753201752),(796,1094503917571219669),(797,1116972981198831736),(798,1053922586415644778),(800,15052993570294320398402),(801,80274013634694),(804,193519952724033),(805,1693419988129865753),(806,16980541660),(807,1433766),(808,3473536),(809,132502896558225),(810,1058470171877130378),(814,106113610784913),(831,3506241),(847,139102986404017),(852,8389328928),(862,896342341883292443312474710090),(866,8389263392),(877,103366643761299),(880,15906242735),(883,1117025214578606255),(884,8966135548799832473746),(885,73146911988719982226849931),(886,1040432681274695830),(889,8523413684433464967302),(929,1292566082363998234),(976,183626025746502),(977,9335151499467107565724),(978,3383655),(979,3383583),(980,8486186887577791701081),(981,576496490458251296),(982,1117024659184681049),(983,1288079525166710806),(984,3449209),(985,1094503917638443206),(986,977399330331181209),(987,136904767873113),(988,445884953096634386),(989,108208048433055081740124230),(990,396352505363431456),(991,576493741612089370),(992,3383424),(993,13651113095330943262770),(994,576527280542253112),(995,9335174031210079281335),(996,2891904),(997,70374650413088),(998,846779546699489455),(999,247613398103517356856889901090),(1000,3481959),(1001,1914086473058533414),(1002,576527279736946744),(1003,562985690770702365),(1004,584374197285134641396436189324),(1005,3547423),(1006,129205167055014),(1007,828762948495417479),(1008,3506304),(1009,576491542320398358),(1010,2351232),(1011,8855139778499468304443),(1012,576527278596030496),(1013,8965991420966902775942),(1014,11437526296992653131814),(1015,1117025214175772872),(1016,132506990739631),(1017,70125741106263291079778394),(1018,16174669994),(1019,16175161519),(1020,16980541611),(1021,1445688469694595098),(1022,9335174031210683580598),(1023,1121523864993988761),(1024,1139547611231568050),(1025,851266649557827642),(1026,1121530463808848073),(1027,963850593868234838),(1028,3514721),(1029,837771247530205330),(1030,176480206848032),(1031,131957033582809),(1032,15772434634),(1033,3383643),(1034,1080966175620202523),(1035,132506923581610),(1036,105565599572026),(1037,119859653386330),(1038,981864992377716826),(1039,3121499),(1040,1134987379708313724),(1041,864771402066083904),(1042,837749804301860922),(1043,8043699262074396303530),(1044,3440768),(1045,1657395039200706664),(1046,139102986444960),(1047,1040432131049119914),(1048,3383607),(1049,1414228693312036890),(1050,1292563883072208918),(1051,3449175),(1052,576509136654090262),(1053,3383639),(1054,1585337445699026969),(1055,819735405792378934),(1056,11812593803),(1057,139101174358176),(1058,9150548936445525671993),(1059,1040432131183337622),(1060,1139532216458084546),(1061,1117010367546597430),(1062,9003105611887496724662),(1063,3416445),(1064,14315123807345938333762),(1066,1139547611231617208),(1067,106115422945458),(1068,103366643826827),(1069,1058448728581857446),(1070,1062978718233223343),(1071,576509136654090295),(1072,1085473625686343855),(1073,1139547611231699122),(1074,1094504467595583658),(1075,127005875372207),(1076,3383631),(1077,3416411),(1078,136352327803005),(1079,9298280537558256320614),(1080,1139547611231748312),(1081,16644571265),(1082,136351656714294),(1083,132504104698016),(1084,1139543212648243401),(1085,1044962120432017583),(1086,127005875364010),(1087,1134992872366907451),(1089,15503745190),(1090,95667310641286),(1091,1117025214578606256),(1092,1035930179346415643),(1093,16644964481),(1094,842274297670213779),(1095,132505715417264),(1096,1396214294534086678),(1097,15772238013),(1098,3383659),(1099,11745411121),(1100,12550799535),(1101,15200693613227128848416),(1102,316932297315501120111107112986),(1103,2842752),(1104,3689646080907303731218),(1105,70375925571666),(1106,1085489020191482032),(1107,129207784136843),(1108,1085497266260017296),(1109,129205167063215),(1110,6490997537324055928353631408422944),(1112,1116999922856960055),(1113,15906234538),(1114,12685009066),(1115,1548463),(1116,139104060407983),(1118,11585073225236054728730),(1119,1950091627960090666),(1121,1139545411738575036),(1122,96718788498638895130738720),(1124,14020102025498623565884),(1125,9150449786876590481433),(1126,111225898334040836727767088),(1127,3449191),(1128,7084252354570109820987),(1129,995414828352340162),(1130,96768768565387),(1131,9150670557827942711496),(1134,8634112159971199967296),(1136,9187577558973267247304),(1137,1914089222441615402),(1138,2580608),(1140,9150454358654328242328),(1141,134156726853683),(1142,1094477526070509718),(1143,1094477526070542490),(1145,16913006721),(1146,3247018808627060539418),(1147,576493191252230170),(1148,133605831188693),(1149,316932297315501116812438011930),(1151,157788509241376),(1152,1288077324331466777),(1153,1094498968359362743),(1154,2842911),(1155,4722929499351238246456),(1156,8590655520),(1158,846779545692643467),(1160,981878737481195666),(1161,1099011915513651410),(1163,4722929468560952786973),(1164,13356005721448725102666),(1165,1121528813870252208),(1166,38688873246482259215908886),(1167,869298094457725081),(1168,409868251980627990),(1169,65893393987040003142942866),(1170,133603213631642),(1171,190222692999197),(1172,34457706651298202059554834),(1173,96718677800186443045756969),(1174,8523269556600267137170),(1175,1288061931168702486),(1176,576517383058546710),(1177,190773858074656),(1178,1099011914909311159),(1179,13577380161132188983369),(1180,228707009232928),(1181,12550815898),(1183,38690238400119305159311389),(1186,190773858009120),(1187,1121523865061171353),(1188,9187559539076259971256),(1189,1711502557166149692),(1190,1288077325875019802),(1191,96718788498638895130804256),(1195,190221619118139),(1196,76473708761179823231574216),(1197,9298276039463033012434),(1200,11806713414681264324640),(1202,133605831123122),(1205,1842020080779804695),(1206,38690238400125353480118301),(1207,9187573055923462799573),(1208,106114684551325),(1209,70375925571613),(1212,9298276039462093471922),(1214,576496490189815840),(1215,1540287703315832914),(1216,134156727500883),(1217,134156726722611),(1218,139102986543292),(1219,9150449852305653301398),(1220,136905372786896),(1222,1085473625686147217),(1223,70377133735996),(1225,576496490458316832),(1226,132506923434160),(1228,1121502422705299632),(1229,277330306866276256178634031138),(1230,20771479616325677961960456857401491490),(1231,13577600845760602898512),(1232,106115422879904),(1237,114857140314786375599095865),(1238,4722929468561154244640),(1239,190221619183645),(1240,8590860376),(1242,235853834813520),(1246,132506990543037),(1249,1121523315976626377),(1250,2312442308819152052944432278290450),(1251,132506990485703),(1253,1139532215182966941),(1256,132506990485680),(1257,1139544311555875029),(1259,116007067541595),(1260,11806492703664571351065),(1263,576529479901274220),(1265,931042135440921994812029796393),(1266,1085494518957662409),(1267,129205569806490),(1269,132506990739645),(1270,869298093987963025),(1271,1085496717980950733),(1272,1085473625417711761),(1273,1139540463869247708),(1276,8590860320),(1278,1085497266528592017),(1279,1044962122311057582),(1280,8929061901822569136274),(1284,96723253146667723518345248),(1287,1540294300318351379),(1288,9187564044324886380738),(1289,8590860353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082588,get4 s2082588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214e25e83cb0075 0x209a440c5330f31 0x213415088530692 0xbec23484650306) (w 0x12f403681c702ca 0x14c44154349897e 0x90c45f8520904f 0x56429f85789057)) (q (w 0x214e09d818e909b 0x147428c836b09c5 0x4ec04b81f4915f 0x12fc4b284e69177) (w 0x230616784f4917f 0x86a463c8b70471 0x183415b48d983ce 0x138e46184e291b7))) (q (q (w 0x1192461c4890dcd 0x231a46fc1610906 0x138c27048c782ba 0x138e171896c89c3) (w 0x239e3ba83a50d19 0x7d2186c2e30619 0x136428c48f18276 0x242e0b5865491fb)) (q (w 0x632487c4c51301 0x540c64915827e 0x17660f981ef0bb2 0x272c17e884907c5) (w 0x5fc44c493d86d6 0x22d645a82349283 0x101440bc161102d 0x203c28149438386)))) (q (q (q (w 0xa844a4480f8a02 0xda640784e506d2 0xca2272c5250a15 0x25f2193c327053e) (w 0xa8c19243298a6a 0x5e40bf8188864b 0x254617e83e29293 0x24f628c893d0a39)) (q (w 0xf024a9c4410945 0xc84152495585c6 0x1494236862492bb 0xb5416487b28c4b) (w 0x18340f3850485ab 0x14b43cf495f888a 0x272c1e849638a4e 0xfe43e9865087a3))) (q (q (w 0x259e0cc818a8fa7 0x25a61ca83970d31 0x72a4b6c3a50d15 0x128a4bac4b900da) (w 0x1d9a4bbc19d0dc2 0x1a4a4bdc96912da 0x98413c4981872e 0x22dc13c498b8332)) (q (w 0x7bc03281ca9323 0x5840c5499783e6 0x26960b6818a9347 0xfd2082c1050999) (w 0xa4420344cd8632 0x19e1c18066880f 0x25b21c1c10d0cc5 0xa3419b496d872a))))) (q (q (q (q (w 0x12061478480866f 0x23121e9c4dd07a5 0x149446648c58a52 0x166e291859a919b) (w 0x23c2464c5251191 0x4a43dc48f1813e 0x171e29885c68f73 0x27124d3c53513b1)) (q (w 0x103c19a49a9850e 0x174629885d0866b 0x2132140c28f0501 0x148c483484d824a) (w 0x1536292854c920f 0x278a4d8c5311361 0x10344ce49b38a56 0x10de2058436933b))) (q (q (w 0x16220e9c52903a5 0x102c2194589881a 0x169e29785a68867 0x118c232802f05d9) (w 0x24de2988936805f 0x10ea189c5250625 0x2c375443b8a56 0x24fe293893e8dd7)) (q (w 0x26b22dbc5350b6d 0x14a441549ad8a52 0x2b629a80ac9057 0x28024dbc1090d75) (w 0x117c15b49b98276 0x105215bc7b30802 0x87413c445f87f2 0x3400788229377)))) (q (q (q (w 0x27061568416937f 0x1e2a4e2c1370319 0x4f444349c9855a 0x203e09e880e939b) (w 0x189a4e7c06b0985 0x7ca313c9bf0386 0x1834227480f901e 0x22dc13e444f884a)) (q (w 0x1e2c216879e937f 0x1406220850093ab 0x1e6a4ecc13b0021 0x10a23c3c787085a) (w 0xb8c1e148db91b6 0x2776171845a93b7 0x13da4f0c15d0fe9 0x26c0f842cf859e))) (q (q (w 0x129426e895093c7 0x27a6244851c92a3 0x27d624484e10119 0x8d24fbc1790469) (w 0x1624fdc18703ce 0x131c3ca40598332 0x15ac2ce4a018f32 0x280e21684f28b3b)) (q (w 0x8e2502c0c30a81 0x70411a4a0784b2 0x283619686409417 0x63250ac15d031d) (w 0x5fc4574a178276 0x28660bf8464915f 0x166a50dc09d03e1 0x143a2cdc52302de)))))) (q (q (q (q (q (w 0x18fc487c3bf121e 0x28763f087c10bca 0x8141cd80870c1d 0x7860da81e0810f) (w 0x1ab2102c15d0db5 0x69c13c439b818a 0xfe43b6460f84c2 0x288618f82a4943f)) (q (w 0x24821cdc0cf0735 0x95c11a4a2385c6 0x289e0a4818c944b 0x183c25184fb0119) (w 0x183e2448261034e 0x28a604780830d15 0x1a8a515c52d0b09 0x21437e4a2d818e))) (q (q (w 0x1942514ca290d02 0x23c0f14a2f8a4a 0x28ce06281049463 0x1fb420a84c511d5) (w 0x1ec42a288cf09e6 0x28d60bd818891d7 0x1efa115c15b0455 0x14a42de4a37818a)) (q (w 0x28e6100897c8b7b 0x256a51dc19f04f9 0x28f6148828f053a 0x130251fc1631415) (w 0x15d41e04a418382 0x290e09e89488aeb 0x1162522c5ab134d 0x90c4644a4782ae)))) (q (q (q (w 0xd6419a4a498c7e 0x161419189090636 0x18fc49b88c90496 0x24de23687c10c42) (w 0x59a175c2eb08d1 0x12ac4cb41678742 0x16540da822a9497 0x1fb409b87dc949b)) (q (w 0x80c0fd85428fbb 0x22d60b488b48407 0x2422527c61308ad 0x226c3e0863f09da) (w 0xc643e544ed8f82 0x1cec0d9882a9137 0x6ce0fc86c70eba 0x28ba23ac56908e9))) (q (q (w 0x1482415c46d149e 0x7f40d9449b8936 0x14a43e085a304e2 0x1ca437e810d0486) (w 0x5bc28641b382ae 0x6ce0d9871282df 0x90c527c10d1325 0x1ca44228a518a52)) (q (w 0xe3c08686a894a7 0x119c17b84a494ab 0x111c152847f033a 0x2954281850509b6) (w 0x295639e8a5103ee 0x14a41c7810d1135 0x10540ed822a94af 0x11942b483f70aee))))) (q (q (q (q (w 0x152c3e8850d08d6 0x1f0429086510c7e 0x7e40fe82430a52 0x140c28284c50856) (w 0x1d8c52881f714ae 0x1b1c3ae875f14aa 0x13140b74a518ec2 0x2194200846b0692)) (q (w 0x14a437e8a5314a2 0x5be3b087290486 0x16f4528c1910315 0x14fc2bc8a4c8b7b) (w 0x293641881e10112 0x9c43df80f90fc5 0x1cec5268a538b46 0x1ca412185290d8e))) (q (q (w 0x293637e8765036a 0x152c2b485770455 0x14a4363875d0a42 0x7f40fc822b8486) (w 0x1d940da8729149a 0x263a0b7c16f0dfa 0x12fc26282430a52 0x15de22887290b42)) (q (w 0x129c526c1a30cd1 0x6744a94a558882 0x1214262850d08d6 0x29541878649071e) (w 0x1edc32444858a52 0x174418c850d0856 0x14a4242876308da 0x1f0440486210c7e)))) (q (q (q (w 0x121612185290cfe 0x1ca42bb85bd108a 0x173419d416f82de 0x12c4259856b0996) (w 0x1efc31580cb019e 0xcee12185290052 0x14a4286c7c114a5 0x1d940da87290486)) (q (w 0x32c3dc456b8dfa 0x1b1c3ae87bf0676 0x7e40da82430a52 0xcee3b2856b03fa) (w 0x1ca437e81b302de 0x25941a7416f8e26 0x55c52841b38986 0x213c435890e8ad7))) (q (q (w 0x16f608b89708aef 0x25c22e6c19f0cd1 0x19262e686690232 0x5bc38980c50d56) (w 0x243e2f585c68f6f 0x17342e1c8e50b85 0x1c4c0b785270f6e 0x1aac324816e8f6f)) (q (w 0x5be3db8713048e 0x61a2dec1990b79 0x1a2a0c3c1e5026e 0x42408586ab0b7a) (w 0x1d7c49b81968c93 0x8ac2b484850b02 0x211410081fd03f2 0x1d7439d89ad149e))))))) (q (q (q (q (q (q (w 0x90c29486fd0d8e 0x5bc0d684ab0e52 0xcec394810d0e26 0x8ae38987290dfa) (w 0xd7402782c10b5d 0xfc41f9850f05ea 0x18fc07380e50202 0x16542ad85491012)) (q (w 0x91c062822d0b32 0x67c4f6404f8a4e 0x9fc0fb87e281cf 0xbd637e819f0232) (w 0xcee29380cf0b19 0x28a429382f50cd1 0x192402786ab0b7a 0x1b1c389816f035a))) (q (q (w 0x5be115873b0eba 0x272a115c9a9077d 0xbd6244851d13a2 0x19a21aec2650ed1) (w 0x5bc1ae44858336 0x1da439e82f486bb 0x1004306456982de 0x1656370851c8b03)) (q (w 0x28323dbc16f0ed2 0x28ac1ce823f0636 0x13143e28a39149e 0x23f428c8767108a) (w 0x1bf4363875d0e76 0x62a472c7290a66 0xaec47285130ff2 0x15a43b187b71396)))) (q (q (q (w 0x1c4c39e848506ba 0x16ba1aec16f0ed2 0x1ef4044831d06b6 0x1cec497880d0636) (w 0x168c3d386c70eba 0x16942ac80c501ca 0x1d8c120853304e6 0x1ca437e8191149a)) (q (w 0x396389835d0d56 0x170a18dc9d11091 0x1aac1208535018a 0x394389835d0e52) (w 0xc7618c8a2a81cb 0x1eaa1adc0210091 0x644394835d8a6a 0xd5e1ab84d68ab3))) (q (q (w 0x156411e869f0ed1 0x1566132851a89af 0x7e406587b90961 0x14343df862b03fa) (w 0x1d940da87290052 0x156429a84c50dfa 0x1c4c0b787690e52 0x1da411e85948a1b)) (q (w 0x5bc26b850d02de 0x6d451b44d781ca 0x1ca412086fd0eca 0x1ca426b86ab0a6a) (w 0x4e226bc71301ca 0x61407a413989b2 0x6d407287648a1b 0x16ba072c6fd0e26))))) (q (q (q (q (w 0xfcc044835505e6 0x1ebc4ab83bf07e2 0x15242f285599012 0x33c29a822d0b32) (w 0xf6c4e5875b0576 0x1cf4363875d0e76 0x18ae06287fa8ad3 0x24bc34fc0890a6d)) (q (w 0x8b42cc85490a7a 0x1cec13881fd03f2 0x1ca437e86c70eba 0x1aac3158535018a) (w 0x15a639486fd0ad2 0x16a43d388130ab1 0x4022acc0cf0b46 0xe9a315c0cf0d3e))) (q (q (w 0x17ac1df83f10662 0x18ac2af87a710d6 0x4d42da88550eca 0x8040fe83b50a7a) (w 0x1d7439d81f7108a 0xaec05186fd0d8e 0xcc63948535019e 0x1d8c08a832106b5)) (q (w 0x18ac29e81930cd2 0x644363875d0e76 0x15e4171815a86b7 0xfcc1aa82f30b82) (w 0x8c44ab83bf07e2 0x1e9c2cb886b0bd6 0xcc413a835b0abe 0xaec06785350ab2)))) (q (q (q (w 0x1aac1ed89cb0eb6 0x1cec2b48241047e 0x1bf439e86c70eba 0xd5404043318e52) (w 0xbcc1df81dd07e2 0x15142f585df04ea 0x1e9c2ac858d10d6 0x248429a855f0ac2)) (q (w 0x1d6c15d80cf0f5e 0x1d7439d83db1396 0x2060ff873d0d8e 0x90406287431465) (w 0x1a2c51480810d56 0x1c4c07284d70662 0x1ca40b787690dfa 0x146a040c729021a))) (q (q (w 0x6d43df40e589b2 0xcc629a89f883bb 0x26ea1adc5cd0101 0x5bc3b482630b7a) (w 0x170c38943b58102 0x1c4c06287670a5a 0xd6c1da86ab047a 0x87408d8668876b)) (q (w 0x15662958a0289af 0xed413e84d704f1 0x1da21adc35b0102 0xed6040816f04c2) (w 0x163226bc1190cd1 0x135c35580c50632 0x9f413c82171452 0x14c43248199076a)))))) (q (q (q (q (q (w 0xd6c30787630e26 0x1b8c0b787690102 0x14842d58a088103 0x223c17f82a482df) (w 0xc04023435b894a 0x135e0658536876b 0xffc20a45698a7a 0xe841f745798bf6)) (q (w 0x12c41ab84b28b6b 0x170e20087fc86af 0x4d41fd84c90961 0x1b40e343fb8bf6) (w 0x17ee23d84a48b9b 0x15da1adc36706b5 0x66c0c6462b819e 0x1b1e29a8a4e8c93))) (q (q (w 0x14d4121810d09d9 0x292237ec7670e26 0x1bf43b4473b8f82 0x33c419862a8dfb) (w 0x1d0e17189568c57 0xe9e2b685db074d 0x15b60b9817f08cd 0x1294253848b1421)) (q (w 0x1d6e18f895c8bb7 0x252c0b7475d8bb6 0x14d43e0863f0a6a 0x1bf438987690486) (w 0x1bf629a873a82df 0x1ca4086816f0e51 0x1cee4e6818882df 0x2040ce88671185)))) (q (q (q (w 0x4f42d047ab8ec6 0x274449e47b7831a 0x5ba3fdc4a50f73 0x203413847ab8f56) (w 0xc3c1e886ab0482 0x128c25289d109f6 0x1cf40fb819d0912 0x16321e8c5350e26)) (q (w 0x250c06281f100fa 0x4ec13288070d56 0x274418785d9127a 0x67443385fb134a) (w 0x14d4389873d08f6 0x1d8a2ecc3d10102 0xa041a747fd833a 0x12f42f081c3111e))) (q (q (w 0xa0626c84bf10aa 0x233c20a8489093d 0x265c1fc8829026e 0x1d7c2d082810eca) (w 0x1ff43b0808110ce 0x1d8c1e885350bb2 0x5be0b787290f56 0x5ba140c093100d)) (q (w 0x5be39486e30662 0x129a198c137082d 0x17ea190c4430642 0x20241f9830f02f6) (w 0x184422d434f8b52 0x4340b743d18052 0xaac209416f8e52 0x3de45b80f688b7))))) (q (q (q (q (w 0x1a8224fc65d02dd 0x57411c45d98402 0x1ff60b4890c8f57 0x1e5a406c19b1131) (w 0x66c0c548338b8e 0x23960bc8238908b 0x64409b818d0035 0x23c038894c921b)) (q (w 0x9462ce825080e3 0x1d722cec1f90a79 0xc64339475d8352 0x24de0cc801a9243) (w 0x250e07580e9046d 0x83e311820f0d01 0x188e31188cb0d09 0xdce2f28373077d))) (q (q (w 0x27da465c4890949 0xdcc2ab494b84b6 0x23921b9c9090fc2 0x24842c2495d84b6) (w 0x137c3dc85da932f 0x257411c808d02e6 0x96c4f4423984b6 0x8e611c83c90f73)) (q (w 0x171a1e4c3e70b8d 0x17fa1f3c3190ace 0x9343cc456786da 0xae41c6495d8d6a) (w 0xc6e18d851c93d3 0xa1c39f88a30e8d 0x19041248542850f 0x33c1b9454384e2)))) (q (q (q (w 0x27b60d687be86e7 0x27de148828b0845 0x161443582f30781 0x15941284a098052) (w 0x58e0b18a068acb 0x281e002800701bd 0xf82506c30f0095 0x1dc0774a1186d6)) (q (w 0xf7c4c243d587aa 0x3540b1498584ca 0xe3400282b882c7 0x96c1144a3385da) (w 0x120c13288fc946f 0x7c404981b29493 0x120c17684668367 0xbb61f4898502ca))) (q (q (w 0x1472526c5c70e0d 0xc542da494b9296 0xf040aa83be8b6b 0x293e156841882ab) (w 0x1f3a2ecc5d90d71 0x294e3b586c90e7e 0x1b443be874b0f9d 0x12f42e684be94ab)) (q (w 0x8d425b85188b9b 0x29660c1846494af 0x23252dc1090d49 0x142a4f5c48913d6) (w 0x424351481f903e 0x27d613089f494bb 0x1e4c3c6860f0f21 0x1c74501872094bf)))))))) (q (q (q (q (q (q (q (w 0xd2c1c64a618e32 0x2996084865894c7 0x2e2533c11b04f9 0x1e62534c38906fe) (w 0xe32535c5310a4e 0x4bc4f14a6d871e 0x46c4f8412f8136 0x29be084892e93e3)) (q (w 0x7c42dc80930021 0x29c6129833c8b73 0x44e34a81130e65 0x29ce086810b0d09) (w 0x29d608581090cf5 0x195a53bc3a50e41 0x29e61f88677074a 0x1e7a4a8c9510a39))) (q (q (w 0x1a0a53dc69b074a 0xfa44734a7794ee 0xe5c3b44a7d92f6 0x46413f4a7f8d36) (w 0xfcc18c87ac9503 0x2a163e48a8387e2 0x1a42543c10b0cad 0x4644c64a89872e)) (q (w 0x9ee131827a9517 0x27d2114c2530451 0x46424f49f58c1e 0x9e40be80f4893f) (w 0x4640234a8d84be 0x1c8c0678776951f 0x2a4e2d088be9523 0x197254ac2fd07c1)))) (q (q (q (w 0x33c3304a978232 0x27404f85dc9533 0x1e7c02786b89537 0x1c843a986d50efe) (w 0x1e644838794953b 0x19c25e4a9f8f2e 0x9aa033c4d910aa 0x10b43ea426b84c2)) (q (w 0x2a8e067822c9543 0x1f0a552c0c70e29 0x1f0e3ca878d1402 0x24be49787af0d59) (w 0x29e2500c46d0645 0xe5c3b14aa78f92 0x23243b84aa98d2a 0x1d864c087609557))) (q (q (w 0x2ab634183970e25 0x2abe33d83970d55 0x10402382d30049 0x18ec550861e804b) (w 0x97c43b42d38bf2 0x127e24f816e8c77 0xbb22dac52d0b69 0x103423a42ed82c6)) (q (w 0x13e084804e88eb 0x263a0d7c127035d 0x14cc13748778a4e 0x59e296816684df) (w 0xf9a4c7c5270a1d 0x14bc51c43e78a62 0xbd613282f49473 0xc92315c5270c55))))) (q (q (q (q (w 0x1f0c3c243258542 0xa3c25e47c38f2e 0x1f5448389d49543 0x27560b9827c920f) (w 0x42558c2571416 0x4f42274ab3837e 0x1c4e1ca8712956b 0x1e1a001c0030375)) (q (w 0x24020ddc7d5120e 0x17ac4194787818a 0x6644b848338f82 0x6ee0dd8a9e920f) (w 0x1c824b8c3950ed1 0x66413c42cf859e 0x13964ce84e4953f 0x1d8a55bc21104fd))) (q (q (w 0x1c8255cc797072a 0x8444c547138e26 0x2af608c86769577 0x6a55fc1370c9d) (w 0x2ac44574ac19186 0xcf2457c25704fa 0x6fc50d433d84c2 0x62c0bb80249437)) (q (w 0x2ac60868908804b 0xa02561cab3046d 0x33c1df42818136 0xbae0b682ea958b) (w 0x3b2563c3410981 0x43452d4ac9822a 0x2b2e086872e94b7 0x2282411c10d1045)))) (q (q (q (w 0x9043638209041a 0x2b3e1ed86b8959b 0xfc21c0c1c30701 0x47c05b4ad1872a) (w 0x2b56451871a95a7 0x1b9a4acc9590549 0x168c4564ad788fe 0x16c456148ad8f82)) (q (w 0x2b0e11e850e8b63 0x2ea2aac06d0aa9 0x273a164c2c9059a 0x43439449cf80d2) (w 0x2b6e2cd873895b3 0xf8256ec3f913b9 0xbcc2194adf91f2 0x134426783ef0782))) (q (q (w 0x1f143ea85eb10d6 0x2882179c7c10052 0x9c1ea80470042 0x68c00686050066) (w 0x165c121862a804f 0x10ce12686a287ab 0x2b1a267c1690475 0x664420462b89ba)) (q (w 0x70c1a584c29443 0x4be10a812e958f 0x1752165c2cb0571 0x118a570c2990516) (w 0x1602571c2f905fe 0x3c3744581826e 0xba572c291051e 0x188c37b4ae788f6)))))) (q (q (q (q (q (w 0x14ac29187988c47 0x1e4c4aa877695d3 0x2bb644f895495d7 0x1cc439c85230192) (w 0x1cdc386872b0d4a 0x2aae555876e95df 0x213c4358aeb077e 0x11b429284e295e3)) (q (w 0x1a9439587310e72 0x2bc42d244e38e66 0x18f4511881c8b4b 0x1e5a578c07d013e) (w 0x632579c5230a4a 0x41c32c4af58842 0x2bb60678aec95ef 0x24163d789051589))) (q (q (w 0x2a5257cc89f1589 0x20c5114afb864a 0x2bf608687309447 0x6a57fc10d0e55) (w 0x91c2ba4b018346 0x2322064c2e30192 0x18fc22c8955044e 0x1f843e086130bca)) (q (w 0xb8c2368525145e 0x1cac1218aaa844f 0xc644da86468aeb 0x18a22bac7710aea) (w 0xb8c08687330632 0x15d62ba890915fa 0x19aa314c7430ee1 0x27b450e46478232)))) (q (q (q (w 0x8042d5894e8e87 0x1dd429486ff0a42 0xa7c15083e0936b 0x33c1218742943b) (w 0xe0c33189b5145f 0xe0c4d68662936b 0xf8417f84a50322 0x26d44c485a111f2)) (q (w 0x6324d6cafb11e6 0x12924dac13d033a 0x23e41f082ff033a 0x6c57d89b50b42) (w 0x33c3a149ad935a 0x90c555c8f3136b 0x2c160d188669607 0xbfc1f64b078036))) (q (q (w 0x168447c83e105fa 0x2c0c2768775015a 0xfb64d688f30486 0x1cac581caed0e61) (w 0xf821f6c8f307da 0x129426082fd06c2 0x68c0d684c508d6 0x6c116850f0a22)) (q (w 0x179c409854b0c7e 0x23cc57e80cf12aa 0x26b612183ed135a 0x2bfc4d688f31605) (w 0xbfc56f43ed87da 0x6a4d6c61d0802 0x74c19a4adf95ae 0x213c1ac8311062a))))) (q (q (q (q (w 0x21dc35485850b56 0x6a0e9c5210052 0x255a19ac3ed0fee 0x1b141acc86b060e) (w 0x213c4d543ed8052 0x2292581c0290d8e 0x25bc54a48a585fa 0x26343384a959312)) (q (w 0x1d0c435823d12aa 0xfb408180cf0052 0x235a1f6c527066a 0xc92584c2fd05fe) (w 0x22941f08995152e 0xfb419a83e5034e 0xbe42b688a4864b 0x1c03289e887db))) (q (q (w 0x239c08b863a932b 0x19aa585c3e51212 0x2c2c586c103131a 0x2a3a585c3e504be) (w 0x6ae18082fd0356 0x168447c83e10cd6 0x2a3e1f28b0b152a 0x2b7a585c995038d)) (q (w 0x149c5478adf935a 0x27f2547c335064a 0xc54201866b08d6 0x1614484830f0622) (w 0xa4427876b0e7e 0x284428149fd8a4e 0x1a3433582170356 0x2a3c27489fd0216)))) (q (q (q (w 0xf942558335064a 0xcd644f8aea864b 0xd6601483590b09 0x1ce4086889f8eee) (w 0xcd24fec32511e6 0x1ddc0678adf12c6 0x6ac33c4335864a 0x23e4508c3e10357)) (q (w 0x2a3e1f28a950b42 0xdac26085f31615 0x26b45088aeb86c2 0xc944fe8335151e) (w 0xc9611083e5143a 0x1d0c4aa82430e61 0xcd6067802910d6 0x23da113c2270c51))) (q (q (w 0x190402e857b02b6 0x2b141ce82df1352 0x26c42da80cf12ae 0x89c3bd878d0f22) (w 0x1f844358809050e 0x2bcc255836f0052 0x13ac312415b864a 0x89e18c89b11402)) (q (w 0x13ae3b887750ede 0x56e1928af302b6 0xe744ce85091365 0xc644d885b5104e) (w 0x1c94399872f085a 0x26d412182450d86 0x1f0440486210c66 0x1cda122caf30fc2))))))) (q (q (q (q (q (q (w 0x2bcc4d68245145e 0x71a122c15b064a 0x45c53c45098696 0x1f8440481030232) (w 0x15b62b6827c936b 0xf0411e82dd136a 0xa443583e50e86 0x56c12280cf15e6)) (q (w 0xaac1724245864a 0x187409a876d0b66 0xa4c18b846b09a2 0x24ac13785110a1e) (w 0x1f842d5884f0b92 0x1cfc22885210052 0x2bcc12186c90ed6 0x13ca137c7750ee2))) (q (q (w 0x16244ce850f039e 0x15bc1ff84150296 0x16d424c839d10a2 0xc4c18c89b1104e) (w 0x20243108633119e 0x1f843e08829109e 0x1cfc22884ab0052 0x1db421686c90ed6)) (q (w 0x1dc4579815b135a 0x56e1228775064a 0x116a122c9ad0669 0xd5402e89a9058a) (w 0x33c56289b111ee 0x1ccc39783f702ae 0xbc417c846308ce 0xf84235840d0486)))) (q (q (q (w 0x13141b583230a1e 0x233c19a8a1d11c2 0xa4414886b109e 0xc94255836f048a) (w 0xa9c154405d82b6 0x151c18684550ba2 0x18fc3228869112a 0xb8c464846d0632)) (q (w 0xa4e032880a848b 0xaa6236881f12a9 0x1cca155c21513c5 0x174162c5250a52) (w 0xbf41da405d864a 0x13fc20d84bc85cb 0xc4e041833a861b 0x19c218bc1990319))) (q (q (w 0x17ac40980cf12aa 0x40c08c892107e6 0xed6483801a866b 0xf944d68335866a) (w 0x12fa1ffc05d064a 0x11562f984bd0a12 0x265a22dc32b15f1 0x15b208cc1030232)) (q (w 0xbe419a811904be 0xf9450e8aeb054a 0x174192822107fe 0x161202ec52702b6) (w 0xc6457f87710a4a 0x466192805d0ee2 0xf940adc6470769 0x284a02ec05d0232))))) (q (q (q (q (w 0x4663cc87390a66 0x1e7a192c05d064a 0x2a5c33c433595d2 0x17602e832507ca) (w 0x1cdc1ea810d1271 0x1bdc0ed8418864b 0x255c1f789e3060a 0x21ac40488cf035a)) (q (w 0x1f8441488f703ee 0x1cbc06782f30052 0x2aac12186c30e4a 0x119c1fb815711e6) (w 0x76e479832508c6 0x1dc2179ca731211 0x26c43b843058632 0x26c40858694864b))) (q (q (w 0x6741ad43ff9212 0x258c2c1838f0aea 0x1caa20cc05d0036 0x26b458481db04de) (w 0xedc00d85bd0832 0x287419b83e5071e 0x1741b383e105fe 0x168427c84bc83b7)) (q (w 0x1e32137c9890942 0xb8c48c44198c52 0xbfc13783fe89a3 0xdfc2c1836707c2) (w 0x1740ed83b1071e 0x33c395426f8a4e 0x16ac2a588c50462 0x6b453983f10bee)))) (q (q (q (w 0x12840c884f90982 0x55c2c1838f06b6 0xe3c47983ff08ce 0xcdc13781db0762) (w 0xf8417f8a1d06fe 0x6a137c05d06ce 0x143e1ad85098342 0x9bc287852707fd)) (q (w 0xe3c2c181db0762 0x275c4ad41db80ba 0x255a137c7930b42 0x2ac2287c10d1266) (w 0x76c39c805d071e 0x2bb43c9451191e6 0x235c3cc456d8eee 0x258c2b689ad1362))) (q (q (w 0x76c50e8583071e 0x1741b383e105fe 0x227c0d58a6a8adb 0x15b41d8869b0216) (w 0x76c1f283e10a22 0x1a4a02ec05d06ce 0x228c4048791107a 0x239c48441ab8fc2)) (q (w 0xa7c17e895883b7 0x14462d089d307c6 0xd62117c56b045d 0x28d428c456b90e6) (w 0x7d425b8a430ff2 0x6c04d813d156a 0x15b641a810083eb 0x102190c1a30641)))))) (q (q (q (q (q (w 0x26441180330336 0x2b14195838d012a 0x40c158802910d6 0x29cc010801b14b6) (w 0x27422b7c38310e6 0x25405b45758346 0x2364324458980ea 0x1624374809b017a)) (q (w 0x21ac562832b0986 0x842b785a10052 0x17453989cb0036 0xe0c08188730442) (w 0x1efa05ec56b14b6 0x904566855700aa 0x1cfc02ac6ad0736 0x15be3ba86c90ed6))) (q (q (w 0x19ac00d81a305e9 0x1dd451583190ee2 0x1cac57f856f0b13 0x2f602e8873017a) (w 0xf8a2b7c47b13a1 0x187420082ff13a6 0xa7e14f82e08b67 0x1b243ba80550e55)) (q (w 0x21cc1ac873f0ed6 0xb860d1856e80ab 0x6c18c866b0ee2 0xa942b588730b0a) (w 0x17402a83df07ba 0xb7c23b4055817a 0x17941ce882712ae 0x1f844d8842d0c42)))) (q (q (q (w 0x1c9439b87330f82 0xb7e565810d0e5a 0x173200cc1370031 0x187420081f50a26) (w 0x29cc00d82e105be 0xf7415282bb15fe 0x21cc1c18a5b07be 0x88405e845100aa)) (q (w 0x1cca02ac05d0a0e 0x200205ec5310a6a 0x6a149c3890526 0x5ec3fc82df8312) (w 0x106c1c683610f46 0xe321eec5cd083a 0x2b14395430d861a 0x17ac2d5881304e2))) (q (q (w 0xb9449083f30bee 0xf8c3d1823d02f6 0x474186832b06c2 0x110405e83dd042a) (w 0xa4c0fb84d909fe 0xb9652d822110aa 0xf8c3d1817b1149 0xb942d088e113a6)) (q (w 0xb7a172c4d9053e 0x79c13287f9029a 0x11142d084bf0b9a 0x215411082e51396) (w 0x17402a84d909fe 0xbe42408a3285cb 0x238423d88fd1126 0xc3626c829f0b66))))) (q (q (q (q (w 0xc3223bc813121d 0x215414982e51492 0x15602e822100aa 0x71c0328af50719) (w 0x22941f188f90c56 0x29d41ac42e58342 0x884172801a8903 0x1ba44ca84c285cb)) (q (w 0xa7c11082e50b42 0x15ae28488a485cb 0x154172836107c6 0x2c2c31542e580ba) (w 0x2c2430ec3e306c2 0x17411082e50b66 0x40c42142e5853e 0xd6602e888b06b2))) (q (q (w 0x20c346811b1085 0xc641cd858d0cd6 0x1ab43b886ff0212 0x6c02e888b06b2) (w 0xbd2172c05505ca 0x15417283598342 0x540a1462980ba 0x110c158838d084e)) (q (w 0x1944e3838c8c8b 0x12f437484c30a26 0x116c4e586450b42 0x884172805d0c52) (w 0x1a64041856c88b7 0x45c0c6852d026e 0x218413e81f70206 0x33c43a82630342)))) (q (q (q (w 0x15402e845b0036 0x2c342c4445b85ca 0x154172826308b6 0x28ec543445b80ba) (w 0x222c54185898206 0x18a408b88428c53 0x222c13187c10bd6 0x154172845b0036)) (q (w 0x69c2b7445b80ba 0x222c3e486288adf 0x98c4e5856f0b7a 0xb9422d801b00ba) (w 0x1edc47c42e580aa 0x6c0d088a507c6 0x235c130893c88b7 0x17422d85b308f6))) (q (q (w 0x2aec240445b853e 0x154172845b1116 0x27e2240c01b00ba 0x120435687710212) (w 0xb9402a845b1116 0x116c1ac801a88b7 0x265a1acc05d00aa 0x98c48f858901ce)) (q (w 0x116c00d888b00ba 0xb961ac805505ca 0xa941b082930719 0x168417f84450836) (w 0x1154130826b11fa 0xb9426c885509fe 0x15602e822100aa 0x21cc1c78a5b1211))))))))) (q (q (q (q (q (q (q (q (w 0x16cc58442e580aa 0x1ed41794359853e 0x17443983df071e 0x1ad2172c2e500aa) (w 0x1f9c39942f38222 0x114c1ef83588837 0xbf42bf82e488a7 0x1541b383e305fe)) (q (w 0x4244d886b488ab 0xe3c22a888b1212 0x1424447445580aa 0x115402e82e51396) (w 0x222c1ff42e580aa 0x11541ef87b505ca 0xb9602e8055071e 0x44a0edc10b03b5))) (q (q (w 0x2f41f883ef0632 0x2a8c4c183be8227 0x204c2fb854b019e 0x171408944558bd6) (w 0xdfc25e84550b42 0xbfc17e83b1071e 0xd9c3d1823d07c6 0x17402a82e509b2)) (q (w 0x1684033880e8227 0x1e8c130811280cf 0xb9402e84d906ce 0xbf41ad411380aa) (w 0x43c3de819107c6 0x1e8c11e838f0d5a 0x1a3402e84d906ce 0x1cac02a82e50762)))) (q (q (q (w 0x6c433806686b7 0x7dc0ff86ff06b6 0x6442fb85ab134e 0x1cac40d87bd07e2) (w 0xd9c3d1823d071e 0x1ab4087805d09b2 0xb9408983b10d1a 0x183c192406780aa)) (q (w 0x1541c7811300ce 0x1744e5805d05ca 0x19e02a82e5075a 0xd9c3d1860107c5) (w 0xb9402e806709b2 0xb941d689cb00aa 0xf8a02ac05d00aa 0xf8202ec29b053a))) (q (q (w 0x143a033c29b053a 0x208c578838d071e 0xa3c004872710e6 0xb8c007800d0516) (w 0x1cea087c7410e92 0x6c0ab86290342 0x152c2f5891f0462 0x25542f38813021e)) (q (w 0x145426c84630e92 0x33c02e80670a26 0x2b9426184bd035a 0xa44147828d0e82) (w 0x1ce202ac22100aa 0x176436879f0a5e 0x43e39889730d49 0x1ce439982e90e61))))) (q (q (q (q (w 0x131435e411380ba 0xa450088a30c22 0x2bcc19a42e585c6 0x416063810485d3) (w 0xeec17189af0d65 0x3a407587aa864b 0x1ff42b940eb8cc2 0xd6e0bc84a4866b)) (q (w 0xc444d480cd12a9 0x228c1ce83a10bca 0xeb6354867f0b0a 0x1c8454a88a50751) (w 0xdbc33081a3075a 0x1c8c38b88f30956 0x1c34086871b0e1a 0x19b41d643bb80aa))) (q (q (w 0xdbc33186710cee 0x19e447984ab075b 0x74a22acafb1312 0x34400841d389da) (w 0xcd2240c0d508b7 0x2454240c48104b2 0xeec22a85098346 0x14241c1445587ca)) (q (w 0xeee1f283bb08aa 0xeec38a85090cd5 0x19e21ddc3e500aa 0x24ea1d6c8f3075a) (w 0xe744d444558fd6 0xeee1dd801a8a13 0x27e0a0809f11d9 0x282c2ae802b08b5)))) (q (q (q (w 0x506086870c8057 0x23e41f0819d1149 0xeee00d83bb0b42 0x15454b80eb120d) (w 0x3ae1f283bb0036 0x1ff419a80d10bb9 0xeb61c183ac8777 0x18842e3826d1199)) (q (w 0xc6430a88951012 0x17f42bd815884db 0x9b448c845907fa 0x1c74171824508da) (w 0x104438d87230e1a 0x9b609f8a1482b3 0x56413682590775 0x4fc214426d8956))) (q (q (w 0x116c19a43bb856a 0xeec24043358ffa 0x154255815904da 0x56600d83e501d6) (w 0x9b61d8838f07fd 0x10ac4138aff0791 0xcd415a813f084e 0x1dc43b7846d04b2)) (q (w 0x5643bb87150dca 0x56607583e500aa 0x198215ac4eb0eed 0x91411e83c981ce) (w 0x1c6c391871d0036 0x1eac074890687ff 0xffc213c01b04aa 0xffc213871487ff)))))) (q (q (q (q (q (w 0x3ac1f2805502b2 0xffe1748ad482b3 0x10e1d681150085 0x12ac0218a730355) (w 0xa1c08681d28087 0xcd411e811304de 0xffc17484ab0086 0xf94075895b0656)) (q (w 0xf8418082fd00aa 0x6c0ac85a111f2 0x44e06087aa8087 0xba4014886b077e) (w 0xffc021801b04aa 0xcac07583e500aa 0x5642d088f912b6 0x10e07582e9056a))) (q (q (w 0x1c7429282e50e35 0x220439c41ab8e46 0xc64362426f858a 0x44a162cafd056b) (w 0x1ccc58183c1047a 0xb8c01482e510d6 0x44c162878c8227 0x6ac137811904da)) (q (w 0x6c075804300aa 0xf9402a81ab084e 0x10bc201411381d6 0xa44d88625109e) (w 0x11b4292876b0e7e 0x12ac1f082f10632 0x1dbc3bb84e911f2 0x44c3b680eb0ee2)))) (q (q (q (w 0x10e0ac85a10086 0x284c38640eb95be 0x1c7439187210a46 0x26c2089c05501d6) (w 0x1c7408985bd14ee 0x6c02a83e501d6 0x44e5288a3881d7 0x46617f82f910b9)) (q (w 0x1ccc383810d0225 0x267c44c41138f2e 0xc642e38acb085a 0x1f0431087e11012) (w 0x4342e3415980ba 0x202408981590e6e 0x2b5c4b3805d0fc2 0xf841b0836b1482))) (q (q (w 0x10c0b589ad0232 0x804475405d81d6 0x17602e801a81d7 0x44e1b0836b1481) (w 0x11d425281fd12c1 0x92c38e840308d6 0x171c1878311062a 0x16140e985ab109e)) (q (w 0x148401488091212 0x1bd4386867f021a 0x1b0438b870f0e46 0x5ac3fa415991e6) (w 0x17427481590036 0x12ac02a804308a2 0xea41b588e08357 0x6a0e9ca1d07c2))))) (q (q (q (q (w 0x6ac125c1d30232 0x114402a84ab02b2 0x10c4d6805d09d2 0xf841d48aea82b3) (w 0x10c4d68a1d00ba 0x112c4a341ab82b2 0x171c1c7810b0d06 0x6ac2b5871d1362)) (q (w 0x1c8c29387c10bd6 0x26b450e805d00aa 0x18ea0d5c1590086 0x6ac12589e701d2) (w 0x26b402e83e502b2 0x193c00d40e98086 0x140c26081e702b3 0xfb41f0836106d6))) (q (q (w 0x6ac1f683a88357 0x3a6074804300ba 0xbe423381610035 0x17407481d305fe) (w 0x1422021c043135a 0x4341f983f10622 0x17942da895500b6 0x228c3e087e10bd6)) (q (w 0x1c6c38b836f0e42 0xa5202ec8190e1a 0x2912074c71b0b42 0x1a0c2fb823d03fe) (w 0xd9c1d883f10f46 0x6ae3518111071e 0x215427f829307b9 0x206438686f50356)))) (q (q (q (w 0xea424a41d389b2 0x3a40e983df1396 0x12ac40c805d09b2 0x17602a87150086) (w 0x1c6c38a89730d45 0x74e02a87210a5a 0x98c33080e70035 0x17402a81d30497)) (q (w 0x4244a241d38086 0x1c6c38a86a3124e 0x183c38e83190a62 0x3a2136c0550086) (w 0xf7c4e583a9092a 0x183c38e853104da 0x10c02e81d309b2 0x150a02ec0550e2a))) (q (q (w 0x64c1ce83a10b56 0x171c1f382cf0bee 0xbc41ac871d085a 0x14b438787170d82) (w 0x1c6435181110e42 0x3a602a80430b66 0xd8431583671615 0xa7c2d980e907c6)) (q (w 0x1c34100805d0086 0x3a602a87210dea 0x74e33082e10035 0x75c0ef858114c1) (w 0x9c40c98251039a 0x16ac2c987b104ea 0x1c742e385f70bde 0x38c4e5810d03a6))))))) (q (q (q (q (q (q (w 0x141c386820101d2 0x17438b86c10086 0x154390852d0dea 0xd64229861c81d3) (w 0x17402185b3053e 0x1e9429f857883a7 0xf9c2f5890d0112 0xc6421685c70b1a)) (q (w 0x31c08481d30e3a 0x12ac35185b30e32 0x1c3c38a86c10086 0x14b437a805d08a2) (w 0x3a412580550e42 0x9c2074c0550086 0x11ec47e823d069e 0x44442a88e103ee))) (q (q (w 0x136414f86a30356 0x1bd452488190e1a 0x3a426c826b0b86 0x176021805500ba) (w 0x3a635c89730f21 0xe7443580890455 0xa42ab8a090582 0x28e20d5ca2b1212)) (q (w 0x27720e9c8a50322 0x1f8c3098057109a 0x8ae10088a30ca2 0x16d41f980890869) (w 0x16a43d388090202 0x232125c0c70b46 0x92c128c271047a 0x6b411586cf0ef6)))) (q (q (q (w 0xdac47c862b07ee 0xa1c0e983e306a6 0xc5428441d38402 0x28ac48480cd0622) (w 0x1abc35988a30356 0x6ae255836f03a6 0x18ac3f581690c09 0x68c48a88a507c6)) (q (w 0x43c0d580e883a7 0x10c52d887300aa 0x22940d4866a8357 0x19ac329801a8457) (w 0x168c41887ed026e 0x18ac12881ad0eea 0x80411583e306d6 0x296c0d587750e56))) (q (q (w 0x16120d5c8730086 0x1ad2115c3190222 0x16144358319124e 0x92429e424b8052) (w 0x1a7c13a82710326 0x171c2c685f70b56 0x1acc3c680c70632 0x80412586cf0ef6)) (q (w 0xa1c52d810f01d2 0x24343f640e990e6 0x161c008804d037a 0x62c29e891502d2) (w 0x9c40c881930492 0x17dc2d5859304ea 0x1dc410085c70dca 0x1b2435687750e56))))) (q (q (q (q (w 0x296c43984ab0ed6 0x17402a81ab01d2 0x197c0e986d8821f 0x6ac18e87068357) (w 0x1c2435086f70222 0x43e02e8043021e 0x294a088c0430a22 0x13dc12483a1073a)) (q (w 0x64c2d587b104e2 0x171c1f385f70bde 0x1db43b8842d0402 0x3a435687750e56) (w 0xf8c1788a5b10e6 0x44402185a113a6 0x8ac38340e9821e 0x44407486a10dee))) (q (q (w 0x16cc02140e990e6 0x235c12d893c821f 0x446021829f08f6 0x1f720d5ca5104e9) (w 0x8040d585a31062 0x203433b41bd82d6 0xf8c31581ad037a 0x21cc00d80430232)) (q (w 0xf9c0c885ca8233 0x1c243818707085a 0x43c02e81110232 0x1b7208cca5b01d2) (w 0x10b41f381911156 0x1cdc39781110e66 0x43c02e811914b6 0x252452b40e981d2)))) (q (q (q (w 0xcd409f83bb02ba 0x3aa087c01b04ba 0x171c21685ef0032 0xcac451878d0f06) (w 0xebc04c801f071a 0x9c200cc2b3150a 0x64c2d587b10aca 0x171c1f385f70bde)) (q (w 0x1b243b68771085a 0x20cc10080190ed6 0x21cc07185071186 0x272c02a810f066a) (w 0x174074804304ba 0xe3404c86808033 0x2424195838f074a 0x1bfc38487051146))) (q (q (w 0x21cc19a82b30032 0x174074825d1396 0xbb4086801b0086 0x6602180e900ba) (w 0x198c00fc80d0035 0x2a1200cc05d0032 0x248c51240e99116 0xd2c25c80eb84ae)) (q (w 0x4460cc8898821f 0x17400c81198036 0x45e08b83b48033 0x64e4e98ae307c5) (w 0x96c0ae88b311f9 0x10c00c805d0036 0x1760c5801a8033 0x2c1c56041bd82f2)))))) (q (q (q (q (q (w 0xc7438e41d38cc2 0x1c34390810d03a6 0x74e00c804300aa 0x18d42ae89111415) (w 0x28fa115cac7126a 0x67400d424984b6 0x261a128c8a50497 0x27406f426b8382)) (q (w 0x7d4124845504d6 0x168411541f5813e 0x10c1f1825103ea 0x7d600c81d30226) (w 0x97401588f10035 0x10c0e981c103ea 0x28dc0e9402b8032 0xae02180190056))) (q (q (w 0x249c351826301cd 0x42c1f885eb1026 0x198455d868314ee 0x74e390852d0036) (w 0x11ec0d089cd0319 0x10540c889c483eb 0x1c7418c842d0932 0x16cc1fb871903ea)) (q (w 0x151c2f587a50326 0x42c53b83f10be2 0x14b400d8abb0d06 0x1c540e9871b0e42) (w 0x15400c802b0086 0x74c13183c883a7 0xac02180550036 0x10841db838c83a7)))) (q (q (q (w 0x2b1c19782110b42 0x3ac0878a1b013a 0x44c0e087a3053e 0x250c457409d84ae) (w 0x704021802b013a 0x74c114801903a6 0x1812015c0190056 0x1c7404ec1a306b6)) (q (w 0x17ac1f985c7061e 0x1984493801b1026 0x23f40c2806281d7 0x13fc13282d905a2) (w 0x1a8c1ef89cb0752 0x2064086866101d6 0x10c01584d90e36 0x18e02a870d0e2a))) (q (q (w 0x26942c18a9b0619 0xac00c81a30bf6 0x292400d80430326 0x1e8a075c0430056) (w 0x23841b383371126 0xa7c2d9866101d6 0x136402a80631492 0x1772031c0430056)) (q (w 0xd2c3e3809f0492 0x168204fc4d91482 0x27e3e3809f146e 0xea417f826111f9) (w 0x136404f80630be6 0x6602180190056 0x1f8c3e2807d14d9 0x1c9c458852f0057))))) (q (q (q (q (w 0x3c481883f0516 0x130c0d68009001a 0xa4414784bd098a 0x7dc13d40438eaa) (w 0xf8c296802b0c86 0x131426c87550086 0x130c25e883f035a 0xa6c38880671206)) (q (w 0xa2c14e800d001e 0x641488009051e 0x7b40c7401980aa 0x10e29489728057) (w 0x149c3ca860f0f39 0xa4455040558a62 0x19e45b899880c7 0x27e08087af1459))) (q (q (w 0x3ae0ae82570391 0x43e1cf83a30c81 0x644089c8670035 0x584203418584e6) (w 0x66c48a818911b6 0x64e18883f2831f 0x26f20e9c07f0a81 0x11fc4a941f58912)) (q (w 0x2a402881008453 0xe541cc405180fe 0x197435b407f8a5a 0x1cd408181090cea) (w 0x160c025422b821a 0x14bc456404b816e 0x14b402a879a816f 0x926406866280ab)))) (q (q (q (w 0x9462b881e71169 0xfaa12bc13d0851 0x92c4e8425d81b6 0x1292131c727127a) (w 0x2f447982630496 0x5d43fa801a84c7 0x98e29a8263017a 0x1c60da80c500e1)) (q (w 0x23cc13184890179 0x98e22089f6817b 0xfca107c20f0c45 0x27c38a426b9012) (w 0x9b63f2809f925e 0xba137c0bd0b09 0x108a13dc46305ee 0x13ba143c591058e))) (q (q (w 0xa4e328897d0a8e 0xdf214ac1611089 0x58452c429b8c06 0xace12a80e6853f) (w 0x1aaa024c01d0091 0x40c538849f0212 0xb3e4718650858b 0xb1633482c515b1)) (q (w 0x1412170c07501dd 0x12140c542e58432 0x20604086e302ba 0x62a0a9c1531335) (w 0x6840c542e9893a 0xb3e17182ce85db 0x162c02b83550b5d 0x155c3f085e51412)))))))) (q (q (q (q (q (q (q (w 0x161448482c1018a 0xe441c9864085e3 0xafe15f83f285ef 0x2a40a881d51141) (w 0x146055827500a2 0x10fa054c4010ca9 0xacc00d40ab87f2 0x43433986b50e66)) (q (w 0x5340c541d58212 0xfe431684b1098a 0x11a405e878d1052 0x1e54202802d1316) (w 0x282c30f81ad03ce 0x4f43c286db046a 0x57409d874d0b62 0x7dc48b402d84b6))) (q (q (w 0x1e64119810703e2 0x94c39980bd005a 0x1f0a119c2590d6a 0x7dc0f881ad06d2) (w 0x148431685ab04e2 0x1194179823d1052 0x1ccc11988ef080a 0x60c0ba8259017a)) (q (w 0x8ce016813d04a6 0x8cc09d874d0b61 0x34406a861e8567 0x35657b87d681a3) (w 0x6440cc819b0e66 0xbce0ae86b513f6 0x2034399819101a9 0x57435a80590316)))) (q (q (q (w 0x4ec15980d105e6 0x285401687990466 0x1460288270805b 0x7a40ae8a350469) (w 0x7bc06ac02d03d6 0x1ccc083855683d3 0x34435a8857017a 0x8ec06081e90276)) (q (w 0xac01680d500fa 0x1c32015c15d005a 0x1c72016c7210402 0x222a068c771019e) (w 0x35605e896313ea 0x23da0f4c489110d 0x94c4fd41eb836a 0x8ce02c819902ba))) (q (q (w 0xdec1be8355067d 0x8b411f81348477 0x155c04481af0a7e 0x99c05e85210a96) (w 0x8b411f853c8113 0x167209ac0ff0d3e 0x4d42ab87e309ae 0x2f4290854b035e)) (q (w 0x9d40fe813584ce 0x99c05e87c10b46 0x77c1118270835f 0x99c05e814b029e) (w 0x88e04185e2829f 0x234a116c0970501 0x2d605a80b905ae 0x2212140c19d0311))))) (q (q (q (q (w 0x6fe0f6864f037e 0x6fc50b817310a5 0xe5c32b41bf8036 0xb5e1b183508567) (w 0x6c0df81ed0ae1 0x236c1c58428837f 0x12a416b850285e7 0x40c020838285af)) (q (w 0x6c0b487f485f3 0x94409e836885ff 0xbfc00d81c10ae2 0xbfe0b5846484a3) (w 0x62119c2330035 0x14b4460401987d2 0x16244c581f7098a 0x262c108801912f6))) (q (q (w 0xc0628c851d09c2 0x23e425e83c50075 0xc0613083008077 0xc04186c1990dc1) (w 0xfac3c38ace8603 0xfc42fb87db0ece 0x40c11987211116 0x25ec18086991086)) (q (w 0x147428c84e10032 0x262c1088261061a 0x229418d83e2863b 0x14741b5831d05ea) (w 0x664130830d0a32 0x1e1a180c3010eaa 0x1d9c34c8a7d11fe 0xc363ba810907d2)))) (q (q (q (w 0x67c186811b156d 0x2af4483430d8cee 0xc3618686b9063b 0x1d4c3bf896305e1) (w 0x8cc39086b90daa 0xc3418e86b90212 0xc044b182330e42 0xc360cc89908467)) (q (w 0x4f40f381611525 0xc760cc83170316 0x18fc34b843b0d25 0x1f0453d83a50f5a) (w 0x84418e89cd0376 0x4f40bc816103ee 0x22dc18b818b04f2 0x664180823312c6))) (q (q (w 0x129449041bb8036 0xc643cc4211861e 0xc0618c8aa88467 0x19e0dd819900cd) (w 0x6ee13084890635 0xbd424489510119 0x2364b180d504c2 0xbd603e89ed03e1)) (q (w 0x258c0d381bb0119 0x19e033801a811b 0x25bc28083b30431 0x193a0d3c75d09b6) (w 0x13640a641bb827a 0xbd617a8556829b 0x240a0dfc1bf03e5 0xc6e00885dd051e)))))) (q (q (q (q (q (w 0x7ba18ec13f0c19 0x15405e41bf837e 0x7be03380bc80ab 0xea197c4d90979) (w 0x14a44a7403b8032 0xcfe29884cc866f 0x4ba17fc94105fd 0x27dc143412f8762)) (q (w 0x1b60368994850f 0x69a0a9c40b02a5 0x149450041a784c6 0x616299818484c7) (w 0x9a1a7c5350925 0x14d42764027822a 0x89e296822686b3 0x2f21b0c52313bd))) (q (q (w 0x14c444d408d811a 0xaa629282a886c7 0x9a012c19b0049 0xb743d0402781ae) (w 0xb7606e84ce81af 0x6a05fc11f017d 0x6644df43679346 0xdae1cd8aa486d3)) (q (w 0xdf618c846d127d 0x21921ccca751211 0xeec008816d1166 0x18c48984010696) (w 0xd6e1ad818a875b 0xbec23e827b095d 0x6f60bf81bc84f7 0xbe15183e9005e)))) (q (q (q (w 0xa8e34680830dfd 0x1e7c34d864b0e15 0x1f04319832305f7 0x5c50a43af92c6) (w 0x15c204cc099071a 0x6c04c80110292 0x258c561409980da 0xc3c3f742fb85f6)) (q (w 0x29ca1dbc3f31506 0xbec1db810311d2 0x17ac319863f0132 0x258c14e86e90f82) (w 0xd0425e84c5087a 0xa844b2806d13a6 0x17ac1db406d8bc2 0x2664b18a730f82))) (q (q (w 0xe3415c80170c9d 0x19c04c801b0136 0x10f42f082a100da 0x113a036c9d30682) (w 0x10f409e818d033a 0x1aea04cc06d0036 0x1b5c3c0872305e2 0x10ca17dc7770eae)) (q (w 0x2bbc17d835910fe 0x8c0818115153a 0x193c46c80bb0172 0xeec04c86e900ca) (w 0x6b42f082a10036 0xdb421e896312ca 0xfa40178341097a 0x161204cc06d13a6))))) (q (q (q (q (w 0x258c0d483af0362 0x258c5428aa714e6 0xd0425e84c5087a 0x6a604c8a7313a6) (w 0x4f4179821f0dd9 0x1b421e801b0776 0x26ea04cc1a90132 0x664033818b02ea)) (q (w 0x6a604c843d0036 0x265a0d8c11b06d1 0x62c20f81790946 0x258c0d88a65062e) (w 0x6c2de801b0332 0x1ba4032838d0352 0x274c2f0809900ce 0x1b41a08965087a))) (q (q (w 0x1fd449086c48133 0xcd40cc8a5b101a 0x5a443b823d0316 0x80436341a98fd6) (w 0x1aec19a823d1006 0x1e4c3cf870b124e 0x258c3f085e50352 0x9220d4c1c10442)) (q (w 0x62c09b81990fda 0x164c0b481ad0ae2 0x6a43ba86ff0a42 0x258c14e83bb0fd6) (w 0xd0425e84c5087a 0x70403683e9005e 0xbe4e989650132 0x23a2036c1db0d19)))) (q (q (q (w 0x40c5398a7504aa 0xbe017801a8133 0x2a0c2f588130649 0xeb40b1806d13c2) (w 0x1fac19583870de6 0x28f44ad84e712c6 0x70404c802f07d2 0x96c459851c80db)) (q (w 0x1ee4074416982ba 0x1b40e080990032 0xac4256838c80db 0x6432682a50972) (w 0x3a627c838c8133 0xa3c14589f700c6 0x3a607484bc8353 0x3a41bf84b90a05))) (q (q (w 0x108c37981110432 0x76e0e281c10142 0x92620f85710035 0x9244ff811105c9) (w 0x6a43f581db070a 0x7140e080a100da 0x2860118ad280db 0xe2c0b18567101a)) (q (w 0x27dc21189470fd6 0x6a61d889c30036 0x20342b38023017d 0x16600d805902c6) (w 0x187c23683190a99 0x13ec02c863d1042 0xcbc26281a90856 0xec44e181c5097a))))))) (q (q (q (q (w 0x1b400d89e105fe 0x20342ff80a080b3 0xe243f5811102c6 0x270c1d88059051e) (w 0x166036801b005e 0x2364534816912b5 0x203408885ff023e 0xbc00c81630ae2)) (q (w 0x1ee42ea40a18036 0x1fac14c828b147a 0x16403680190142 0x1641dd801a80b3) (w 0xc6408683f280b3 0xc0a036c86f0e72 0x216401e830f05de 0x8f44ae846b077a))) (q (q (w 0x263c285873303aa 0x17ac31f806d0ba2 0x10ac17183c31026 0x1dc2036c93b0182) (w 0x10ac03687770ba2 0x1e3423b83be80db 0x304036876f15fa 0x96c4a5406d9276)) (q (w 0x1f04310806c8143 0x270c15284c50822 0x12fc27d8857051e 0x110453583e90656) (w 0x28426183870846 0x594054406d8032 0x284273806d114e 0xfa402c84bf1276)))) (q (q (q (w 0x19e202cc02f0032 0x248433086630b6e 0x2860cd838300db 0x28840c580bf8322) (w 0x24b400880050de6 0x13ec0f888630776 0x108c2208389097e 0xa3c1a583870852)) (q (w 0x59600d80590986 0x276a0b4c8470035 0x11bc52941a9819e 0x26cc41381fb073a) (w 0x1dc427984f10632 0x6a60d487750dfe 0x21ac0d48ac50edd 0x188441487b10052))) (q (q (w 0x80c2dd41a98f82 0xb8c2798319055e 0x1c6c39086f50e3a 0x6a438a86c10e2e) (w 0x1f8441485c90f62 0x104415d84431116 0x296c1f941a98856 0x7d41308809061e)) (q (w 0x1234046851d0fc2 0x6a415285d5130a 0xcac1c3842306de 0xe240b483e9051e) (w 0x11b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949416089176902293798930),(12,16309264599),(13,174),(15,1532049),(18,788217905921794182),(19,72845861093901949281116299),(20,3408000),(21,1080966727188471920),(22,9150449853946866901047),(23,133605831139541),(26,792721505884709000),(29,134156727894237),(33,563008783400837149),(36,7674638256168789745799),(37,36723858606824665919647665611294736520),(39,37782621509041917975085085),(40,29233222134318968871025431756740292259702865338390),(41,7018560504076852365449125547261986),(42,16241401970),(44,1094501718212403387),(46,1441962),(47,8117414157133615882380),(49,16376553667),(51,1581239),(54,76171181937670411291852832),(55,63475173277808086433841299),(56,34759827313132582266470429),(63,8120885328),(64,14362787926),(67,38690090808156164995727385),(68,2028404388097574244849405648961562),(70,2821381866606714071302653457530398058902601844),(76,2821381868102278120628330461164217371979047062),(78,132505111224465),(79,10552519497145680920598),(80,76171181937670413507485744),(84,8966176092743498285194),(85,59822521210099691757040891695767027782),(86,75264524642054431891218464),(88,4722884453457749278807),(90,547231159739103878495264227476),(91,76472675203001665288863776),(94,1572993),(95,9298239982625782898863),(100,4612167953619255377949),(104,1080983769819512859),(106,16644980865),(107,183632065863750),(114,1139547611231649980),(115,869298093920854161),(116,616567590404861635698158518422),(117,9335142478522279706799),(123,8117355610338460074124),(125,4132521061064267595810),(130,1288079524898250777),(135,15052993573043099418649),(136,12953542831),(137,15503646896),(139,12953297049),(140,1581243),(151,75263565325826098019377288),(154,247607957531442168560718463008),(156,139104933011676),(160,105565598990369),(166,1139547611231387825),(167,6491138615640113003696900110884896),(169,33853797224871843798065186),(170,104576326598212372157186074),(172,166),(173,119859720724570),(177,12550643851),(178,9187573050425569108146),(179,193522167259168),(183,117660630597718),(192,990879889489084564),(194,96722588789153246367678496),(195,93698245062271103771492374),(199,8929264580848835149969),(201,193522637053984),(202,576523980329639962),(211,75264598474125005643235473),(213,96720522695278442079256608),(215,247607957531442168561255333920),(216,106114617385105),(217,601707171445247327774319198361),(221,15503646895),(222,237),(223,102816686727334),(228,1089974476467519658),(232,25942769221037435847080815516898551768567796441114),(233,1842008533760155671),(238,4722884429816101527578),(240,11437499272096421175318),(244,1139547061341700272),(245,4722884429266077171738),(247,1499265),(257,15089981642828732096546),(258,103366643802259),(263,1116998272919207993),(264,129754184417361),(265,576524531696156754),(273,4722776342875020197913),(275,68727597834347),(276,1121528814138876080),(277,16241279009),(278,824242854582894678),(279,11585343441213696909338),(281,138554572243025),(284,9335174030110097948859),(285,846853145309220564801958363154),(290,8522958774136822521916),(293,1974449),(296,9298280512273448853643),(299,1040455772025577647),(302,117660294799507),(305,68727262290027),(309,235853834747936),(310,8043618171438552580118),(311,12885557280),(317,1085496717980942541),(320,132502896591014),(323,1044962122311319761),(329,316949224232465717916732882976),(330,15772016785),(331,6936696433977169445009),(333,1932092074401251350),(335,129207784415407),(337,981884784526180375),(340,4612208498113751244826),(341,1121514516997619865),(345,83572548116567),(346,8389533728),(347,8966176093294126874824),(348,126457260597382),(350,132506923434129),(351,4722776354421167357978),(353,9335174018564219273410),(354,14362001441),(356,7416487435122425118868),(357,128108541304966),(359,576520133112717354),(361,5030631862443092946351995080081464),(362,1094503917571219657),(363,9187568539678109270162),(366,986391134678147211),(367,11812552870),(368,66496823744058005826723980),(370,9187523502581048852632),(372,1085497817961980074),(373,1058470171944280203),(374,132504104591530),(375,128657491845258),(376,316942876560152407531963285533),(378,55617339787097661344317466),(379,15052993573043837698114),(380,864787894874734625),(383,129207784399023),(384,1080981568514367569),(386,131956025802833),(390,12953518255),(393,37782289530698986321870873),(395,12953444518),(397,8965959893568273334406),(398,1040455772226838663),(400,1085494517279613073),(401,70377133736044),(403,16107839632),(404,35737886392352),(406,123616834470152191827386402),(407,1139547611231699154),(408,1612380482799722566),(411,11806479192865622130720),(413,4612095889977903415318),(414,139101174235281),(415,193521630511136),(420,1099011915513610422),(423,4464621020978478514208),(424,1089990970819895442),(427,921139219441970303187357696050),(429,132505111232687),(430,35738154827808),(431,8670987648019666911370),(432,68727597850732),(433,7584022560),(435,1925296),(436,12953444512),(437,981886983817371675),(440,1950108670390173718),(441,576510785921441824),(444,1121502421899804825),(446,4612194984013112541213),(448,1094498968963309715),(449,12886081569),(460,85772108562520),(461,119857236893723),(467,2434136767347830231678982132613144),(468,1121515618656944322),(474,12953321629),(486,139103993299101),(488,576519582752784426),(489,1139544312226996437),(490,15385679000908801253435),(492,995415927595483293),(499,62129386684448),(509,67133518578307852735244229908847984674),(510,194621209362531),(514,16242229475),(515,16242262243),(524,12766227891575069737019),(525,8855301932278463569979),(536,1121529913046376658),(539,2535600816102142132265419658395682),(543,7302553858654636807934968194465862),(551,1117024664487215270),(558,76171514204273961841959128),(559,13208386729564038815782),(560,1121515617918664857),(568,132505111371936),(572,901329760961728956335557017674),(587,76473745663678469178458306),(589,576493741612023834),(616,13356005721448725102683),(617,15200693644017212915800),(618,132506654998729),(619,1751936542890541083),(624,1117027414004564156),(625,623994323983066653078063677499),(626,63140865388220204789723465664258441250),(646,8744747586220979339412),(655,1040432681274515591),(656,3539072),(667,213859441066002),(668,1860046026913366058),(669,216058464321554),(672,224854557343762),(674,3449143),(675,3481969),(676,3514655),(677,3547451),(682,116010826260627),(683,70370891874326),(684,13872496542763753201720),(685,3514653),(689,1121496924475826326),(692,30225580726324427030282267),(694,2066283055127843782678),(696,102816082608267),(698,1085497266058682513),(699,1032515441575166157706720935962),(706,8590589984),(708,869298093920813089),(713,3547447),(714,1139531664621699247),(715,3416379),(717,68727597850684),(719,3350845),(720,15705358563),(722,794833676403340975668904558618),(723,596758433233301074223644999712),(725,3547457),(726,106114683740217),(727,30226244885683271100547090),(728,58639839069354977142194310),(732,7158165463548002771082),(734,106114617417881),(735,11812593707),(736,14942313105852063088706),(737,9335174031210683621558),(739,23623245856),(740,3514703),(742,1099011914909302966),(744,1657393389933256808),(745,1842008535437951003),(748,9150404801458388541468),(749,9187564032779745771696),(750,124804368777350),(751,96718788228419618550841369),(753,576510784042172438),(754,3514715),(756,80273610948643),(762,80273610948709),(764,1035908187906162790),(765,1139543212648169648),(767,116560246309013),(769,3514711),(772,133606435250378),(774,127008761258150),(775,139104932995265),(777,3481963),(781,1085494518957547718),(786,563012083009781840),(787,601696894284350887331099623488),(790,3449203),(792,702641815480746012),(795,13872496542763753201752),(796,1094503917571219669),(798,1053922586415644778),(800,15052993570294320398402),(804,11745411217),(806,16980541660),(807,1433766),(808,3473536),(809,132502896558225),(847,1751936542622105623),(852,8389328928),(866,8389263392),(867,4362567736),(880,15906242735),(883,1117025214578606255),(884,8966135548799832473746),(885,8929066404873044705419),(886,1040432681274695830),(889,8523413684433464967302),(894,563012083009462331),(905,1117010367815032890),(941,1085484072456175761),(942,1121528812595069073),(944,1053959970750283865),(976,183626025746502),(979,3383583),(980,8486186887577791701081),(983,1288079525166710806),(984,3449209),(985,1094503917638443206),(986,977399330331181209),(989,108208048433055081740124230),(991,576493741612089370),(992,3383424),(994,576527280542253112),(997,70374650413088),(998,846779546699489455),(999,247613398103517356856889901090),(1000,3481959),(1001,4722884455657577693222),(1002,576527279736946744),(1004,584374197285134641396436189324),(1005,3547423),(1007,828762948495417479),(1008,3506304),(1009,576491542320398358),(1012,576527278596030496),(1013,8965991420966902775942),(1014,11437526296992653131814),(1016,132506990739631),(1017,70125741106263291079778394),(1018,16174669994),(1019,16175161519),(1021,9335137998562622144688),(1022,846779546028187787),(1023,1121523864993988761),(1024,1139547611231568050),(1026,1121530463808848073),(1027,963850593868234838),(1028,3514721),(1030,12550791313),(1031,75264635363083714307678358),(1032,15772434634),(1034,1080966175620202523),(1035,132506923581615),(1038,981864992377716826),(1040,1134987379708313724),(1041,864771402066083873),(1042,837749804301860922),(1043,202317723697256),(1044,3440768),(1045,563012083009732650),(1046,139102986444960),(1047,1040432131049119914),(1051,3449175),(1052,576509136654090262),(1053,3383639),(1056,11812593803),(1057,139101174358176),(1059,1040432131183337622),(1060,1139532216458084546),(1061,1117010367546597430),(1062,36287776382994),(1064,14315123807345938333762),(1066,1139547611231617208),(1069,1058448728581857446),(1071,576509136654090295),(1072,1085473625686343855),(1075,127005875372207),(1077,3416411),(1080,1139547611231748312),(1084,1139543212648243401),(1085,1044962120432017583),(1086,127005875364010),(1087,1134992872366907451),(1089,15503745190),(1090,95667310641286),(1092,1035930179346415643),(1093,16644964481),(1094,842274297670213779),(1096,1396214294534086678),(1097,15772238013),(1098,3383659),(1099,11745411121),(1100,12550799535),(1102,316932297315501120111107112986),(1104,3689646080907303731218),(1105,70375925571666),(1107,129207784136843),(1108,1085497266260017296),(1113,15906234538),(1114,102816284008587),(1115,1548463),(1116,139104060407983),(1117,824256600088977543),(1118,11585073225236054728730),(1119,1135043461848514738),(1123,12550791322),(1125,139104395854000),(1127,3449191),(1128,7084252354570109820987),(1130,96768768565387),(1131,9150670557827942711496),(1133,1040455773099180166),(1134,8634112159971199967296),(1135,139103993348271),(1138,130304745889946),(1144,968374537145409671),(1146,3247018808627060539418),(1147,576493191252230170),(1149,316932297315501116812438011930),(1150,1139547611231781052),(1152,1288077324331466777),(1153,1094498968359362743),(1154,409872650027139094),(1156,8590655520),(1157,8670987648018593210506),(1158,401447),(1159,27649777696),(1161,1099011915513651410),(1162,127005405601927),(1165,1121528813870252208),(1166,38688873246482259215908886),(1168,16107307089),(1170,133603213631642),(1172,34457706651298202059554834),(1176,576517383058546710),(1179,1581233),(1181,12550815898),(1187,1121523865061171353),(1188,15906234534),(1190,1288077325875019802),(1193,1121528814205984944),(1197,9298276039463033012434),(1199,75264155684704996470218931),(1201,16913465473),(1204,136349643120727),(1205,1842020080779804695),(1206,117657945710681),(1208,1135024762164027481),(1210,134704335896755),(1211,16175136943),(1212,9298276039462093471922),(1213,136353804386393),(1214,576496490189815840),(1215,1540287703315832914),(1216,1053925882802675799),(1218,16980222109),(1220,136905372786896),(1221,139101174431919),(1222,1085473625686147217),(1225,576496490458316832),(1227,131951060058144),(1232,106115422879904),(1233,15772025007),(1234,129204428857483),(1235,1441187618913452057),(1237,114857140314786375599095865),(1243,138548935098401),(1244,73146875099735434166681735),(1248,1612345848116207654),(1249,1121523315976626377),(1250,11812593703),(1251,132506990485703),(1252,1135033558256771143),(1253,1139532215182966941),(1255,133605830647955),(1258,106115489947808),(1260,7158160955549590634634),(1262,1630361895557619754),(1264,16174768303),(1265,968375087236792473),(1266,1085494518957662409),(1268,69521204589670402100478086),(1269,139104597450984),(1271,1085496717980950733),(1272,1085473625417654417),(1273,1139540463869247708),(1276,8590860320),(1281,113643749955257346237980728),(1282,1842008533760188443),(1283,119857237680263),(1286,6493974569610130817105),(1287,1540294300318351379),(1290,12550791334),(1292,129207784317098),(1295,8486484121854260568154),(1296,12953444491),(1297,3948013091779219030041),(1299,1035927981665935494),(1300,117659959230487),(1304,1396163716999208998),(1308,544971292731113504),(1310,138555110088899),(1313,130307631538351),(1315,1630397080600928330),(1317,837770698042949747),(1318,1585399022444003360),(1319,1612345298024849446),(1322,72539681625894416395173928),(1325,12886179873),(1326,102265050841121),(1327,8633945489401927565418),(1328,7626800101776549144912080545464376),(1329,8966090515553142882451),(1330,10470162465),(1331,869298093987930257),(1333,16913399937),(1335,157234122432534),(1336,106115422748817),(1337,12886147105),(1338,10470228001),(1340,12987624804171660656672),(1343,1135024764043100249),(1344,869295894964707473),(1347,10201727009),(1348,1035911484024758359),(1349,1085473625686122641),(1350,8117436688325892325524),(1352,1135026965348057115),(1356,102264245805083),(1359,106115490054319),(1363,1116976280136319008),(1364,1080981568514555993),(1366,963872585039945786),(1367,963856092365529116),(1369,7158178974346951868550),(1372,1117024663345430617),(1375,1433639),(1378,190221619183675),(1379,1094498968694874259),(1380,56825306493165181198278796),(1381,126456722931745),(1384,1585337445699477536),(1387,1117025214511497391),(1389,9298023770806240673852),(1390,13355960682153648021546),(1392,1117024664487215299),(1394,133603750527158),(1395,9335137998015014060236),(1406,128655746220065),(1407,119859653066785),(1408,16174686353),(1410,1085494516071653521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082588 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc046848313e5 0x130c25f84c502ca 0x23602c802f0032 0x596214813d0035) (w 0x2341c3834b038e 0x2b8404c416980b2 0x1224246844f03da 0x5ec417801a8353)) (q (w 0x13640d4851d02ea 0xe2c0f941a98032 0x716212842909f6 0x7561c2841f0a09) (w 0x754074c0e90845 0x12f40e281ed03ce 0x7140d484e6838b 0x5a425e808d005e))) (q (q (w 0x5d40bd82de8353 0x1834152848d0a3a 0x6a4017801915ca 0x22dc0a141c580b2) (w 0x279415284870a3a 0x26424688b883b7 0x13640e281db0286 0x2b9425e802f0032)) (q (w 0x6a43748065000e 0x266046805902d2 0xaa20e2c26b0b31 0x1c6c38e86a3018e) (w 0x8c20edc7150e46 0xc3c0ed839b038a 0x55c0bb830301ea 0xbbc53580190316)))) (q (q (q (w 0x22dc2c486e107d2 0x7160a182190332 0xe6c271887f1139 0x7d65358a5b03b6) (w 0x7d401e88b701e9 0x641f481c5128e 0x2a201ec1f70286 0x122c3f840a982c2)) (q (w 0x107c0ea80a9007a 0x5641c283e90286 0x256c4e182a501d2 0x273c03080650132) (w 0x2b9437480070016 0x5a425e84c50352 0xbc02c808d035a 0x1c741118694807b))) (q (q (w 0x286202cc7070ee2 0x23600d89a302e6 0x60204cc2db0fb1 0xe401b812101c2) (w 0x7b41c484c2806f 0x9d443f85a48153 0x76c0c884e30736 0x440af87f50316)) (q (w 0x7dc00d80670276 0x7c4147832b098a 0x2b1c0f784c3097e 0x296c1f481590152) (w 0x2a9a074c08d00ce 0x140c00d813b004a 0x296c0f7837f12ea 0x50e0f38067023a))))) (q (q (q (q (w 0x138c1cd887f11f5 0x1fd40c581db0322 0x18f4064882482d3 0x57c3188821103a) (w 0x19c09d816902ae 0x50c25e84c50036 0x7bc04680e9035a 0x296c1f48159158e)) (q (w 0x12e44f440c980ce 0xaac1d887ff05b2 0xbc2738215025e 0x6c09d80a9007a) (w 0xfc42040e982b2 0xdfc05c80bb023e 0x12fc25e801103ce 0x6c09d80e900c6))) (q (q (w 0x19c017807b0192 0x1ee0ac80a9158e 0x1fd40cd8383132d 0x18c008815f0316) (w 0x4ec0338ac703de 0xe32031c1590036 0xec43ff84b90596 0x18c27382150556)) (q (w 0xf4017801b0276 0x382031c1590152 0x22dc0c580f502be 0x3dc09080370336) (w 0xfa400d8067006e 0x18c03c807b0032 0x6a01bcac7005e 0x18e0b180110276)))) (q (q (q (w 0x37c50388b5028d 0x240c492828f00c6 0x2b1c0ac80370382 0x1cca01bc03d07d2) (w 0x140c0fb897d07ce 0xe3416d84b90856 0xc9c1c180bd0752 0x11241bf82da80c7)) (q (w 0xc0c152806312b6 0x5f40bf8235064e 0x57440689e10322 0x22dc00c81111132) (w 0x66c193809880c7 0x161203cc17d02fe 0xc3c19380410206 0x62c0bc81770132))) (q (q (w 0x644bb8a6b00f2 0xbe402289968083 0x13ec54f818b02ee 0x112c1688a6b116e) (w 0x1c374837f0082 0x5403185cd09ce 0x5c1f4800505de 0x5140a480090026)) (q (w 0xbc01e808d006e 0x10427d8a9f017e 0x139c00386e906fe 0x1417780630b9a) (w 0x2400a8013002e 0x22dc01783e9011a 0xf401b81450292 0x1ee1c1826e80f3)))))) (q (q (q (q (q (w 0x10427d8a9f0eba 0x22dc00386e906fe 0x1e40ce85db061e 0xbbc03185cd09ce) (w 0x540098017000a 0x2340a281490012 0xbc01b803d07d2 0x5d413c400582b2)) (q (w 0x6c10b81990312 0x5ec0ba805c802b 0x40c0798a5a802f 0x5c0de851c805f) (w 0x1600280378032 0x1ec43e287a909e5 0x88c34c403d9052 0x16401e87090eea))) (q (q (w 0x222c41487b114c2 0x1060868736807b 0x2b9a016c02d0de9 0xb8c15f405984f6) (w 0x1e6490807a80c7 0x226408889e10336 0x278400d407b8036 0x13f41bf84c08133)) (q (w 0x17ac2e384188153 0x27c2af87a710d6 0x13141c681db00fa 0x444bb84ff0696) (w 0x288448a841d0842 0x2a7c10e80a9062e 0x1ec0338291116e 0xfa400285a10332)))) (q (q (q (w 0x85c20e85048153 0x298a00ac3b1002a 0xda45108011015e 0x4fc18680050522) (w 0x2fe00285a10842 0x3261bf83ab12f1 0x3240cc80bf0319 0x142d080a9002a)) (q (w 0x19c45118660802b 0x16f4335865f0cae 0xfa400a825f01ce 0x6644d1806700f6) (w 0x40c1da40158036 0x69400b827c8153 0x5408180a914ca 0xe3c0598398802b))) (q (q (w 0x10844bb838d14d6 0x22dc18b8a9f083a 0x6644d185a106d2 0x71c03280050976) (w 0x6c00a806700f6 0x9dc0bb805c80cb 0x97c07880f5151a 0x71c034806100ca)) (q (w 0x19c03d8019002a 0xac4057838c802b 0x9e4152821d0166 0x5fc25a84dd0b42) (w 0x146c0728483091a 0x54130882d0a3a 0x14148801900ce 0x1cc40678062802b))))) (q (q (q (q (w 0xe0c05e870d0e56 0x2a44031879280cb 0x67405040af8eee 0x2a6403140a18322) (w 0x18c1ea871a80c7 0x19ac1f985ed00ca 0x84405e80af017a 0x3cc46a85dc80c7)) (q (w 0x19608a803900be 0x1e3439980430d69 0x129418282330632 0x194050826f061e) (w 0x2842d08063122a 0x296c48a80648087 0x80419b40658706 0x1943708042815f))) (q (q (w 0xdc05085a10032 0x1403d80150036 0xde00d88b707d2 0x5ec1c1851d00d9) (w 0x1fdc0c8819b02fe 0x6400d80371346 0x18a01bc01500f6 0x2a1c05089a30dc2)) (q (w 0xdc03d83e90036 0x22542684043802a 0x1fcc29c40638bd6 0x269c19d85a30ede) (w 0x19612181ff0106 0x2ce34982450d19 0x19437f82450e09 0x19618c82430166)))) (q (q (q (w 0x1c5438d80630b8d 0x1cac189868480c7 0xc6403180650dee 0x20c1b8861680c7) (w 0x1c8c3c9869b13ba 0x1e32032c7770e16 0x1c1c34a87711446 0x25dc03280630e3a)) (q (w 0x6340c5841d02ae 0x1ec01b801507ee 0x10c0cd89a30b42 0x29cc00d800507d2) (w 0xf2031c015006e 0x145c0bd84c503d2 0xfa42d084830a3a 0x1cca01ec0190272))) (q (q (w 0xcfc21584c513d6 0xe943ea84f5016e 0x1f042f588290f62 0x88c3844065817a) (w 0x2f403287210eea 0x15142d1814e80cb 0x22441487c107a2 0x1a641718a39019e)) (q (w 0x1a0433e86870d06 0x1a4c34786850d1a 0xfdc01e840100ca 0x4e405e8a73041e) (w 0x5401b8063000a 0xde1f4801900f6 0x120c0bf81130b41 0x1474132826c807b))))))) (q (q (q (q (q (q (w 0x29cc05e83e9007a 0x193425b81f100fa 0xf600c8139043e 0x6c3fb819b00d9) (w 0xf42d083670322 0x284433406394e6 0xf601e80630036 0x27a2031c1bb0035)) (q (w 0xaac27380c90542 0x26c1a581c30982 0x5401b803d00c6 0x269200ac00500f6) (w 0x27640c4403d8336 0x70c021819b007a 0x18c2d081610522 0x19600280370036))) (q (q (w 0x542ee803d0085 0x168400d806511e2 0x56002803700c6 0x168400a84831171) (w 0x6401b801b00c6 0x9343914005800a 0x1c0a00ac87f0d46 0x11844a34019811e)) (q (w 0x5bc0338080806f 0x19618c87328087 0x1b6241889311f9 0x74203dc42b0661) (w 0x7401a40898582 0x31c06786a2803b 0x9ca050c39b0e2a 0x16ac0838241045e)))) (q (q (q (w 0x22f2059c5210a96 0x157c2cb81e10b5a 0x1caa05bc5610a8a 0x6a05fc68d03fe) (w 0x18407740c990f6 0x2ca06fc1cb00d2 0x2f435c8721018a 0xbc2059c0670e6e)) (q (w 0x141f4877501aa 0x2cc384894d0086 0x3143bf86d50ea6 0x2ce37886b90e42) (w 0x1c6206ac5270645 0xa92072c71b07f2 0x26e2074c63905aa 0x149c52f40ef800e))) (q (q (w 0xa02078c0bd0a5a 0x139207ac13b02ba 0x3ba07bc209041a 0x12441b04097812e) (w 0x41e3e085eb07de 0x1a9403382030d41 0x141c34e86af002a 0x10dc0e683fa8227)) (q (w 0x14ac2798a030872 0x884127411f898e 0x47c07b81cf0226 0x11cc32085c10b3e) (w 0x166c1b0863f0c5a 0x1a7435787c11052 0x131c131852b0d4e 0xe741d087c10c66))))) (q (q (q (q (w 0x134a07bc6b90a56 0x14ac07b87c1020e 0x8c207bc6b9098e 0x20c3d7410782ae) (w 0x47e0bc87f48227 0x49409489dd0d9d 0x1c8437e87908243 0x4be2ef8568824b)) (q (w 0x24220a1c2551515 0x1f844048193021e 0x155c02b83c2828b 0x15e3f085e5019a) (w 0x51e156839506f5 0x1b144c9855b0111 0x126a044c7e10d52 0x90c24d414f80aa))) (q (q (w 0x39c33a415980aa 0x53c11e82470d6e 0x39e37781590e6a 0x53e37781a30ce9) (w 0x53c24487510ff5 0x39c3ce849b047a 0x27e43ca40e780aa 0x57402a871f01ce)) (q (w 0x19d2073c6ef02ae 0x1bbc02e814f8336 0x8ac07f80e781ce 0xc2c1fe83d082b3) (w 0x17f42e7823b055a 0x1743c781570ba6 0x20a441b815906ce 0x32c02a874f0da6)))) (q (q (q (w 0x33c3b983e90eca 0x39c37788990e3e 0x156377814f0456 0x39e4c48441050d) (w 0x1432087c1d3021d 0x75c3e7414f86da 0x1f5427982c1073a 0x168c41487b104e2)) (q (w 0x8943f141598f82 0x99c05e85571326 0x19c0dd86dc82d3 0x90c4d5833682df) (w 0x5f6176801a82f7 0x6061c782e512d1 0x14c434c860f0d29 0x626293869b0a5a))) (q (q (w 0x1dc20d4c5310e0d 0x14b41fa41bd8a62 0x3c629880f0838b 0x1e2a0e3c1190179) (w 0x62405e41cd8a4e 0x19c293870a8313 0x149c39141cf817a 0x756261805483a3)) (q (w 0x1c720edc52d0ea9 0x14c435a41e78a62 0x5360a6805483d3 0x20c06780b70225) (w 0x76c3fd40b7817a 0x2f400d888b0342 0x2f20edc88b0912 0x3ac0f341ed926e)))))) (q (q (q (q (q (w 0x6a400d84ab016e 0x2de05e80670c1e 0xcac2a288911001 0x79c08989050ac2) (w 0x20c05b8055038e 0x183c03381a90312 0x76c13c821703ee 0x2f40f6827d0206)) (q (w 0x3144e2856c816f 0x210c081819903ce 0x85c0c4808303ee 0x183c0d4801b1316) (w 0x3ae05e806703b6 0x3ac0f483db0b29 0x2dc0de8199038e 0x2f40ed860f0036))) (q (q (w 0x15205bc0bd04c2 0x2dc4b140eb8b9a 0x29ac0be80bc8227 0x2dc535417d816e) (w 0x57403385cc8333 0x5d443084a309f6 0x6840bc89530b42 0x5840898199017a)) (q (w 0x117a0d4c17d0036 0x7842c787d1157e 0x584078815d03a2 0x734251842b03ee) (w 0x20c0d0817912a6 0x5d443082170312 0x73c05e801b02fa 0x15205bc0b70226)))) (q (q (q (w 0x2de0cc80b70352 0x164c0c340bd8a42 0xb8c42683d081e3 0x1402a4113816e) (w 0xc444b582f682fb 0x2dc2c289090aae 0x61e39687250d86 0x24241888a0505ed)) (q (w 0x1c9436181870b0a 0x1a9452d80b70e5a 0x6a0c3c0050e52 0x96c28c817f1132) (w 0x444406838282ff 0x43434241118036 0x6660548a748313 0xf2c01841a994e6))) (q (q (w 0x16e40d9815f11aa 0x189c0c540318986 0x1401c803100ce 0x1c9c52d82150fbe) (w 0x66c0b785a100ce 0xe0c0d4801b021a 0x2a4532400580ce 0x67c1bc40318706)) (q (w 0x6f60cd80308367 0x136c3ae41c78036 0x2b940d385a10b9a 0x17342628262839b) (w 0x1ccc2df882b07ee 0x43457e8739039a 0x6cc0028111038e 0x40c00d81a90062))))) (q (q (q (q (w 0xc607b86b4800b 0x64407bc15700b9 0x71e25581ca8223 0x1520e5c4bd00a9) (w 0x100402a41cd8982 0x7463f58054839f 0x1520edc4ab080d 0x2dc13a41e7896e)) (q (w 0x7b6255835083d3 0xfc20f7c0b707e9 0x136402a41f5816e 0x80e05b84f083f7) (w 0x152106c34500a9 0xd3402a420f868e 0x85e05b83f28423 0x1520e0c1c100a9))) (q (q (w 0x70c02a421d89b6 0x87e05b82708387 0x2472111c4ab0809 0x2dc4844225816e) (w 0x8be4ad80548457 0x217a118c0b70fc5 0x1ecc02a4233816e 0x8ee05b87c0846b)) (q (w 0x20a2122c0b70f89 0x2dc0144247816e 0x92605b87e08053 0x228a127c0b70ca1) (w 0x2dc47b4255816e 0x99e1e9805484c7 0x1172135c0b70aad 0x2dc058426d8956)))) (q (q (q (w 0x9be05b85de8163 0x1f2a138c34900a9 0x182402a4273816e 0x9de25586ea84eb) (w 0x1f4a13cc4ab09c1 0x2dc109427b816e 0xa0615b80548427 0x15214ec0b70b09)) (q (w 0x2dc04342a9947a 0xaae3748054810f 0x1efa157c49700a9 0x215402a42b7816e) (w 0x2dc2bb80548577 0xb062e18054857f 0x126a168c0b706e5 0x12ac0e442d5816e))) (q (q (w 0x77605b81dc8393 0xb4a16cc91300a9 0x2dc53c42d3816e 0xb7e05b87d485b7) (w 0x178a172c38100a9 0x2dc0d542ed816e 0xbbe57280548357 0x6520c9c0b70325)) (q (w 0xcbc02a4195816e 0xbce438805485e3 0x7aa0c7c4ab031d 0x2dc02841eb816e) (w 0xa4e05b829280a3 0xf4217dc0b71261 0x2dc1674303816e 0xc2e05b8ad0859f)))))))) (q (q (q (q (q (q (q (w 0x152186c0b71071 0xec02a41a7834e 0xb5e25582d68077 0x15217ac0b705e9) (w 0x249402a43138636 0xc6e2188054862f 0x15209cc13900a9 0x2dc4c9406d80da)) (q (w 0x37e25580de8647 0x512074c0e900a9 0x12ac0774145816e 0x25e255809681df) (w 0x222097c0b7025d 0x2dc02b4089816e 0x56605b815880af 0x5ea192c0b70fd1))) (q (q (w 0x61c02a40b7816e 0x16002805482f7 0x115a02ac41b0e39 0x93c30982cf143e) (w 0x17c07080f2830f 0x3861b1871c80bf 0x17aa167c38f0455 0x42c34043278476)) (q (w 0x42608486a0865f 0x11a198c10d0ded 0x97c198433585fa 0x69453341098212) (w 0x197c08686f70212 0x69619581ca8213 0xc8a084c109065d 0x1bd4084870b0486)))) (q (q (q (w 0x8ac1ca86768397 0x34007882284bf 0x271c30d432f8012 0x1c8403886b88663) (w 0x16a440482168677 0x2400688228683 0xd1e22282f2868b 0xa721a4c9d50391)) (q (w 0x16ba1a5c3190212 0x424185408b8116 0xa921a6c17d0102 0x27bc23d82670662) (w 0xa841404331839e 0xcc4101822f0856 0xddc19582d9098a 0x17ac2f7883b0f62))) (q (q (w 0x39c384884b069a 0x5f404086fb039e 0x59c188808a81cf 0x1afc3808709064a) (w 0x5f404081090df2 0x1eea045c2491012 0xecc18d821d07ee 0x28a41a9820d0116)) (q (w 0x22e12388cf02fa 0x1284101c31f0cbd 0x11f41fb84130856 0xc2c384422f93de) (w 0x20240be80810212 0x7dc19b42818492 0x42401b85050dee 0xa0422386fb08c2))))) (q (q (q (q (w 0x233c045822f054a 0x1c2c05e82470b56 0x39c3818a290df6 0x1bd40be834b0e0e) (w 0x7ec43c8804806f 0x1b62045c47b055e 0xc3c2fd865f0346 0xdc045884b04e6)) (q (w 0x1bec084834b0e0e 0x4241b1403782fa 0x2041ba808b8e0e 0x1bca073c03702fa) (w 0x8341558007102e 0x39c4f78443054a 0xab438181cf046a 0x20437d8037054e))) (q (q (w 0x5b40ed403782fa 0x39e441801111b6 0x9ca012c9150049 0x2624180416d8612) (w 0x80410f420d861e 0x8d614d8248845f 0xa0600a88d10e71 0xd3a14dc1f705e9)) (q (w 0x1e7a153c201072a 0xc9439b42ab92e2 0xa0400a870c855f 0xd5402d8928802b) (w 0x9ac15682fb046a 0xa142df830280b7 0x68c33242358512 0x1d1a11ac01b046a)))) (q (q (q (w 0x8d636f82350fee 0x1d2c14282830f41 0x8d612485c9046a 0xa062d5889703d1) (w 0x540bd8a5b0645 0x74e11a81d28507 0x74c08080cd0a81 0x1cb43428a73028a)) (q (w 0x8d405e87db0d86 0x96612c8204850b 0xfaa144c75b0949 0x2bc38e42d982fa) (w 0x1e6439987070f2e 0x64444c8714815f 0x2f42d581e9066e 0xc0e490829c85eb))) (q (q (w 0x268c0cd819d00f1 0x1cbc047805a80f3 0xc2611a86c30dee 0x52408a80130069) (w 0x231c0cd864f1112 0x9ac02d80c10cde 0x5f400d8081011e 0x1b32009c235000a)) (q (w 0xd60918129149e 0x72c091c15d0355 0x252410188a88293 0x4dc0ce875d0bb6) (w 0x10ac2e884170e0e 0x7dc2818505043a 0x1c1438582ad0292 0xd400986fb0e06)))))) (q (q (q (q (q (w 0x233c00d8081071e 0x16ac1278547048e 0xc24002817d017a 0x20400d8079000a) (w 0xf14178401382fa 0x1e42d080130272 0xa0a009c01b05b2 0x7dc03084650a1a)) (q (w 0x7440088161053e 0x754222831d0a0a 0xf2c1e7821d054a 0xbac14682e7078e) (w 0xb040e7827504e2 0x72e544875e8293 0x19da0e2c3950389 0xfa402181d1864a))) (q (q (w 0x9c6490820394ca 0x1bb40fb8a430b4d 0x1f4047865f02de 0xfa4021801b04d6) (w 0xa6e14d83228507 0x197c03386630482 0xa0c33782ad11ea 0xc3c32c8661018a)) (q (w 0x10c33b83950406 0x80e1388a6507d2 0x197a138c19d1195 0x6b44a6807d0ac6) (w 0x19b402780c514de 0x196433c86610cb6 0x29941f48043046a 0x13e05e87db0406)))) (q (q (q (w 0x2482101ca65042d 0x13c101830f04e2 0x6ca027c3270036 0x31414d41b38236) (w 0x44416a42038482 0x31612080c506ba 0x44648588a704ed 0x95418a835510a1)) (q (w 0x17ac0c9869f042e 0x4443c1823b0456 0x6c3b682231596 0x6404083e902fa) (w 0x8d43bc86cd0e06 0x6c10a880e8483 0x5b60b6830c84ab 0x37c025802107b1))) (q (q (w 0xa7206fc039022a 0x150417b82718622 0xcda141c23502da 0xb8c23c429b8682) (w 0xb560bc88b28583 0x1702178c2350a81 0x8d44284309846a 0xc3611a86408617)) (q (w 0x14ea18ec2350a6d 0x8d42e9431f846a 0xcde11a84d68663 0x4d21a0c2351141) (w 0x8d40284135846a 0x6be11a81ae80a3 0xbda1a5c235074d 0x8d40a242f7846a))))) (q (q (q (q (w 0x4be11a812e828b 0x222001c2350005 0x8d40ac4089846a 0x44e11a811282b3) (w 0x16a087c235021d 0x434399405b846a 0x38e071836a846b 0xd361f489710455)) (q (w 0x24c03080df0385 0x68c01388210b72 0x1d6418c86790f32 0xd3e10a801b0fbe) (w 0x1a6c53f808505f5 0x31435d829d069e 0xfa402180670e72 0x2140b6434f8442))) (q (q (w 0x884021869b14fe 0x8860338739021a 0xb721a7c34f0f15 0x1f7c446801104a2) (w 0xd3a1a8c01b042a 0x18c0338739021a 0xd3e3ac83510e46 0x1ce40b481fd0269)) (q (w 0x1c8c36b87810366 0x4d63b4870b011e 0x19e409a8a7f02d9 0xfa43b4870b011e) (w 0x1a6c0d98738826b 0x4d4085810d0cf2 0xbec3c541358036 0x6c406867882d3)))) (q (q (q (w 0xcfe19f879886a3 0xcfa09ac3510269 0x7dc14089e10bee 0x19c39c813d037e) (w 0x6c3b4808502d2 0x1a6c53f82210e46 0x4d4033834f14e6 0xd343cf408587d2)) (q (w 0x2140338739021a 0xc540eb8152826b 0x91416f86c70652 0x1da436b810d064a) (w 0xaac3cf870b0402 0x10441f48135010a 0x60c4c64153891e 0xc3c33c84a50236))) (q (q (w 0x6842de89b704e6 0x21c09b865282d3 0xc3c33c84a70856 0x5a434d810b04e6) (w 0x1da40a987390342 0xfa404282ab0f3e 0x1ce2043c1350e16 0x2a608689b70152)) (q (w 0x6c04383630f31 0x2a41f480850556 0x194c03d84a6810f 0x1f443cc801b0346) (w 0x175c33c830f0632 0x1e2c4e48147044a 0x1c2c04780a9010e 0x2143cf82ab026a))))))) (q (q (q (q (q (q (w 0x1ce203dc3e90ed2 0x13140d24085821a 0x2e2043c63712fe 0x10c1d8822d042a) (w 0x7740ca80410212 0xafa054c1030b36 0x2a415b8029035a 0x21452d8a7300ee)) (q (w 0xa5a014c1410016 0x8740e640a980d2 0x5f4021410b841e 0x2a4085804100fe) (w 0x29cc03b83830206 0x78203fc31914b6 0x91c084854501fa 0x2e415c81f702de))) (q (q (w 0x2541d58343071a 0x90c03f81950086 0x40c0a08029047a 0x296c53980770542) (w 0x208a014c007010a 0x40c02380490066 0x11e1c18a5b14e6 0x207203fc2ef0021)) (q (w 0x23c02183e9019e 0x7ac123854503ca 0x4dc41281b502ae 0x1774008828b0852) (w 0x95c4088170810b 0xa2c2ee80850df6 0x5c2042c011051a 0x21403f825704ea)))) (q (q (q (w 0x44146828b0bba 0x44145816480ff 0x57437940858bba 0x1fc00885dd0516) (w 0xccc029407f810a 0x179430182ad0162 0x51404840538492 0xc7c178855100a6)) (q (w 0xbb40f582630372 0x1d240b58825019e 0x55c127861315ba 0x221400885f50bd2) (w 0xb6440e807f0bf2 0x19c0cf8a2680a7 0x221403f8085868a 0x4402986670022))) (q (q (w 0x934044835c80a7 0x2460ae88848113 0x16c0d680ff04c5 0x128c16940a983aa) (w 0x11340fb8179072a 0x158c0f881730eaa 0x1bec03e81ad0d12 0x253413582631202)) (q (w 0x2094008829902ae 0x2c603f82490a92 0x3fc17d827105ed 0x2a450782f10162) (w 0xa3c2ee85f50bd2 0x14c33380850772 0x20940ab8011110a 0xab412486030122))))) (q (q (q (q (w 0x201a03fc07f0bf2 0x14e029807f07d2 0x1fe0ed89c30585 0x216088841d10b5) (w 0x512048c1bf1495 0x33417840a985e2 0x1c040a281d304d6 0x196c05440b18d7e)) (q (w 0x67c54040fd8cda 0x9ac14280cd01fa 0x6c058808303fe 0x2fa07fc1f70146) (w 0x28c07f86ff02b6 0x19ac0cf889881ff 0x1bfc04f80bf0036 0x9242a480a30546))) (q (q (w 0x1a7406680a8813f 0x20c082826b0d5e 0x152407f809f0162 0x67c142409f8492) (w 0x6dc0c6828101fa 0x20c0f18231026e 0x164c05180b10036 0x67c3954083817a)) (q (w 0x19ac09b818d0502 0xa8c37f81e30036 0x164c051809f0106 0x1cc0534083817a) (w 0xcdc097854f02a2 0x1c54071826f0196 0xe7c11e813b0b62 0x1440f4821f0502)))) (q (q (q (w 0x1cac364876b0e82 0xd02028c0c100ce 0x82c10386c90ed6 0x9242a4826b00a2) (w 0x2f411d85a30aa6 0x20c00d80670e56 0x1c52039c3e905b2 0x32c00886ad02c6)) (q (w 0x4ec039804d0186 0x20c00d826b0e82 0x7dc04883e905b2 0x2f4135801b00a2) (w 0x152411d85530b46 0xfa416c80830492 0x7d4138810e80a3 0x17ac3b586c900a2))) (q (q (w 0xc72028c3e90476 0x1ce0e9826b019a 0xc3c07e82bd14a9 0x4841ab86c50b8e) (w 0x4a4000812b025a 0xc2c3178073024e 0x91c31681450612 0x17ac0c9824f0c26)) (q (w 0xe8c1cf83a50476 0xe17680028003 0xc740f4857d032d 0x84c19c8003014a) (w 0x4cc36588270962 0x102c204840d0262 0x18842d18001081e 0x764123862d0476)))))) (q (q (q (q (q (w 0x19c02882850456 0x28c1f482d90106 0xf344c2807e8003 0x242001c3e905b2) (w 0x1461f482d9027a 0x85402840738036 0x111406440518036 0x1a2400189cb0562)) (q (w 0x92001c0510002 0x47400d86570336 0x14400080670006 0x1a0c2d581228007) (w 0x171c14d85f70036 0x26434140258632 0x1a6c0128695015a 0x14403981f70006))) (q (q (w 0x1d72001c00102de 0xd2c32b869506a6 0x1b1435485c7062a 0x64c344868f09d2) (w 0x15c18e8618804b 0x1a4c17183f90582 0x184c33e869500b2 0x14634d868d049e)) (q (w 0x17ac0c980250b8e 0x9611186910476 0xb2c1c6855505ad 0x8543ef87ff0762) (w 0xc012801b0136 0x41f482d906de 0x28408380e48007 0x454406818b134a)))) (q (q (q (w 0x2e405d8023007e 0x7b400882a106ca 0xa3c19585550966 0x58c0e340238fbe) (w 0xb2403085ff0022 0xe3414582b90542 0x278c3ef81ad0046 0x26c00d83e905b2)) (q (w 0x66c19486628047 0x19c02e80258322 0x1144908216807f 0xfc0b98177094e) (w 0xb2c15c82c7059a 0x7dc11d85eb0036 0x3bc09d8a14807f 0x12ca01fc01b007e))) (q (q (w 0xbfc0ae81ab11ba 0x19c47880ef035a 0xb64111809b0036 0x18b411d85a307d2) (w 0x2b6c39b4045848e 0x1f340d5823d04b6 0x15e0fb806702ba 0x33c07281130e35)) (q (w 0x1cac17a877680b3 0x18402c83be80c3 0x9e428c8011009a 0x17445b817902be) (w 0xcac14782490bca 0x19c00d82d9004a 0x5844d2835e809b 0x15c012804d1022))))) (q (q (q (q (w 0xfc1c6832b008a 0x152c316802303ee 0x8ec05e82470b46 0x19c1f482d90446) (w 0x18c04d801b0006 0x1aa40284023859e 0x96348822306c6 0x11ac187857511ad)) (q (w 0x1441b086c505b6 0x92440481930d2a 0xfe34882230d32 0xcb426482090ab1) (w 0xc3401f83190526 0x1a3c3488025073a 0x64c11d86330cfa 0x1a64124880902ce))) (q (q (w 0xa4c1348280807f 0x16ac18c8363030a 0x195a022c13d017a 0xfc0228695160a) (w 0x19c34283e905b2 0x400180230d32 0x52c0ac40038036 0x129c0d6842b03be)) (q (w 0x28e411e8191046e 0x8ec2d18201045e 0x8e18780bd0b26 0x1441a584cb01a9) (w 0x88c348802508d6 0x64c347891b094a 0xc54187823b0bd6 0x2c0434c83190d2a)))) (q (q (q (w 0x19ec0a186850046 0x30406780c70d06 0x17ac0c9867d0d1e 0x1a5434686810476) (w 0xc540aa86570632 0x9242f2867d0d1e 0x792011c29d0d1a 0x164c0da81af121a)) (q (w 0x27432f4025817a 0xc3c001801b0e0e 0xd6a01fc29d0632 0xa74187801b0496) (w 0x179418a8154808b 0x7c068404d8492 0x24843be86d1009a 0xb6414e8319008a))) (q (q (w 0x61c3b7404587d2 0x88c174811102ae 0x291c02e404d88d6 0x134042876f060e) (w 0x11ac253824f0c26 0xc3c33581a3094a 0x3dc0f5404d860a 0x8fc0a580fa80a3)) (q (w 0x15e1178a390fda 0x1243ba891b144d 0x16f408a872b00ae 0x1c540da80510736) (w 0xc1433581a3009a 0x164c022876b0d92 0xfc11d80bd0b46 0x6c14e830f0632))))))))) (q (q (q (q (q (q (q (w 0xdbc00080030046 0x6a000c3e905b2 0x66c00e4003840a 0x40c52d83831046) (w 0x19c1a440238036 0xfa416c81030046 0x2992001c0030002 0xc3fe8a5b14e2)) (q (w 0xe00d80010206 0xfe08181bd04f9 0x6c01f819b0705 0xe452d40458002) (w 0x400d803f0706 0x211c136821a8093 0xe3401482b9046a 0xb643da83e1016a))) (q (q (w 0x1ac060800715fe 0x844e58ac900d2 0x1d402280950096 0xc024805f0706) (w 0x8c00783e90206 0x400d803f14b6 0xfa4024805f066a 0xfc1c18a5b0206)) (q (w 0x11400080030036 0x8403b82a48007 0xbe4076802f05fa 0x2c01988d5008e) (w 0xe0c0228003001a 0x4081803f14b6 0x40d480170036 0xe01886ba8003)))) (q (q (q (w 0x2f400d80f901e1 0x42452e81b5056e 0x8ec487400780ce 0x123c0008300802f) (w 0x8c0d4829c8047 0x137c3ae82b28047 0x44bd868b0d12 0x453f80231552)) (q (w 0x1a2c1998ac48047 0x239428c40298002 0x17940148aad04b6 0x29fc0ca82490182) (w 0x4345868d0046 0xbe180829c8053 0x6a40148849088e 0x8c32684ff0d12))) (q (q (w 0xe3c000897b14fe 0x1a2c16886828053 0x53413e40318002 0xce081818904c2) (w 0x5fc01980310d19 0x25ec53f80230052 0x1b42d040318002 0xc41e38849088a)) (q (w 0x13fc32680290076 0x25ec1c78a7f0046 0xfaa011c6890002 0x94455940298002) (w 0xce0cc81888063 0x168c03380b70d09 0xa0a01dc23b0c7e 0xab405540458196))))) (q (q (q (q (w 0xc240e589810c16 0xc04188820d057a 0xa742e38657061e 0x20241c8868f12da) (w 0xe4c12388cf0492 0xcc000897b0d16 0x8c1c7803a808f 0x1a0c000897b0066)) (q (w 0xcc4138830c8077 0x1a0c01d8a2904d6 0xe4c1c8867d0d1e 0xee00080330d16) (w 0x30406c8089155d 0x1a140e080011276 0x8c33e868f00ce 0xec02380290066))) (q (q (w 0x6c03c87608067 0x1d7455483010c4a 0x25ec01186890cae 0x140c215821d0002) (w 0x1a2c1c782190302 0x44bd80470066 0x6a011c03b0232 0x8e4017403381ea)) (q (w 0x10c014873d14fe 0x44bd8023072e 0x36c06e8010805f 0xc02018c0311276) (w 0x20402182170066 0xc41248809072e 0x1cf4014802f0a0e 0x25ec1cb80810086)))) (q (q (q (w 0x8a017c0230002 0x401782c5072e 0xbcc22288488047 0x8c115402f8272) (w 0x5244af82a48047 0xf2c074831b03aa 0x73c408828d05ce 0x8e0d480228063)) (q (w 0x15c428f888d0021 0x6340c8832903ee 0x10c39e8729027a 0xce01180010102) (w 0x147c376809301cd 0x414081f710fa 0x6c0b7813d0046 0x9446387128077))) (q (q (w 0xe543bf86d50e6e 0x212c4a680c1011e 0x9242a480bd0076 0xce00d80010066) (w 0x8aa01dc03b0179 0xa5418140338066 0xa1c48d40478fee 0x1260008441033a)) (q (w 0x12e11d85eb1499 0x6d40db87170681 0x7940fc81fd024e 0x193c09b804b1462) (w 0x404080bd0b26 0x11e02381db0092 0x1b0c39680450e19 0x4040826b008e)))))) (q (q (q (q (q (w 0x11613580c1118e 0x11e526819d0451 0x11c0ed80491499 0x8ec2f58045011e) (w 0xec00d80010102 0x96400840338066 0x4340b7403b827e 0x79409b818e808b)) (q (w 0x23c05e8593036a 0x1922023c001058a 0x50406c82770076 0x41f5801b008e) (w 0xe0c19780450212 0x11a2019c03314b6 0x3e007828d00a6 0x9201dc5c71571))) (q (q (w 0x1cbc3bc87030032 0x6612388cf006a 0x232004c009001d 0x1b9a007c0330446) (w 0x9c3374045823e 0x1c642fc82030d62 0x112023c0230e5e 0x19ba022c01b0066)) (q (w 0x1ac42dc807501be 0x11c101800b0126 0x25c3a2872f0e32 0x6c0ce80330052) (w 0x2e0228023042a 0xab420b842b12ed 0x292c09b800b0093 0x8c00d8045042a)))) (q (q (q (w 0x412388cf0086 0x6438c400b8132 0x12200cc0010102 0x644e28247119e) (w 0xcc00d819d0102 0x231a005c00b0002 0x9242a481010182 0x2e04c800a8033)) (q (w 0x17ac00085c70ec5 0x17ac01d40458476 0xd8c3c2403b8476 0x17ac2e387848097) (w 0x4dc4e0404d8476 0x8542828a4b0856 0x8c1c7804d0076 0xcc0058247119e))) (q (q (w 0x2c022822b0002 0x11400b802a808b 0x9200bc00b0036 0x1df438e8707011e) (w 0x404087330da2 0x2c11d85eb0b8e 0x90400c4025802e 0x10fc18e86068057)) (q (w 0x283c3c6877d07f2 0xe4c01582ad0b8e 0x8ec2f5801b072a 0xd401282490c06) (w 0x3c0058247119e 0xcc00080170102 0x23c00c400b8456 0x8d406b8810801f))))) (q (q (q (q (w 0x6c5658817055a 0x2c16280330446 0x4dc32440178002 0x2b2c1c182ad04f6) (w 0x416280330036 0x172400b800b15fa 0x34004400b8492 0x36425808a8013)) (q (w 0x34038871301c1 0x9fc0fb833d0006 0x13c0cf811b0366 0x2c03380810046) (w 0x16f401140038002 0x8c2de8a64802f 0x94c0ae81c88033 0x212a012c00b00ce))) (q (q (w 0xc3c0f781c50676 0x6cc0fb8471064e 0x8c02789f10236 0x2c00b80670102) (w 0xa015c0250002 0xa400b802b004a 0x5d400340038016 0x67c11e89a1002e)) (q (w 0xc0818019007e 0x25da001c01b0016 0x11841a340078882 0x8c09c89851396) (w 0x1c00d400b8006 0x5e0d18288800f 0xc8c01680c50bb1 0x66001817b14b6)))) (q (q (q (w 0x4f43244015802a 0x12241338016804b 0x5e014801b0006 0x1542a482a70165) (w 0x296c00680190492 0x4021800302f6 0x941778015002e 0xc011804f0036)) (q (w 0xc0d340158052 0x5e00d819b10ce 0xbc09c83d708c1 0x1c1a00cc0030046) (w 0x1bd4350870506fa 0x253415a8814804b 0x402182490a92 0x5c00c807b004a))) (q (q (w 0x54018886705de 0x8c027801b0336 0x56014800314b6 0x139a00cc25f0085) (w 0x11941e783c7029e 0x6ec075829f11be 0xc0e7881102c2 0x1472012c0290036)) (q (w 0x6c1ed826505aa 0xc3c26a402b8052 0xb82016c3d9042e 0xb4008802f81a6) (w 0x45401c8027122a 0x5412480191012 0xa4000800305de 0xb6011801b033a))))))) (q (q (q (q (q (w 0xc8441183d9005d 0xe0c00e8039004e 0x6c0ce802d0206 0xbbc00a80290046) (w 0xa9c09240278006 0xb403282ae805b 0xb605e85ab015e 0x10457e82270469)) (q (w 0x1ec013800d005a 0x402180630056 0x3600a80250052 0x1c00180050605) (w 0xbbc005801b0062 0xa400a800300c6 0x22dc0794007801a 0x1c1437e8706804b))) (q (q (w 0x2832013c6f70dea 0x4541ec82170042 0x253406080248043 0x152440480270042) (w 0xe40cd80170492 0x10c0028007022a 0x8c00d80310002 0x18c177800b00f6)) (q (w 0xa400680150006 0x2e49081d0800f 0x8c00d8295009d 0xf6c1e6400d8052) (w 0x2a00ac029001a 0x10c00d838315ae 0x1ba005c0070002 0x8440e1809301a6)))) (q (q (q (w 0x66c01e801d0022 0x6c006800b022a 0x5415480290046 0x23c01b400b8006) (w 0x1b5402d8788801b 0x541ca816c802b 0x10c1dc8003002b 0xc00680290002)) (q (w 0x2c00380010086 0xab411940178052 0x1040848acb072a 0x40218017003b) (w 0x16a005c00b000e 0xee4001866f0cb6 0x1c00080430052 0x440e185b8802f))) (q (q (w 0x8c3ef8003007a 0x8601182150036 0xbaa004c2910011 0x1fdc008825503ce) (w 0x2400185630386 0x6c10a87df0052 0x1f400b40258046 0x2c0108383004a)) (q (w 0x4c11540098012 0x2c1dc80178046 0xc0148009000e 0x2b2c00982fa8043) (w 0xc011800d0042 0x402180290772 0x26004800b000e 0x11a005c0010031))))) (q (q (q (q (w 0x66c025818d0276 0x10c00d8789072a 0x2400185a105ca 0x3600380010052) (w 0x10c0d189c50091 0x3401d80138002 0x2c0008247119e 0x8d2005c22b0036)) (q (w 0x6c1ca80870026 0xe0c00185a10086 0x9243018acb0082 0x91c467823b0c66) (w 0x2c00380010012 0x23c425822a8017 0x10c1dc8003002a 0x2c00380010052))) (q (q (w 0x4021800b003a 0x66c420400b800e 0x1bf415d807a801b 0x11c0258785071e) (w 0xb9439787190f06 0xc00380090b42 0x2c10a87df0052 0x1412009c0230036)) (q (w 0x4dc20b842b059e 0xab402d807d03e6 0x10c1dc80350026 0xc01182150002) (w 0x1c0148247119e 0xc00b40138016 0x1c01480130772 0x3400840138016)))) (q (q (q (w 0xc10a82e50fbe 0x3601480230036 0x1400181fb01d5 0x4c1c1832f001a) (w 0x1c00485a10016 0xc18940058006 0x1c12e8316800f 0x40e082dd1176)) (q (w 0xa4011801b0006 0x204007801a8007 0xc32f80010006 0x6002801f000a) (w 0x14000801f0705 0x6c0d8804e8003 0xe00080290046 0xc00081170045))) (w 0x10232 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h7 h15 h31 h39 h46 h48 h55 h59 h61 h79 h86 h95 h103 h112 h119 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082588 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1401,Z2525,Z3787⟩,⟨Z516,(R Z1658 u128 128),Z2787,Z3923⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128),Z4042⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2198,Z3547,Z4151⟩⟩,⟨⟨Z185,Z1447,Z2636,Z3826⟩,⟨(R Z559 u79 79),(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128),Z3944⟩,⟨(R (R Z828 u79 79) u112 112),Z2056,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4063⟩,⟨Z1217,(R u48 Z2240 48),Z3613,Z1217⟩⟩,⟨⟨(R Z400 u71 71),Z1503,Z2678,Z3874⟩,⟨Z618,(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨Z963,Z2093,Z3327,Z4084⟩,⟨Z1274,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3668,Z1274⟩⟩,⟨⟨(R u65 Z440 65),(R u86 Z1541 86),Z2745,(R Z3902 u8 8)⟩,⟨(R Z670 u79 79),(R u39 Z1855 39),(R (R Z3013 u90 90) u114 114),(R Z4021 u23 23)⟩,⟨(R u86 Z1053 86),(R u98 Z2148 98),Z3463,Z4119⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2376 u112 112),Z3735,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1407,(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1669 1) 34),(R u86 Z2794 86),Z3927⟩,⟨(R u48 (R u15 Z781 15) 48),(R u39 (R u7 Z1965 7) 39),Z3195,Z4048⟩,⟨(R (R Z1177 u95 95) u119 119),(R u111 Z2209 111),Z3559,Z4156⟩⟩,⟨⟨(R u65 Z227 65),Z1464,(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨Z588,(R u39 Z1751 39),(R Z2911 u128 128),Z3948⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2062 u103 103) u112 112),(R u63 Z3268 63),Z4068⟩,⟨(R u86 Z1224 86),Z2252,Z3618,(R u86 Z1224 86)⟩⟩,⟨⟨(R Z404 u71 71),Z1512,(R (R Z2695 u84 84) u114 114),Z3880⟩,⟨Z628,(R u98 Z1827 98),Z2969,Z3997⟩,⟨(R (R Z967 u81 81) u84 84),Z2102,Z3337,Z4094⟩,⟨(R (R Z1285 u81 81) u90 90),(R u111 Z2306 111),Z3686,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z449 65),Z1617,(R (R Z2752 u119 119) u125 125),(R Z3907 u8 8)⟩,⟨Z701,Z1888,Z3071,(R Z4028 u23 23)⟩,⟨Z1063,(R u98 Z2157 98),Z3489,Z4123⟩,⟨Z1370,(R u127 (R u111 Z2420 111) 127),Z3756,Z1370⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1426,Z2594,Z3803⟩,⟨(R Z536 u3 3),(R u98 (R u65 Z1695 65) 98),Z2871,Z3934⟩,⟨(R u48 Z793 48),(R u48 (R u39 Z2013 39) 48),(R (R Z3201 u46 46) u61 61),Z4052⟩,⟨Z1182,(R u48 Z2224 48),Z3578,Z4160⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1473 u31 31) u61 61),Z2654,Z3854⟩,⟨Z599,Z1780,(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨(R u18 Z893 18),Z2070,(R u63 (R u48 Z3272 48) 63),Z4074⟩,⟨Z1242,Z2259,Z3633,Z1242⟩⟩,⟨⟨(R u1 Z411 1),(R Z1525 u22 22),Z2700,Z3884⟩,⟨Z650,(R u98 Z1837 98),Z2978,Z4009⟩,⟨(R u18 Z982 18),Z2115,Z3424,Z4098⟩,⟨(R u18 Z1302 18),(R Z2327 u125 125),Z3716,(R u18 Z1302 18)⟩⟩,⟨⟨Z459,(R Z1629 u31 31),Z2761,(R Z3913 u8 8)⟩,⟨Z720,Z1905,(R Z3092 u59 59),(R Z4032 u23 23)⟩,⟨(R Z1075 u81 81),Z2172,Z3496,Z4129⟩,⟨(R (R Z1390 u95 95) u123 123),(R u48 (R (R Z2458 u46 46) u47 47) 48),Z3761,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z1441 u84 84) u90 90),(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨Z547,(R u98 Z1730 98),(R Z2884 u55 55),Z3938⟩,⟨Z817,(R u48 (R u39 Z2019 39) 48),(R (R Z3225 u125 125) u128 128),Z4059⟩,⟨(R u86 Z1210 86),Z2231,Z3595,Z4164⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1497 u95 95) u125 125),Z2665,Z3863⟩,⟨Z614,(R Z1795 u103 103),Z2948,Z3959⟩,⟨(R (R Z938 u3 3) u23 23),Z2083,Z3318,Z4078⟩,⟨Z1254,Z2276,Z3641,Z1254⟩⟩,⟨⟨(R u1 Z423 1),(R u86 Z1534 86),(R (R Z2724 u55 55) u61 61),(R Z3896 u8 8)⟩,⟨Z654,(R u98 Z1841 98),Z2992,(R Z4017 u23 23)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),(R u34 Z2131 34),Z3452,Z4102⟩,⟨Z1341,Z2364,Z3722,Z1341⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R (R Z1654 u95 95) u128 128),(R Z2779 u22 22),(R Z3917 u8 8)⟩,⟨(R u15 Z725 15),(R u98 Z1936 98),Z3111,Z4036⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2193 u47 47) u59 59),Z3524,Z4141⟩,⟨Z1395,Z2499,Z3765,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1403,(R (R Z2537 u81 81) u114 114),Z3789⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1663 1) 34),(R u86 Z2788 86),Z3924⟩,⟨Z777,Z1955,(R (R Z3120 u123 123) u128 128),Z4044⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2200,Z3550,Z4153⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1452,(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨Z565,(R u98 Z1739 98),(R (R Z2907 u119 119) u128 128),Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2058 u103 103) u112 112),(R u63 Z3265 63),Z4064⟩,⟨Z1218,(R u48 Z2241 48),Z3614,Z1218⟩⟩,⟨⟨(R Z401 u71 71),Z1504,Z2679,Z3875⟩,⟨(R u15 Z619 15),(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),Z3987⟩,⟨(R (R Z964 u81 81) u84 84),Z2094,Z3328,Z4089⟩,⟨Z1277,(R (R Z2302 u47 47) u61 61),Z3670,Z1277⟩⟩,⟨⟨(R u65 Z443 65),Z1542,(R (R Z2747 u119 119) u125 125),(R Z3903 u8 8)⟩,⟨Z671,(R u39 Z1866 39),(R (R Z3015 u90 90) u114 114),(R Z4023 u23 23)⟩,⟨(R u86 Z1057 86),(R u98 Z2151 98),Z3465,Z4120⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2377 u112 112),Z3738,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1411,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨(R u15 Z525 15),(R u98 (R u65 Z1689 65) 98),(R u86 Z2795 86),Z3929⟩,⟨(R u48 (R u15 Z784 15) 48),(R u39 (R u7 Z1971 7) 39),(R (R Z3198 u46 46) u61 61),Z4049⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u111 Z2214 111),Z3572,Z4157⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1469 u31 31) u61 61),Z2647,Z3835⟩,⟨Z590,(R u39 Z1752 39),Z2912,Z3950⟩,⟨(R u18 Z885 18),Z2064,(R u63 Z3269 63),Z4069⟩,⟨Z1228,Z2253,Z3619,Z1228⟩⟩,⟨⟨Z405,Z1513,(R (R Z2696 u84 84) u114 114),Z3881⟩,⟨(R u15 Z630 15),(R u98 Z1828 98),Z2971,Z4001⟩,⟨(R u18 Z971 18),Z2106,Z3339,Z4095⟩,⟨(R (R Z1286 u81 81) u90 90),(R u111 Z2313 111),Z3697,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z1618,Z2753,(R Z3908 u8 8)⟩,⟨Z713,Z1898,Z3085,(R Z4029 u23 23)⟩,⟨Z1064,(R u98 Z2160 98),Z3491,Z4125⟩,⟨Z1375,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3758,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1427,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z541,(R u34 Z1719 34),Z2878,Z3935⟩,⟨(R u48 Z796 48),(R u39 Z2014 39),Z3220,Z4054⟩,⟨Z1200,(R u48 Z2228 48),Z3579,Z4161⟩⟩,⟨⟨Z275,Z1479,Z2655,Z3858⟩,⟨Z610,Z1781,(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨(R u18 Z898 18),Z2076,(R u63 Z3273 63),Z4075⟩,⟨Z1247,Z2265,Z3635,Z1247⟩⟩,⟨⟨(R u1 Z417 1),(R u86 Z1528 86),Z2706,Z3885⟩,⟨Z651,(R u98 Z1838 98),Z2989,Z4011⟩,⟨(R u18 Z983 18),Z2117,Z3432,Z4099⟩,⟨(R u18 Z1303 18),Z2361,Z3718,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z484 u2 2),(R Z1630 u31 31),Z2767,(R Z3914 u8 8)⟩,⟨Z721,(R u34 Z1906 34),(R Z3093 u59 59),(R Z4033 u23 23)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2174,Z3500,Z4130⟩,⟨(R (R Z1392 u95 95) u123 123),(R u48 (R (R Z2459 u46 46) u47 47) 48),Z3762,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1442 u84 84) u90 90),Z2623,Z3813⟩,⟨Z548,(R u98 Z1731 98),Z2897,Z3939⟩,⟨Z820,(R u48 Z2025 48),(R (R Z3226 u125 125) u128 128),Z4060⟩,⟨(R u86 Z1211 86),Z2233,Z3596,Z4165⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1499 u95 95) u125 125),Z2670,Z3866⟩,⟨Z615,Z1799,Z2958,Z3960⟩,⟨Z960,Z2086,Z3319,Z4081⟩,⟨Z1256,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3651,Z1256⟩⟩,⟨⟨(R u1 Z424 1),(R u86 Z1535 86),(R (R Z2726 u55 55) u61 61),(R Z3898 u8 8)⟩,⟨Z663,Z1850,Z2994,(R Z4018 u23 23)⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R u34 Z2132 34),Z3456,Z4114⟩,⟨Z1343,Z2365,Z3726,Z1343⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z1655 u95 95) u128 128),Z2781,Z3918⟩,⟨(R u15 (R u7 Z726 7) 15),(R u98 Z1937 98),Z3112,Z4037⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2195 u47 47) u59 59),Z3525,Z4143⟩,⟨Z1398,Z2511,Z3773,Z1398⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1404,(R (R Z2538 u81 81) u114 114),Z3791⟩,⟨(R u15 Z519 15),(R u34 (R u1 Z1666 1) 34),(R u86 Z2789 86),Z3925⟩,⟨(R u15 Z778 15),(R u39 Z1959 39),(R (R Z3122 u123 123) u128 128),Z4045⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u111 Z2201 111),Z3551,Z4154⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1453,(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨Z575,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2909 u119 119) u128 128),Z3946⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2059 u103 103) u112 112),(R u63 Z3266 63),Z4065⟩,⟨(R u86 Z1222 86),(R u48 Z2242 48),Z3615,(R u86 Z1222 86)⟩⟩,⟨⟨(R Z402 u71 71),Z1507,Z2681,Z3877⟩,⟨(R u15 Z621 15),(R u34 Z1813 34),Z2965,Z3990⟩,⟨(R (R Z965 u81 81) u84 84),Z2096,Z3333,Z4092⟩,⟨Z1280,(R u111 Z2303 111),Z3680,Z1280⟩⟩,⟨⟨(R u65 Z446 65),(R u86 Z1546 86),(R (R Z2748 u119 119) u125 125),(R Z3904 u8 8)⟩,⟨(R Z694 u46 46),(R Z1877 u5 5),(R (R Z3016 u90 90) u114 114),(R Z4024 u23 23)⟩,⟨(R u86 Z1058 86),(R u98 Z2152 98),Z3467,Z4121⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2378 u112 112),Z3739,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1412,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z528,(R u98 (R u65 Z1692 65) 98),(R u86 Z2799 86),Z3930⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3199 u61 61),Z4050⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2220 u123 123),Z3575,Z4158⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1470 u31 31) u61 61),Z2652,Z3837⟩,⟨Z596,(R u39 Z1763 39),Z2920,Z3951⟩,⟨(R u18 Z887 18),Z2065,(R u63 (R u48 Z3270 48) 63),Z4071⟩,⟨Z1235,Z2257,Z3620,Z1235⟩⟩,⟨⟨Z406,Z1516,(R (R Z2697 u84 84) u114 114),Z3882⟩,⟨(R u15 Z631 15),(R u98 Z1829 98),Z2972,Z4005⟩,⟨(R u18 Z974 18),Z2109,Z3341,Z4096⟩,⟨(R u18 Z1293 18),(R u111 Z2315 111),Z3703,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z452 65),Z1620,Z2755,(R Z3910 u8 8)⟩,⟨Z718,(R Z1900 u103 103),Z3087,(R Z4030 u23 23)⟩,⟨Z1065,(R u98 Z2163 98),Z3493,Z4127⟩,⟨Z1381,(R u48 Z2453 48),Z3759,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1430,(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨Z542,(R u34 Z1723 34),(R Z2880 u55 55),Z3936⟩,⟨Z814,(R u48 (R u39 Z2016 39) 48),Z3222,Z4055⟩,⟨(R (R (R Z1203 u8 8) u22 22) u23 23),(R u48 Z2229 48),Z3589,Z4162⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1495 u95 95) u125 125),Z2656,Z3860⟩,⟨Z612,Z1792,Z2946,Z3957⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2077,(R u63 (R u48 Z3274 48) 63),Z4076⟩,⟨Z1248,Z2269,Z3637,Z1248⟩⟩,⟨⟨(R u1 Z420 1),Z1529,(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨Z652,(R u98 Z1839 98),Z2990,Z4013⟩,⟨(R u18 Z985 18),(R u34 Z2119 34),Z3437,Z4100⟩,⟨(R u18 Z1305 18),Z2362,Z3719,(R u18 Z1305 18)⟩⟩,⟨⟨Z486,(R Z1631 u31 31),(R Z2776 u22 22),(R Z3915 u8 8)⟩,⟨Z722,(R u34 Z1918 34),(R Z3094 u59 59),Z4034⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2179,Z3505,Z4131⟩,⟨(R (R Z1393 u95 95) u123 123),(R u48 (R Z2460 u47 47) 48),Z3763,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1444 u84 84) u90 90),Z2624,Z3816⟩,⟨Z554,(R u98 Z1732 98),Z2898,Z3941⟩,⟨(R (R Z826 u79 79) u112 112),(R u48 Z2028 48),(R (R Z3227 u125 125) u128 128),Z4061⟩,⟨(R u86 Z1212 86),(R u48 Z2235 48),Z3602,Z4166⟩⟩,⟨⟨(R u86 Z293 86),Z1500,Z2671,Z3868⟩,⟨Z616,(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),(R Z3981 u23 23)⟩,⟨Z961,Z2088,Z3323,Z4082⟩,⟨Z1260,(R (R Z2298 u46 46) u47 47),Z3661,Z1260⟩⟩,⟨⟨(R u1 Z426 1),Z1536,Z2732,(R (R Z3900 u8 8) u23 23)⟩,⟨Z664,Z1852,Z2997,(R Z4019 u23 23)⟩,⟨(R u86 Z1051 86),(R u34 Z2137 34),Z3460,Z4116⟩,⟨(R Z1362 u31 31),Z2374,Z3730,(R Z1362 u31 31)⟩⟩,⟨⟨Z512,(R (R Z1656 u95 95) u128 128),Z2782,Z3920⟩,⟨(R u15 (R u7 Z729 7) 15),(R u98 Z1942 98),Z3113,Z4039⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2196 u47 47) u59 59),Z3545,Z4145⟩,⟨Z1399,Z2512,Z3774,Z1399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1406,(R (R Z2539 u81 81) u114 114),Z3793⟩,⟨Z522,(R u34 (R u1 Z1668 1) 34),Z2793,Z3926⟩,⟨(R u15 Z780 15),(R u39 (R u7 Z1962 7) 39),Z3177,Z4046⟩,⟨(R (R Z1176 u71 71) u95 95),(R u111 Z2207 111),Z3553,Z4155⟩⟩,⟨⟨(R u65 Z226 65),Z1455,(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨Z586,Z1746,(R (R Z2910 u119 119) u128 128),Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2061 u103 103) u112 112),(R u63 (R u48 Z3267 48) 63),Z4066⟩,⟨(R u86 Z1223 86),Z2247,Z3616,(R u86 Z1223 86)⟩⟩,⟨⟨(R Z403 u71 71),Z1510,Z2690,Z3878⟩,⟨(R u15 Z622 15),(R u98 Z1826 98),Z2966,Z3995⟩,⟨(R (R Z966 u81 81) u84 84),Z2100,Z3335,Z4093⟩,⟨(R (R Z1282 u81 81) u90 90),(R u111 Z2304 111),Z3684,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z447 65),Z1606,(R (R Z2750 u119 119) u125 125),(R Z3905 u8 8)⟩,⟨(R Z695 u46 46),Z1886,(R (R Z3017 u90 90) u114 114),(R Z4026 u23 23)⟩,⟨(R u86 Z1059 86),(R u98 Z2154 98),Z3488,Z4122⟩,⟨Z1369,(R Z2379 u112 112),Z3741,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1413,(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨(R u15 Z531 15),(R u98 (R u65 Z1694 65) 98),Z2859,Z3932⟩,⟨(R u48 Z790 48),Z2011,(R (R Z3200 u46 46) u61 61),Z4051⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2223,Z3577,Z4159⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1471 u31 31) u61 61),Z2653,Z3848⟩,⟨Z597,(R Z1770 u3 3),(R (R Z2933 u59 59) u61 61),Z3953⟩,⟨(R u18 Z891 18),Z2067,(R u63 Z3271 63),Z4073⟩,⟨Z1236,Z2258,Z3632,Z1236⟩⟩,⟨⟨(R u1 Z408 1),(R Z1521 u22 22),(R (R Z2699 u84 84) u114 114),Z3883⟩,⟨(R u15 Z634 15),(R u98 Z1836 98),Z2977,Z4007⟩,⟨(R u18 Z981 18),Z2112,Z3412,Z4097⟩,⟨(R u18 Z1299 18),(R u111 Z2317 111),Z3706,(R u18 Z1299 18)⟩⟩,⟨⟨Z455,(R Z1628 u31 31),Z2756,(R Z3912 u8 8)⟩,⟨Z719,(R Z1904 u103 103),Z3091,(R Z4031 u23 23)⟩,⟨Z1069,Z2170,Z3495,Z4128⟩,⟨(R (R Z1389 u95 95) u123 123),(R u48 (R (R Z2456 u46 46) u47 47) 48),Z3760,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1439,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨Z546,(R u34 (R Z1729 u2 2) 34),(R Z2883 u55 55),Z3937⟩,⟨Z815,(R u39 Z2017 39),(R (R Z3224 u125 125) u128 128),Z4057⟩,⟨(R (R (R Z1205 u8 8) u22 22) u23 23),(R u48 Z2230 48),Z3591,Z4163⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1496 u95 95) u125 125),Z2664,Z3861⟩,⟨Z613,(R Z1794 u103 103),Z2947,Z3958⟩,⟨Z917,Z2080,Z3317,Z4077⟩,⟨Z1251,(R Z2275 u112 112),Z3639,Z1251⟩⟩,⟨⟨(R u1 Z421 1),Z1530,(R (R Z2722 u55 55) u61 61),(R Z3895 u8 8)⟩,⟨Z653,(R u98 Z1840 98),Z2991,Z4015⟩,⟨Z1023,(R u34 Z2125 34),Z3451,Z4101⟩,⟨(R u18 Z1306 18),Z2363,Z3721,(R u18 Z1306 18)⟩⟩,⟨⟨Z498,Z1649,(R Z2778 u22 22),(R Z3916 u8 8)⟩,⟨Z723,(R u98 Z1932 98),(R Z3096 u59 59),Z4035⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2191 u47 47) u59 59),Z3521,Z4132⟩,⟨Z1394,Z2488,Z3764,Z1394⟩⟩⟩,⟨⟨⟨Z176,(R (R Z1446 u84 84) u90 90),Z2630,Z3823⟩,⟨Z558,(R u98 Z1735 98),Z2901,(R Z3943 u23 23)⟩,⟨(R (R Z827 u79 79) u112 112),Z2053,(R Z3229 u128 128),Z4062⟩,⟨Z1216,(R u48 Z2236 48),Z3604,Z4167⟩⟩,⟨⟨Z396,Z1501,Z2673,Z3873⟩,⟨Z617,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z3983⟩,⟨Z962,Z2089,Z3325,Z4083⟩,⟨Z1273,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3665,Z1273⟩⟩,⟨⟨(R u65 Z437 65),(R u86 Z1540 86),Z2733,(R Z3901 u8 8)⟩,⟨(R Z666 u79 79),(R u39 Z1854 39),Z3003,(R Z4020 u23 23)⟩,⟨(R u86 Z1052 86),(R u98 Z2145 98),Z3462,Z4118⟩,⟨(R (R Z1363 u31 31) u59 59),Z2375,Z3733,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z1657 u95 95) u128 128),(R u86 Z2783 86),(R Z3922 u23 23)⟩,⟨(R u15 (R u7 Z735 7) 15),(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),Z4040⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u111 Z2197 111),Z3546,Z4149⟩,⟨Z1400,Z2513,Z3784,Z1400⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
