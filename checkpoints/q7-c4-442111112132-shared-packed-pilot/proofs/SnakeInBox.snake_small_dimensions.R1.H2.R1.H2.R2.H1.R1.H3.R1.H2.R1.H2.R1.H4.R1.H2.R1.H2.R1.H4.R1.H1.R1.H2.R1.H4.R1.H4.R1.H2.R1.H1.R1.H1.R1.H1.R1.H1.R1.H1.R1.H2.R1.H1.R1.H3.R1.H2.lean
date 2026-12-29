import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2441957 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 101167352135846) (lf 63229100089443) (lf 16241524850)) (node (lf 1677910035) (lf 138551351550138) (lf 68726792478797) (lf 126456051843126)) (node (lf 2214813719) (lf 1679437) (lf 112434528969722038816768052) (lf 133057014022256)) (node (lf 7315234859) (lf 16443416725) (lf 3260709) (lf 7315234859))) (node (node (lf 13490069641) (lf 12953526455) (lf 57181517430822) (lf 136349643374616)) (node (lf 48932092846103) (lf 106115490054304) (lf 16175194287) (lf 138550948364346)) (node (lf 106113677861009) (lf 15906611405) (lf 66527500640313) (lf 106113677861009)) (node (lf 12953460911) (lf 66526426865689) (lf 3277117) (lf 12953460911))) (node (node (lf 792721505079361672) (lf 32438948806682) (lf 132506789404873) (lf 138548935098396)) (node (lf 3959660571) (lf 6912811079) (lf 132506789224625) (lf 16643981379)) (node (lf 12282290311) (lf 132505178546321) (lf 68726792364093) (lf 12282290311)) (node (lf 63225878437907) (lf 50583642390554) (lf 3309923) (lf 63225878437907))) (node (node (lf 12013707411) (lf 68723570860085) (lf 59380809154602) (lf 1425475)) (node (lf 3394471143134332141588) (lf 13490512009) (lf 134706483585203) (lf 16912449626)) (node (lf 1908873) (lf 1744981) (lf 3162371) (lf 1908873)) (node (lf 4094107701) (lf 1135028616360984732) (lf 3187075) (lf 4094107701)))) (node (node (node (lf 9799024774) (lf 100617260679318) (lf 133606435250403) (lf 10200834072)) (node (lf 3691175955) (lf 35738222010417) (lf 110016382146554406048989228) (lf 136351656640566)) (node (lf 2147696662) (lf 6241787981) (lf 136905641320661) (lf 138554706460786)) (node (lf 7315234829) (lf 48934106488855) (lf 3211559) (lf 7315234829))) (node (node (lf 13624254603) (lf 136901614297241) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 119307280507029) (lf 581699) (lf 1080995317913796782) (lf 12885729344)) (node (lf 319523) (lf 663627) (lf 66527433523256) (lf 319523)) (node (lf 132504104607919) (lf 136903762026649) (lf 3227973) (lf 132504104607919))) (node (node (lf 936845490254913672) (lf 102816351084699) (lf 15638257865) (lf 12885426211)) (node (lf 6107127827) (lf 13423403142) (lf 1085498367650955440) (lf 15435874390)) (node (lf 127005875364007) (lf 50033618231379) (lf 68726725247036) (lf 127005875364007)) (node (lf 102816619585683) (lf 51133398294557) (lf 3260777) (lf 102816619585683))) (node (node (lf 14161207443) (lf 68723839311925) (lf 130307900334251) (lf 15436464230)) (node (lf 86322065875085) (lf 15638143177) (lf 134156727763122) (lf 16241279077)) (node (lf 1342104577746755618) (lf 6241853525) (lf 3260675) (lf 1342104577746755618)) (node (lf 7852171285) (lf 14967054545) (lf 1179683) (lf 7852171285)))) (node (node (node (lf 13355901063) (lf 35737953558553) (lf 827491) (lf 105563317338136)) (node (lf 100615582834823) (lf 35738154893360) (lf 132507057873101) (lf 12482953274)) (node (lf 4362346521) (lf 3984911095072614334476) (lf 138555110105330) (lf 4362346521)) (node (lf 96768768688294) (lf 48384350666774) (lf 3244331) (lf 96768768688294))) (node (node (lf 147337511141389) (lf 16711622809) (lf 66528037642343) (lf 10469687324)) (node (lf 6789122479188201341064) (lf 630857) (lf 62129722499121) (lf 133053792796736)) (node (lf 434221) (lf 1712209) (lf 136904835801273) (lf 434221)) (node (lf 16174686353) (lf 136903761928345) (lf 3342663) (lf 16174686353))) (node (node (lf 3422724115) (lf 103366643761306) (lf 16712016073) (lf 15704342563)) (node (lf 102814874558611) (lf 5973286983) (lf 64329148555315) (lf 16643981398)) (node (lf 1515687) (lf 50033618214931) (lf 139104127525053) (lf 1515687)) (node (lf 102266796662930) (lf 68725718491165) (lf 3244397) (lf 102266796662930))) (node (node (lf 7748434236364146507923) (lf 68723570745373) (lf 1071986469458690218) (lf 16644423800)) (node (lf 121508719763613) (lf 1663051) (lf 2007157) (lf 131956831289446)) (node (lf 129204361715851) (lf 14564368595) (lf 3350935) (lf 129204361715851)) (node (lf 30239992635415) (lf 14832836769) (lf 12886081600) (lf 30239992635415)))) (node (node (node (lf 9731907719) (lf 66524816023605) (lf 1892455) (lf 126454038577176)) (node (lf 100065692762246) (lf 106115557171361) (lf 138554371817676) (lf 128655343566906)) (node (lf 10805813401) (lf 13758980237) (lf 2039929) (lf 10805813401)) (node (lf 130853629149350) (lf 48934106603545) (lf 3277107) (lf 130853629149350))) (node (node (lf 112159850864778) (lf 33539064422427) (lf 13282160193960349040712) (lf 128653330300956)) (node (lf 7969822190145161576584) (lf 1745101) (lf 62129655382064) (lf 737347)) (node (lf 161635054706722) (lf 14027432081) (lf 136904768684216) (lf 161635054706722)) (node (lf 63225610018867) (lf 51133398212635) (lf 3244381) (lf 63225610018867))) (node (node (lf 5570256915) (lf 35738222026797) (lf 59930564976683) (lf 16912449571)) (node (lf 102265051635850) (lf 7047159881) (lf 63779392602162) (lf 15704342618)) (node (lf 1450121) (lf 102158438020455122562727954) (lf 139104060407996) (lf 1450121)) (node (lf 3825639475) (lf 14832803997) (lf 3277173) (lf 3825639475))) (node (node (lf 117108525703317) (lf 139101174472891) (lf 1941613) (lf 12214362166)) (node (lf 8117414157133615939732) (lf 12175328519691929477186) (lf 68727329415253) (lf 131957099724906)) (node (lf 128655344099466) (lf 16443449557) (lf 3293467) (lf 128655344099466)) (node (lf 30239925518358) (lf 122060556337312) (lf 1179749) (lf 30239925518358))))) (node (node (node (node (lf 1138823) (lf 101167352135830) (lf 106993846205060452603936802) (lf 16644178040)) (node (lf 3691192343) (lf 138551150198940) (lf 68726792478765) (lf 128655075131446)) (node (lf 270363) (lf 5436448843) (lf 112434676543674628493180980) (lf 136355548954736)) (node (lf 4094042157) (lf 9003002018649834406036) (lf 3309861) (lf 4094042157))) (node (node (lf 13490135177) (lf 106115288719513) (lf 56631426072614) (lf 138548666662936)) (node (lf 48932092911641) (lf 106115489988768) (lf 16040943847) (lf 12885450816)) (node (lf 10805780625) (lf 14832738445) (lf 66528238960728) (lf 10805780625)) (node (lf 11879702673) (lf 66526426767385) (lf 3326269) (lf 11879702673))) (node (node (lf 936836693155217544) (lf 103916399648939) (lf 16175145191) (lf 1425443)) (node (lf 6107144219) (lf 6912925767) (lf 1085498367919587536) (lf 16912449603)) (node (lf 15503646887) (lf 16174948497) (lf 68727262249052) (lf 15503646887)) (node (lf 92484965266054652776169490) (lf 50033282596890) (lf 3342691) (lf 92484965266054652776169490))) (node (node (lf 14161191059) (lf 68723570860077) (lf 58830449360938) (lf 1425494)) (node (lf 3394471143134332141580) (lf 14564335817) (lf 133605898215603) (lf 15435874405)) (node (lf 1044936280432230536) (lf 5973385299) (lf 3187075) (lf 1044936280432230536)) (node (lf 7852204085) (lf 14967087321) (lf 3219847) (lf 7852204085)))) (node (node (node (lf 10134560903) (lf 1515577) (lf 15705358563) (lf 11678187544)) (node (lf 5838659603) (lf 35738222010401) (lf 110016824868412175078228012) (lf 138550679928886)) (node (lf 1318945) (lf 7315529805) (lf 139104664576213) (lf 138555109113976)) (node (lf 97318524510375) (lf 47834326425623) (lf 3309863) (lf 97318524510375))) (node (node (lf 11476885643) (lf 12953526425) (lf 1071984270166769830) (lf 102265050841116)) (node (lf 119309428007063) (lf 614467) (lf 1974385) (lf 126456722931776)) (node (lf 352291) (lf 663623) (lf 136905641238745) (lf 352291)) (node (lf 132503030849681) (lf 16711885001) (lf 3260741) (lf 132503030849681))) (node (node (lf 7674638256168252833928) (lf 846779546229620890) (lf 136905372803273) (lf 704547)) (node (lf 6107389979) (lf 15436669062) (lf 1085497268139327664) (lf 15704342614)) (node (lf 127005338427527) (lf 63227757764691) (lf 139104664527069) (lf 127005338427527)) (node (lf 133603213631667) (lf 68725718605901) (lf 3309929) (lf 133603213631667))) (node (node (lf 12013756563) (lf 68723839311917) (lf 130307900137643) (lf 15704899690)) (node (lf 103914386186389) (lf 14564270217) (lf 1099011914909499570) (lf 16643981413)) (node (lf 1342130966025822242) (lf 7852466261) (lf 3285391) (lf 1342130966025822242)) (node (lf 1499191) (lf 14967054497) (lf 1425552) (lf 1499191)))) (node (node (node (lf 13356032135) (lf 66524816023607) (lf 860261) (lf 10201251864)) (node (lf 83573018345606) (lf 35738154893344) (lf 139104127639757) (lf 12482986042)) (node (lf 35736342732825) (lf 14027432139) (lf 136355885498580) (lf 35736342732825)) (node (lf 1071953480082866342) (lf 47834259308566) (lf 3309867) (lf 1071953480082866342))) (node (node (lf 147339658756109) (lf 1531963) (lf 62129454243913) (lf 10469720092)) (node (lf 7969714099905612644488) (lf 11953940565911115726914) (lf 62129454063665) (lf 136352327729216)) (node (lf 1315106070263595042) (lf 7583965261) (lf 136905574121688) (lf 1315106070263595042)) (node (lf 132504104607889) (lf 1117012018828214424) (lf 3342667) (lf 132504104607889))) (node (node (lf 3422740499) (lf 102816283967642) (lf 1117024664621465800) (lf 16107044899)) (node (lf 102814874558603) (lf 7047028807) (lf 64329148424243) (lf 16912449622)) (node (lf 1368201) (lf 63227757748243) (lf 139104597410012) (lf 1368201)) (node (lf 133053390700723) (lf 12839352759550854397980) (lf 3342701) (lf 133053390700723))) (node (node (lf 10182981059645284720658) (lf 95507501207548606221221916) (lf 1071986469458493610) (lf 16912859260)) (node (lf 121506572181645) (lf 6107537483) (lf 68727597867123) (lf 133056342933606)) (node (lf 129205167022219) (lf 14832804051) (lf 3244301) (lf 129205167022219)) (node (lf 30790016974886) (lf 14564335777) (lf 1179715) (lf 30790016974886)))) (node (node (node (lf 10268778631) (lf 66524816023577) (lf 57731273482311) (lf 128653061865496)) (node (lf 1253401) (lf 106115288670369) (lf 138554573168844) (lf 131953878499386)) (node (lf 106113677893777) (lf 14832771277) (lf 66528306077785) (lf 106113677893777)) (node (lf 1450033) (lf 66526426882121) (lf 3309875) (lf 1450033))) (node (node (lf 112160656171146) (lf 32989308665898) (lf 13282196222757368004680) (lf 131951865233436)) (node (lf 7969822190145161560200) (lf 14228750536) (lf 62129386946608) (lf 15704342595)) (node (lf 12282355879) (lf 132505178579089) (lf 2072701) (lf 12282355879)) (node (lf 63225878454323) (lf 50033349713947) (lf 3318163) (lf 63225878454323))) (node (node (lf 5570453523) (lf 35738222026781) (lf 58830516477995) (lf 12215238710)) (node (lf 102264984453258) (lf 14027399367) (lf 63228495937586) (lf 16107044954)) (node (lf 1908913) (lf 133604958691475) (lf 1139544861982818492) (lf 1908913)) (node (lf 4094074931) (lf 16980353229) (lf 3309941) (lf 4094074931))) (node (node (lf 116558434312338) (lf 139100906021021) (lf 68727060930667) (lf 12214517814)) (node (lf 8117414157133615939724) (lf 129206375243915) (lf 68727329415221) (lf 133056611369066)) (node (lf 3288703019) (lf 14564368533) (lf 3178789) (lf 3288703019)) (node (lf 101717107957927) (lf 122060287901856) (lf 15436218470) (lf 101717107957927))))) (node (node (node (node (lf 1204359) (lf 828762948696850582) (lf 106994141352965631956762658) (lf 16912613500)) (node (lf 5838675991) (lf 138551351550108) (lf 68727060930637) (lf 131953610063926)) (node (lf 270359) (lf 6241755211) (lf 112434676557187076642734132) (lf 138554572243056)) (node (lf 7315267629) (lf 48934106587207) (lf 3326245) (lf 7315267629))) (node (node (lf 10403029131) (lf 12416639129) (lf 1071984270166999238) (lf 10469269532)) (node (lf 3246879176145877778452) (lf 106115221553312) (lf 16040943791) (lf 12885606464)) (node (lf 12953329817) (lf 15906480269) (lf 66528238960696) (lf 12953329817)) (node (lf 16174686383) (lf 16711885013) (lf 3350935) (lf 16174686383))) (node (node (lf 936845489248239752) (lf 103916399648923) (lf 136904835915977) (lf 12214255651)) (node (lf 50031738724379) (lf 12027736550504451858498) (lf 1085498367919587504) (lf 737366)) (node (lf 15503515783) (lf 1080978823225868432) (lf 68727262249020) (lf 15503515783)) (node (lf 92487031301390908245950482) (lf 1810525) (lf 3178857) (lf 92487031301390908245950482))) (node (node (lf 10403111059) (lf 68723570860061) (lf 131407546245347) (lf 1425498)) (node (lf 103914654638235) (lf 15638077641) (lf 134156727894226) (lf 15704342629)) (node (lf 1400875) (lf 6241820755) (lf 3195139) (lf 1400875)) (node (lf 4094074901) (lf 14967087313) (lf 10201727000) (lf 4094074901)))) (node (node (node (lf 11208302727) (lf 35737953558581) (lf 16242229475) (lf 100065759117336)) (node (lf 5838921751) (lf 35738221944865) (lf 110016824881924623227781164) (lf 105565599039546)) (node (lf 2214830105) (lf 7315628109) (lf 139104933028053) (lf 2214830105)) (node (lf 131403519221931) (lf 48384350765126) (lf 3326247) (lf 131403519221931))) (node (node (lf 13624369291) (lf 16711688377) (lf 1071983720075411622) (lf 105563585773596)) (node (lf 119307280490633) (lf 680003) (lf 62129722695761) (lf 128655746220096)) (node (lf 417827) (lf 614471) (lf 136905641238713) (lf 417827)) (node (lf 12953460881) (lf 14564270233) (lf 3293509) (lf 12953460881))) (node (node (lf 1204243) (lf 103366643826858) (lf 16712081641) (lf 737315)) (node (lf 50031738707987) (lf 1646665) (lf 1990771) (lf 16107044950)) (node (lf 127005875298439) (lf 63228026200147) (lf 139104664527037) (lf 127005875298439)) (node (lf 133602945163411) (lf 68725718605853) (lf 3342697) (lf 133602945163411))) (node (node (lf 14161240211) (lf 68723839311901) (lf 131407411962027) (lf 16107552880)) (node (lf 103914386186381) (lf 15638012041) (lf 1099011914909499570) (lf 16912449637)) (node (lf 102816082649227) (lf 7852499029) (lf 3293443) (lf 102816082649227)) (node (lf 31339772796967) (lf 14966988961) (lf 12214992950) (lf 31339772796967)))) (node (node (node (lf 891803995751907463) (lf 66524279136281) (lf 893029) (lf 10201284632)) (node (lf 100065759912082) (lf 35738154827808) (lf 139104396091597) (lf 12483076154)) (node (lf 88521223381137) (lf 14832738507) (lf 138554908754132) (lf 88521223381137)) (node (lf 130853696299178) (lf 1777753) (lf 3211569) (lf 130853696299178))) (node (node (lf 86321394720907) (lf 33539064487979) (lf 66527500755017) (lf 10469810204)) (node (lf 7969822190145161576596) (lf 1679561) (lf 62129655578704) (lf 138551351017536)) (node (lf 1368103) (lf 7583965257) (lf 136905574121656) (lf 1368103)) (node (lf 1466419) (lf 51133398278219) (lf 3342675) (lf 1466419))) (node (node (lf 5570224147) (lf 1548349) (lf 1925227) (lf 16241279011)) (node (lf 85772310036618) (lf 5973352521) (lf 63779392733266) (lf 827482)) (node (lf 1908903) (lf 63228026183699) (lf 139104597409980) (lf 1908903)) (node (lf 133053122240658) (lf 12839492372788570325020) (lf 3285391) (lf 133053122240658))) (node (node (lf 10182981059645553156114) (lf 95509714816837451367415836) (lf 1062978719843958954) (lf 102266795671606)) (node (lf 121508719730829) (lf 7181279307) (lf 66528306159701) (lf 136354877866086)) (node (lf 102266259726474) (lf 16443416787) (lf 3227925) (lf 102266259726474)) (node (lf 30790016974870) (lf 122060556402896) (lf 1179734) (lf 30790016974870)))) (node (node (node (lf 10268844169) (lf 11511056563710617616408) (lf 57181517660230) (lf 131951596797976)) (node (lf 31338296188951) (lf 869298094524989600) (lf 16175194347) (lf 133053390143546)) (node (lf 10805813393) (lf 15906513101) (lf 66528306077753) (lf 10805813393)) (node (lf 62126769446957) (lf 48934106505241) (lf 3178809) (lf 62126769446957))) (node (node (lf 114908697043081) (lf 32989308665882) (lf 13282196226605860028488) (lf 133051376877596)) (node (lf 1269787) (lf 1630279) (lf 132507057856689) (lf 16107044931)) (node (lf 11745419399) (lf 16174948553) (lf 68727329366109) (lf 11745419399)) (node (lf 32439284424723) (lf 50583642456138) (lf 3162467) (lf 32439284424723))) (node (node (lf 10134659219) (lf 68723839311931) (lf 59380809351242) (lf 12483674170)) (node (lf 1286173) (lf 14564270279) (lf 134706483716307) (lf 16241279066)) (node (lf 1515657) (lf 14228807826) (lf 1958111) (lf 1515657)) (node (lf 3557187605) (lf 14832738461) (lf 3342709) (lf 3557187605))) (node (node (lf 116558702747794) (lf 139101174472861) (lf 62129722712141) (lf 12214550582)) (node (lf 8117414155484147122316) (lf 13691871370) (lf 68727597867093) (lf 136355146301546)) (node (lf 4094009387) (lf 16443482325) (lf 3195173) (lf 4094009387)) (node (lf 101717107957911) (lf 120960776274080) (lf 15704653930) (lf 101717107957911))))) (node (node (node (node (lf 1204363) (lf 101167352037526) (lf 106994141370980030466244642) (lf 85772107743256)) (node (lf 47832447000599) (lf 1581121) (lf 68727060930605) (lf 133053121708086)) (node (lf 221207) (lf 7315497035) (lf 139104933028083) (lf 136355683172466)) (node (lf 7315365933) (lf 48934106587159) (lf 3162407) (lf 7315365933))) (node (node (lf 11476770955) (lf 16711622839) (lf 1071984270166999206) (lf 11678220316)) (node (lf 84122774184073) (lf 869298094524989600) (lf 16040911023) (lf 12885639232)) (node (lf 12953329809) (lf 8707854109071898132620) (lf 66528238829624) (lf 12953329809)) (node (lf 106114751783057) (lf 14564368537) (lf 3178821) (lf 106114751783057))) (node (node (lf 936845490254913676) (lf 103916399583387) (lf 16712016103) (lf 12482723875)) (node (lf 3959644179) (lf 15436677319) (lf 1085498367919390896) (lf 827478)) (node (lf 100617059360903) (lf 1728595) (lf 68727262117948) (lf 100617059360903)) (node (lf 92487031319405306755432466) (lf 68725718605909) (lf 3228009) (lf 92487031319405306755432466))) (node (node (lf 12013723795) (lf 35738221977629) (lf 130307900334283) (lf 1425509)) (node (lf 121506840682651) (lf 14027399305) (lf 134156727894194) (lf 16107044965)) (node (lf 58827831877675) (lf 7852433491) (lf 3227907) (lf 58827831877675)) (node (lf 7852236853) (lf 14967087265) (lf 10470162460) (lf 7852236853)))) (node (node (node (lf 11208417415) (lf 66524279136309) (lf 16242262243) (lf 102264782405656)) (node (lf 100615582834835) (lf 35737953509409) (lf 139104396091627) (lf 12482797626)) (node (lf 4362346525) (lf 7315496973) (lf 1135043461982863572) (lf 4362346525)) (node (lf 131403384971431) (lf 48384350765078) (lf 3162411) (lf 131403384971431))) (node (node (lf 13624500363) (lf 136902151184537) (lf 1908841) (lf 10469531676)) (node (lf 119309428007061) (lf 811075) (lf 62129722695729) (lf 131954281152576)) (node (lf 811043) (lf 5369315398) (lf 136905641107641) (lf 811043)) (node (lf 16174817457) (lf 16711884953) (lf 3342661) (lf 16174817457))) (node (node (lf 1812111379) (lf 103366643826842) (lf 16175145161) (lf 15435874339)) (node (lf 10404369013426366930962) (lf 5436416071) (lf 64329148555347) (lf 16241279062)) (node (lf 1450151) (lf 63228026216531) (lf 139104664395965) (lf 1450151)) (node (lf 133603213598867) (lf 68725718556701) (lf 3178861) (lf 133603213598867))) (node (node (lf 14161436819) (lf 68723570810909) (lf 1071986469458690250) (lf 16241770610)) (node (lf 121506572230797) (lf 8560262142083443769480) (lf 133605831098546) (lf 128658296356966)) (node (lf 129205167055019) (lf 7852433429) (lf 3326211) (lf 129205167055019)) (node (lf 31339772796951) (lf 14832836817) (lf 12483428410) (lf 31339772796951)))) (node (node (node (lf 84122371432583) (lf 35737953542169) (lf 958565) (lf 10201374744)) (node (lf 100065759912070) (lf 35737886392352) (lf 131957302051020) (lf 126456320278586)) (node (lf 106113677893785) (lf 15906480331) (lf 138555110105300) (lf 106113677893785)) (node (lf 130853696299174) (lf 66526426882133) (lf 3162419) (lf 130853696299174))) (node (node (lf 112710479126669) (lf 33539064487963) (lf 66528037642313) (lf 126454307012636)) (node (lf 7969822186296669536392) (lf 1745097) (lf 62129655578672) (lf 704579)) (node (lf 161631833481250) (lf 16174948557) (lf 136905573990584) (lf 161631833481250)) (node (lf 32439284441139) (lf 51133398278171) (lf 3178845) (lf 32439284441139))) (node (node (lf 3422773267) (lf 35738222026805) (lf 59930565173291) (lf 16643981347)) (node (lf 102265051635858) (lf 7047094345) (lf 63779392733234) (lf 15435874394)) (node (lf 1515697) (lf 102158438002440724053245970) (lf 139104597278908) (lf 1515697)) (node (lf 133053390676114) (lf 16980353237) (lf 3178869) (lf 133053390676114))) (node (node (lf 86321931657363) (lf 106115557187741) (lf 1071985919098699946) (lf 105565330604086)) (node (lf 8117288054694580748428) (lf 7181393995) (lf 66528306159669) (lf 138553901154406)) (node (lf 128654538793098) (lf 14832836821) (lf 3277077) (lf 128654538793098)) (node (lf 30790016876566) (lf 122060556402848) (lf 1179738) (lf 30790016876566)))) (node (node (node (lf 110511187435657) (lf 11511308765289750364184) (lf 57181517660198) (lf 133051108442136)) (node (lf 48930482233367) (lf 106115490054320) (lf 16175194343) (lf 136351925076026)) (node (lf 12953329821) (lf 14027432077) (lf 66528305946681) (lf 12953329821)) (node (lf 167133284016172) (lf 66526426882073) (lf 3211577) (lf 167133284016172))) (node (node (lf 114910844559501) (lf 32989308600346) (lf 136905372803303) (lf 136349911810076)) (node (lf 1946378259) (lf 5839069255) (lf 132507057660081) (lf 16241279043)) (node (lf 15503581351) (lf 14027399313) (lf 68727329366077) (lf 15503581351)) (node (lf 63225878470707) (lf 50583642456090) (lf 3260771) (lf 63225878470707))) (node (node (lf 10403094675) (lf 33539064504349) (lf 59380809351210) (lf 12886327360)) (node (lf 51131384602653) (lf 15638012103) (lf 134706483716275) (lf 16643981402)) (node (lf 1908921) (lf 16242073746) (lf 1949918) (lf 1908921)) (node (lf 7852171315) (lf 16980353181) (lf 3252619) (lf 7852171315))) (node (node (lf 1237015) (lf 105565801365660) (lf 62129722712109) (lf 12214640694)) (node (lf 8117414157133615890572) (lf 15705137290) (lf 68727597867061) (lf 138554169589866)) (node (lf 3020251149) (lf 14832803989) (lf 3227941) (lf 3020251149)) (node (lf 100617327796375) (lf 1859683) (lf 16107307120) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a386c4150915 0xaea387c129025e 0x32c084471185c6 0x1c5605e824e8e27) (w 0x19a238bc4090849 0x10c429147198862 0x1b5c06586968e37 0x16b42dd85828e3b)) (q (w 0x80a38fc2b30266 0x1c8e104872182a2 0x1c42392c20b0405 0x177c2e847278626) (w 0x122e099848b0afe 0x81a394c16f0331 0x942395c091028e 0x96c31d472d817a))) (q (q (w 0x1cc615e838c8e5f 0x1cce149825b0c65 0x165a39ac1cf0011 0x4cc0e2857b0bc2) (w 0x165e12e8290838b 0x130a38ac2550e29 0x177c2ba4737891e 0x177c2d445758ae6)) (q (w 0xf4e1e982b30b72 0x1a8239cc149084d 0x1a3239dc6b504ee 0x1cee39d827d04f6) (w 0x2c239ec27b049d 0x6bc152473f844a 0x1d0e19e83fa8e83 0x1d1606880d30011)))) (q (q (q (w 0xaea3a3c2830541 0x35a3a4c3db07ae 0x1b4206bc0d9000e 0x366352867b0426) (w 0x15f23a5c1490411 0x1d36099859f0bc6 0x16623a7c2290405 0x15ae2c081c70ad6)) (q (w 0x16123a8c5a70565 0x6622b8c1330ae2 0x141c29b458582da 0x1d560aa85388ea7) (w 0x9323abc279049d 0x64a3acc24f0056 0x5bc239475b82de 0x1d7e28384e68ebb))) (q (q (w 0x65a3b0c40908e1 0x141c29947638292 0x1b3421f86c88ecb 0x4fc221842a8ecf) (w 0x1dae0ad85388ed3 0x1db60a484a70855 0x1b5a3b7c1490331 0x19023b8c6f3069e)) (q (w 0xa523b9c25d04b6 0x96c31b477584da 0x96c34e47778d2e 0xd3c35847798c7a) (w 0x9b4339477b8d4e 0x10c4210477d8c4e 0x1bac3a6821e8eff 0x16162ae8584843f))))) (q (q (q (q (w 0x65a3a6c16d0329 0x1e0e09d87818342 0x1e1604781c90405 0x1e1e17182e90991) (w 0x1e260168473081d 0x65a3c5c31d0935 0x9c020478d8336 0x1e4623c84c48f1f)) (q (w 0x1324262831d0931 0x1e562f085608f27 0x1e5e09980010af6 0x1e6637e82130d59) (w 0x15862b185610001 0x18822b1c4f309b1 0x197a3cdc2110426 0x151a3cec65b0426))) (q (q (w 0xffc237479f89e6 0xac01684768f43 0x1e9610982968f47 0x6523d3c48f08e1) (w 0x9542ab47a982de 0x123c2a947ab89e2 0x1ebe1bc85128f5b 0x6523d8c4f10aad)) (q (w 0x6fc11e47b3829e 0x1ede110829e8f6b 0x125a3dcc1ad0081 0x68c0cb44bf897e) (w 0x1ef623c84c28f77 0x12e23dfc42f0839 0x11ec2a447c18336 0x1f1610a86b28f87)))) (q (q (q (w 0x14923e3c2650c59 0x56c26347c98862 0xde415d47cb8986 0x1f3e1d582ba8f9b) (w 0x149a3e8c5150a65 0x100435647d3873e 0x57c29b47d58d56 0x55c3b547d78a66)) (q (w 0x1f6e0b881988fb3 0x169a3eec19b0549 0x169e15980010f2a 0x1e5625384a50815) (w 0x1f7e0db81bd0f2d 0xf823f0c54f0a2d 0xa823f1c27904ee 0xaea3f2c2a302ae))) (q (q (w 0x72c10447e7867a 0xfec18d83f68fd3 0xad415c83b30fd7 0x1fbe24b85528fdb) (w 0xfda3f8c20b0401 0x94a393c3f90e4e 0xb8c1fb47f38396 0xde42a947f587f2)) (q (w 0x1b1406286308fef 0x8601082ba8ff3 0x13923fdc2dd0591 0x15ac09947fd86fa) (w 0x1d8625187608ad7 0xdbc18781890e3d 0x38c2a385490432 0x4220c4c29301c2)))))) (q (q (q (q (q (w 0x72c277430f810a 0x200627985268fff 0x622401c2f30b4d 0x2016087826d0186) (w 0x201e17282db0855 0xc3a404c40909c9 0x9b4149480b8182 0xfdc08e8344901b)) (q (w 0x203e15c82b707ea 0x148a408c3210931 0x1172409c42f09e2 0x10fc264481588f6) (w 0x45c15048178aba 0x1c9e2ae87269033 0x22c40dc3490b4d 0x206a40ec391071a))) (q (q (w 0x4dc211481b86a2 0x15b42dd858b103f 0x22c16188218002 0x1074219881b0726) (w 0xaea411c2f30586 0x1322412c3ad074e 0xa5c294819b085e 0xe943e748278436)) (q (w 0x1f9e19b87e68f9f 0x20a617b80c30781 0x422415c1570a71 0x1ecc0cc482d8182) (w 0x13242a6849a8f67 0x15740e8814f04a2 0x109c27284ef0286 0xadc16f82db06ba)))) (q (q (q (w 0x10242ae84710592 0x20c60aa842c905f 0x10242ae8833884a 0x11dc17d802d105e) (w 0xbee00384090aba 0xbec277817303a1 0xe4217dc0070812 0x198c161882f873e)) (q (w 0x182c17d86690106 0x93c32e48358cb6 0x20e609185ea906f 0x42241dc01d0bd5) (w 0x189c061883d821e 0x2cc11580790cbe 0xe9c41d88390172 0x196c0038099011a))) (q (q (w 0x20d63318665106a 0x182a41dc20b03e9 0xb0c1c883a9010e 0x1f5c1ca8663107f) (w 0x2106334865b0a12 0xbec42088350ce1 0x20d6046810885f7 0x200c19783090781)) (q (w 0xe6c1a888419036 0x1fca421c3910726 0x110c213484582e6 0x142c24d8143108f) (w 0x157415c840909ca 0x212e0d682a49093 0xae428487cf0fad 0x162c203881e909b))))) (q (q (q (q (w 0x42b685bb0b82 0x199406581090116 0x133433386430cc2 0x198c161865d08aa) (w 0x32c0828842903f 0x2134338881f0cca 0x1984422865d0586 0x7ac1b086670c86)) (q (w 0xbec42486690cc6 0x80c0928092903f 0x126c0d78221054a 0x13a4126850b050a) (w 0x210e15c87450396 0x4dc2b685bb0b15 0x22c410484f8002 0x1994421865d0e26))) (q (q (w 0x7ac00386430cc2 0x1574015847707fe 0x212433486630586 0x21461a185ea9043) (w 0x19b41ca885387fa 0x107408284310722 0x42c42180d707b2 0xb0c42686711042)) (q (w 0x207c015847707fe 0x19a4003855d0cc6 0x189a17dc2fb1092 0x15141e6825501fa) (w 0xdf4339881f8a86 0x1394278850b0702 0xa401684670cca 0xe4217dc47905f6)))) (q (q (q (w 0x208604384678586 0x1f5c3348395107d 0x142427286630812 0x13bc2348252907f) (w 0xe6c42048438e6a 0x23406583910726 0x210c32e82c30cca 0xd8433386430cc2)) (q (w 0x19a43388009009a 0xf2c40d48418cc6 0xe441c9839b0a86 0x19cc1618665011a) (w 0x1ac27484f10a16 0x198433486631082 0x2423c86670c86 0x20fe41f867105f6))) (q (q (w 0x13bc23b873502e9 0x20bc30548418aba 0x734038807f011e 0x194391482f8012) (w 0x19c433182c3105e 0x73427485090702 0x1024334883f0cb6 0xbf417d80091082)) (q (w 0x189a17dc2fb0572 0x894103482f84f6 0x2062420c141107f 0x16bc159481984ee) (w 0x210e04683908b5f 0x1fc04288410c15 0x24442048498722 0x21241cf860b1083))))))) (q (q (q (q (q (q (w 0xff41ec803a9093 0x17ac09180170086 0x182c401832f0662 0xe541cd839f06a2) (w 0x196c04683910726 0x198c16186651092 0x190c330884d0ce2 0xc1b082b90cce)) (q (w 0x211a424c66905f6 0x142c423c49b028a 0x212415c840909ca 0x107217dc55d05f6) (w 0x215633688498862 0x157a42bc33107e9 0x1cd2232c4e508ca 0x127424d485982e6))) (q (q (w 0xbec2af850b0572 0xd1217dc2fb08ca 0x12741fa83f70246 0x217609183fa90b7) (w 0x217e0e8800702e9 0x7d2430c83907ed 0x182a431c087042a 0x99411e486190c2)) (q (w 0x219e0af82a490cb 0x2182434c1250541 0xa7a430c395073e 0x44103486b835e) (w 0x89c29c486d8026 0x21c6042839090df 0xebc16188738c16 0x145c1fa8663072a)))) (q (q (q (w 0xc8418e866908ca 0x119617d82bb0926 0x150c08483b70725 0x210c1ca83fd0216) (w 0x32c1204875811a 0x196c0e5865d10ef 0x11dc278816510ea 0x21ca43cc1b509ca)) (q (w 0x1f5c43dc395075e 0x21f4424867090fb 0x19b443c83ff09be 0x4d421148798cd2) (w 0x196c28b82270402 0x13bc27883ff10ea 0x198c161887909d2 0xc5c23c84650aba))) (q (q (w 0x124c339831d0642 0xbec15d84910cd2 0x216442f44658cca 0x109421380130286) (w 0x13bc23b8517088e 0x119420484a309ca 0xbec15d83170926 0x11961ba87d685f7)) (q (w 0xfd242cc49d0abd 0x198a42fc321063a 0x119243cc347071a 0x182a232c2bb0f9e) (w 0x17ac10d887d8246 0xe3243fc65f0a52 0x216c30582c3073e 0x220e1ff88489103))))) (q (q (q (q (w 0xe543eb84e70ce2 0x18c40f838d09e2 0xd74339806d00de 0xae42498321064a) (w 0x19b417d834708f2 0x19a433182c30cca 0xcc441c83fc903f 0x55c1034885896a)) (q (w 0xe7c442860a910f 0xdcc3388431071a 0x207c15d846506e2 0x19b417d834708f2) (w 0x207e33486630586 0xf0a442c2210401 0xe4c0458803020e 0x19c41c6839b1113))) (q (q (w 0x190c33082c30fae 0xdc41b083470cce 0xaec331866506ea 0x19a417d881f0922) (w 0x222e0348202903f 0x14e2446c4a30abd 0x223e223842702a2 0xaca448c143084d)) (q (w 0x4c16445a98b52 0x22562128893884e 0x32c11f4897885e 0x155c12181d09133) (w 0xbf442384e708ee 0xd7415c837506e6 0xc0028011040e 0x2254164815502be)))) (q (q (q (w 0x1024251883305f6 0x10fc29942fb903e 0x211e2838552903f 0x197a44dc229040d) (w 0x13c409385470efa 0xfd43eb83fb07ba 0x14ec421889d872a 0x17ac19886690586)) (q (w 0xc9c01b8626913f 0x17ac44f83c5079a 0x42c1fd43278662 0x17ac1dd83390212) (w 0x210c1ca808d0726 0x228633482c3065e 0xf34393811d0c4d 0x227c19385eb078a))) (q (q (w 0x157c193c2bb1142 0x199417d865b0cc6 0x19cc1ed88468e4f 0xbec15d8727113f) (w 0x17ac44e881c8e4f 0x190c3308331066a 0x14ec33683010cce 0x21da40ec6690586)) (q (w 0x11d40da865d02ca 0x208c1ff84ef0ffe 0x198440e832f05e2 0xb0c0f586670c86) (w 0x207617d866d0cd2 0xfe443bc11d0bd5 0xce42f5489d8662 0xe54451c3f51143)))))) (q (q (q (q (q (w 0x227419783b5071a 0x20741e283cd0c4e 0x1c9c15d86690586 0xaec44f86650cc6) (w 0x13c42a1472785f6 0x10741ca84ad0fae 0xffc20e481d9086 0xbc4401846f05b2)) (q (w 0x12b443a489d865e 0x101c40e841d078a 0xacc2d685bb0b82 0xd2444e8331066a) (w 0x1f5c278839306a2 0x11540468843072a 0x32c1e0481d8586 0x1ffc178865d10eb))) (q (q (w 0xcba44ec55d08de 0xffc20e84ad1046 0x190c3308543113a 0x227632d82c30cce) (w 0xcc4452c87707f9 0xbc43d08822914f 0xf3431388a7065e 0x1f5c278889d078a)) (q (w 0x1984161881d10f6 0xc0426686670c86 0xbec33686630576 0x1994393855d0cd2) (w 0x1c9e15d82fb113e 0x182a3d0c5ad0565 0xffc272481d8436 0x1c6c20e84f11047)))) (q (q (q (w 0x145c272489d8862 0x86c0898292913f 0x1704203841c8227 0xe5c15985ad0b76) (w 0x1984161889d0736 0x115426686670c86 0x19b433884310602 0xaec39386630cd2)) (q (w 0x1c9e19d84c68b5b 0x1f2a44ec43d0839 0x20bc32e48a9866e 0x17aa417c0cb0186) (w 0xaec17d87cb0676 0x14da19dc5ad093a 0x213419d45ad8752 0x22ae04681f4909b))) (q (q (w 0x19a2456c71b0cd9 0x22b433448af90aa 0x22c624e87ca915b 0x182c218839f0a45) (w 0x216e24e885b0cda 0x197c10d877d0525 0xd1409181270c16 0x42c1fa82b9101e)) (q (w 0x216c2af48b387ee 0x213433882b90cc6 0xdf41bc84f10cd2 0xb0c42a485b8676) (w 0x19c442ac6690cc6 0x213424e84e507fe 0xbf242dc55f10b6 0x11c423788b5805e))))) (q (q (q (q (w 0x22e61eb8552916f 0x21443e548bb8a16 0x19a416188ae917b 0x22dc1ff88bd117f) (w 0x216c331855d0ce2 0x213417d833b0572 0xfe41bb83fa8677 0x216e13b824e909b)) (q (w 0xcba45ec7490aa5 0x90c0ba48c18586 0x22d615c88b49187 0x156444f84471129) (w 0x230c45a82bb062a 0x13bc251846f005e 0xbec19d87610812 0x22d621f84c28677))) (q (q (w 0x215624e83ff10a9 0xe32461c2030cb5 0xe5433188c58586 0x137442a86710fae) (w 0x2156334833b068e 0xdcc1fa8331065d 0x231e2ae833b06e2 0xc4c1fa839510f1)) (q (w 0xcec46382bb062a 0xbc433182c30aba 0x215433482fb08ea 0x1194440867090f3) (w 0xd1c15c837106e6 0x1196334855d0676 0x157417d83270a2d 0x215427384650a76)))) (q (q (q (w 0x1a403787230cb6 0x199419d846506ba 0x218429443278cc6 0x5d439182790f3a) (w 0xd74218800700d2 0x211c1ba84e10ce2 0x19cc3a488bd0ab2 0xbec3318879064e)) (q (w 0x19b42ae86690676 0x49c2f54327893a 0x215606183be88cb 0x84414b48618c4e) (w 0x80c007820090f3 0xbec27188b69103 0x1072271c33b064e 0xb0c444838d05b2))) (q (q (w 0xdd427184e707fe 0x190c33082bb06c2 0x198c19d83470cce 0x1f2271c6650cd2) (w 0xdf43f0488980c2 0x5ae095816a8fc3 0x140a21cc4130871 0xaa41624503882e)) (q (w 0xbe615582f8858b 0x10f221dc4130875 0x105c282443d8826 0x140620b85008a0b) (w 0x70a0e3c12d038d 0x4a409b41c3825a 0x123620a848c826f 0xd62244c4150911)))))))) (q (q (q (q (q (q (q (w 0xab41ab4359855a 0x5a6095816886af 0x101209cc1290271 0x4bc2014405825e) (w 0x101e09784068807 0x87a0e2c12d0389 0xf64407421f8cae 0x200e1558802901f)) (q (w 0x2463c2ad1035 0x15bc000456d8ada 0x15962b280008adf 0x22b3c5670001) (w 0x15ec09940018ad2 0x15ee2be81328ad3 0x4ca2bec57f0265 0x160c099457f8b02))) (q (q (w 0xace2d582b28267 0x161a2c0c5e10b79 0x17842c745838bc2 0x15962f185648b0f) (w 0x171a2bdc5e30af5 0x177c2b3458f8bbe 0x15f62ef857c8acf 0x16fa2d4c5df0b51)) (q (w 0x17542e445ab8baa 0x62ea80008b7b 0xaca2bfc5d50afd 0x16ec2bc42b38baa) (w 0x15b62dd856c8af3 0x16322ddc5bb0f41 0x16942d1458d8b4a 0x15be2d2856e8b47)))) (q (q (q (w 0x100a202c2af0809 0xabc2034403855e 0x10162088404880f 0x101a201c4110805) (w 0xc7425f44078822 0x16960158788897f 0x14cc33888a9115d 0xe3420e8395085e)) (q (w 0xd1c17d84e707fe 0x19a419d84e3064e 0xe6c1cb85ba8b7f 0x196a2e4c38d0b8f) (w 0x41c1c94205840a 0xbc42efc3c30bab 0xbec2df84dd08de 0x1bc3328327068e))) (q (q (w 0xcec27182b906ba 0xc9e33486630586 0x20c226ec06f06b9 0xae41ae80050592) (w 0x11bc017889505fa 0xc9c20487610946 0x2302193c2fb0676 0x31443244e385ee)) (q (w 0x178614485248b7f 0xc3a2f1c4b70a8a 0x46430587898196 0xbdc1e147a18216) (w 0xa4a432c0cb1063 0x137427348a984b6 0x189c10d880c89bb 0x232617b83bc915f))))) (q (q (q (q (w 0x1c7a451c3db1145 0x10d438f48cb85aa 0x233e0158176919b 0x189a468c0690e45) (w 0x5dc12948d38186 0xefa46ac00700da 0x118246bc5470e2a 0x23541ae42398472)) (q (w 0x166e2b6859a91ab 0x1f2a46cc0c31069 0xdcc3fe48db892a 0x139c1ba84ee8ffb) (w 0x197c457860a86eb 0x42c0938123023a 0xff433986710bd6 0xde428585090662))) (q (q (w 0x177c1a384e509c6 0x22be16182f70ffa 0xf7446ec8290c4d 0x182a46fc665078a) (w 0x21409a86711136 0x1084291865b00fe 0xb5416b88430722 0x139427184f1118e)) (q (w 0xaec18085df068e 0x102c3218667115e 0x19a433182c305ee 0x226e193866b0cca) (w 0x157a457c1b30bd5 0x205433688e1893e 0xffc33982f711c7 0xf5c3fe866b0cca)))) (q (q (q (w 0x336066816891cb 0x11e445c88e30ce5 0x238e17b83ff08ba 0x19c444d88e11165) (w 0xde428588b38a12 0x2394335866511c6 0x238e193889b0576 0x19b224cc4990985)) (q (w 0x22ca473c66b102a 0x139428588e506f2 0xc9c15d889b11c6 0x164c06685609167) (w 0x60418685bb0ea2 0x118c1de83c3057e 0x1984333832f08ba 0x22e2066c2f70c86))) (q (q (w 0x3242b648e3892e 0xf0c475c5c111d3 0x190c33080cd080a 0x106433584cd05ee) (w 0xfd4198866306c2 0xd1c1b8866511ca 0xc9c44d82bb1166 0x239601380f69167)) (q (w 0x20ca476c26b0ae1 0xffc19788ef857a 0x142440f48f191ce 0x23ce15f85a6903f) (w 0x23761e283d911b9 0x189c47ac3cd1051 0x226c46e88f1114e 0x199417b855d0576)))))) (q (q (q (q (q (w 0x23c6193866b1166 0x182c47bc39f104d 0x189c08f81190cbe 0x21441fe810b11ea) (w 0x23c440f867111ba 0x198c2ae82bb1136 0xc9c33588b30cca 0x11741a38822903f)) (q (w 0x22e441784790786 0x19cc3a4850b0aae 0x199417b82bb103e 0xf0240fc3270cd6) (w 0x32c11e86730a82 0x72c23c865d1172 0x6d4431865b08ba 0x13a4305867107fe))) (q (q (w 0xe9c3e7837909ca 0x199417b881f06e2 0xc9c33582bb0cc6 0x208e4538626903f) (w 0xff244bc3ff112d 0x189c2f58339023a 0x19ac40f88df11ea 0x53410348b3864e)) (q (w 0x23762b785c29173 0xce446fc11d07f1 0x189c2f588f187ba 0x152247cc66b11ea) (w 0x7d410582a104aa 0x6d40e5865b010e 0xc9c47c881e91f7 0x1cc61a3873091f3)))) (q (q (q (w 0x20cc1a382bd0bbd 0x14ec47383ff113e 0x23f633582f70cc6 0x14c444a83ff11cd) (w 0x21ec19584b88a63 0xfac29882a50336 0x19ac336847b05ee 0x207c15c855d11fa)) (q (w 0x198c45983271136 0x23ac187453191f2 0x190c33088e7080a 0x197c088866b05ee) (w 0x23f41d7860b0a62 0x133447c855d0cc6 0x207c15c889b0832 0x16d2298c8b3064e))) (q (q (w 0x8ac150487b8ade 0x23f61a384e891d7 0x32c11e83c3036a 0x95413b865d0a2e) (w 0x205a47fc3b311d6 0xbdc1f588ff115e 0x14ec45988f50c4e 0x23e440f83370572)) (q (w 0xc9c335889b0a62 0x10bc09a842a902f 0x210c29481f7057a 0x1e7632d879d011a) (w 0xe44457c2bf118d 0x145c27448f9871e 0x23560e588d511ff 0xf0c0da834711fd))))) (q (q (q (q (w 0x1974065825d047a 0x14ec338879d11aa 0x117246ac65f0cc6 0x130c44a847907fe) (w 0xbdc40b88d5087e 0xe54298849f066e 0x207c15c889b1166 0xfe2298c3270cd6)) (q (w 0x228c1d988a11072 0x19cc40f83db0572 0x20bc08448178a62 0xebc305810b010a) (w 0x155c18e83f507f2 0x198c40b8507108e 0x207c298867307b6 0x228e12a8292902f))) (q (q (w 0x764459c1670e3d 0x10dc11e823f06ca 0x148c32e83c10786 0x95413c882f0a4e) (w 0x199c45e855909e2 0xf6c18086430cc2 0x14c4339867105ee 0x2356193866b103e)) (q (w 0x1fec42188410cb5 0x11741ff8833057a 0xe541d988d508f2 0x198c2ae82b91136) (w 0x19ac40b881f05ee 0xc3a46ac66d064e 0x182c31389018186 0x240e0858125023e)))) (q (q (q (w 0x125445e88130985 0x240c1fe839511aa 0x19c4331855d07b6 0x205c29886731142) (w 0x11fc22e4813903e 0x22542dd83ff0266 0x864217843706ca 0x149c29183c10786)) (q (w 0x22f42ac84f1105e 0x226c32186610cce 0xbdc2ae83db0602 0x207c29886730ce2) (w 0x197c193866b102e 0x21043fd447f9026 0x11e422e83ff1066 0xe541d9879d08fe))) (q (q (w 0x198c2ae82b91136 0x205c335867105ee 0x19b44098327103e 0xf0c1c381088f3b) (w 0x198c2ac847f105e 0x1e741fe810b0cda 0x14c433988a107b6 0x207c193866b05ee)) (q (w 0x10bc2e3887e870f 0xffc20288950b82 0xff41c3847908ba 0x133433086670f3a) (w 0xf6c180889b0832 0x228433886630aba 0x19ac17b85310ce6 0x204c40f8817064e))))))) (q (q (q (q (q (q (w 0x205c2ae88a111b6 0xc9e40f85310ce6 0x189c1c3c10d061d 0x444187447f84fa) (w 0x182c23f865f0f3b 0xc7433183fd075e 0x211c2838557105e 0x19cc40f83db064e)) (q (w 0x228c32f447f8a62 0xfac29b820b0532 0x141c2ab847f0216 0x19cc1ed8817064e) (w 0x19b214cc81f0a62 0x1c92193c66b0f86 0x9e42ac447f836a 0x1c9623d84b88a63))) (q (q (w 0xff214cc2990cc9 0x21447c4813824a 0x207e1aa8802902f 0xefa43fc4790a85) (w 0xd3c331489b869e 0x241623c88b691ab 0x2156331834f10a9 0x19941ec8627078a)) (q (w 0x241e14c866f0576 0x199445b84e30cd5 0x242e480860a9213 0x1524486c479098d) (w 0x151a487c7750336 0x134c1df491184ca 0xa8a2dfc5470b7e 0x244e13b80fb007e)))) (q (q (q (w 0x245646b81b509b1 0xefc06589178cba 0xa6433784f3069e 0x246e24d88b69233) (w 0xaf42e4491d881a 0xffc20188330b82 0x157448e841909aa 0xf2c313887707ee)) (q (w 0x19cc2798919079a 0x19c448386610cce 0xa64337834f08aa 0xd14091890a8b93) (w 0x21dc313890b8216 0x246648383f507ee 0x155c313838101f1 0x20be05e882f0186))) (q (q (w 0x156415184790f81 0xe6c1c6491d84f2 0x424045832d1006 0x1f7425c491f8786) (w 0x196c23c82230fbb 0x8f40b281bf08e6 0x182c48e865d047e 0x37c087810d0cbe)) (q (w 0xe6c15f838c923b 0xbcc1ea85b90b52 0xf0c178891f123a 0xff4198882f1136) (w 0xd8432186610cce 0x247a2d4c53b069e 0x16e643b86270186 0x24642ae85a90216))))) (q (q (q (q (w 0xd8432186670b92 0x19b433889070576 0x198c14c866f069e 0x17261ff891a8b53) (w 0x20cc334491989aa 0x177c20082bd123b 0x198c1a782f7019a 0xfdc1fe855d0662)) (q (w 0x19bc48382bb06c2 0x16a414c840f0cd6 0x198c1a785b88b53 0x190c33385a90216) (w 0x19bc33882bb06c2 0x86c40045a98532 0x2486042838e8b73 0x24963058923872a))) (q (q (w 0xaec331834f074e 0x16a62d482990cde 0x155a493c2150a4d 0xafc40149299146) (w 0x172e2dd85ca9257 0x16a62d4890710a5 0x214e26a88970a45 0x19bc331834f1245)) (q (w 0x24a433948978532 0xe9c44b860a9247 0x182a2d4c2bb0b52 0x24a61cf88979072) (w 0x20e4496c9210c15 0x100a41cc34f1252 0x20e433148dd91ba 0x248a41cc2990cde)))) (q (q (q (w 0x16a22dcc21b0b72 0x24722d4c6711072 0x199241cc2bd0586 0xf3448845a98b52) (w 0x121c242871e9223 0x13c41168536923b 0x1e2c45b83ff09aa 0x14e426082a49247)) (q (w 0xff42ae8923045a 0x19bc3318665069e 0xe9448383f70532 0xe4a260c2bb0b52) (w 0xa4c2d78101057e 0x14f429f8571077e 0x12ec25a8185090a 0x14dc299820b085e))) (q (q (w 0x19b448c84f109f6 0xd3c32186610cce 0x197c42889238a76 0x15741b0853b0982) (w 0x198c33283fd0662 0x241c1fb82990cde 0x130615d85a9074a 0x19b421784790969)) (q (w 0x14343d685330aa6 0xff419884c10ce6 0xaec2d483a5120e 0x24a623d84b48983) (w 0x1094417842f0ce6 0x19b415e86690786 0x33442885df0802 0x1304335840f05ee)))))) (q (q (q (q (q (w 0xcc43318665069e 0x19bc1fb83fd0aba 0xe9448383610532 0xd12066c2bb0b52) (w 0x13061fa855f093a 0x474313890b0cc5 0x3342af84c1093a 0xaec1d2890707ea)) (q (w 0x1f5a260c6650b52 0x82c406482f8a1a 0x229c27886270a6e 0x240c32f89231232) (w 0x242e1a786730216 0x189c3be83cd121d 0x240c32f88770ce6 0x15741f686631216))) (q (q (w 0x241c1b0882f0982 0x42c15d85a9074a 0xa643378665019a 0x16a643b86268983) (w 0x198c1a783c30186 0x334260866b05ee 0x33614c866f0cca 0x14da260c50d0fdd)) (q (w 0x241e2a3820b09e2 0x16fa485c25d0529 0x10722dfc3cd018a 0xf74430490f8586) (w 0x19bc1a780cd078a 0xf341df49198532 0x22841fe49238186 0x246606686631232)))) (q (q (q (w 0x19aa468c06f11a1 0xf34430492f9052 0xf241df49318c4e 0x21dc31380c3123e) (w 0x198c48fc34f0793 0x19bc33886430cce 0x199448c810b0532 0x2f40da824e9233)) (q (w 0x3ec02f807a9267 0x244448b493581fe 0xf7431383c509e6 0x228406648d591aa) (w 0x19bc06688d507f2 0x214c45648a18532 0x130c2178522915b 0x19a246ac4f30922))) (q (q (w 0xbdc2ef82c310a6 0xd3c45688d50cd6 0x22842ae83e90cc6 0x19bc2798395019a) (w 0xe32429c6710532 0x103c1fc855d1072 0xf6c14c8493063a 0x144c2a94839819a)) (q (w 0x198c1a788389143 0xae445082990cde 0x19cc06683db0532 0x24641ca866510a6) (w 0x5660ac80429073 0xef2429c31508dd 0xbc41de48ad868e 0x1024251834708de))))) (q (q (q (q (w 0x50c41f49178676 0x1fde1bb87f6907f 0x11ec2a149379142 0x12262e884889273) (w 0x131249dc2b5116d 0x4ca49ec4c705ca 0xb14197493f84d6 0x1c5e2518716858b)) (q (w 0x128c204893b122d 0x24ee204889e922f 0x128c4a0c40908dd 0x14a40f185029287) (w 0xc1419749458a46 0x1cc438b49478612 0xadc22084991276 0x2512398c49f056a))) (q (q (w 0x160421285d7085e 0x175e1ff8669080a 0x15443dc87b06b1 0x148a4a4c38d0722) (w 0x46c15144398872 0x6d40f788c29297 0x230e105807f09b2 0xcba4a6c5c10805)) (q (w 0xc6402142f985f2 0x1cde24e8736929f 0x2546186830508b9 0xe3a2c7c58f0ba1) (w 0x15c42e645d19186 0x254e19180429187 0xcee49d82b70675 0x250417d82b50935)))) (q (q (q (w 0xb7c21342fb8946 0x9e41284955885a 0x25660ea825292af 0x256e17182e90e6d) (w 0x5cc4aec0d304a1 0x24641ca88d492bf 0x334338849d066e 0x25863f383f891ab)) (q (w 0x24b61ca83ad1259 0x13641e181c11005 0xb3406583bf078e 0x21dc32186671072) (w 0x19cc27989110c4e 0x19c43318665069e 0x1f0415149118cde 0x2446488865c8f83))) (q (q (w 0xeb412e881d0525 0x42c23283f50cbe 0xadc33889610fce 0x259643b83fa92c7) (w 0x11044aa814f0991 0x21c24b3c49d0812 0x23ac1fe860b072a 0x974313865f0f42)) (q (w 0x21ca438c25504ca 0x622439c395075a 0x1194313865f079a 0x21c41fe810b0f42) (w 0x19c432186610cce 0x231a0c4c0cb0cc6 0xf041df887185e6 0x21cc0c483c511d7))))))))) (q (q (q (q (q (q (q (q (w 0x32c4b386690586 0x198c33986430cce 0x1f9c33282cd0cba 0x6264888299056e) (w 0x1cc44b4c40b113d 0x1e841a383fb072a 0x258c1e283e11192 0xad432e86630ce6)) (q (w 0xa6415b87e70cca 0x1e860c4866b1222 0xf0c4b1c347113d 0x126422080cb0816) (w 0x19ac17b87a10aba 0xad432e87e70312 0x19944888299056e 0xcec17888ac8313))) (q (q (w 0xbcc2e347a185f6 0x227c1a3838d077a 0xb0c1ff84070b82 0x11543d08669117e) (w 0x198c33886610cce 0x244414c82b7099a 0xf02456c1890cca 0xc9c17b847b0472)) (q (w 0x197433988ad0cd6 0x8e60c4866d0cca 0xcec17e800706b9 0x115420388bf05f6) (w 0xad426686630ce2 0x16ec2e08189056e 0xf2c3308667078e 0xb3433286730472)))) (q (q (q (w 0x258a11cc9110532 0x20541e182fb87fe 0x8e433580cb05ee 0xadc33281890cda) (w 0x19cc32e89110532 0x8e646a866e8313 0x66c2a284790995 0x189c32f87750512)) (q (w 0x149c08c8125085e 0x42c1ca83b30a46 0x19c4279896107ea 0xcee06683370572) (w 0xf14332834f1191 0x198c11c866b0676 0x16e430542398cde 0x240c1ca83ad0cbe))) (q (q (w 0x19c44b083f50216 0x245219dc33d056e 0xf1419d45b9878a 0x19ac332834f1192) (w 0x8e415b850f10b2 0x8e633786630ce6 0xcee41c83eb1231 0x198c1a788771261)) (q (w 0x143c2dc83fc8a1f 0xd3c19d833d125a 0x19bc27982390cca 0x62433186730ce2) (w 0x16e61a3838c8473 0x19a420582c3113e 0xadc33183950e62 0xa4c43b877c8e63))))) (q (q (q (q (w 0xeb432f860b0436 0x25841fa810b1206 0xcf415b86630ce2 0x1cc44b248ad8532) (w 0x199442c88ad07c2 0xa6419e82b7056a 0xf3440247318472 0x182c08c8627100b)) (q (w 0x42c481865f11ee 0x22b632186610cce 0xd1c46ac1cb11fd 0x198c421838d0cb6) (w 0xef4064880291ef 0x21fc26148ff877e 0xffc20e842f0a36 0xe5c47f8347113e))) (q (q (w 0x22b41fe83c511ee 0x199c33482c310e6 0x198c33986710c86 0xcf416682b70312) (w 0x19942ae82390532 0x259c24c487f8e62 0x1cc42ae887f0882 0x8e414c82b5067a)) (q (w 0x199428788388473 0x2002398c66f0ce6 0x174627983950ba2 0x143c3fa83c511ad) (w 0x19941a784d9036a 0x13cc0c486630e62 0x143e33886730cde 0xe541d6881d1001)))) (q (q (q (w 0x207619f85ea8e63 0x197c10d880d0b51 0x182c232810b0ce2 0x20741fa45a9875a) (w 0xa6433987f50b52 0x1df408945a98a1e 0x233c12741138c4e 0x95447d877d849a)) (q (w 0x19b4335832708f6 0x11ec12a87c09073 0xc9e336866b064e 0x197c2f5811310f9) (w 0x239c2c084048227 0x19ac13582f70ad2 0x19a448e87a10a92 0x149c21884ff09fa))) (q (q (w 0xeb4305821b0a52 0x190c3308667072a 0x133433686730ce2 0xfea3e0c299059a) (w 0xa6432f87c1103a 0x21fe38b866890fb 0x14a430584311072 0xe541d682dd05d2)) (q (w 0x1c6241cc2990cda 0x1e2c19384bb122e 0x82c41c83fb0662 0x9dc15182a10336) (w 0x198c339867110fa 0xf1411c866d0312 0xad415b85a907c2 0x21dc332850f0532)))))) (q (q (q (q (q (w 0xadc15a85a907c2 0xa62193c50f0532 0x13f448e450f903a 0x15242a385a989fe) (w 0x232417d88148e33 0x172445f42fb85ee 0x172617d866b0f42 0xff2089c8770225)) (q (w 0x19cc398881d903a 0xf2c40b47318cbe 0xe541d687c10c16 0x1cc4337850f07fa) (w 0x19cc33886430cce 0x199419d82390cc6 0x2452398c65f064e 0x19ba3e0c4f3069e))) (q (q (w 0x1cc41e287c10b92 0x62433186730ce2 0x19942ae82390cda 0xc9c19d82b7056a) (w 0x109448486688b93 0xcc417282db0f16 0x13542e883ff07fa 0x199433984f3069e)) (q (w 0x200c40a45d1856a 0xd241a8866b07fe 0x19a41c78717084a 0x21cc30582c3010a) (w 0xe541d682dd05d2 0x207416686430cce 0x19cc33885d10cde 0x157411c866d0cc6)))) (q (q (q (w 0x174619386650676 0x10c41ff8905096d 0x19ac3d08669117e 0xa8c337819b05f6) (w 0x17441e287e30f82 0x198c33986710b92 0x157411c866d0312 0xcec15b82b50cca)) (q (w 0x240c0894189864e 0x198c33886650312 0x62624d846e8227 0x8e619984850969) (w 0x126217dc85107e9 0xc9e15a849f0882 0x33418e82b91141 0x1d0a2e4c7f507f2))) (q (q (w 0x215433245d192b6 0x17241e283df0c4e 0x19922e4c66f0226 0x190c3338663123e) (w 0x172408586710cde 0xf141ef88608b93 0x44c19d892d103a 0x17243328663069e)) (q (w 0x42c1e4433b8cde 0x198c332834f0676 0x19c432186670cde 0xf142e8892e8677) (w 0x1fd433283df0c4e 0xf26089833b0532 0x160417985cf0e19 0x22fc1618407065e))))) (q (q (q (q (w 0x1334089853b0ce2 0x61433186690676 0x19a421884b50976 0xb6c414866b0e2e) (w 0x19c41fd833105ca 0x19941ef8627078a 0x44c19d82990fea 0x4da2e4c3c90cda)) (q (w 0x10842e182150b1a 0x10c416184070a52 0x115438b8669117e 0x19b419d84cd0ce2) (w 0x198c305892f0b1b 0xe541d682dd05d2 0xf7c31383c50b92 0xcec14c87f50cca))) (q (q (w 0x8021e4c3c90226 0x30c47545c98396 0x17461e283df0c4e 0x198c16686430cce) (w 0x1172386c2990cca 0xb0c23c82f70bae 0x21cc261866b0692 0xb74174895b125a)) (q (w 0x19c438683fd072a 0x198c2ae84cd0a76 0xa6419e83c90cca 0x231a19ec1130676) (w 0x200c335845d08fa 0xd44161858d0bae 0x24b4439860b0692 0xe541d682dd05d2)))) (q (q (q (w 0x14ec33886430cce 0xa6416684cd0226 0x1994331855d0676 0xcf61e4833d0cda) (w 0x143c19e85d107f9 0xb3408986430cce 0x1994331833b0532 0x2ec02e807c8227)) (q (w 0x1eac149405d8172 0xe1c44b433b8a4e 0x21dc31386650186 0x1772089c6630226) (w 0x82c149433d8ae2 0x11bc190849a870f 0x163627885348793 0x17462be859102d5))) (q (q (w 0x22522ebc1d70411 0xaea16ec42505ba 0xa921d4c3b10752 0xdf43e843b1845e) (w 0xddc18d87108ce3 0xadc22587d08e1b 0x1cc624884c28e23 0xa4a3d0c4450fa1)) (q (w 0x1ac0ea47c184ba 0x103240ec24d04a2 0xb943e848398946 0x12c42a44851856e) (w 0x49c32f826d0eea 0x5a2258c10b0bd6 0x1efa2c3c5690b0e 0x82242ac2c30802))))))) (q (q (q (q (q (q (w 0xffc44748618392 0x21ba439c4f109aa 0x20ac2624877888e 0x20ae247849d089a) (w 0x33415c844d0fa1 0x33243ec1130e22 0x15ba44bc2b70572 0x16ec15f839300a6)) (q (w 0x213a456c5c10b86 0xe4c210805303e2 0x136445684030586 0x229c25a853d09aa) (w 0xf141e383cd0c4e 0xd3c32186610cce 0x12c4313484f8472 0xc7425a83fd114e))) (q (q (w 0x23fa258c4790642 0xd3c3218667066a 0x12ec0ce8796915b 0x14dc116865f115a) (w 0x13c427c84fb00ae 0x11bc1ff84d509b6 0xefc32186610cce 0x128c1a783bd05e2)) (q (w 0x213c3d080cd0962 0x19b444b87d1085e 0x1154089867310fa 0x1752258c66f0cca) (w 0xefc25886690586 0x1f44336842f109e 0x225c089845510fa 0x1994337834f0ce6)))) (q (q (q (w 0x21cc2a944b18cc6 0x128c06687490926 0x11144398532819b 0x12c408984a3019a) (w 0x336332866f069e 0x12c630580870cb5 0x13640da81f10409 0x4d403f84f10a5a)) (q (w 0x10bc210834f0fae 0x89c11884b083e3 0xb0c1c981f10a72 0x19941a780cd0cd2) (w 0x33633181130cde 0x208a0f8c7e70e6d 0x150a102c3c5079a 0x12d410288c9099e))) (q (q (w 0x199417b866f11ce 0x334335866d08f6 0x44c3e8842f087e 0x198a102c673112e) (w 0x10bc3e844b18586 0x19a420084b1083a 0x334335866f040a 0x234a102c8970226)) (q (w 0x111c08944cf914e 0x95411b88368bab 0x42c481865f0526 0xaf4212855d07ee) (w 0x2f40da84cf065e 0x23241e184d9078a 0x82c29984f1069e 0xbdc2ea866f0a72))))) (q (q (q (q (w 0x334207866b0cca 0x1232267c6630226 0x12b40c0889d0b1e 0x117423182d70616) (w 0x1004258832f083a 0x81429d84cf0cd2 0x199c066866b05ee 0x19bc33281130a32)) (q (w 0x8161a6881e819b 0x1fea1a6c10b0085 0xd3c46244ad8022 0x133e3f387308963) (w 0x198c1a783af1249 0x199433780cd0226 0x163e1c38202819b 0x22e22eac0830211))) (q (q (w 0x72c12746618122 0x16e62dc84e48e63 0x21fa3d0c31b098d 0x132240fc2bd0586) (w 0x20de24e882382ae 0xffc26ec4dd09c9 0x225c33182c3083a 0x213e2228669085e)) (q (w 0x21ce08980cd0532 0xfec1fa811d07c1 0xffc33588b70aba 0x150c20e847908f6) (w 0x225c2f586630586 0x10bc33983ab056a 0xa64222866905ca 0x21cc2788113019a)))) (q (q (q (w 0xe4c08383be90e7 0x19ac331881f118e 0x19942a1848508f6 0x19cc16686430cce) (w 0xeac439853309e2 0x190e08980cd0532 0x72c32d808303e9 0x97432e824f036a)) (q (w 0x3c4305865f0a8e 0x33408c80e7023e 0x11e414d84ca81cf 0x189c40685430cbe) (w 0xbec3a1810b01ce 0x82c41b84990aba 0x112c299853909e2 0x225c321866d0fce))) (q (q (w 0x33414c83ab056a 0x2292073c6730226 0x19941e686270a1e 0xeac07383c50ce6) (w 0x39e08980cd0532 0x39c283884f0a65 0x44c06682990756 0x39e13285be819b)) (q (w 0x3c60cf857b0b29 0x2282089c4c10575 0x15c20cfc2bb0926 0x134c0fa429b833a) (w 0x112e08d82a085f7 0x13062dd85db0a01 0xaea19ec33d0a01 0x143e247895b0fee)))))) (q (q (q (q (q (w 0xa9a2cac08d0e25 0x73c12942a784aa 0x182e2cc81c28b7f 0x22822edc5bb0bb5) (w 0x14e2313c2b9092a 0x125a321c4470462 0xd3c1c7465b8572 0x199e1a7838c8cbb)) (q (w 0x93a335c4310975 0x1d240cf46738e6a 0xfe41d58748833f 0x124c2a947f787f6) (w 0x130c2958552903f 0xdf428a4837892a 0x1f9c411484f8a6e 0x208e29985390a1a))) (q (q (w 0xe2439c3790a29 0x102441943198632 0x3c034800890fb 0x225e10d868890ff) (w 0x65244ec40908ed 0x229e11f88a582ca 0xa4a456c4371239 0x151a45cc21904d2)) (q (w 0x22fe134829303c6 0x233e1ee83d90575 0x85c14948d387ea 0x96c14a48d784ae) (w 0xde41b884e491cf 0x23ee0d5819491ef 0x23da47fc16f04a1 0x16c0e249038812)))) (q (q (q (w 0x24260bc8198920b 0xbf2488c1ab032d 0x245623b8471062e 0xa922edc5db1289) (w 0x24660d689178456 0x3fa48fc1cf049d 0x2502492c0fb00be 0xba415d492d8936)) (q (w 0x1024251890305ba 0x24be09f81929207 0x1f5a338c6710a65 0x19c00449318a2a) (w 0x256e0e884ee9283 0x25624b1c4830a89 0x12840ca496582da 0x25ae0a4820692cf))) (q (q (w 0x13624b6c1b10091 0x10bc25b496f837e 0x6fc0f949718a72 0x25d62a7851492e7) (w 0x8ea4bbc0110859 0x14da130c1b704c2 0x100426b497986fa 0x25f628384dc92f7)) (q (w 0x25fe28387d711ee 0xc5e238831708ed 0x18ea4c0c08d071d 0x13724c1c69b0182) (w 0x11c24c2c7d711ee 0x8ea4c3c3170936 0x15b42c9498984ba 0x69c358498b82d2))))) (q (q (q (q (w 0x51c0cc498d8c02 0x15541be8512931f 0x24410449918ab2 0xdd428b4993828e) (w 0x12940ca499589ce 0x26662508192932f 0x2ca4cdc4a1032d 0x2554164499d872a)) (q (w 0x2686204842c933f 0x268e35582c30d49 0x13a24d2c409084d 0x5440c949a780da) (w 0x5440cb49a982ae 0x6424d6c1571357 0x139a4d7c15702a2 0x1f9c26449b18f2a))) (q (q (w 0x26d624784c49367 0x26de2b885c30809 0x24524dcc2f7065d 0x128c2154915894a) (w 0x26f627986dc9377 0x26fe1fb87eb07c1 0xea4e0c4010d01 0x270e0208049063e)) (q (w 0x65a4e2c321092d 0x5bc48a49c7827a 0x1ca62528728922b 0x1ca24e4c16f08ed) (w 0x13c447e49cb801e 0xad415b83e091fb 0x273e11682a4939b 0x155a4d3c9a7123d)))) (q (q (q (w 0x65a4e2c555138a 0x90c4d7414b8296 0x68c09e819093a3 0xce419f82ba827b) (w 0x2756007819693a7 0x55429a49d78aba 0x14541bc875493b3 0xc24465451593b2)) (q (w 0x150c25a818303c2 0x12da465c4b70a8a 0x137c20649db8862 0x277e00f80b293bb) (w 0xc9a4f0c279053d 0x15624f1c2b70fce 0x8b44f049e58e92 0x27a63f383f493cf))) (q (q (w 0x27ae4f4855d1365 0xf0241bc8370f9d 0x111c21349ed85ee 0xb24002835c93df) (w 0xbf400182c893e3 0x27d61cf892693e7 0x11408d80270075 0x11615a82e10092)) (q (w 0x183a170c4010845 0x18324fbc69f073e 0xa924fcc689073e 0x27f60d089fb8442) (w 0x1386270806f03ad 0x27fe15b82b90689 0x1dba500c2f70dfd 0x129c2af476f894e)))))))) (q (q (q (q (q (q (q (w 0x80403381d69407 0x125c2ad4a05840e 0x157a503c2b907ae 0x5c40ca4a09894a) (w 0x283619280389417 0x3e407f8559004a 0xad44128742941f 0x28460aa81968e87)) (q (w 0x11343c94a1382b6 0x175608685d4942b 0x250250bc13f0815 0x2866127825102da) (w 0xc624bac37d12e9 0x12943ae40298052 0x1d7624f88b48633 0x1da2090c1211231))) (q (q (w 0x129c4974769893e 0x24be24e89b4916b 0x282a480c10d1201 0x105c26049b5894a) (w 0x262e095898a8983 0x2472267c49d099d 0x104c456491d882a 0x16a620a85a8915b)) (q (w 0x25a466c4131199 0x269a04ac095000a 0x128c4964097839e 0x25960038964925b) (w 0x21f2489c11b1225 0x51c2eb487d8946 0x1c5c2048892934f 0x282e200841e9127)))) (q (q (q (w 0x65a50dc4a10abd 0x5e40ca4a1d8276 0x287e161842082f3 0x1bda510c31305f9) (w 0x1b42774a238586 0x15ec2cf821c944b 0x1bdc218870a8b3f 0x28a63fe84dc944f)) (q (w 0x11c4237802f02e9 0x5d62c48136805f 0x155a21dc8c30875 0x10c438348c387be) (w 0x10c437e4a2b8de6 0x267c2164a2d8dde 0x28be27986d2933f 0xbdc2314a318d9e))) (q (q (w 0x130c19284989467 0x130e25087a88933 0x12844d54a358352 0x28e6032824e946f) (w 0x1eda51dc48f0a61 0x72c4ca47b7835e 0xfce1f984ca947b 0x17244ca81430815)) (q (w 0xd3c26a4a3f8396 0x290e13881329483 0x1c02522c1a10545 0x169a523c70509e6) (w 0x62c14f4a4988fa 0x5f60be85868317 0x1a222d0c57f0b41 0x68414f4a4b89e6))))) (q (q (q (q (w 0x21432e4a4d845a 0x27e64fc867a949f 0x1a0a498c37d1261 0x294623c847b0632) (w 0x15ba4cbc16f132d 0x128447d4a53817e 0x11cc41c847491f7 0x20e60e5824c88eb)) (q (w 0x80a52ac06504a5 0x295e0e585c9001e 0x197252cc147032d 0x196c2894a5b873e) (w 0x14e232dc9c51322 0x64252ec2e505c6 0x1941014a5f82b6 0x5d2125c1c90496))) (q (q (w 0x52410041758af6 0x298e121829e94c3 0x151a532c143133d 0x151247ec3bf11fa) (w 0xb0c4a44a67921a 0x14d443985389293 0x22b41cd852290e7 0x4941524a69923a)) (q (w 0x7d2536c22b14d7 0x4ec1034a6f837e 0x18ca539c22514e3 0x141c29a4a758182) (w 0x172e2e5843c94ef 0x29d253cc4010dad 0x15341f94a758196 0x11344e785350a72)))) (q (q (q (w 0xfce116886b035e 0x64a3d3c49d0f4d 0x20c309486b82ca 0x9401c4a7b811a) (w 0x5e253ec0ff01f2 0x30c31541798006 0x183c042869094ff 0x1834042867a9503)) (q (w 0x2340fb4a8394f6 0x2a1e06085d4950b 0x1eca544c14f0331 0xaf400a4a8b82de) (w 0x8440888292951b 0x2a460b5823a951f 0x2a4e20b81e30265 0x18624b7c34f12dd))) (q (q (w 0x69c1514a958222 0x13a254cc127152f 0xde41d94a9b8396 0x1e542368176953b) (w 0x1b4c461863088db 0x23b2461c25d04b6 0x59423048ed84d2 0xa6c2ee4a9f832a)) (q (w 0x2346468835c9543 0x2a860f18aa10a01 0x26da551c4cd1409 0xa4a4dbc4f309fe) (w 0x284c2134aa581b2 0x83e1078570954f 0x1512554c0d10011 0x12da28ec4b70a3a)))))) (q (q (q (q (q (w 0xaea555c5250a7e 0x5243944aad92aa 0x2ac617b86c4955f 0x2ace2188137083d) (w 0x12d255ac0cb0d89 0x16a438c85af0612 0x13fc27e82d10536 0x97442485250a52)) (q (w 0x271c0044ab78862 0xbb617680489573 0x14da55dc8990d89 0x4fc4f74abd875e) (w 0x2afe252840913df 0x2aea244c57d0911 0x2b060b286a504ba 0x131a561c47b08bd))) (q (q (w 0x2b043484ac58686 0x2b1e27885449583 0x1d84204847909ce 0x233420f4ac984ba) (w 0x4d40db83cb078e 0x32c4cc823d11fa 0x2aec362819b02f6 0x1adc27383ff0b2e)) (q (w 0x2b2436486d10c96 0x10bc3c8499984ba 0x165c0cd85250a8a 0x129412e899909e2) (w 0x2adc2cb47918da2 0x261c1ff84090d92 0x1b4406c87910d9a 0x19ec32586c70d6e)))) (q (q (q (w 0x1e4625286a50a76 0x2a3c30983af0fad 0x66c533499984ba 0x13c428487e70b2e) (w 0x299e252825d1332 0xebc55bc44d0a71 0x299c10582110c26 0x274c1d783fc94cf)) (q (w 0x17d4309810b078a 0x142454782930a8e 0x266612e899909e2 0x164420f81ed1521) (w 0x121c238857d07fe 0x83412e854508f2 0x14dc29c84f1085e 0x82c1088613075e))) (q (q (w 0x1b2453386cd1332 0x1b2c252864b0d8e 0x11e456389848afb 0x1e442be87610812) (w 0x1b2c352825d0cf6 0x16460cd81948afb 0x4040fa47918b2e 0x299e1498999847a)) (q (w 0x1b3c0df86a504ba 0xffc26b4a918cf6 0x13c42a2847908e2 0x84430983af0a6e) (w 0x974548820b01b2 0x1b3c0df86cb0d4a 0x1b2c252857d0cf6 0x2a461e283fc8afb))))) (q (q (q (q (w 0xfec1fb83d913a5 0x2b1e47888251577 0x13bc362834710c9 0x1e42564c4550816) (w 0x2b1c3184791894e 0x11ec2a24acb8bea 0x14e42788767159b 0x84430983af0a6e)) (q (w 0x10643c8820b01b2 0x1a9412e867b1592 0x2ad411e457d8afa 0x1b3c0df825d0ecf) (w 0x2b042be867b0d4a 0x43c565457d8d22 0x1e4608886130216 0x22560c0cb0479))) (q (q (w 0xdd41ae4ac98056 0x27545644acb89de 0xf02564c065032a 0x29b2567c54908b2) (w 0x1c4c54185f5034e 0x45c48b4ad18d8a 0x2b4e0d385f4922f 0x15f256ac13f032d)) (q (w 0x64a568c69115a2 0x47c4e74ad7826a 0xa8c48b828295b3 0x2b760d0891695b7) (w 0x2b6a56fc1350321 0x1e544ca4adb8a76 0x6840858ada95c3 0x65a56dcad10afa)))) (q (q (q (w 0x2b640a8853b15c2 0x2b6c309810d0c62 0x42c2be81a1054a 0x30411e4ad995a2) (w 0x245c570c63115b7 0x245e15182550d22 0x245c571ca8303e9 0x82c56c86cf037e)) (q (w 0x2b4408581a1054a 0x15f62be86910cf6 0x1d9a48bc9d307f5 0x1a9412e857d036a) (w 0x69c4a54ad18d22 0x2b6655a81089297 0x2b443488add1506 0x4941418a4495bb))) (q (q (w 0x2b4429d8ad91506 0x1d9a56cc69115ba 0x2b640858a4504aa 0x2b442be81b50d22) (w 0x24be221892e8afb 0x17d2522c1150be9 0x211c5524ad18346 0x2b66352857d0da6)) (q (w 0x2a941188a1114ed 0x95456c854d1362 0x1a94568857d0da6 0x2b662be86d307be) (w 0x2e405d80770131 0x1e1c011817915bb 0x125424782bb135a 0x12842ab85590a16))))))) (q (q (q (q (q (w 0xf7c0bcc57d0da6 0x1b22572c57d0da6 0x2552573c4a70f92 0x1f24364813f0812) (w 0xff2574c4930576 0x125c18e8527072a 0x141c368850b15d2 0x155c366855909e2)) (q (w 0x364573857d0da6 0x155c27885070da2 0x2b9e366857d0da6 0x2b4456c8ae507be) (w 0x29162be86d3148a 0x1eb256cc0c1114d 0x102c1d4848f0f42 0x141c3af843f0a6e))) (q (q (w 0xa4c10580d914ee 0x15f436986a50942 0x1b4406c87c88f43 0x26c43af86c909e2) (w 0x1b3456c8795094e 0x18c412d8ad10f42 0x15f43698691148a 0x84414947a18d4a)) (q (w 0x291633d86130f5b 0x7d250bca17032d 0x291456cc109046e 0x184c541867b0422) (w 0x1a4435287a1148b 0x2b96249840a8f43 0x1b32574c2950d49 0x66c5744aeb834a)))) (q (q (q (w 0xd9e1b3850495d3 0x1582576c5830ad1 0x1b143898aef8112 0x192c36386b70ad2) (w 0x1a9433d825904ae 0x11342624ae995d2 0x2bce0bd879695e3 0x8f410680c70476)) (q (w 0x1b1c35b829514ce 0x1a9436781bf0c96 0x90257ac6910cf6 0x1b2257bc0cb114a) (w 0x2be6200855f094e 0x129457bcaf70d89 0x2bda57dcaf90d96 0x13c426b8afb0aba))) (q (q (w 0x19ec36781bf0aae 0x1a442be86d304aa 0x1e843488ae915ea 0x1a4406c8a6695d3) (w 0x299e0da86a50cf6 0xea4272844715c9 0x8c43eb806f14ee 0x299c283884703a2)) (q (w 0x15f457486d315ea 0x3f408a8a0c8753 0x1c035806101f2 0x156426f84e112b6) (w 0x96c31881d30aae 0x1a4457483a904aa 0x3f6352857d0da6 0x6d40df87a10d9d))))) (q (q (q (q (w 0x1a921d4c67b0d22 0x3f634880fd148a 0x2b82270c19b0529 0xf7c31847a187be) (w 0x1a943d0825b141b 0x1b4c34883a901fa 0x157445340fd8afa 0x68c3c886c50196)) (q (w 0x1a9407e86910bea 0x1e864e983fc8753 0x2af4522c3af0a1a 0x2b9a533c20b01b2) (w 0xea412a81a302f2 0x17d4087863107be 0x42c35281110c26 0x5e62be86d301fa))) (q (q (w 0x9040b28ad712e5 0x5e436781bf15a2 0xf7c36280cb14ce 0x184c2fa86310aba) (w 0x42c088810f0f22 0x1b4c33d869101fa 0x285a07ec6a50afa 0x12940cb41798aba)) (q (w 0x25841d283f68753 0xfe41d389d294cf 0x141c2ab4ad787ee 0x2b9656980fc95c3) (w 0x1a42573c4a11359 0x2a1c3484ae9914e 0x29b4309827d0c62 0x3f4572857d0da6)))) (q (q (q (w 0x175433d457d8cf6 0x18c406081250c26 0x2b942be82a3023e 0x17d207ec69101fa) (w 0x198a2bec2a3024e 0xb4c21e40fd81fa 0xaea21ec41f0846 0x2b9626387870642)) (q (w 0x15a457ac0c70ac1 0xfec1ee87ce95ef 0x16042014afb87f2 0x135c1b384da95fb) (w 0x2bfe204897e86cf 0x4cc20184f709ad 0x1ff40894b018b82 0x742089c2b70572))) (w 0x12742634b0380de 0x2ab2583c48f160b 0x2ab625184090a16 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(16,116561923940489),(20,13624279181),(23,8781713157805590397102),(34,62871559107400788855840913),(46,65289816507427531120648328),(74,12215058583),(75,1099011912359174291),(102,174),(107,12483526811),(108,1116998272918667321),(115,563013181447299101),(120,4132521061064267628578),(126,12483739734),(137,76473745663680669208559829),(144,12953264273),(153,1819509228529090594),(155,19730448423),(156,19730841639),(158,96218677125255),(165,1071983716719779975),(172,936846040010727564),(180,163831125213227),(181,163834346438699),(186,3689592037712043761698),(188,1053967122341167279),(190,3689623566208507142178),(196,76171182144862937689981130),(197,7121289990348647784615),(207,9335169527061300281544),(225,11289668611578937106450),(226,34458075451054643992690706),(227,11289920815357093109778),(248,1139543212648366292),(258,34760307072608531540148258),(263,123617129618052973334986786),(271,74957828291419568188260376),(284,68727060889677),(293,6936818046012461760659),(304,562982392705753130),(332,16309092526),(333,123616834470152191827386402),(339,869295894964731965),(345,14794739153262386675778),(354,12027736550504988753992),(366,1071984270166999257),(368,517972787932479526),(374,8597119597583875178641),(380,12175328519692197920838),(381,4317056072838673784854),(391,47830903504921),(395,1071985919098724522),(396,1062978718233223343),(403,9298244509318174605513),(413,76472675203001665288863776),(414,297140974715023048830643175458),(422,936828446482432033),(427,12470512451469814947858),(428,12470512453668838203410),(435,112434676557185976996626482),(442,133605831123122),(451,101709188136992),(468,129204428857510),(472,1121502421899804825),(484,76171182144862937690120394),(489,247616118703174372530829410332),(505,139104932995265),(513,194620672491619),(514,194621209362531),(515,194621209395299),(540,108807788399861599707005000),(541,297137347494842340577020051490),(542,13282196226605725794342),(549,869298094524833937),(562,12953436321),(563,56630755123222),(566,131406874632330),(570,1090000867967975594),(575,100615380738099),(580,277331515939669825596508438562),(581,307042076882518952194087419938),(582,13429788193594314162220),(588,76171219038350535755956365),(598,14564253847),(600,517970588104065111),(607,130307833077937),(608,297140974714950986839901093940),(609,1085496715363352751),(615,1085496718383546573),(622,134156727894228),(624,97311141625888),(625,481941791085092944),(640,13724918087124272185396),(641,13724936101522781667380),(642,13724936103172250435636),(647,1139543212648243404),(650,1135044011536875687),(654,37783396483989134968823856),(664,1139540462862344379),(688,213859441066002),(689,563016481592983602),(690,216058464321554),(691,218257487577106),(692,1747451634491162658),(693,282280554242613596177798807570),(694,222655534088210),(695,224854557343762),(696,1842027226665943074),(698,2269453),(700,3318043),(701,1769969632628015138),(702,106115489988694),(703,1805998429646979106),(704,3187043),(705,3186983),(706,1004405532986228875),(707,3689610052110553276450),(710,136904768422005),(711,6752310054179102490656),(712,130853629149233),(714,409875398806396960),(715,562985691509096496),(717,168779464327186),(719,247607352773361936419642425368),(720,1427696060947857442),(721,3350845),(722,8929296118144344219787),(723,30226244885683271100547090),(724,309521584144435491191459954722),(725,3285347),(726,1121530461929537689),(727,15052993570294320398402),(732,9003105606930432450630),(733,14942313105852063088706),(734,3285353),(735,1094477525197996179),(739,122408203798455938494070850),(740,1094477526137757862),(741,297139463225707137219013705794),(744,3911160132179417456674),(746,30238516133913),(747,8929061901822569136274),(749,20605488388510002600252167781001789506),(751,409875400350056518),(752,4464634540573453688881),(753,37783396497502685851615297),(773,14757656497436332810258),(787,9335169527061703000269),(801,136904701575321),(813,9335169527061636006076),(814,517963990832963606),(816,1040432681274515591),(819,517963990832963654),(821,544997684231667760),(824,9298280542513307295960),(825,8965964399367460831366),(902,14832836817),(903,6980165667),(904,9298280542513911234761),(905,50031738748950),(906,102816283074587),(907,1094503917638443206),(908,2535600816101810032318700660949026),(909,544999334170386520),(910,126456320278555),(911,247613398103517356856889933858),(912,100617260687510),(913,12282380438),(914,563012083009585200),(915,8892402629995448893585),(916,129205167055014),(917,828762948495417479),(918,103366643761179),(919,8855139778499468304443),(920,1094478076094898330),(921,5755789510701931233312),(922,1094477525801844870),(923,1139543212648366288),(924,8781695141208057634991),(925,851266649557827642),(926,1139513522008596634),(927,6752228991040782237832),(928,132504104665248),(929,1085489569477165209),(930,102814874558598),(931,9298028310144627245212),(932,16980353224),(933,1040432131183337622),(934,1071959527463968907),(935,1121496924475826326),(936,14315123807345938333762),(937,1139547611231617208),(938,136903694680231),(939,1139516821147631770),(940,103366643826827),(941,8781708627814328426662),(942,1121528814205984976),(943,1139547611231699122),(944,1094504467595583658),(945,1071983717189550255),(946,1139547611231748312),(947,47283027009586),(948,132506654916783),(949,136903694680241),(950,1044962120432017583),(951,127005875364010),(952,1089997560506671187),(953,1134992872366907451),(954,562985690770702365),(955,8486340029205837258813),(956,8929061886975671803965),(957,1089976668779077696),(958,1053945679448522926),(959,544997684231585830),(960,130854837149862),(961,130854837215407),(962,842274297670213779),(963,1085498366644265136),(964,409875398806208537),(965,138554573168849),(966,130853629116465),(967,6494024117452704669832),(968,122051562577953),(969,9298244511517399384240),(970,16040878255),(971,3689646080907572166674),(972,9150639008432972570679),(973,1116976274834137143),(974,47833118097433),(975,563016481593065532),(976,990910679505698961),(977,1071985919098314891),(978,544971292731113504),(979,1139543212648317098),(980,1071985916481241263),(981,139102985822269),(982,292766964819165209),(983,136355885498585),(984,139102986403957),(985,15973343402),(986,517946946456313882),(987,132504104698039),(988,869282698744660104),(989,130853629116561),(990,1085498367650955373),(991,128100017651782),(992,562985691509096480),(993,563012083009683516),(994,9150449786876590481433),(995,7084252354570109820987),(996,544999334170386488),(997,132507124990160),(998,134704738697416),(999,16711885004),(1000,9298280542513307254996),(1001,544999332425170969),(1002,8634112159971199967296),(1003,16712106200),(1004,16711876785),(1005,1071985915675852939),(1006,7121271962751837503568),(1007,30225580726326077036003362),(1008,136355885326525),(1009,8154415755863763951803),(1010,12953551008),(1011,16174973137),(1012,1094477526070509718),(1013,122060287877280),(1014,1117014767137194136),(1015,9335151511563212128460),(1016,100617260679225),(1017,1094477526070542490),(1018,122060556279968),(1019,1139547609822265504),(1020,85767678812187),(1021,14564253830),(1022,133605831188693),(1023,1094498968359362743),(1024,563016481593032760),(1025,30226503176130749723328530),(1026,2535600812172468987102537921609757),(1027,1071983718934585510),(1028,1099011915513651410),(1029,391845605321973785),(1030,562985691307573277),(1031,1080985970856861853),(1032,138554371817693),(1033,990910679237533849),(1034,563012083009732682),(1035,30226503194151745571012633),(1036,869297544769020057),(1037,247615514129579597174357377058),(1038,1089974476467519658),(1039,1139544861915709645),(1040,463919145969704985),(1041,9335174030111373328600),(1042,14564294809),(1043,596759037696210881538232156185),(1044,58830046847005),(1045,1139547611097555160),(1046,32437740740630),(1047,139104932790485),(1048,58829979664410),(1049,130857387704518),(1050,47832447057946),(1051,76473745654672369502593232),(1052,1094478076094898346),(1053,101708516966422),(1054,35736074272790),(1055,127005875183766),(1056,12282175623),(1057,48384350666807),(1058,8966176068551893532811),(1059,1139547611231781084),(1060,544997684231815238),(1061,106115221422225),(1062,122060086575264),(1063,9298280542512569057464),(1064,9298280542512233455817),(1065,8781713157805590683853),(1066,1049401942277414999),(1067,122060556402769),(1068,16175161566),(1069,869297544366366874),(1070,999917878491947153),(1071,130307027828941),(1072,842273746773524627),(1073,544983387359035417),(1074,58829979664443),(1075,128106058088608),(1076,106115490054297),(1077,1071953480082833451),(1078,109413756493959),(1079,136904768684215),(1080,30226503189645946853589026),(1081,1135044011537268920),(1082,50583642390587),(1083,136904701575351),(1084,292764215570333721),(1085,34457706651298202059554834),(1086,133606435250374),(1087,116009685147786),(1088,101167352135815),(1089,1022383643450728518),(1090,106115154460838),(1091,100617193570454),(1092,116560246309013),(1093,950360688727310483),(1094,15772475614),(1095,1121527164602958040),(1096,1071984270166999223),(1097,8966189605742343676104),(1098,1071984270166999240),(1099,9150404751430072582169),(1100,50031806079018),(1101,517964540790104090),(1102,8966189605742276329642),(1103,9298276039463033012434),(1104,9335169527061367455956),(1105,103908211359776),(1106,130853696299051),(1107,8781442908831458222106),(1108,292766415130460189),(1109,47832514355250),(1110,2535600816102142132265419658395682),(1111,30226503189645946920689698),(1112,132506990764240),(1113,17780452892580513814275794922415415330),(1114,127005405601962),(1115,1071986469458690252),(1116,563016478237302816),(1117,139104530301141),(1118,139104597409992),(1119,563000535318700064),(1120,56630687957066),(1121,9002857831983569412155),(1122,56630755123282),(1123,30226503189645946920697890),(1124,58830046847058),(1125,170160459558587824708729868625326983553058),(1126,2454431560583041301546289728946210),(1127,14832697501),(1128,14228807863),(1129,999917878492332189),(1130,76171477315273469722058935),(1131,292766414929133593),(1132,409875398537773085),(1133,1139543212849496269),(1134,3911169165218671771666),(1135,999920077515235473),(1136,16175128798),(1137,9335151511563212071116),(1138,66497229585940075653529739),(1139,292766414593589277),(1140,1824007881293578267),(1141,30226540101150691603791898),(1142,15089999657227778498594),(1143,130857387704391),(1144,122059549286545),(1145,247614305093047990156351782930),(1146,68726658129949),(1147,133605831155925),(1148,30226503194151745571012630),(1149,132502896590993),(1150,73448811145479500027363354),(1151,1058449279075868826),(1152,50033617772569),(1153,1094503917571219660),(1154,34458075581660132765229100),(1155,9187451394952519974969),(1156,8781704123664878059658),(1157,562985691509030944),(1158,1085498366040080493),(1159,57181517660247),(1160,1085498363825406097),(1161,66498631687124958158471313),(1162,1058470169796796554),(1163,999917878760439953),(1164,106113610752145),(1165,9298240007917839073484),(1166,309519165997517732023196090402),(1167,1094478076094660755),(1168,48384350765081),(1169,68725584314397),(1170,8117414157133615882380),(1171,544999332492271641),(1172,563012083009781840),(1173,247615514129584100224161562642),(1174,76171292834334579537576138),(1175,1139543212648358064),(1176,9298280544163245826264),(1177,103366642786331),(1178,66498742345056558871937164),(1179,9335169527061367455961),(1180,563013732679901276),(1181,76171477315286115515269330),(1182,1085498367919333552),(1183,122106119917491674992246818),(1184,98416425255046),(1185,1094504467595583690),(1186,112434676561689027271131220),(1187,6241755206),(1188,282281462117732077247570395170),(1189,869298093920854161),(1190,222108463186019),(1191,7674768884197953249416),(1192,58830449516621),(1193,8154397742012795330696),(1194,1071983720075436198),(1195,1139516821147566234),(1196,8929066404872709161106),(1197,8966135548799832473746),(1198,846779545692643467),(1199,1058449279075721355),(1200,1085489570752659616),(1201,563013732276863021),(1202,8929066404873044705419),(1203,132502963740842),(1204,76171477315285565692346578),(1205,1040432681274695830),(1206,1085481870144184456),(1207,4280162589091381600311),(1208,9187451427389522673712),(1209,517946396499173414),(1210,134706416558269),(1211,8781690634855624401031),(1212,1121517817747382456),(1213,522480785875066930),(1214,1139547611231699156),(1215,139104933011682),(1216,48384350765111),(1217,1080966175620202523),(1218,136905574211810),(1219,9298240007917839073450),(1220,562985691509047338),(1221,297269464196800530),(1222,1089968428347703360),(1223,1071957328373563527),(1224,1139547061408858300),(1225,824256600088977543),(1226,1135043461848514738),(1227,129205167063215),(1228,2213875032013178028065),(1229,132502963740838),(1230,5903647236803349512281),(1231,1071983720075149446),(1232,8966189605742276296870),(1233,126456722677824),(1234,8966189605742343676070),(1235,73146875099735434166681735),(1236,130854300278954),(1237,130854300287151),(1238,15973425327),(1239,12416573610),(1240,1099011915781652655),(1241,1085498367650988208),(1242,129204428857483),(1243,309521584144385946649568313378),(1244,58829979648070),(1245,1058473471284658342),(1246,1089939837421527130),(1247,9298158931028374454428),(1248,8486321992267675230262),(1249,6493974575657780330632),(1250,1139544862251368636),(1251,130853696299143),(1252,8781708649256550097071),(1253,1058448728514551943),(1254,138553297805468),(1255,136902151110816),(1256,851283146326827183),(1257,14228791441),(1258,1071953480082710663),(1259,1004399485672153223),(1260,136905573728423),(1261,544997684567400496),(1262,134705611301043),(1263,65289410570967669760229521),(1264,1139516821147680944),(1265,1135039612953878729),(1266,139104060244156),(1267,1139547607875936432),(1268,1085489570752692436),(1269,8892375599602330140848),(1270,58830046847002),(1271,1121527164602957999),(1272,116562394153159),(1273,112163810771143),(1274,544999332425162777),(1275,9150422813659485626426),(1276,1116992773347287094),(1277,106115154444448),(1278,106115154436256),(1279,131955691233424),(1280,1135035757280059467),(1281,15503966383),(1282,1089973376754573478),(1283,9335151511563212071100),(1284,15772401839),(1285,517972787999858726),(1286,139103052677148),(1287,76472675504782428916056208),(1288,130857521512623),(1289,15973818543),(1290,9298280541963954241712),(1291,1071985369409781935),(1292,6936818041062713122950),(1293,16175055023),(1294,130854166069423),(1295,57181517570086),(1296,14027415690),(1297,1135033558256771143),(1298,1094498966211616915),(1299,9298276032309361516649),(1300,134156727894237),(1301,9150675058121249792105),(1302,9150639029324163661929),(1303,1134973634403524694),(1304,1135040155125456982),(1305,58830449500202),(1306,1085496715766096047),(1307,132503567728815),(1308,846779546229465235),(1309,9335137998014611202235),(1310,9298276039463032807607),(1311,76171477315285562806436023),(1312,522480785270988887),(1313,122106119917489475364864029),(1314,76473745672676868380369041),(1315,9298249016208954138736),(1316,2292182188483658372653995285299218),(1317,9150404784419448447030),(1318,136902151209135),(1319,517963990832963609),(1320,500184299868763656465291255862),(1321,1842008533760188443),(1322,842270998262898835),(1323,1094477526137757831),(1324,1071957328440713351),(1325,4464630029828476837910),(1326,136903225057464),(1327,128104850079910),(1328,1040432681274720431),(1329,7121285486749288890539),(1330,1071983720075288710),(1331,1121528813266370720),(1332,20771641892937597656637687405249724450),(1333,106115221553305),(1334,12953452697),(1335,517946396499173398),(1336,101167352111254),(1337,100617059246230),(1338,10469466139),(1339,1139547611231748280),(1340,1035891143395270746),(1341,10200997911),(1342,66498447197151379519078544),(1343,837755298705260571),(1344,102264782405655),(1345,12215058455),(1346,47832514355238),(1347,32439284244505),(1348,130853763408042),(1349,130857655820463),(1350,747680010643497031),(1351,35738154885145),(1352,118761215754333),(1353,1819518574713471010),(1354,1035911484024561697),(1355,869298093920878737),(1356,106115489980561),(1357,1099011913835569335),(1358,1117027412326547608),(1359,8781442908834679840842),(1360,19940793260981850140194676532354359330),(1361,837770698042949747),(1362,74960485185533728843595808),(1363,1071983720075223206),(1364,842259452384067718),(1365,37783396483986936012668976),(1366,76473598089725330551570598),(1367,1058472918575931567),(1368,7181353035),(1369,10847230513025448165430),(1370,5771845659),(1371,136905372663992),(1372,1071953480082669706),(1373,999917875270754449),(1374,136905573728409),(1375,1121529913650503855),(1376,50031806079026),(1377,563012083009732650),(1378,1085498367919128721),(1379,999887088743817361),(1380,1071953480082743447),(1381,133605830836370),(1382,563013732679901244),(1383,37782879880570133077647386),(1384,11879702614),(1385,106114751782998),(1386,130857387294895),(1387,999920074293977233),(1388,2250768520160596983830),(1389,32989308665885),(1390,534845714274322056791045767302),(1391,96768768688167),(1392,1139547611231649980),(1393,819738698823688242),(1394,72846562277375322411892912),(1395,16174751919),(1396,71937949248595603304710170),(1397,97318524026966),(1398,1328616869145706530),(1399,1751936542622105623),(1400,1121528814340243632),(1401,30225580694797580572573714),(1402,1751936542890541083),(1403,30225580726324427298717723),(1404,8191142561890930810966),(1405,1121518366965891229),(1406,213862125977699),(1407,1139547611231772903),(1408,8194393096125310396387571234340898),(1409,116010960470195),(1410,1085497268340654256),(1411,1139543212648169648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441957,get4 s2441957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156246fc34311bd 0xddc5724b0987be 0x96c5068ae086ef 0x8bc55e4a0d84aa) (w 0x26ec207842895c3 0x2b960b2876e8853 0x136a585c2f710e9 0x4ec5024b0d8802)) (q (w 0x279649e89e4961f 0x2ab2448c15f1121 0xc1c2464aad8926 0x11041a084c89623) (w 0x2c4e20084628683 0x66c36280cb114d 0x1a44369825d1216 0x241258ac6630d4a))) (q (q (w 0x8fc11e816703b2 0x2c5e0cd88a6920b 0xa5258cc44f0575 0x2ba43314b17962e) (w 0x2ad435282950336 0x59447d4ae98d22 0x1b2c17b84610bea 0x276a47dc479091e)) (q (w 0x65a2f0c4310bc2 0x1b2407e814915a2 0x1b1447d86cd0bc2 0x11e446184f10da2) (w 0x96c31883df0ab2 0x95458a86a50d22 0x1a92461c66315d2 0x23ee3488ab5162e)))) (q (q (q (w 0x44e283811309b9 0x283407e8227161d 0x2c54352869111f6 0x163a461c6631186) (w 0x1d9c08481b500fe 0x1b14065825d01fa 0x163e36986a50d22 0xfda3b3c4a10cc5)) (q (w 0x1fc10348fb8f9e 0x2ad619c87ce941b 0x18c4574c4791611 0xa5447384b704aa) (w 0x1b4425386c90862 0x1a943b386cd0cc6 0x2c26348858f1186 0x9543188ae908b9))) (q (q (w 0xbdc57c829511ce 0x129408986cb0d9e 0x1b142ae84a10f2a 0x1a943488b090cc6) (w 0xf0a473c58f1186 0x2acc3fc8401120a 0x15a40918583158e 0xa4c10d82190c26)) (q (w 0x3f40f5864b0d8e 0x239c2fa819d0aba 0x1a9434886c51186 0x14941ef87b08b07) (w 0x95412d82890c62 0x1b2c21882f70b06 0x129c25286cd0d92 0x1b142c788c30942))))) (q (q (q (q (w 0x1a9436888e70d22 0x2b7c20f45838cc6 0x2c4c0b2845d095e 0x1b2c36782f715f2) (w 0x129436681130d92 0x15742508795094e 0x160c331819b0d8a 0x44e2c788c311ce)) (q (w 0x1a922c1c12315ad 0x2bea2c7c1130f22 0x12a3d8c3d90fce 0x198c0d584c902c2) (w 0x18c40858825006e 0xd0c0888613021e 0x1fe608986a50bea 0x6c449e84790a91))) (q (q (w 0xf141ec83dd0576 0x17d41a187f907fa 0x44c085810f0c62 0x1a9434886d304ba) (w 0xff446d88248363 0x17d430983df0686 0x6c408781110c62 0x6c6089810b0d4a)) (q (w 0xdc3fcc1a3008d 0x239e1fe88251187 0x2416348820b0b2d 0x2ec01e8ac901ed) (w 0x68c482893d816a 0x239c1f489d300f2 0x43c31886d30216 0x163c08886130bea)))) (q (q (q (w 0x241633186a50226 0x274c03c82251279 0x66c33188e707d2 0x18c408580fd120a) (w 0x44430985f5021e 0x241635281130b1e 0x1b1c35b87190da1 0x24f6369825d0c96)) (q (w 0x2ec559c0f30085 0x1b34348893d0452 0xb341f283c50362 0xf741ec82bb003e) (w 0x184c48283e30bea 0x163c08786310222 0x3f4089810b0d4a 0x42c47386628363))) (q (q (w 0x184c2fa810f0c62 0x239e35281130222 0x1e4112801d0175 0x184c47383e913a6) (w 0x43c08886310bea 0x42c35280fd0b1e 0x43c318458f8226 0x1a940d8858f07be)) (q (w 0x15743c841b18226 0x44e08986a50362 0x44c42580fd0442 0x18f427986408363) (w 0x212e10982928b1f 0x158a473c2130c51 0x166c0e34905869e 0x166e0b6895c838f)))))) (q (q (q (q (q (w 0x93a49ec93303e9 0x5244cf495d850a 0x15de00085769593 0x2b5e15482ad0725) (w 0x4d4574c1970199 0x71a584c19b15f3 0x9d20e3c12d00ae 0x8342b442758b42)) (q (w 0x5bc14282508b43 0x2c5606185e6850b 0x10aa58dc34f1245 0x225c3064b1d888e) (w 0x1f1430848978f36 0x68c50e479b8f36 0x4ec44381968f8b 0x2c861128202963f))) (q (q (w 0x2c8e30182130bd9 0x2c9631d826d0e09 0x2c9e31d80c30db5 0x2da2e7c5610b9d) (w 0x82c29c4b298046 0x2cb60da823c9657 0x148a597c1431409 0x81a598c4170826)) (q (w 0x19f2599c1350416 0x169a59ac6c5011a 0x50c2e44b378192 0x2cee01b80429673) (w 0x2e4058837b1111 0x93c4af87349113 0x81c006888892bf 0x36a006c0911102)))) (q (q (q (w 0x19d2444c003000a 0xdc07b4b3d8196 0x2d0600f804a967f 0x2c825a1c153040d) (w 0xb5c2604b218396 0x15742048a648983 0x2d1e1618848968b 0x1c9a55bc231156d)) (q (w 0x108a393c55d0922 0x1efc29c44238586 0x239e473863e9693 0x136a5a5c2c30d2d) (w 0x1c7a5a6c1bf069e 0x1c7e32986e70d7a 0x2d3e2728b0309cd 0x2e25a2c8411689))) (q (q (w 0x18b25a1c2251686 0xd2c2d3473b8e76 0x1d7624a875c96a3 0xd3c32e8101077d) (w 0x1a6c3e4869e96a7 0x23c0044b558d2e 0x3525abc2031102 0x1bc206ac24f0eb2)) (q (w 0x32c34f47598586 0x18403d4b598dbe 0x1d06110874096b7 0xba225c27d0895) (w 0x1b825aec49d091e 0x15da5afc6a10196 0x1c022bbc6470d1e 0x1a3e38187051002))))) (q (q (q (q (w 0x14a24ecc50713b1 0x110c3c94b618862 0x2d96061869296c7 0x25ea5b3c5151409) (w 0x2da638086f9148e 0x2dae41687130c65 0x50c5b6c15b084d 0x2dc63e186da96df)) (q (w 0x2272549c1291525 0x129c39c489d8946 0xd0624f83408e73 0x224a5b9c55d163d) (w 0x19c51c48938946 0x28e63ca89a880cf 0x65a3b1c4a70ec5 0xb6c0224b758aba))) (q (q (w 0x10ee209843a808b 0x5f22c3c12b0b0d 0x4bc4db417d8256 0x122620a8488936f) (w 0x1f7a563c115158d 0x2cc42ed47df825a 0x238e28588e28bb7 0x26da171c2e310a1)) (q (w 0x2da43784851882e 0x291c3e949b78e06 0x291e30e87030d9a 0xeca42bc3c510ad) (w 0xd14426c3fb109a 0x27dc3484b318fda 0x14a44008a268d23 0x2dde086863a96d3)))) (q (q (q (w 0x179a5bcc82507f5 0x25825bdc5e5021a 0x1b5a4b0c3f7074e 0x2df61c8865d0586) (w 0x186a5bfc47b13b5 0x3325c0c6cb073e 0x90c0c84b838342 0xa0c066813b0402)) (q (w 0x8845c1829f023e 0x4ec252875a970b 0x2e260e48008970f 0x28aa000c0010c15) (w 0x18625b4c52916d2 0x18fa5c5c6c9073e 0x1b44310869f1016 0x10041c48848971b))) (q (q (w 0xe7c303861f105a 0x2e3e1cf85e48713 0x1b3430e8983061d 0x2e4e25087829723) (w 0x15242a283cd0b1d 0x27ea2c7c545137a 0x27ee5c289bd9706 0x1a3a5c2c4a508e1)) (q (w 0x202c31b468f96d2 0x2da636486970c32 0xa925cac0690125 0x2ddc30e4b978342) (w 0x2846508879296ef 0x232a5ccc165047d 0x43431e48cb923a 0x4ec1004b9b8c3e))))))) (q (q (q (q (q (q (w 0x2e7e13c865a973b 0x3345cf81a1170d 0x63c4424ba193f6 0x2e842af81cb1072) (w 0x27ec13c80cd0f6e 0x1edc58780cc8f6f 0x2e345b08b68910b 0xe242fa49fb9722)) (q (w 0x2da44fd86911702 0x47c0938b91171a 0x1edc442820b0446 0x12943c142238216) (w 0x16e2111c223019a 0x2da438d82c309e2 0x42c5c885f5171a 0x49c092811f0816))) (q (q (w 0x1edc06682231412 0x17d45c78b8c8447 0x47c09281270446 0x3344fe87b70216) (w 0x88c23287408447 0x332111c2231726 0x1fa21c4c2231406 0x13a2232c1cb0e42)) (q (w 0xd402345b986fa 0x1c8639088608e83 0x5b409d89af0b91 0x21865c4824e8f6f) (w 0x2182442c1ff0321 0x20c4353486184f6 0x4bc26d49fb8d5a 0x11e423049fd825a)))) (q (q (q (w 0x1c860e4872096d3 0x1bca586c34f1619 0x2e3632e83910586 0x287246dc8db0575) (w 0x86c3e94b8f834a 0x69409d81929723 0x12845c74b938942 0x1be037888a971f)) (q (w 0x28923d4c19b0f51 0x1004519488b80d6 0x2d461a98b50944b 0x22f25d0c157032d) (w 0xa4245ec2b50926 0x22445974ba39556 0x21ae0cd886a9123 0x10a498c9310fad))) (q (q (w 0x9b43e14b2f8076 0x2e9e21f82dc974b 0x1b4a5d4c47b08c1 0x18c436586cd174a) (w 0x2eb628387d69757 0x13ae1b9837d09d5 0x23725d7c48f116d 0x1e6c33b48dd855e)) (q (w 0x1bfc4f686e09763 0x2dc65b886d89767 0x17da5dac10f0bcd 0x32c1df4bb78e26) (w 0x2eee08e85ee9773 0x3325dec1a90199 0x43c3194bbf8356 0x18b408686109783))))) (q (q (q (q (w 0x2f1608886069787 0x2dc6353825d16e1 0x23f2585cb0b0db5 0x6bc4e74bc7965a) (w 0xc6c19088b09793 0x9940628bc69163 0x2f2e19f83fa978f 0x1dae116876b139d)) (q (w 0x273a5e2c10f1789 0x740254bcd8342 0x2e5e1158b96979f 0x2052585cb0b0df1) (w 0xcfc42e4bd185ee 0x2ec40fa867690bb 0xd060d5834097a7 0x2f2a46dc49d11b5))) (q (q (w 0x1cbc3574bcb824e 0x2f5644b82968e5f 0x1ad25e1cbc51785 0x17525e2c641021e) (w 0x18fc3448bd78186 0x127c5b14bd98c42 0x19ce2cd867296c7 0x5da2dcc3730b71)) (q (w 0xac5544bdb806a 0x2c725eec8390e62 0x19ca58ec4a7027e 0x27ba2cdc59b1552) (w 0x5442154673894e 0x2aa60b6800893df 0x2f7e1b9837d1535 0x6522c8c591052d)))) (q (q (q (w 0x20e25f0c16f0342 0x2ed2398c7310056 0x2f8e08583fb0686 0x18025f2c1ff0331) (w 0x2e840664be7824e 0x2fae0ca80cc97d3 0x3325f6c3430c01 0x20442654bef8942)) (q (w 0xe4a5f9c15717e3 0x1c4c53f4bf58586 0x248c31b4a7f8212 0x2fde1a78a230586) (w 0x10f25fccb150bed 0xcdc3ae4bfb826a 0x66c3b180cc8ebb 0x441644bfd852a))) (q (q (w 0x30061bb83fa97ff 0x18f2601c1ab0c01 0x2c3a602c70904da 0x1c0494c0782ae) (w 0x15643844c098006 0x29402781089817 0x3b43dc404f8102 0x3b607a804a8103)) (q (w 0x1ee61fb8bcb119d 0x19ba077c0ef0085 0x202606c10b152e 0x2060858c0d02ba) (w 0x1c44218a8d0011 0xd401e81d302a2 0x244c1bd837101ee 0x1b3c1ca83f913a6)))))) (q (q (q (q (q (w 0x1ee43e783890d0e 0x19ba038c8f10216 0xbac02481d3834e 0x20403883ef119e) (w 0x1ee43e78389012a 0x2fc2038c8f10216 0xddc17483df093a 0x6cc1a1884d07f2)) (q (w 0x12c07a82a28103 0x77c45687dc85d3 0x1afc0fa85270a52 0x1c2438387010caa) (w 0xd8422583890d0e 0x1f3c1ca833113a6 0xdee478810b0f72 0xfe417581d305d1))) (q (q (w 0x1c410a837b109a 0x1c1c04083890d0e 0x1ee436787cf010a 0x180430f810b11e2) (w 0x68433740719736 0x1c4115810b054a 0x20618e847480e3 0x18f20e9c25d0e31)) (q (w 0x1c4358810f158e 0x2b402542e98c02 0x187a175c03701ee 0x1c435882e90222) (w 0xba62528a8a80e3 0x20941fe437b819a 0x81a1f7c1230713 0x5bc09d820117ca)))) (q (q (q (w 0x157450e444b894a 0x1ee632e86a688eb 0x2e223eec1c914a9 0x244e1038203028e) (w 0x80a52ac4f30d69 0x1d144af4a8b844e 0x2a362ae8be892bf 0x20da411c44d1045)) (q (w 0x157441183e307d2 0xae419b88da9047 0x2c640f84837856a 0x26cc0d280cc83e3) (w 0x30c39d48db889e 0xd3c1e1473b8196 0x236e46d82ba97e3 0x14e4606c1511519))) (q (q (w 0x2ade1d78ab6981f 0x1232608c16f0199 0xc5417e448d8b9e 0x304e0df869a8b9f) (w 0x123260ac1990199 0x1e94301448d82ce 0x2ec644b8bb0982f 0x33260cc3db0c4d)) (q (w 0x28240664c1b9436 0x4741fb4c1d8df2 0x21c45dc4c1f87be 0x274c2f84c2190ea) (w 0x30960df81f89847 0x2252613cb0903ed 0x20ac207443f887e 0x11343b2849f111e))))) (q (q (q (q (w 0x1d961a78392893f 0x1a4a415c0bd0211 0x22da53fcb6b14fe 0x2dd25b5c46f0626) (w 0x10925fdca1b17f6 0xa92614c89505b6 0x23c41f4c2b9356 0x30be09382a4985b)) (q (w 0x30c63a4801f00b9 0x107a46ac35d11a9 0xe7c490441f9612 0x2f1e1e68bc69243) (w 0x1e02553c55d154d 0x6b461747818aba 0xa4c38a879c9867 0x207c3e747158222))) (q (q (w 0x2faa40fc53707c6 0xd3c26c4c358aba 0xf1c59b83c2986f 0x177c46482bf0796) (w 0x15743c14b3785ee 0x105c20884d48f07 0x4ac09784629873 0x30e41548b369877)) (q (w 0xbdc61d834f0bbe 0xf0c1968392966f 0x252e13b894a9873 0x30ee10384ad0a71) (w 0x30f60b781a51169 0x184a61fc0170091 0x9dc318822b021a 0x43c3524c41854a)))) (q (q (q (w 0x7c46783ee9887 0x11e0238049064a 0xa8a0d8c10b0361 0x42c0d881ad1882) (w 0x2092620cc430363 0x2cfa621c3e3167e 0x68c5a04b3f87ba 0x2d0607b88cf07ca)) (q (w 0x3d400f8a190165 0x54405d4c45919e 0xfbc0d1803d032e 0x44c2ae8b41188a) (w 0x1dc59f87911886 0x1a9408886130012 0x42c62086310362 0x55c05d4b418cc6))) (q (q (w 0x233c1f2801f0e82 0x184c0858c4301ee 0x310431880350222 0x31160d886a50f22) (w 0x1e44e981590e81 0x42c5a08035188a 0x4443098c410c62 0xd3201ac1b10d4a)) (q (w 0x1e44e98035002e 0x6c435281110c26 0xfba0accc410c62 0x274c0ac803701e6) (w 0x184c620863100f2 0x5660d886a50222 0x2ec059800f1519 0xd400b81591886)))))))) (q (q (q (q (q (q (q (w 0x42c3c881110c26 0x310431881b10d4a 0x2cc0078be8806b 0x157408583e90176) (w 0x44430980170f22 0x18c401a87450d4a 0x5660d881131882 0x42c0ac8b3b07dd)) (q (w 0x1a940888613002e 0x310431880350e8a 0x3ba0acc1b10226 0x42c0ac80ef87ca) (w 0x44430980170f22 0x18c401a87450d4a 0x5660d881131882 0x1e407489d30085))) (q (q (w 0x444309801702b2 0x44c08580350e8a 0x310431881b10d4a 0x233c4b040358bea) (w 0x24439f40e98e86 0xe1c05841598036 0x1fc08440b1806a 0x1a9400d80b10363)) (q (w 0xd412a827701d6 0x6e0728745017a 0x1e44e98ab307f9 0x303405d40b1822a) (w 0x7408a80b101cb 0xbac0d186628163 0x2c41f183e9104a 0x65c33140b1822a)))) (q (q (q (w 0x2cc07f800f007e 0x4541fe89d300f2 0x3bc00b8ac70aba 0x45400d8745002e) (w 0x2cec412401b958e 0x74058801b07d2 0x6e07e8115158e 0x184a01fc27704a1)) (q (w 0x82c1088539075e 0x280c09f87808163 0x117c0b288b481df 0xd3623d82950336) (w 0xd343698ba114ed 0x111c339813f07fe 0x129c12a80350d96 0x261a39fc0ef0d4a))) (q (q (w 0x1cfc2048aff02de 0x198c25580fd094e 0x1b4c28389c48e7f 0x9ac2c3845e8e83) (w 0x11ec1a6874384d2 0x1b2c1ff8741019a 0x1b1c0668abf0ce6 0x1a942558233006a)) (q (w 0x17d21a6c73f01fa 0xd34116829f035a 0x6b4151434d8e7e 0x1d061e686c48e7f) (w 0x25863e187918c62 0x49c39f825504ee 0xd43d286a50bea 0x9dc3c8473f8d96))))) (q (q (q (q (w 0x1e4455286a48f23 0x1b2c01a82550f86 0x166a3c8c0fd069a 0x33431884a70296) (w 0xd435280d9101a 0x15f40cd834d01fa 0x1b4439f819b0f22 0x1b4c07e867b069a)) (q (w 0x3be07786628afb 0x247c032805f1339 0x13c400e80090a4e 0x5b42fa89c50296) (w 0x1e94066819b094e 0x17e36884ab006a 0x198c2538ad10329 0x19ec01a88a300be))) (q (q (w 0x364352857d01fa 0x247a02fc34d01de 0x5b40a580091056 0xa4c2c8819b04aa) (w 0x364352803517aa 0x3f4253834d01de 0x17d2077ca830cc6 0x17e077805f0246)) (q (w 0x22d2077c06d06b9 0x198c0b7813f16da 0x3f402f84090946 0x1a9406c859080bf) (w 0x5bc4c3897f17c2 0x157425580fd006a 0x1b1417b8a9e8297 0xd36369847b0aba)))) (q (q (q (w 0xa7c2bec1510f01 0x1b2c568834c8e7f 0x15f44f0434d8296 0x27640c9457d81fa) (w 0x1d7c4e282431352 0x13c44e247918a0e 0x10c4149852504aa 0x1a943c886d101b2)) (q (w 0x52c568834d0afa 0x17c36484ab006a 0x1ca20a5c0fd0aba 0x17c0a5840b029e) (w 0x102c0b7819501fa 0x157402f80fd0296 0x52e1d6885c80bf 0x15f62c1834d8e92))) (q (q (w 0x7dc0ed80530ad5 0xa5c0ce829303e6 0x15ae0ed856a8f23 0x192c363820b0f21) (w 0x1a94119867b006a 0x1b1c3c8482b81fa 0x1e4611980350c96 0x10bc49488571271)) (q (w 0x1d4c29c84f10da6 0x129436583af0a6e 0x36410886130abe 0x1b3c02f882b0f22) (w 0x1a9407e86630cf6 0x261c321840c80bf 0x198c255816f094a 0x84430980d901fa)))))) (q (q (q (q (q (w 0x25c23a9c6a50cf6 0x14dc27885450512 0x82c3a986cb08f6 0x133436986a501b2) (w 0x184c06c83af00be 0x17e352867b0422 0x14dc2868c311489 0x82c2fa87538246)) (q (w 0x844309805f075e 0x17e06c86a50cf6 0x184c02f801b0be9 0x17e352867b0422) (w 0x60c13a81db03e5 0x1b1c06e8293052e 0x14ec11980350c96 0x1adc3258aee8f23))) (q (q (w 0x60c133856903ee 0x192c3638293052e 0x17c3c88631006a 0x1e4607e867b0d4a) (w 0x17d40fb801b1505 0x1e44369880d0c62 0x19ec01a86a500be 0x1e4649981f880bf)) (q (w 0x9e413b89610da5 0x3f4365882b84aa 0x1e44084485780be 0x17c42b81251506) (w 0x1f9407e80350cf6 0x6523c8c05f10ae 0x1e44252816f15a6 0x17e02f80fd0cc6)))) (q (q (q (w 0x4d407e87290cc5 0x8ac434479180be 0x2f401a81091506 0x82c1158ae290af) (w 0x6d433d81a1053e 0x3f43318857049e 0x3f43c886cb1056 0x1d063a08baa8f23)) (q (w 0x18c41d787530da6 0x184c2fa87538036 0xa4c10580d90422 0x12ac33d803504aa) (w 0x20ae3c884550d4a 0x215e13a81db15c5 0x42402b88e9019d 0x4cc2bc8a8303ea))) (q (q (w 0x844149880d04d2 0x1adc32586c70c26 0x3f4119867b006a 0x33e3c886a5033a) (w 0x12ac00d87410c61 0x6e36987910d4a 0x6c30980cf10f1 0x1e44352867b006a)) (q (w 0x6e2fa86d308aa 0x36410887530c25 0x1a94255867b0416 0x157458440cf8f22) (w 0x17522bcc05f0afa 0x3f433d8a83127a 0x15e442b85790c26 0x33c14b8293033a))))) (q (q (q (q (w 0x20ac00d853b0bea 0x19ec01a864b0d8e 0x1e4435280fd0466 0x11e42f0401b88aa) (w 0x1ca436540cf89e2 0x198c02f81350036 0xd43d2401b81fa 0x1e9a2bcc67b00bf)) (q (w 0x2ac4230474182de 0x6540b287410d96 0x6a44c884790942 0x1a943a9c51904f2) (w 0x3f400d86cd0af2 0x6c3a986cc8af3 0x11044d9475381fa 0x2da2220c74907ae))) (q (q (w 0x1104362855905ee 0xa4c2c8825502ca 0x1d0436584a1006a 0x66c07e801b0d9a) (w 0x1d4c06c86a50af2 0x11e44f244418a32 0x164412a816508be 0x110436484010526)) (q (w 0x66c3a986a501b2 0x1b3c01a85190af2 0x1b343a086cb0942 0x2bc2220c0fd0036) (w 0x12840b2845f08f2 0x6c36684a1032a 0x1b2c3648401034a 0x1b44339801b0d9a)))) (q (q (q (w 0x3f436787410882 0x1b42220c01b0d9a 0x36414b45798ce6 0x13240cd81a90d4a) (w 0x6c36684a1006a 0x128425e81948b23 0x164225ec01b0d9a 0x6c36684a11852)) (q (w 0x3f40b78471097a 0x146400d86cd0942 0x6a43d286a4897b 0x1b3433d80350336) (w 0x259c36645918036 0x46407447418036 0x146406c852481d3 0x12f42c88b6281b3))) (q (q (w 0x110400d86cd0af2 0x12840b78a10897b 0x6a44b345798352 0x6c36680fd0af2) (w 0x1e4c21780d88af3 0x1b3425080fd02de 0x1b3425081950036 0x66c02f40d98036)) (q (w 0x19ec2bc86a501b2 0x7b421e405f8882 0x23b426b85cd01b3 0x1b2c2008297052a) (w 0x1b2401a864b0d8e 0x1004217841e83db 0x5bc365879303da 0x19ec3528aeb0e82))))))) (q (q (q (q (q (q (w 0x1b3425080fd0d9e 0x1b2422086d30036 0x28520f6c05f097a 0x6540d484a102de) (w 0x17c36881ed0352 0x6c36684a101fa 0xb042d7405f8882 0x117c24184810ae2)) (q (w 0x1e4c200842f083a 0x1d040b2816f0d96 0x1adc32586c701fa 0x1b2400d86cd0942) (w 0x69436984f909f6 0x1b3422084bd00be 0x103202fc6cf0036 0x103c00d86cd187a))) (q (q (w 0x17e33180fd00be 0x9e40d78a37053d 0x6c36680fd0cc6 0x107e17b846083db) (w 0x6940ca816d1571 0x27aa04bc4a1012e 0x152c15d8787089e 0x12840d2850b092a)) (q (w 0x17c04b81a513ca 0x6c36684a101fa 0x2a944118a1a80bf 0xd412a801b0d9a) (w 0x198c02f81ed0d4a 0x13bc445835c80bf 0x284c0664097849e 0x6c366876703db)))) (q (q (q (w 0xa5c05886d0887b 0x10f433d80350f4a 0x6bc35240b18336 0x2c600d86cd0162) (w 0x1e4a220c1251505 0x10f4261844f8942 0x2c400d86cd00be 0x27ea00dc0fd0cc6)) (q (w 0xd3c418405f8ef6 0x1a1c058c67d0d06 0x10f639986a681fb 0x1e5a25ec8490d55) (w 0x16ba261c23f02ce 0x19f22bcc3350666 0x96c11f45918cba 0x7943cb4663818a))) (q (q (w 0xa5c02780a50306 0x19ee12e8548809f 0x1bc2399c4f30a85 0x43c4544741883a) (w 0x1d9e087863a8ea7 0x26da0c5c18b0495 0x274432d424b8cb6 0x129425389b714e2)) (q (w 0x6d409d87e9163e 0x4ec1048a71044e 0x13e02782928ef7 0x1b9c32986bd0222) (w 0xe7c36647878d5e 0x1dec105807f0f0e 0x89430e87030442 0x1e461008221844e))))) (q (q (q (q (w 0x1e423cbc83d0d5d 0x2c9c3cb47918276 0x1fc4db827b0c76 0x129c11184a50ef6) (w 0x1e440e581b50aba 0x1dec3c881ff0332 0x129c252824a8447 0x93441c81b517ca)) (q (w 0x1e42111c77b0446 0x1ffa125c2230486 0x17240a4887f0816 0x1e1a3c8c16d02de) (w 0x1b341cf86af0436 0x68404887878c3a 0x1fc0cb82011282 0x1dec110816d0e06))) (q (q (w 0x62c3c347978446 0x1e5c0a38009011e 0x5b4381807f0496 0x62e111877b0442) (w 0x1b34125cb370db5 0x804121865b0e0a 0x1e44380818b031e 0x1dec111816f0df2)) (q (w 0xe545a4418b8442 0x63e161840108ce 0x72c2e4887f09dd 0x1e54378818f0e02) (w 0x8843bd807f094e 0x1f7400442238316 0x8843bd8a570f22 0x5244bb899e8f0f)))) (q (q (q (w 0x1dec03f818f0de2 0x1c04207818b0442 0x1b3437c82230f0e 0x1f744c780088447) (w 0x88c3bd84a502de 0x1ca44bd86f88447 0x8040da87010de2 0x1e1e11085c909e2)) (q (w 0x12b643b84ad1639 0x12b43c38a5f0a69 0x62c111816d0ef6 0x1dd20c5c13b0442) (w 0x2f043534221821e 0x1bfc1e686388447 0x18e408786ac895b 0x199c59a83908ef7))) (q (q (w 0x1a7c109868c8f0f 0x1a4c111843c8f23 0x1acc087863e887b 0x1b6c065869a8f2f) (w 0x15462a888109047 0x180a415c13b0b09 0xa5c10d84d70b1a 0x17f408885fb0802)) (q (w 0x4422585e50eda 0x56c41580090e56 0x7243008b750336 0x8042e48207036a) (w 0x1e0c5d0813b0be2 0xd62225c13b0aba 0xd661c8839306c6 0x1514280c36d0a01)))))) (q (q (q (q (q (w 0x4ca2c6c25d0cf6 0x1f7c2b6823d04ae 0x15a23c1c1090112 0x41c577823d04ae) (w 0x7d457a85a09057 0x16863ef882b0212 0x130a3efc29504b2 0x1f7c3c181310306)) (q (w 0x253a044c1090112 0x20c38941318626 0x20ae08a89de8f07 0x1cde583815b0e6d) (w 0xfe2418c1190fe9 0x1ea241ec3df0232 0xeb40cf47a9894a 0x1c341bb4857874e))) (q (q (w 0x1c3625289c886ef 0x112e2ae87c50895 0x21762ae878b16d5 0x642225c44b0199) (w 0x7f406681a114c6 0x47447d486983fe 0x21ca43bc8cf11e2 0x21e60fe81cb02b6)) (q (w 0x1b1243fc0590ad9 0x12408e86310186 0xd3c36c48fb8bea 0xcac23083930df6) (w 0x3340c881650652 0x23ee198810911f6 0x23ec0858afb1785 0x1d9247dc4b50662)))) (q (q (q (w 0x1bbc36c87658586 0x1bec36580cd094e 0x19b247dc8fb08f6 0x63c37b493d8316) (w 0x1b4c37f80cd094e 0x1fc49e88fb0e12 0x112c005809103fe 0x21cc2178b8910d2)) (q (w 0x157c43c81fd0396 0x1ee4352418f8896 0x10a243cc6b10f73 0x6343964429888e) (w 0x14ac08581630212 0x156418e885f0fee 0x1a9a0c6c3db138a 0x42414a872d8e76))) (q (q (w 0x9ec0c88bc30336 0x14ec0c682550486 0x20bc22882ba831b 0x12a40c687cf0a72) (w 0x72c0c7855f0852 0x2c04881ff00fe 0x21a40fe844b0022 0xc4c040400b9712)) (q (w 0x7fc39480cc8103 0x2e2258c1b0016 0x63636e897b0db1 0x63e2338771071d) (w 0x63626c834f0319 0x72400580030125 0x14e40ad88848127 0x24c066816d075e))))) (q (q (q (q (w 0x14e2005c1fd0016 0x7261d5809388a2 0x81a0fec2950cbd 0x1452214c00b044e) (w 0x7ee0e5842903f6 0x80a214c16f1709 0x14e2225c07f165a 0xa92254c229075e)) (q (w 0x12d228ac127034e 0x14e2167c2cf05a6 0x2f407b47f78f9e 0x21a609d80cc90bf) (w 0x81a225c44b0211 0x443f448858016 0x11b43ff40118026 0x119400387dd00d2))) (q (q (w 0x1ac458686a68027 0x11b635686ab0d4a 0x1ab4355897b0d61 0x23ee58c89b28fbb) (w 0x8c44a0ca130a71 0x258625084c8929f 0x2582442c8850401 0x89c442444d889a)) (q (w 0x17c20a0c14112c3 0xae42674977976a 0x25ee28384e4899f 0x238a4bfc4a31349) (w 0x43440548e38572 0x263e08e8b3e9017 0x17424c8c15f17e5 0xebc42b45d18256)))) (q (q (q (w 0xbae08a82ea90af 0x25a4cec2ad16a1 0x4ac246409789d6 0x13ae24e8bae891b) (w 0x1a3a023c115008d 0x111c20541158a32 0xece15a83b28d1f 0x1f924d2c08d17e9)) (q (w 0x27bc53b4117822e 0x258e13189629353 0x17942fa89010bcd 0x49c08f81250bee) (w 0xe7c5b049b7937a 0x272653a8b64937b 0x63626c818d0ee1 0x1dc62ae81a515a9))) (q (q (w 0x27462488b6b0f95 0x276630a80830cf9 0x2eca4efc25d1581 0x9407f49e196be) (w 0x3e2012c0db01ae 0x86c34f40d78502 0x9ec2cd49e58c1e 0x27be3d180da93d7)) (q (w 0x221a508c9ab0a71 0x30c3144887829e 0x280650086e09427 0x1eea51bc10313d9) (w 0x7640e34a458aba 0x1e463c8867494bf 0x1a1435782130e05 0x2a3610580b894c7))))))))) (q (q (q (q (q (q (q (q (w 0x33254fc07f16e5 0xde428b4aa596e6 0x2ace17b845c9563 0x1b7c55cc2130f81) (w 0x68c2ae89c69583 0x2c142348966938f 0x2e1c0ab85c892cf 0x69423a4ad18276)) (q (w 0x2b562ae87ca95a7 0x66c0d18c170bd9 0x4fc5224ae3832e 0x57c2644a458816) (w 0x2bc60d0817895d7 0x1e0c08481c703e9 0x9b43504aff8106 0x3e23b9c7730c56))) (q (q (w 0x7845214025804a 0x11bc18a88b69487 0x2c161fd855d07fa 0x103426d81b50e95) (w 0x1a02583c4cd07fe 0x8c02e4b19811a 0x44c4db801a963f 0x2cb625280cc8227)) (q (w 0x2c62226c1a50899 0xe361c7838d0586 0x15a23edc7db0011 0xa542a488bf030a) (w 0x2cee0bd85d09633 0x5dc41c4b3f8476 0x295c5ee47318e62 0x9ec5e14b4184f6)))) (q (q (q (w 0xe045ad4b4984f2 0x107a5a8c0f9049e 0xcfc43b4b5b82ca 0x13c449c487795f6) (w 0x307c3fa87cc96c7 0xf6447d47cd87be 0x2da61148abc96cb 0x107417883ff0791)) (q (w 0x2c7c3a44b6d865e 0xf5c1ef822b104a 0x1e9437e4b8587b6 0x1aca5c3c6ad0d06) (w 0x2eae35786ab0cd6 0x2ebe16184011091 0x1a9c14b820b00b9 0x7c024819b0446))) (q (q (w 0xf5c1ef87490bee 0x2ece1f183e707ca 0x122033c06701a9 0x1741f383e502ae) (w 0xf8c1f383d707be 0xa5c03f8a8c97ab 0x66c1f183e70212 0x2ecc1ef89770186)) (q (w 0x179c5ea85f117aa 0x332546cbd507be 0x2a3402e8bb39356 0xf8c1f383d70aba) (w 0x32c315405d87be 0x8c3a44a8d8186 0x2a34349405d80ba 0xf9c5c24a7594ea))))) (q (q (q (q (w 0x84024405d80ba 0x2a0c53f4a8d835a 0x1f8c5468b7b136e 0xf9c02e83e50fca) (w 0x1f8e1ef83d707b6 0x1f8c5eacbc314fd 0x1225f0c3df00ba 0x19942fb80210346)) (q (w 0xf9c1f283db07ae 0x2324174863897cb 0x18c431e834f019a 0xf145f081090186) (w 0x2f941ef805d1786 0x2a945414be18fc6 0x2f8602e8be100fe 0x2a0430888a90c0d))) (q (q (w 0x44c5e18109010a 0x181c414861a9153 0x44c08480850c2a 0x1f8c5e183c514ea) (w 0x1fa25f2c3df00ba 0x2a6c0a1835d00d2 0x424149872c97d3 0x2f0c29d89c504aa)) (q (w 0x1745d88a8307be 0x13742058be90fc6 0x2f845d683d717ca 0xf5c2ae88db07c6) (w 0x271c5fc472d87b6 0x944066816d0012 0x2a0c08480bd123e 0x4ec1044bf39786)))) (q (q (q (w 0x2fcc0e5873100ce 0xf7c5f2872d0a9e 0x153e5f087e300ba 0x19e033872101a9) (w 0x2f841eb88d109d1 0x275c16582ee81ab 0x8240ae815702be 0x1d24066813b0402)) (q (w 0x3542a58b050812 0x153c1f18be107ce 0x2a7c08440d587ca 0x3540e58a75019a) (w 0xf7c02e87e31786 0xf7c5ea40d597c2 0x3543f1805d1506 0x187a02ec54f06f6))) (q (q (w 0x1a1c36e86bf15fe 0x153e187811281ab 0x2a0a396cbc314ea 0x22a411e807f08fe) (w 0x183c12d8bc30212 0x29d439686110c0e 0x19d403f8aa488ff 0x18ac08788d90212)) (q (w 0x1cb653a868d0d26 0x1f8e087825b162d 0x18a4454c225161d 0x2346319863d12de) (w 0x1ac44b788a90ced 0x33446887e30d4e 0x13c43968a750aba 0x174089847f0aae)))))) (q (q (q (q (q (w 0x82c225472d84fe 0x1b5c5a386de8fc7 0x234608788e69153 0x25dc4ebc9d307dd) (w 0xc9400e8042953f 0x42c4bb8a9f0672 0x48c3fc4b1780ba 0x22422585ec8ff3)) (q (w 0x17e42f485fd04b6 0x179c2f885ef0be6 0xc7419289ad0ff2 0x33453a855d0926) (w 0x15642ab850b162e 0x11fc396805d04fe 0x23453985ec8113 0x275c089810900fe))) (q (q (w 0x2c5c0668a750112 0x9fc2ac85570a16 0x22623f872d00ba 0x17b213fc34307dd) (w 0x11fe084844b811a 0x123c45d87e70e6d 0x1cde278871a8e5b 0x2a9a3fcc7e715a9)) (q (w 0x10240178ad5827e 0xecc546402f8aba 0x42c5bd89d307fa 0x29b45418a7f0767) (w 0x26dc283850b1706 0x332546c05d0112 0x1f3c5d64af195e2 0x2f5609085ec962f)))) (q (q (q (w 0x44c53f8a83011a 0xd125f0c089136e 0x48411589ff163e 0x2dec0d68c34963f) (w 0x2c7e08583fd163e 0x74402580070075 0x6b461984e902ba 0x20941d98b7b06e2)) (q (w 0x124c2348b1f07d2 0x26dc5a785530e5a 0x42c02e8089151a 0x26dc5a78af117c2) (w 0x2dea01dc089151a 0xec57089cf035a 0x2245468be10216 0x1a4c480862a8077))) (q (q (w 0x22453681130c1e 0x273c0858a7e8767 0x1cb64db8a6d1506 0x18fc31481bf10c5) (w 0x26dc089872d1016 0x2a0c5cd81088e5b 0x1ed2405c9b714da 0xd3c5dc8a7f01be)) (q (w 0x1cb430a86070c1a 0x29b454183b31016 0xec53a8089136e 0xee0448b830226) (w 0x2263da87ab12dd 0x37e13e811f0fc9 0xece06687c50bed 0x1cb62ae80cb0cfa))))) (q (q (q (q (w 0x17c43d5c7c50199 0x6b42f6480b8cee 0x26dc13e82a3151b 0x1792578c10b1016) (w 0x100c26a4b1f8f56 0x1e74578830e9737 0xec089855d0e5a 0x1cb458f860c8e5b)) (q (w 0x1f4c37e472d8aba 0x251c4634af18c36 0x149c4f682d9070a 0x188406588650a4a) (w 0x2bfa58fc6150c2e 0x1f4c35986df0222 0x4b456b8af1163e 0x29ec3cd81f5036e))) (q (q (w 0x1fbc18082b295e3 0x10ac28184430bb2 0xe3c15e82d106d6 0x13a420583470726) (w 0x2bc420b84f1169e 0x7dc0da81b7026a 0x157429d879b03ea 0x29ec56b84cd03d6)) (q (w 0x111c15e89a88567 0x2d3c1ca840b0722 0x157415985070fae 0x2c5a159ca7b03d6) (w 0x140e02e88470926 0x211e23385270de9 0x26a63598a8f0c41 0xe7c5c587c90c39)))) (q (q (q (w 0x9543cd88471352 0x124c2788559005e 0x44c53d8837117a 0xec06f805d0a06) (w 0x18743e48618906f 0x44438947d38fa6 0x211e35986df0c42 0x7c23e9c1130fa6)) (q (w 0xcea0f8c48f1176 0x2d8435548bd8222 0x22f61cf88bd0d5e 0x22f430e8b470c31) (w 0x1f4c2788b4f07fe 0x211c41b81f10f36 0x1740f582b30a06 0x1cb453d803b01be))) (q (q (w 0x4fc06645038226 0x10240178b4f155a 0x17406f82b30a06 0x44c39681eb0076) (w 0x1ac408880d4805f 0x7d40df81b70c3e 0x29ec3cd80d583d6 0xec06f802f0e5a)) (q (w 0x140e25f83fc8567 0x1f4e53d820b01a9 0xacc28684930575 0x187a286c05d0ab2) (w 0x25bc02f88378422 0x84435348478196 0x35442388bd8c2a 0x1cb4089850d14f6))))))) (q (q (q (q (q (q (w 0x13c401d80df005e 0xbc39687d30392 0x726159803b01be 0x25bc30f8a8f0d61) (w 0x95453d80d5117a 0x1cb408984f10392 0x72601d80df005e 0x22f443c865d106d)) (q (w 0x1f4c29b839501aa 0xbc15980df0392 0xec089872d14f6 0x8446138296805f) (w 0x17ba06ac1110aba 0x157406681c98f8a 0x2a0434680d50cea 0xec06f802f0c1e))) (q (q (w 0xe400e80b2805f 0x3e407f800700ca 0x1ebc15c8079004a 0xdc4eb40d58a26) (w 0x46402e80ff141e 0x30d206fc03b005e 0x13bc18e849708d2 0x2bc0e8835d07fa)) (q (w 0x57c4d980df00ee 0x4642ae822502ae 0x142c2ac803b005e 0x46406a805d0aae) (w 0x1742ab803b005e 0xc9444480fa815f 0x10ac24b83ad0592 0x12fc0ad81a507fa)))) (q (q (q (w 0x1574066813f032e 0x156401d802f0232 0x2d144ad40df80ba 0x1dc1ae80df0812) (w 0xec0178119141e 0x37e02e85570a16 0x29cc50e80a90a05 0x102c4ad80cd0aba)) (q (w 0x142c507807706ba 0x15642ab80d501be 0x17401d802f0232 0xe4013847681bf) (w 0x9e4f780fb0052 0x804014c14f1869 0x222401c80fa81f3 0x3e405c80990006))) (q (q (w 0x11a441282bb0046 0x37c249802709be 0x283c03b850b0aba 0x15642ab80d5015e) (w 0x17401d802f0232 0x17424989d6804f 0x236c24b40af805e 0x3e6192804281bf)) (q (w 0x7405780df063a 0x155c06a850b004e 0x46402e855d0ab2 0x10a013c03b005e) (w 0xec08c80370672 0x332057c02f003a 0x8940ab809913aa 0x2cc1c180bb00d2))))) (q (q (q (q (w 0x275c412850b00f2 0x1742ae801d015e 0x2be01d802f0232 0x59461a8a890199) (w 0x17bc2fb80cb047e 0x9c12a80af0aba 0x32c0448600815f 0x8940148a048113)) (q (w 0x22411f85ed02ca 0x44c12a85f70196 0x9c017805d0bde 0xd0c4b64029815e) (w 0xbc08c8029003a 0x2ffc4dd40298076 0x2ec059815f02a2 0x2b72044c2b700f2))) (q (q (w 0x201c0a88143028a 0xff42ae8089033e 0xbc08c805d10ae 0x27fc0cf40898076) (w 0xd7a06ac2e7003a 0x1e4059838300d2 0x3fe21885fa81bf 0x274c2ff84b50c06)) (q (w 0x2dac23c854d01be 0xcc406a8089081a 0x1742ae885707fa 0x9c01d802f0232) (w 0x3f2013c0af0052 0x22603f808d0e46 0x75c035806101ed 0x63c477839081ab)))) (q (q (q (w 0x3de59e867c81bf 0x1fc391808d0112 0xff41ca80d501be 0x22843f7831d064a) (w 0x46402e855d0a26 0x44c014803b005e 0x9e0578027081e 0x7405d89ad0199)) (q (w 0xe9c03c83fd068a 0x157401382b70572 0xec017811900ba 0x7b429c40278052) (w 0x9c2ae83af0462 0xd3c4d24027805e 0xbe18e82ba8053 0x303c01dc55d03d9))) (q (q (w 0x29dc40f868e815f 0x63a06ac50712fa 0x554442801b1506 0x21a444240df888e) (w 0x5160c7801b01fb 0x3f60a280fd1505 0x3340b7813f0331 0x37c1d58895081e)) (q (w 0x157407e8395075e 0x3541d78395004e 0x35605783a5181a 0x1b6206fc37b004d) (w 0x1b1436e88a914f2 0x33456a86d681fb 0x1b7436f86d9175e 0x4220a2c40f0d8a)))))) (q (q (q (q (q (w 0x30c08780898112 0x63e36586ad0c72 0x30c4738b9d0199 0x67e14980890416) (w 0x2f0c4bb801d01c9 0x67c39d40e58216 0x954072819f8112 0x2ff458986c883af)) (q (w 0x6c01a86a50d9e 0x9540c782f703ae 0x5160a286da831f 0x1c8a072c0e50111) (w 0x39400d80350362 0x63c0b28253017a 0x30c0d840e5828a 0x6c01a86310e46))) (q (q (w 0x67e12a819e831f 0x274c19c83810fdd 0x42c02e80e507fa 0x5140c7819f12ee) (w 0x396013827b0a76 0xfa449b80f91049 0x2f0c4bb801d01ca 0x14ec0c7819f0216)) (q (w 0x9c32d827b028a 0x39606a80df00ba 0x3e600d8b730bd5 0x1fc0468aa50bd9) (w 0x42207cc07f01f2 0x5144bb80f9162a 0x5160d18c3481f3 0x90c07c819f819a)))) (q (q (q (w 0x9c32d827b01ca 0x37c5cf80d501be 0x2baa072c0d5004e 0x6bc3f2829f07da) (w 0x17f207cc0e50aba 0x9fc0d7c5f7083e 0x189c013824d02ca 0x39402e855908f2)) (q (w 0x30dc37d41d781aa 0xace2fb841f0d96 0xb9e40e8b930199 0x6d413f82b302ca) (w 0x11e4313802703ae 0x1742ab84f10ab2 0x9a0ebc0d501ca 0x1852159c0e505ce))) (q (q (w 0x1b1435386df1722 0x2e04527861a85cf 0xc7637e86cb0df6 0x156423c8b5b0565) (w 0x155c27882e7063a 0x35407c81d700ba 0x2f0c13f897681f3 0xace0cd8c3483af)) (q (w 0x90c0eb831d852a 0x1cec02f432584aa 0xeb656980cc8703 0x22414980c311ce) (w 0x9541c0832503ae 0x1a94192818e8113 0xeb433e40898112 0x1b7c11182930426))))) (q (q (q (q (w 0x9e413d80890d4e 0x9c29d80f904aa 0x35402e80e50c4e 0x66c0d281fc8113) (w 0x95413d81d7125e 0x123c2758559081a 0x39431380891476 0x22606a802700ba)) (q (w 0x23ec1ba82431869 0x75c12a82950336 0x9e413d80890aba 0x202a072c05d004e) (w 0x1a9c39d8109011a 0x14ec07280f98d4a 0x9e413d855d03ae 0x3e2072c05d004e))) (q (q (w 0xa6207cc55d0a76 0x66c47d82b7142e 0x75c07280f9052a 0x954044855d03e2) (w 0x9c13c805d04f6 0xae424a87f881cb 0x4416440e581ca 0x63e0af842a8023)) (q (w 0xa620f8c1430b92 0x72c1c382010276 0x1d344e14325856a 0x2ec459180cd0246) (w 0x95406a855d0526 0x53c0a9827904f6 0x9541928153804e 0x3321c0c0270112)))) (q (q (q (w 0x15741c0838795c6 0x3540448255064a 0x4c44a14325804e 0x18fc38d86368263) (w 0xad414c43818c76 0x149c61688e68533 0x43c3cb80090702 0xa640d1874d138e)) (q (w 0x25dc4e983fd072a 0x1574192810b1786 0x9e413d808901aa 0x13c415c80e5004e) (w 0x231a14cc05d0aa6 0x1a9c4fd8523086e 0x1aaa192c6490d52 0xe5419281310e36))) (q (q (w 0x25dc00e89d307fa 0xc0415c810b1786 0x21f44d141318d4a 0x4c407c4325857a) (w 0x1a9c35986af0e76 0x14ec2a984f10532 0x17413d808901aa 0x4c6072802704f2)) (q (w 0xa663538ab30d59 0x18e4341810f11b1 0x212c33e43819566 0xa641c086df0446) (w 0xffc2058be90036 0x11e4249854d09ba 0x22406a82b90262 0x9c13c827b04aa)))))))) (q (q (q (q (q (q (q (w 0x4c41bd84968263 0x2f0a1d6c02701ca 0x20945944469953e 0x1a4031806f1762) (w 0x54c0b1406f8416 0x66c15d802316ae 0x954149820b052a 0x2241d688bb08d2)) (q (w 0x9c13c827b0262 0x2ce444b447780ba 0x13bc205844908ee 0xaec39a800900de) (w 0x95406a82930416 0x2241d688bb08d2 0x9c13c827b0262 0x3024232406f80ba))) (q (q (w 0x1edc04c4449912e 0x275c01185eb016e 0x1c03e8449104a 0xa4c10582bb00de) (w 0x22ec234825501aa 0x9ec0988089075a 0x1be02e802704f2 0x1bc52b8153070d)) (q (w 0x22ec23482930416 0x9e41d6855d0262 0x954013827b00ba 0x9c1bd80d50112) (w 0x17423480f880df 0x1f6013827904f6 0x1bc03e837b11c5 0x22401380e50262)))) (q (q (q (w 0x7e409a8c1480df 0x93433b81b5011a 0x1ab420f81651072 0x157435286a701be) (w 0x156423c8089004e 0x1cfa03ec05d00de 0x26603780cd0342 0x332033c1cb00cd)) (q (w 0x3562ae80b78f66 0x5942ac8479035d 0x17403780df01aa 0x117c1c086d881cb) (w 0x27ac004888b07fe 0xac3be80e5138e 0x1f42ac84790492 0x26406f805d00de))) (q (q (w 0x59400d80270112 0x271c004407d81aa 0x247c06a80cd02da 0x9c037807d0112) (w 0x11e406a8165035e 0x37c02e806f0ab2 0x2f740ab89d480bb 0x1c8c39880671682)) (q (w 0x1bc06f805d0396 0x9e013855d0112 0x1b6c37c8b0d0de1 0x1b5a02ec6cd0e02) (w 0x1b7c36c86c5175e 0x226c49984d880cf 0x26dc316406f869e 0x1f610a821b0c52))))) (q (q (q (q (w 0x712044c8350225 0x3840bf805103ba 0x1f4303405181c6 0x26616885ae80fb) (w 0x117206ac4cd0e21 0x1a5a06fc3030616 0x1a0a072c6990802 0x128c4d040f99382)) (q (w 0x123c42984ea8263 0x3fc5554153893a 0x181438c8a03051a 0x17cc2f486031646) (w 0x3a42f240ff8bf2 0x3fa0bfc5f10222 0x233c1ef83c5059a 0x25dc0bf85ff019a))) (q (q (w 0xd3c5dc40ff8be2 0x7762508a1c835f 0x2c4c181c47b0ded 0x86c5b0438188c2) (w 0x1b2c3ce861a870f 0x1ba452086c6875b 0x112620b84110daa 0x17dc30189050c09)) (q (w 0x1c245bf86fa88d3 0x81a23bc6f30e0e 0x293c310448f82be 0x124e36887070dbe) (w 0x187224ac1110c41 0x269a275c8230f3a 0x2d7c1874503800a 0x66c52c45078c46)))) (q (q (q (w 0x2b2c03484648a17 0x1c82286c1cb0ffe 0xc8c412406580ca 0x1512191c3fb0b06) (w 0x25441e9451394d2 0x18e41ff893917a2 0x10bc31b897f084e 0x14943e4839b072e)) (q (w 0x14de31786350a4e 0x8e42d7829b1745 0xd1c4c0839b0a36 0x13c427f84fd09d2) (w 0x18b40fb81350a6e 0x23431786250c6a 0x15f228dc8ab036a 0x40c1e04537804e))) (q (q (w 0xb0c5968b6c8a9b 0x18e440486370862 0x14dc3cb854d05ee 0xf141438bb51786) (w 0xdf41b987d70c76 0x160c1fd89bf0662 0x2ed45e185370216 0xdce1438be30446)) (q (w 0x150a213c15f084d 0x16bc27e852706d2 0x12dc21b829111da 0x86429088ca89fb) (w 0x140e04885028a9b 0x18b44db820f0c51 0x18d4315877304c6 0x2c02107c53b0c4a)))))) (q (q (q (q (q (w 0x14943e488ad03b6 0x9ca131c48709e6 0x15340f0820f0466 0x16bc2dd85a304c6) (w 0x1e7c3998487090a 0x24e431786250c6a 0xd2c318420f89e6 0x15c42e1840309aa)) (q (w 0x1ccc0f08487115a 0x18bc31286350f3e 0x149c29184f31272 0x78631f84f30e36) (w 0xa2431681250539 0x149425d820b0336 0xe8c21b82d50c0e 0xe5c318426384aa))) (q (q (w 0x7843cf8263041e 0x179a0f0c63f09e6 0xf2c2d7420f8246 0x23b431983c704c7) (w 0x18d42a085e3086e 0x2fda139c62f0c4a 0xbc42ef82bd1066 0xd3c26a83ff08de)) (q (w 0xa762ae86330c62 0x86431983c71159 0xfdc1ca88010a46 0x151431c8479053a) (w 0x18bc3128273159a 0x78410783c50a76 0x2532107c63f09e6 0xe4c26a85c70586)))) (q (q (q (w 0xf2c59b834f0cba 0x18a43198631011a 0x18d4107862d136e 0x18fc0f084f30c5e) (w 0x20041cf863083c3 0x18fc0f0807d0c0e 0x83e10988aa83c3 0x200c2e084f91735)) (q (w 0x265a139c2f70ada 0x28cc328429d8342 0x1632237c12b025e 0xa6c26885538bba) (w 0x11ec130845f1312 0x154a2bec25d159a 0x26643e045538536 0x163612e820d036e))) (q (q (w 0x15f426884c1096d 0xdb4130845f1312 0x19ec184825d159a 0xb5c459426188f6) (w 0x1c9425b830904c2 0x19ec12e8acd06da 0x116c197426188f6 0xb5c43f84da85af)) (q (w 0x1b0432b85af05a6 0x974566836d0dd6 0xb5e34f847b0cf6 0xac44a884010875) (w 0xa6c33d84b305ae 0x4cc34f847b0aa6 0xb5e3758657033a 0x1ed416b85791251))))) (q (q (q (q (w 0x15f414d8553037e 0x1bac360865704c2 0x19ec12e8acd06da 0x163434f86fd08f6) (w 0x9ec41c42d78d3e 0x274c3e68a068613 0xf7c01383f911e2 0x116e0b388508877)) (q (w 0x1c92260c8770c01 0xf1c4f642b38566 0x10142e085bb11d2 0x1ba435f86550586) (w 0x134440d85de89a3 0x5941598333066a 0x1b3c17b841f17a2 0x11ec37486bf0caa))) (q (q (w 0x2322268c7090e02 0x18022bec3c70692 0x235c57b458d823a 0x17ae04284668b47) (w 0x189e0b784a5130d 0xfe2347c78f1385 0x3cc05d46c19802 0x42402a83c28e23)) (q (w 0x14842e547218192 0x2824337452185b2 0x79411b81c68b97 0x1afc41a80a503ea) (w 0xe7c343808d00e2 0x8de185848a83cb 0x2442185c08315b1 0xa54358448b8942)))) (q (q (q (w 0x1cc65eb861e8e5b 0x1cee35f81c70211 0x30413288a70cdd 0x1cfe34e87090c7a) (w 0x14c56681df0985 0x8f408486fb0e02 0x195439f84a50942 0x42c33786e90d7e)) (q (w 0x18f4060870904ca 0x242c4c641df8d3a 0x77c085819b0cde 0x1cb20efc69d0e12) (w 0x996337819b0352 0x1cb6255858d0875 0x19bc32d813b12c1 0x1cec0fa473f8956))) (q (q (w 0x99c39f86870106 0x187c31e877904b6 0x172c30085370e5a 0x2b12396c255004e) (w 0x107c26884790356 0x9ac47f898b0df6 0x252c3588b1904aa 0x1a74300863d0ac2)) (q (w 0x1c4c05e80c30192 0x1ba435f86550212 0x1b74384855d0cde 0x190c379473b804e) (w 0x170c3838407083a 0x15bc16c83950736 0xbcc19688c70722 0xefc1e089ed06a2))))))) (q (q (q (q (w 0x1954088861f0206 0x1b3c36e86e90d7e 0x26ac28a46438e76 0x157433786b1131a) (w 0xb541da832e8e77 0x16bc15f83910726 0x1cec32183c70796 0x1afc32a81050ade)) (q (w 0x1b3c36e87090dd2 0x29cc3374643804e 0xd440458c388e77 0x1b74300864306a3) (w 0x131a321c1030d9e 0x107c23c8bed1806 0x5940b786fb09a2 0x1a74013855d0cde))) (q (q (w 0xc72268c6dd0196 0xfc12886b104aa 0x32c31e869d09a2 0x190c36e80bd0186) (w 0x187c39d8686807f 0x424187883500fe 0xfe3678643007e 0x26417b87210add)) (q (w 0xfc2e540999372 0x2b340f18292863b 0x157a268c29b11da 0x19bc25085cb807e) (w 0x19ba39dc7010c87 0x108239fc03f1406 0x16340ef477d9612 0x1d244678c0483bf)))) (q (q (w 0x18f41368c0a8f5f 0xebc3d783f70232 0xa5c12a82110c3e 0x1c43d28707052a) (w 0x66c25f898d007e 0x2d8438044bf8cde 0x273c57383950e0e 0x1bcc01f874907ee)) (w 0x19bc152820b0e7e 0xf6f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949416089176902293798930),(5,1121499123834839191),(6,6789226065828324253831),(8,1094484673970004151),(9,1094506113641406611),(13,1491030),(16,116561923940489),(18,66497856892333821558685842),(19,2072799),(20,517970588104056887),(23,130306356682952),(26,704545),(29,1908959),(31,16242172018),(34,7416487440071771119761),(35,8744693536428381118609),(39,2028458857761755621914343976935446),(40,18943527408694519464203902536458149914),(46,8929305124244288307250),(47,8929278079547182940186),(50,102816619389075),(51,9150639029324297936986),(55,56826413126651923451830359),(56,133055806062625),(62,702645112874147868),(64,1090000316467355818),(68,102258272632858),(73,136903694819512),(74,12215058583),(75,8966135554847280685234),(76,17780452909915603815969783826421661728),(87,16711934168),(88,8633895944856009097242),(91,1949866),(102,174),(103,74055450753084659509764157),(106,9298280541962477576307),(107,623988277804297944960393756820),(108,891353100192596833955064766515),(111,58830449418317),(114,8634112156672665083962),(115,563013181447299101),(116,132506050601113),(118,547232368480420023590592848008),(119,14228807835),(120,4132521061064267628578),(123,102266795638811),(124,8634112154473641828406),(126,9150675060328057675866),(127,74961592165876818852839457),(137,1523798),(138,76171255940843675956478008),(139,106115489833113),(144,12953264273),(152,1094503917571063974),(153,1819509228529090594),(155,19730448423),(156,19730841639),(158,96218677125255),(160,136901748514951),(162,122607291941009),(165,122059280818321),(169,1139543212648317149),(172,824246703007891591),(180,163831125213227),(181,163834346438699),(186,3689592037712043761698),(188,1053967122341167279),(190,450393501734436907),(191,8892330548208933666849),(196,76171182144862937689981130),(197,1080966727188471920),(198,73148646198803254827737138),(199,1071983718196256934),(207,14966669457),(215,517964540790104123),(216,10133700634),(225,11289668611578937106450),(226,34458075451054643992690706),(227,4206154918270511505435),(228,1071958978177916986),(233,20771641885506027784754795814830170146),(235,8892321547609097601057),(238,132503433511087),(239,1135040159487893618),(240,9150287690829002579996),(242,4908892824471736369426945553137689),(246,1949929),(248,8966189603541038358711),(253,1135044007845879987),(254,864786789993676832),(258,34760307072608531540148258),(263,544983388030165042),(271,74957828291419568188260376),(272,68723839205405),(273,105563585986593),(283,307042076882518954942866489378),(284,68727060889677),(293,8855000168563441754199),(304,1393959929221801902705929776795895486736629794),(305,1010196854678500961020067512386),(306,8929309596500049231904),(313,170160293181962034983775755310436083580946),(314,307039355139028688265558638620),(319,1085488470166806673),(322,76170997470230226033410202),(332,1053947873169522752),(333,123616834470152191827386402),(334,129205569806511),(339,869295894964731965),(345,8228013537538173919312),(354,12027736550504988753992),(359,62129655324743),(363,614088988508747883508341940279),(366,1071984270166999257),(368,517972787932479526),(369,1135044011537080521),(371,1116998270905647194),(372,15772115119),(373,4462667441652123926058495919726737),(374,8597119597583875178641),(380,12175328519692197920838),(381,4317056072838673784854),(385,9298194903193631940710),(388,9335146978823103660189),(389,2250768520160596983833),(391,47830903504921),(395,1071985919098724522),(396,1062978718233223343),(398,16242270322),(401,8191291205420733046925),(402,1094503914952777792),(403,9298244509318174605513),(413,76472675203001665288863776),(414,297140974715023048830643175458),(416,1085494517279613073),(422,1139532766347731089),(424,50033617747987),(427,12470512451469814947858),(428,102158438020456770957393938),(435,112434676557185976996626482),(441,601705962445379474737684815900),(442,133605831123122),(443,1085498366912831664),(445,1925307),(448,76170812655971631136063530),(451,4464621029226359300121),(452,990906280922316953),(454,1035927975759634514),(468,129204428857510),(470,1053925882802479130),(472,1121502421899804825),(473,15973408858),(484,76171182144862937690120394),(489,247616118703174372530829410332),(503,990906280922259601),(505,139104932995265),(513,194620672491619),(514,194621209362531),(515,194621209395299),(527,59380809293866),(529,56631426211878),(531,1071983720075305126),(532,1062978719843836079),(540,108807788399861599707005000),(541,76473413581726353521352849),(542,864793393506238520),(543,9187564047074940698824),(544,106115087212567),(548,1982565),(549,100065222516759),(550,136905372598447),(551,9298244509318241452207),(557,309521584144408465747216916523),(562,133603213631638),(563,56630755123222),(564,9298275985029757329458),(566,8929278100444950298674),(567,15704219683),(570,122607828861103),(571,623996742129925865997706600496),(575,819734302857363482),(580,33853944816841031007174690),(581,132502896558225),(582,2515296122368783587791314941730834),(583,128105386918038),(585,1117025758696374360),(586,1116976278525190177),(588,76171219038350535755956365),(591,1139547611097522392),(596,136904768413849),(598,9298212941231439978587),(600,517970588104065111),(606,69520318722563165909467200),(607,73148646104273846302294071),(608,9187568541873709752434),(609,2170465435548075710088529840390162),(615,132506923630797),(616,8295815047059457006203898740097056),(622,134156727894228),(624,97311141625888),(625,481941791085092944),(629,8855274908481676304449),(638,170161290326085189071339066581334964437026),(640,13724918087124272259124),(641,8929061901823173140615),(642,13724936103172250435636),(643,9297996766251510849568),(645,1071957328373276721),(646,133605830910135),(647,1139543212648243404),(649,20771641892937596844967427467140038690),(650,106115221545105),(653,330794009074635706710393250704952643739676),(654,37783396483989134968823856),(656,277330306792439746886575341625),(664,1139540462862344379),(667,16979796113),(678,1393961290849851779343701017153408306982101026),(679,102256729079833),(680,130307833176253),(681,170161124192880507379636556270046649131042),(688,213859441066002),(689,563016481592983602),(690,216058464321554),(691,218257487577106),(692,1747451634491162658),(693,282280554353321082217820340242),(694,222655534088210),(695,224854557343762),(696,1842027226665943074),(698,2269453),(699,152294843170834),(700,15053052125886106181698),(701,1769969632628015138),(702,563008783401017429),(703,1805998429646979106),(704,3187043),(705,122060555886737),(706,1004405532986228875),(707,450391852064276523),(710,133051712774258),(711,76171255562483582897061948),(712,6715132805171774930966),(714,409875398806396960),(715,562985691509096496),(717,8965964399368870273158),(719,247607352773361936419642425368),(720,247607957531442168560986898464),(721,2028404388097574195306511078744089),(722,8929296118144344219787),(723,30226244885683271100547090),(724,309521584144435491191459954722),(725,3285347),(726,1121530461929537689),(727,15052993570294320398402),(732,133605495578802),(733,14942313105852063088706),(734,3285353),(735,1094477525197996179),(739,122408203798455938494070850),(740,1094477526137757862),(741,16242294898),(743,14832722058),(744,477436539572682795),(746,30238516133913),(747,8929061901822569136274),(749,2515318406800537372743199611224130),(751,409875400350056518),(752,36574286196933771584348221),(753,37783396497502685851615297),(757,56630755123225),(773,14757656497436332810258),(787,9298240006267967332527),(801,16242319474),(813,9335169527061636006076),(814,517963990832963606),(816,1040432681274515591),(817,409863304178384925),(819,517963990832963654),(821,544997684231667760),(824,9298280542513307295960),(825,136904701657263),(829,563009333223759931),(839,6494024117453442916488),(840,1116994972370542650),(864,8892402622299068825760),(902,1058470170803527855),(903,6980165667),(904,547234786147519752868272906376),(905,50031738748950),(906,6899883972134162595865),(907,1094503917638443206),(908,2535600816101810032318700660949026),(909,544999334170386520),(910,126456320278555),(911,72539681625894416395173932),(912,50032745381907),(913,12282380438),(914,563012083009585200),(915,8892389112049741201553),(916,129205167055014),(917,828762948495417479),(918,626470804096855695465919217696),(919,8855301932278463569979),(920,8928908741497053437981),(921,563016481593196636),(922,1094477525801844870),(923,1103448436743397464),(924,1044962122311065775),(925,16241279088),(926,1139513522008596634),(927,16242237554),(928,8855473044874511269958),(929,309517654766528309329511555130),(930,102814874558598),(931,9298028310144627245212),(932,16980353224),(933,1040432131183337622),(934,1071959527463968907),(935,1121496924475826326),(936,14315123807345938333762),(937,35738087784477),(938,136903694680231),(939,1139516821147631770),(940,1080990361923018823),(941,8781708627814328426662),(942,1139547611097522381),(943,1139547611231699122),(944,1094504467595583658),(945,127005875372207),(946,517970588104056854),(947,1080949679992610849),(948,132506654916783),(949,136903694753952),(950,1044962120432017583),(951,127005875364010),(952,132506655121583),(953,1135009371148263485),(954,562985690770702365),(955,8486340029205837258813),(956,8929061886975671803965),(957,1053947876390813729),(958,1071913892831608881),(959,544997684231585830),(960,122608499941542),(961,409860005374984217),(962,842274297670213779),(963,819718360006320198),(964,409875398806208537),(965,138554573168849),(966,130853629116465),(967,6494024117452704669832),(968,9150449853955188408377),(969,9298244511517399384240),(970,16040878255),(971,1116998271174115361),(972,9150639008432972570679),(973,1116998270905163831),(974,47833118097433),(975,563016481593065532),(976,990910679505698961),(977,1071985919098314891),(978,544971292731113504),(979,1139543212648317098),(980,129205167054897),(981,15973408913),(982,292766964819165209),(983,8929219537151885582397),(984,9187564038278176047261),(985,15973343402),(986,517946946456313882),(987,76473487215583010881798258),(988,864754356279836694),(989,130853629116561),(990,1085498367650955373),(991,128100017651782),(992,562985691509096480),(993,563012083009683516),(994,130854166061201),(995,7084252354570109820987),(996,544999334170386488),(997,132507124990160),(998,76473597995132691181445265),(999,16711885004),(1000,9298280542513307254996),(1002,8634112159971199967296),(1003,16712106200),(1004,16711876785),(1005,8781708621216587333766),(1006,73148646198845036336513074),(1007,247607957531442168561255333920),(1008,136355885326525),(1009,6751778579394756608026),(1010,12953551008),(1011,16174973137),(1012,1094477526070509718),(1013,122060287877280),(1014,1117014767137194136),(1016,100617260679225),(1017,1094477526070542490),(1018,122060556279968),(1019,136904768585912),(1021,14564253830),(1022,133605831188693),(1024,563016481593032760),(1025,30226503176130749723328530),(1026,2535600812172468987102537921609757),(1027,1071983718934585510),(1028,1099011915513651410),(1029,130854769131574),(1030,562985691307573277),(1031,1080985970856861853),(1032,138554371817693),(1033,990910679237533849),(1034,563012083009732682),(1035,30226503194151745571012633),(1036,869297544769020057),(1038,1089974476467519658),(1040,463919145969704985),(1041,131953878499355),(1042,14564294809),(1043,596759037696210881538232156185),(1044,58830046847005),(1045,65289410557456870878118033),(1046,32437740740630),(1047,139104932790485),(1048,999920077045473433),(1049,130857387704518),(1050,47832447057946),(1053,101708516966422),(1054,1139532765475348633),(1055,127005875183766),(1056,12282175623),(1057,48384350666807),(1058,8966176068551893532811),(1060,544997684231815238),(1061,544971293066715168),(1062,9150584974039846224024),(1063,9298280542512569057464),(1066,1049401942277414999),(1068,16175161566),(1069,869297544366366874),(1070,9298240006267967627473),(1071,8117288054694178029595),(1072,76471457997153916479946886),(1073,544983387359035417),(1074,58829979664443),(1075,128106058088608),(1076,1499303),(1077,1071952929722081323),(1078,109413756493959),(1079,136904768684215),(1080,30226503189645946853589026),(1081,1135044011537268920),(1082,50583642390587),(1083,1121518363744641169),(1085,34457706651298202059554834),(1086,133606435250374),(1088,101167352135815),(1089,1022383643450728518),(1090,1121499123901980838),(1091,12282372246),(1093,133605830647955),(1094,15772475614),(1095,1121527164602958040),(1096,8929296115395498295479),(1097,1094503917638443208),(1098,1071984270166999240),(1099,1116992773347090489),(1100,50031806079018),(1101,517964540790104090),(1102,1094503917571096746),(1103,9298276039463033012434),(1105,103908211359776),(1106,130853696299051),(1108,9150620950603217190999),(1109,47832514355250),(1110,2535600816102142132265419658395682),(1111,30226503189645946920689698),(1112,132506923540685),(1114,127005405601962),(1115,1071986469458690252),(1116,563016478237302816),(1118,864774697379110967),(1119,563000535318700064),(1120,56630687957066),(1121,7674768868804790558865),(1122,56630755123282),(1123,30226503189645946920697890),(1126,2454431560583041301546289728946210),(1127,14832697501),(1128,9150404801458388541473),(1129,999917878492332189),(1130,76171477315273468178522258),(1131,292766414929133593),(1132,409875398537773085),(1134,477437642238345234),(1135,1085489570752209041),(1136,16175128798),(1137,1139544312495554773),(1138,66497229585940075653529739),(1139,9150404801458388541468),(1140,1824007881293578267),(1141,30226540101150691603791898),(1142,15089999657227778498594),(1144,122059549286545),(1145,247614305093047990156351782930),(1146,68726658129949),(1147,133605831155925),(1148,30226503194151745571012630),(1149,1085498366308745392),(1150,73448811145479500027363354),(1152,50033617772569),(1153,1094503917571219660),(1155,9187451394952519974969),(1156,8781704123664878059658),(1157,562985691509030944),(1158,1085498366040080493),(1159,57181517660247),(1160,1085498363825406097),(1161,6899911046515867697290),(1162,1058470169796796554),(1163,999917878760439953),(1164,106113610752145),(1165,9298240007917839073484),(1166,309519165997517732023196090402),(1167,1094478076094660755),(1168,66526292623385),(1169,68725584314397),(1170,8117414157133615882380),(1171,544999332492271641),(1172,563012083009781840),(1173,247615514129584100224161562642),(1174,76171292834334579537576138),(1176,1135044011537178840),(1177,103366642786331),(1178,66498742345056558871937164),(1179,9335169527061367455961),(1180,563013732679901276),(1181,76171477315286115515269330),(1182,131953946189936),(1183,122106119917491674992246818),(1184,1121527163595980975),(1186,112434676561689027271131220),(1187,6241755206),(1188,282281462117732077247570395170),(1189,869297544165040273),(1190,222108463186019),(1191,1121527163595907225),(1192,58830449516621),(1193,8154397742012795330696),(1194,1071983720075436198),(1195,1139516821147566234),(1196,8929066404872709161106),(1198,9298023807094353002650),(1199,8966176069101917806726),(1201,563013732276854829),(1202,8929066404873044705419),(1203,8892389114248965783727),(1204,76171477315285565692346578),(1205,1040432681274695830),(1208,9187451427389522673712),(1209,517946396499173414),(1210,134706416558269),(1211,105563586428961),(1212,1121517817747382456),(1213,1139547611231699154),(1214,1139547611231699156),(1215,1094503917638443174),(1216,48384350765111),(1217,1080966175620202523),(1218,136905574211810),(1220,562985691509047338),(1221,297269464196800530),(1223,923324245609709713),(1224,9298244509317503516857),(1225,824256600088977543),(1226,1135043461848514738),(1227,129205167063215),(1229,132502963740838),(1230,34760307054594133097775138),(1231,1071983720075149446),(1233,126456722677824),(1237,130854300287151),(1238,15973425327),(1239,12416573610),(1240,1099011915781652655),(1241,1085498367650988208),(1242,129204428857483),(1243,1581239),(1244,58829979648070),(1246,4464621029226292117529),(1247,9298158931028374454428),(1249,6493974575657780330632),(1250,1139544862251368636),(1251,122607291736199),(1252,102265050603547),(1253,1058448728514551943),(1254,138553297805468),(1256,1085498367852429517),(1257,14228791441),(1258,1071953480082710663),(1260,100065759412247),(1261,544997684567400496),(1262,134705611301043),(1263,562999985562935346),(1264,1135035761441079388),(1265,1135039612953878729),(1266,9150422813657874776121),(1267,1139547607875936432),(1268,1085489570752692436),(1269,9335146978822566682758),(1270,58830046847002),(1271,8781708649255476093074),(1272,116562394153159),(1273,112163810771143),(1274,544999332425162777),(1275,9150422813659485626426),(1276,1116992773347287094),(1277,1053947871424413722),(1278,7718191139),(1279,131955691233424),(1280,138554169589835),(1281,15503966383),(1284,15772401839),(1285,517972787999858726),(1286,101167352037399),(1288,9187550532976516661423),(1289,819740900195745819),(1290,9298280541963954241712),(1292,6936818041062713122950),(1293,16175055023),(1294,130854166069423),(1295,57181517570086),(1296,14027415690),(1297,1135033558256771143),(1298,517972787932651562),(1299,9298276032309361516649),(1300,134156727894237),(1301,9150675058121249792105),(1302,9150639029324163661929),(1303,1134973634403524694),(1304,1135040155125456982),(1305,58830449500202),(1306,1085496715766096047),(1307,58830046847009),(1308,124806986326186),(1310,9298276039463032807607),(1311,76171477315285562806436023),(1313,122106119917489475700408349),(1314,1053967122341159057),(1315,76171477310785259364548664),(1316,2292182188483658372653995285299218),(1317,9150404784419448447030),(1318,136902151209135),(1319,517963990832963609),(1320,500184299868763656465291255862),(1321,1842008533760188443),(1322,9298023770806375309376),(1323,1094477526137757831),(1325,4464630029828476837910),(1326,136903225057464),(1327,4206154918270847049755),(1328,1040432681274720431),(1329,9150666030035837517881),(1330,1071983720075288710),(1331,1121528813266370720),(1332,20771641892937597656637687405249724450),(1333,106115221553305),(1334,12953452697),(1335,517946396499173398),(1336,101167352111254),(1337,100617059246230),(1338,12483526683),(1340,1035891143395270746),(1341,10200997911),(1342,66498447197151379519078544),(1343,102265050628118),(1344,102264782405655),(1345,12215058455),(1346,47832514355238),(1347,32439284244505),(1349,136901480038550),(1350,106115087343670),(1351,35738154885145),(1352,118761215754333),(1353,1819518574713471015),(1354,1035911484024561697),(1355,869298093920878737),(1356,106115489980561),(1357,1099011913835569335),(1358,1117027412326547608),(1360,19940793260981850140194676532354359330),(1361,837770698042949747),(1362,14966775958),(1363,1040455773703233702),(1364,842269349062525062),(1365,37783396483986936012668976),(1367,1058472918575931567),(1368,138555110105305),(1370,136903761993873),(1371,16712081561),(1372,4612230989720387510304),(1373,999917875270754449),(1374,136905573728409),(1375,1121529913650503855),(1376,74958012907485140770807840),(1377,563012083009732650),(1378,1085498367919128721),(1379,122056328028305),(1380,8781690634856765448326),(1381,133605830836370),(1382,563013732679901244),(1383,37782879880570133077647386),(1384,1094503914618151087),(1385,132506117922991),(1389,32989308665885),(1391,96768768688167),(1392,136905573802137),(1394,127005875363883),(1396,15973351590),(1398,1328616869145706530),(1399,1751936542622105623),(1401,30225580694797580572573714),(1402,1751936542890541083),(1404,15973351463),(1405,1121518366965891229),(1406,213862125977699),(1409,116010960470195),(1410,8707921672962651586720),(1411,8375646064413279936594),(1412,15972311079),(1413,1080992560946315323),(1414,4243233078744281964594),(1415,1089973376754573487),(1416,13429788193594314154028),(1420,960679253107081232129213087776),(1421,563013181447528477),(1422,136904701427887),(1424,1094477526070403222),(1425,1116992772810219577),(1426,9298239962829606625341),(1427,131951865233435),(1429,136904768684089),(1430,1958123),(1431,62871669612204502599942280),(1432,74962256253171468594249872),(1433,100615380738087),(1434,12214550551),(1435,563013182521303127),(1437,477436539572723755),(1439,32040223838850831765356593),(1441,972878135564640406),(1443,544997684231815255),(1444,1139514622124163105),(1445,1035930174715650106),(1446,4243192539750297198647),(1448,606657117106733172121756975256),(1449,4243165518152600313889),(1450,74962256289192566078259256),(1451,828762948696744074),(1452,136351925075995),(1454,9335137998015013798062),(1455,138550948364315),(1456,544997684231733304),(1457,1103450635766685788),(1458,8892402621749044576413),(1459,9298280542510219985079),(1460,136905573720217),(1461,1071986469458690257),(1463,1071983720075288753),(1464,72544183117864100659150907),(1466,122607359090854),(1467,1080949682677350433),(1468,999913480177057945),(1469,85772108693537),(1470,1035891142120103958),(1472,1053925883809448025),(1473,1581233),(1474,1139532214712926361),(1475,74962034757124696029134880),(1476,842273747645841542),(1477,1035911485299933273),(1478,8929260009623403552790),(1479,16174735535),(1481,132503433502890),(1482,116008678514822),(1483,106114617442457),(1484,94012271190042),(1488,130854300278950),(1490,4612194984015327404061),(1491,9187564047074940698841),(1492,563012083009536042),(1493,74962256289195862197272624),(1494,139104933011672),(1495,4464630041924447559767),(1496,1116998272919207993),(1497,15973425328),(1498,85771571175457),(1499,79168796885014),(1500,50583642456123),(1501,102265387196474),(1502,16174817457),(1503,16174686353),(1504,85767947296801),(1505,105563586494497),(1506,1135012669683630113),(1507,1094443435035156509),(1508,136905372475552),(1509,999917878022512785),(1510,136902151102624),(1511,7674638256168789745804),(1512,563012083009732699),(1513,74960485185570012660121622),(1514,106115087147062),(1515,50031470288921),(1516,9150404801464227528795),(1517,8633859946850014077069),(1518,8965964399369407144070),(1519,1094496219781619895),(1523,133053860290674),(1525,15973351594),(1526,133057081909362),(1527,1974511),(1528,517963990765748250),(1533,891389672560147689193912197218),(1534,1040432123599093792),(1539,1089973376687415471),(1544,15772115115),(1545,8855274888140710928435),(1546,15973302438),(1548,1139547061408899277),(1550,131956294418538),(1551,1139532766012219537),(1552,30226540101150691603996706),(1553,116562259869760),(1554,517946396431925270),(1555,1071887501331144726),(1556,1071984270166999249),(1557,1071962825998852256),(1558,127005875183763),(1559,106115221553297),(1561,12953518225),(1562,14966718634),(1563,522480784801194034),(1565,9187523493234663153830),(1567,7674638256168789745799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a408a842f089d 0x187c41086ce889f 0x113c38383b10fa7 0x82c39f86f3072a) (w 0x13121d8c66f054a 0x1f0c38084a110ce 0xec41fb83c50aa2 0xa8c12a87b70e12)) (q (w 0x1bec01f866f17ce 0x84c19e43b1897e 0x152414983610906 0x1ebc15d88bf0a8e) (w 0x19541fb87eb078a 0x1bec01f80710dd2 0x2ad4300433d8d62 0xcc439f89291456))) (q (q (w 0x187c0438b8c889f 0xe9c3678949097f 0x113c38087e706c2 0x1afc32a833d072a) (w 0xec437d873f0de6 0x1b3c25f86dc867b 0xe5439f87e7074e 0x14a2227c03f07ee)) (q (w 0xe9c3838a2b1762 0x12fe1ca873f074a 0x1c0425f89d30c01 0x1c243a483f7089e) (w 0xec40f5803f067a 0x1a7412a8932867b 0x8445438a8f03ea 0x18f430f80830baa)))) (q (q (q (w 0xcf4300811d0246 0x243219ec3b10d62 0x1ebc384854904ca 0xfc03883c50e92) (w 0x1802132c66f0942 0xcf401f82650b06 0x9941fa83950fa6 0xcf439f86f3007e)) (q (w 0xec65f383f884cb 0x6a4250803f06ee 0xcf433782650d62 0xfd43a48810889f) (w 0x1ac40d484c7089e 0xfc33784a104ca 0x4943984265867a 0x1c2436e8ba50d62))) (q (q (w 0x234c1e287490c7a 0x1bec01f83fb07ea 0x113e1328701067a 0x9543588a970c01) (w 0x1c2431e87c3174a 0xf143a483f1119e 0x99438086fb0cde 0xcf41d88265889e)) (q (w 0x84402743f1807e 0x1804091861f0106 0x9941fc83f10d62 0x1afc32a844f072a) (w 0xcf401f80710dd2 0x1b3c0f287068247 0x203431e811d0982 0x844149872d0e12))))) (q (q (q (q (w 0xfc038814b0c3e 0x20c20f2c12303d6 0x24c383426587be 0x1cec0f286008127) (w 0x12840d488fa83cb 0x180219ec2b7056a 0x2d841ca83f19796 0x1cfc379803f042a)) (q (w 0x113e0f286b10246 0x1ac225fc12516f1 0xfc09181e507e2 0x1c04227870687e3) (w 0x12fc30f866f067a 0x48c15a81e50d62 0x1f3c1f8444f807e 0xfc609182b5089e))) (q (q (w 0xcc449482e31455 0x1c2419e870107e2 0x48c37d873f0cde 0x1802171c1e50d62) (w 0x1b7219ec123067e 0x187c1ef863d17ae 0xfc601f82b5097e 0x794358833d0761)) (q (w 0xb8c19e83f1007e 0x48e09181e50d62 0x1034337862703bd 0xc7409141df8e7e) (w 0x2094413861e8247 0x1ac401f8071072a 0x7960918687136e 0x209438383870c3d)))) (q (q (q (w 0x1ac439f86f30f9e 0xe540918687136e 0x198c028823c85c7 0x1ba434e8779018a) (w 0x26dc358803f00e2 0x14631e81230d0e 0x18044e983a5105d 0xc763968292818b)) (q (w 0x180429b861f0436 0x1ac403880c50e0e 0x48c34389b7007e 0x3145f68700818b) (w 0xfc038831c818b 0x48c34389b70d62 0x180429b861e863b 0x1a1c4db86b10436))) (q (q (w 0x20a437d433d8246 0xf1439f840d02a6 0x54e36e83df0c7a 0xc74105833d0125) (w 0xfd43a481530e02 0x1b3a049c0c5007e 0x14dc062c61f0bd6 0xe5439f86f30c02)) (q (w 0x160c30f40938126 0x1c1c08a821b0c02 0xe5404986b1007e 0x48c34389b70e7e) (w 0x1f0c2808acc82a7 0x195426882890bba 0x1ac401f80710dd2 0x1a1c4db80930e12)))))) (q (q (q (q (q (w 0x10bc439431d8246 0x82c10b831d096e 0x48c34389b70d62 0x1464049870908f6) (w 0x20342c6863c863b 0x54c1d7861f063a 0x1c438081df0df6 0x1a1c4db86b1007e)) (q (w 0x54e04987090246 0xfe40a9844d0cdd 0x9b42c741df807e 0x1f2c08c84790c7a) (w 0x1ac403888270c3e 0x1c240918687136e 0x54c25083950126 0x1c1c337803f07f2))) (q (q (w 0xad43d7415383be 0x1c4383829503ca 0x1a1c4db86b1007e 0x12841bb819b0246) (w 0xa520efc1530cde 0x66c0ef83ab0f5e 0x1c433784a106ee 0x1a1c4db86b1007e)) (q (w 0x1bea0efc1530246 0x1b743e180510852 0xad41ee83210f5e 0xf140ef870105c6) (w 0x1cfc206866f02a6 0x48c34389b70d62 0x1802028c0930e12 0x14438082e30672)))) (q (q (q (w 0xcdc41280c482a7 0x1bcc1ca805102a6 0x11ec4b840518e7e 0x82c31386fb08ee) (w 0x19bc48582970d3a 0x1ac4206803f00e2 0x1c0402880930e12 0x1a1c4db873f0c86)) (q (w 0x2e9431e40c58246 0xfd41fd83c5023a 0x1440498709007e 0x1ac432187010c02) (w 0x1bec0918687136e 0x54e33785cb094a 0x18f42d783d11749 0x24a41b0880f0866))) (q (q (w 0x13440a9833113a6 0x172c25286010df6 0x1443218701018a 0x26dc35880930e12) (w 0x1cfc37981230d0e 0x1ba4337803f00e2 0x301a01fc6550d7e 0x1d8c4db865f155e)) (q (w 0x1d8a028c9b70cbe 0x1440a4897f02b6 0x2242028c9b70cbe 0x197c028840f094e) (w 0x2dbc4ea4071936e 0x90c124848f1432 0x1ce4253814900e2 0x26dc32f8051081e))))) (q (q (q (q (w 0x2984253842680e3 0x524028840f00e2 0x197c3b789b70cbe 0x26dc2f84051936e) (w 0x26dc0d1865e80e3 0x26dc32f876300e2 0x19f41ca89268127 0x13cc56640c5936e)) (q (w 0x54e1ef83f68247 0x77e12e89070f81 0x2c620f2c7a90199 0x10045e842e38ac2) (w 0x4c6098803e863b 0xcf613c89ab053d 0x5424b82b5058d 0x222c04b80090a62))) (q (q (w 0x17b204bc2790492 0x1144db801b1156 0x6d439a8015058e 0x82c04a80970eae) (w 0x5740a8822b136e 0x6440b68279053e 0x9e44cb829f02a2 0xcf425387950942)) (q (w 0x9c50d40458342 0x279c40e816f0cb6 0x11413c89b70342 0xe7c36f4045819a) (w 0xe441c9834f0c2a 0xcf64ca803e812f 0x3e423182f70cf9 0x13bc01f43778d06)))) (q (q (q (w 0x97c0dd823c870f 0xeae1a3838e84bf 0xec60d983430d81 0x3321f8c0271119) (w 0x219c3c94427949a 0xcd419988c68853 0x1b7c17b84e30bbe 0xb0c37e86570dd6)) (q (w 0x1c0c25286f50da2 0x29b2199c7b30942 0x23dc407444d8342 0x16fc01f444f913e) (w 0x1ab409186ae88ef 0x1d9c14a448f8d6a 0x125e34d86af0e5e 0x14dc35a8bc70d4d))) (q (q (w 0x12fe3168bc312ee 0x1ad401f80e70445 0x18b45e189770a6e 0x55444244bf897e) (w 0x23d41bd86ac8983 0x14dc3468bc50446 0x25dc5e1862d097e 0xf145b18a28898f)) (q (w 0x594159833107fa 0x11ec5e8841f07fe 0x10bc48786368567 0x261429983ff0812) (w 0xc640664501875e 0x151c19083150ee6 0x274c1fe83c507c2 0x18e428084f10a12))))))) (q (q (q (q (q (q (w 0x2f1411183730566 0x131c08787670a6e 0x42c4bb8bc3075e 0x43c1b94315806a) (w 0x2ec0ab89c286e7 0x14dc2c189bf06fe 0x2f0c4bb80170216 0x5c15c8b2e898f)) (q (w 0x14044a983e08a03 0x18a2280c01707ca 0x43c3b388d10a36 0x14dc5e283150f2e) (w 0x146e2ae8bc312ee 0x210c197839b10e1 0x1aa433b89a31246 0xd428d862d0c92))) (q (q (w 0x14dc5e283150f2e 0x52298cbc312ee 0x14c4048800d02a2 0x5c111810b058e) (w 0x18e2006cbc312ee 0x42c08787670566 0x18b447a86ac802f 0x88c29b8bc5002e)) (q (w 0x3200bcbc312ee 0xce45108017125a 0x14041fe8331067e 0x25dc29b8009098e) (w 0x12ea006c10b1786 0xf0419483399612 0x30c1e684310efe 0x18b435786ab1346)))) (q (q (q (w 0xc543cb80350a36 0x25dc29b8bc50aba 0x5c406644c79786 0x1e2c19083fc8a03) (w 0x157428084730936 0x25dc5e18537002e 0xcc4460449b8216 0xf141e683fd0c6e)) (q (w 0xb44228a750782 0xd4263849b05e2 0x25dc1118537178a 0xb600b810b1786) (w 0x246c15a82c910f9 0x157400b802d0812 0xc5e189770a6e 0x5840af80ba805b))) (q (q (w 0x140651b877a8937 0x12fc5d581e50d19 0x126c280871706e6 0xf14164833106fe) (w 0x160c0a583fb137e 0xd418a8003005a 0x25dc5e182230a6e 0x220c276402d8216)) (q (w 0xc94496837d0d56 0x14dc2c187eb137e 0x19426341e58d5e 0x13bc12a8409049e) (w 0x1ab417881e511fa 0x1cd41a388f50782 0x30c1e6868d077e 0xc543cb862d097e))))) (q (q (q (q (w 0x2f0c1118537178a 0x34002810b12ee 0x2d1c31b4065805a 0x7344ca83ff0812) (w 0x1d9c1b980170a36 0xb40068065021e 0xd418a87970a6e 0x14a2006c9771786)) (q (w 0x10dc19a84bb051e 0x149c29f84fc802f 0x1472016c28d0516 0x1961488219123a) (w 0xa3c14d84ff0a4d 0x1c641e385af00ca 0x18bc31a8017005a 0xb608787670c4a))) (q (q (w 0x2a6c19288430ced 0x151c3e184f10d5a 0xb3c46340658d5e 0x14fc54d86771086) (w 0xd1c354864909e2 0x150c456852283cb 0xd24032826f03ca 0xf3434683bf068e)) (q (w 0x1a8c25f86af0186 0x88c016862d0c92 0x14dc4128bc50602 0x341ca80350f2e) (w 0x3618a8bc312ee 0x2f7c0da88ab0c51 0xaec3b9828b0b72 0x1f2c23c83210a92)))) (q (q (q (w 0x27341e2810f0c82 0x2f0c29b80350aba 0xb600689770686 0x1962ae840913a1) (w 0x25dc2ae8bbf1589 0x23a41e141e5801a 0x101444f85c1068e 0x79423c845d07fe)) (q (w 0x1064032877b05ee 0x2adc3178625099a 0xae408785370446 0x2f0c006802d03ae) (w 0xd1c4b4406592ee 0x18dc3e588c50922 0xff415c839500ca 0xd41a1802d03ae))) (q (q (w 0x43c55b855d0a6e 0x42c4bb8bc3001a 0xc8c5df8bce805b 0xd0c5e1810b005a) (w 0x1402016c977001a 0x160c1fd88251162 0x42c11183cd0686 0x14dc5e2862d001a)) (q (w 0x1960168bc312ee 0x1404267815b0e4d 0x19429b8bc5079a 0x25dc01682230c5a) (w 0x22aa032cbc3001a 0x6d4421841d0a42 0xffc33b86ab1346 0x1ab4179880909d2)))))) (q (q (q (q (q (w 0xf041be87fd17be 0xd2413f83e111ea 0xf341df8065068e 0x2f1411180350186) (w 0x1aa425f85370d1a 0x12ac016862d0d46 0x364bb8bc3001a 0x21433b8b210c21)) (q (w 0x424346807f011a 0x1a9c06186a5178e 0x3431680270d6a 0x1cc2ba8032805b) (w 0x152445f8349030a 0x248c14a80e301c2 0x22c480826d079a 0x1a2a019c0c30212))) (q (q (w 0x42403f8033154a 0xc0401380c311b2 0x4241d98b3480cb 0xafc1ac40738aba) (w 0x294c1e785b50b5e 0x2fc136810705c6 0x193435c86d5099a 0x1943708073017f)) (q (w 0x179a032c301004e 0x18a4070c0cd0f8a 0x16ba071c55d106a 0x15bc04cc09905aa) (w 0x1c84071810711f2 0x190431c82f70afa 0x189431786350c66 0xc04016800d00ca)))) (q (q (q (w 0x23d43624065804e 0x19431886cb0da6 0xbcc1e04065804e 0x75e1e680c30066) (w 0x18e436586d90dfe 0x26e419883ee83cb 0xf141c586230c0a 0x1b4c1e18109061e)) (q (w 0x23d417b80c31052 0xf44240854884ff 0x1b841368073017e 0x2fe013827f0d8a) (w 0x5a204cc09911f1 0x120458c841f04d6 0x15842c980990796 0x32408388e90ade))) (q (q (w 0x1904071857d0196 0x18bc31a86310c66 0x1940f280bf0c4a 0x196013800d005a) (w 0x72c04cc1b10405 0x38e0e5895c817f 0x75c47e81cb0225 0x38403983cd04da)) (q (w 0x1ce016855d001a 0x38659a800d0211 0x9c0b4c2850199 0x75c07080bd1392) (w 0x6c032802d001a 0x2f40b48a7481c3 0x384314808d0212 0x6c0328027001a))))) (q (q (q (q (w 0x1b8446c868a81c3 0x9c00680e10c82 0x38c53a40e18036 0x38e0708027017a) (w 0x1434032816f1471 0x3405f80cd01c2 0xa4a05fc0e101c6 0x1dcc35081698fc6)) (q (w 0xb40068073017e 0xb607180e1004e 0x1aba039ca850bd9 0x1c03d40bf89d6) (w 0x24d418f8a7d0072 0x1be412587048073 0xa0403d802481c3 0x5be0c2848881c7))) (q (q (w 0x2ba0ebc03b0a71 0x1dbc06641e587d2 0xac0e884730816 0x3ec1ae80db09d2) (w 0xaec189831f124a 0xb41f683e50aba 0x794013851709ba 0x66c25d85fe8057)) (q (w 0x13a40e881ff02c6 0x29f405c807706ba 0xac15a82e50046 0xa0401c83e90662) (w 0x1e2c1f283ed005a 0x9c0f285170fce 0x18144ef85ee8057 0x36c0498baa81b7)))) (q (q (q (w 0x7fc0b1819b0bee 0xd7405384e9036a 0xcc45a1808f004a 0x9c1f683e907ca) (w 0x1f9c0f2842f005a 0x2a145848596814f 0x157459186050bde 0x17c406dc113004e)) (q (w 0x29c07dc1e50bda 0xb414080390056 0x9c28b83e507da 0x89407d402b83ca) (w 0x9c14080390056 0xae01683ed07ca 0x144a01cc1110bc9 0x136444d81bb078e))) (q (q (w 0x17cc279825d0196 0x17fc2f486050bde 0x17dc1a786030be2 0x9c0f28113007e) (w 0x2e2a015c02b0fce 0x57c0a886030856 0xb0c11581e50aba 0x44c1c9838f057a)) (q (w 0x7d42f640a78056 0x29c1a384e9036a 0x145c4db81130896 0x82c01381e50056) (w 0x3ee5c182a4814f 0x29e1f6802b014e 0x92e01583ed01f5 0x2a0c21582bd012d)))))))) (q (q (q (q (q (q (q (w 0x1574115815f02a2 0x44c206824b136e 0x79401580a7007e 0x4d43c080cc8457) (w 0xac4db820b00e6 0x2cdc516424b8226 0x10bc61480fd144e 0x92c152819b0976)) (q (w 0x15741158b6b01c2 0x1e2c0f281130662 0x9c1f6802b0fce 0x332015c0a7007e) (w 0x29e01589ff171e 0x3342f881a91855 0x27fc05385ed01b6 0x7941f6855d0056))) (q (q (w 0x29e0d484288057 0x28da06dc55d146a 0x17f43d2841f0a82 0x664394829102ca) (w 0x84c03981351612 0x17dc302801b0aba 0x1ce01380cd0bda 0x2cdc115c2b3007d)) (q (w 0x92e00d83ed07d2 0x17fc125829d0bf9 0x33403985f101b6 0x794301802b07da) (w 0x1ce2fb80270c0a 0x36e01f81cb0e29 0x9fe042821b14b6 0x179a142c1e10c75)))) (q (q (q (w 0xb5601f834f1246 0xe0c5a1808f06bd 0xf9401380790a22 0x1cc0f283ed07d2) (w 0x201a16ac2d50fce 0xd142d2825303fe 0x24400481730102 0x21742068c2d107e)) (q (w 0x2cdc16a878b0bfa 0x1cc01580270aba 0x2060138605007e 0x243a288e50fe5) (w 0x1e45a18091011e 0xfb41f483e50fce 0x1cc01589b7005a 0x119404788d485ab))) (q (q (w 0x79416a89ff004e 0x17da16ac0730056 0x2062fa82d50102 0x17d4301827f0bc9) (w 0x79403980710056 0xd42015c5f70102 0x101c2e0856d11d2 0x4bc61a8165083e)) (q (w 0x138c37c4071855e 0x66c25c885d0de2 0xac1a1833100e2 0xacc3784071804e) (w 0xcc401384e30dee 0xac1a183ed07d2 0x9fe51686f88103 0x1c65b5847900e1))))) (q (q (q (q (w 0x10bc614808104fe 0xac1a181e50aba 0x157403842af899a 0xb0c3be4071899a) (w 0x1c437c86ef0976 0xd0c198855d0102 0x332038c2af0056 0x1c46148155154e)) (q (w 0x217436c40718aba 0xcc421780819252 0xd0c36d80270dc2 0x10c404042af8056) (w 0x1b6c1578c290dae 0x157403886df0dc2 0xd0c0f28331004e 0x143400d40718056))) (q (q (w 0x9c42e40818226 0x1bba16ac02b0686 0xe02171c27f143e 0xce417142e585ee) (w 0x157407e82e504fe 0xb5407081e50662 0x9c0158343007e 0x270c5538bda81fb)) (q (w 0x5540ad80410f1e 0x59407e8c2902c2 0xb5401583ed0aba 0x30a40ad8c348083) (w 0x115c51642e38aba 0x30d40cd84b90976 0x38402082e301fa 0x9c038803f05aa)))) (q (q (q (w 0xac1a181e50662 0x11ec0be84608083 0xb5436582f70246 0x26dc01f86a51172) (w 0x1b4436680810466 0xd400d86d30d8a 0x9c20880410226 0x106015834303ca)) (q (w 0x1b345e882d50d95 0xd0c01386d30d8a 0x1352038c0410056 0x1a0a07ec34f09e6) (w 0x277c34c850d041e 0x48430d417d8db2 0x1ab44db868310c6 0xfc1ba81b502fa))) (q (q (w 0x1bf437f89d301fa 0x10401581e50db2 0x67a0bec02700e2 0x1040158a3302ca) (w 0x22a20bec2d502fa 0x5f436d82af1852 0xac1a181e50aba 0x1b12020c0710082)) (q (w 0xc1c2a140719152 0x15bc2d982f9128e 0x30bc353417d865e 0x12e42a2819b0512) (w 0x200410581d914d2 0x135c1a9817d070a 0x102401f84f309aa 0x193437086db00e2)))))) (q (q (q (q (q (w 0xffc36286df0d72 0xd0c02089d306c2 0x9c19881e50056 0x12142a1407188aa) (w 0x3241a8417d8796 0x30c0c18030833f 0xf042a483110972 0x16bc2b983cb090a)) (q (w 0x67c401856f0ace 0x1024378864f0dc6 0xaa41ff80fd007e 0xef2018c2bf0586) (w 0x67c401856f04c6 0x1bd4204803f069e 0xafc01886eb0cae 0x1aca018c2a90586))) (q (q (w 0x8fc12a825d1532 0x794015869f0196 0x98e25e86ae841f 0xabe34d88490d2d) (w 0x97412a8a9904c5 0x1041ff802b0686 0xfc20482af1132 0xc641ff820f01fa)) (q (w 0x3343c5847302ca 0x1c4018832f05e2 0xd0c02089d306c2 0x9c19881e50056) (w 0x23c3ed40318aba 0x157458385030292 0x3340208409007e 0xffc3508b4d0d16)))) (q (q (q (w 0x102401f834f004e 0x248431182e90082 0x1c2c204803f069e 0x1c40f28031019a) (w 0x1072107c0270082 0x83c51386f71446 0x1041ff80310e0a 0x9c0f2802b0686)) (q (w 0x12d4160891c8063 0x182a107c4311092 0x135426b857f06aa 0x2ff401f8a3104d6) (w 0x22e410786c90812 0x8cc0f589b70d4a 0x1adc32586d10d9a 0xd400d86d30d8e))) (q (q (w 0xffc03880310226 0xd0c02089d306c2 0x9c19881e50056 0x4600881f08063) (w 0xac19f81130036 0xc4205840f0aba 0x157400840718082 0x102c207802b067e)) (q (w 0x145435640118082 0x200a0f8c20b0426 0xcbc421820f8736 0xe6c2d442af857a) (w 0x10bc25a85250a52 0x2a1409a82af0856 0x1aec0cf80cd03e2 0x1a0c37e86510dca))))) (q (q (q (q (w 0xac4e983610496 0x102c2ae833103ca 0x79603880410062 0x3343b689930591) (w 0x6d41d680790936 0x1a6412e80cb047a 0xb415989b70d5a 0xfa40f289b70022)) (q (w 0xac4e9833f07da 0x104018840b081e 0x66c0b28c348023 0x1b6423d872508be) (w 0xcc402083ff0022 0x12042d340118062 0xbdc15f845d033e 0x194c37386f91372))) (q (q (w 0x1c400886db0d7a 0x1044e9836107fe 0xc4198802b0686 0x67c524845c8023) (w 0x1bfc50089b9057e 0x196436186e10e0a 0xc400886d30dda 0x1044e9836107fe)) (q (w 0x9c198802b0686 0x6fc1068b3e8023 0xc63b0803e8057 0xfa020c4e7007d) (w 0x13a401f407189ca 0x7c6204803e83cb 0x103a125c735007d 0x137c01f42af899a)))) (q (q (q (w 0x75626681d48567 0xfa160c35b007d 0x142401f41cb8396 0x73e0e7803e8593) (w 0x10320e6c1cd007d 0x13343e842d5899a 0xbe644f803e85c7 0xfa183c7e9007d)) (q (w 0x24ec01f431191c6 0xc5638b803e8627 0xfa18cc7fd007d 0x137401f431f86ea) (w 0xc8e26689368643 0x213a192c8f7007d 0x13342eb4335899a 0xd46496803e8673))) (q (q (w 0x19c21aac4cd12c9 0x13344ba435b899a 0xd86481803e86bf 0xfa1b9c91f007d) (w 0x26c401f43758ebe 0xe0651e803e86ff 0xfa1c1c893007d 0x172401f43b394ae)) (q (w 0xf9651f803e879f 0xfa1f4c4cd0cb5 0x2b2c01f43ed9536 0x103644e803e8813) (w 0x2072207cabf007d 0x13345234429899a 0x45626681148897 0xfa22bc4cd16cd))))))) (q (q (q (q (q (q (w 0x133458744739012 0x126e26688908923 0xfa25cc59b007d 0x133449844bd97ba) (w 0x131e2668c18897f 0xfa267c7f3007d 0x25f401f44d992be 0x137e4bd803e89bb)) (q (w 0xfa236c4cd08d9 0x13343ee44e59452 0x1196232803e89cf 0xfa274c4cd12b1) (w 0x133402e40138026 0x17e266805e80bb 0xfa275c9eb007d 0xc2401f44ed95a2))) (q (q (w 0x636266818c8613 0x124a224c4cd0891 0x2eb401f4493899a 0x13f6286803e89df) (w 0xfa028c4cd00a1 0x113c01f44cd8b72 0x36006803e889f 0xfa032c065007d)) (q (w 0x20401f402d805a 0x20659185f0807f 0x1ce1fb807307f9 0x1a9a27fc72f0d35) (w 0x29a280c6ab144a 0x2aa412840a78942 0xf344f6450386e6 0x143627985248a13)))) (q (q (q (w 0x117a288c4f10a8d 0x29e422f45138802 0x107c341451b883e 0x14860928a7a8a3b) (w 0x139a294c4311415 0x149a298c677037e 0x17b2299c1e509e2 0x1974541853f8a6e)) (q (w 0x150633e801b072a 0x16422a1c3af1505 0x15462a1801b072a 0x11e434283370995) (w 0x8842a2819b095e 0x19f2110c42f04da 0x167a19bc79f079a 0x88419b826f04e2))) (q (q (w 0x19fc5418085104a 0x292c29186290c8a 0x154434488010036 0x8861ca85410d16) (w 0x292c30680c51761 0x19742a886891002 0xe542a0868b0442 0x290c19b40c58036)) (q (w 0x31441283010b76 0xe441c782d30696 0x292c40085230442 0x150434585510d12) (w 0x191433f86290036 0x2672062c3950cf2 0x8861c8838f05a6 0x167c2ce896315f9))))) (q (q (q (q (w 0x158c26a81bb043a 0x8843c3838b0586 0x19fc14388190cea 0x13cc291820b0c8a) (w 0x6c04d83951002 0x8764128301018a 0x17142b484870871 0x88612e85450ac2)) (q (w 0x100c21c826b0245 0x16642d585bd0afe 0x135420d82210386 0x19fc1c582d30ac6) (w 0x13cc29186790c8a 0x22c1ca88010432 0x9be3c3801a8443 0x16bc1e988ed0f3d))) (q (q (w 0x88432e838f0696 0x87433b826f05a6 0x19fc412801b0602 0x31406e86790c8a) (w 0x8761ca84f30a46 0x2ec408f8a8d0549 0x1464400820b043a 0x1642062c0c5072a)) (q (w 0x1a241d7801b1506 0x1a2a062c395018a 0x2002062c0c50a82 0x434314421d8416) (w 0x14fc30683df0443 0x14dc110860c84df 0x9f43e685568443 0x44433b802711e2)))) (q (q (q (w 0x42c29b860d0442 0x1832110c5ed04de 0x9be314810d17aa 0x9c61f780110b05) (w 0x18a4137810f0ced 0x209438883fc84df 0xb4e563826e850f 0x1e8219bc98f1049)) (q (w 0x1e82079c07901e6 0x7c4678079015a 0xdc01e838880f3 0x17b201ec01f119e) (w 0x55c14340ad85a6 0x740218049006e 0x209407980b28087 0x42c0214037806e))) (q (q (w 0x17b4056801104de 0x19dc0ae8c2e815b 0x2ce056860d0222 0x19da079c1b503c9) (w 0xf2c45742d38222 0x11cc341867d146e 0x248423383910d02 0x1a2c322867f1506)) (q (w 0xe54056860d0442 0x274c1b88379018a 0x6c08588770d12 0x2cc024826f0022) (w 0x6b416940498216 0x17b4056860d0092 0x44454686768093 0x17b2059c0ad0c1a)))))) (q (q (q (q (q (w 0xfdc1fd88cf067e 0x1392169c26f0216 0x145c340868303e2 0xf6432e84670456) (w 0xff433e801b13f2 0x42c16980111506 0x2b413782210d16 0xf745b242d38092)) (q (w 0xd0c1fd83fd0aba 0x9be137810b0bda 0xb4c088876b0ced 0x124059826f0d0a) (w 0x126056860d0216 0x13a056c34700e1 0x19d44a586771762 0x2141cf8713019a))) (q (q (w 0x19e4322867f0136 0x12e204dc6890092 0x9540cd8675187e 0x12414982970f82) (w 0x7419b80ba8167 0x30fc3a2800900ee 0x442ae811d0e9a 0x5ec11f40bb8346)) (q (w 0x9744ef80cb038a 0x82c05d86751216 0x12433f88b90166 0x18340cf86890022) (w 0x6c013868b0136 0x19da059c11d0cfa 0x26c30680b3172e 0x33408e867d0036)))) (q (q (q (w 0x14e42ae89ac8167 0xff446782ed0166 0x2ee0d18011023a 0x2ec0e2c8c30f9d) (w 0x3340598011023a 0x111416a81888167 0x1ba05dc35b01aa 0x1a24525879f04aa)) (q (w 0x2ee417886750176 0xf1446783dd077a 0x2cdc1a783fd0d06 0x19f400d80b3018a) (w 0x157401380110d16 0x47455d40b3823a 0x183404d867c8177 0x47443b8ac70036))) (q (q (w 0x2a0c389409b8166 0x1fd454e40b38092 0x26e04d85ec818b 0x46e08d82770fc9) (w 0xd9a0c4c0271405 0x15c42ec85cd01b2 0x7ca06cc20d0afe 0x6bc31541f38272)) (q (w 0x197430a41af8c66 0x2f2c1ca81af021a 0x88453d802716f6 0x2f0c0228035136e) (w 0x6be1ef83c50e92 0x25dc0d7810b1709 0x9c1a681ae8443 0x13c407941af8442))))) (q (q (q (q (w 0xd2c1b684d481e7 0x9be27989f48443 0x2dd2169c92b0779 0x5c415742ed8292) (w 0x19720b8c009133e 0x123c359433f872a 0x10fc5d380d48697 0xadc22282e2869b)) (q (w 0x1dcc3e386b485c7 0x18a41e6889a86e3 0x144a1bcc68b0cfa 0xcc425a438988f6) (w 0xfbe1ca85228717 0x1a3220dc2770545 0x29a1b8c3710ee6 0x29e0d482a304f2))) (q (q (w 0xe4c1b1805910f5 0x9e608482c308ce 0xa4c14a836d1541 0x242a151cacd0f86) (w 0x10e612e87c10056 0xab415582a90bbd 0xaae51c83808553 0x1ae2156c3250641)) (q (w 0x2b6a154c6b70552 0x1e3414b443f84b6 0x4c40aa831488e7 0x9c2a583f48263) (w 0xc544478312862b 0xbf4190800706ba 0x103401882bb05b6 0x7c4251831706c2)))) (q (q (q (w 0x27cc20640318262 0xadc09884a3062e 0xe0a018c1f10062 0x27c403883130a56) (w 0x1c61f8813103e2 0x1c40f884a3111d 0x1c44f8831280e3 0x128c45b82b500e3)) (q (w 0xb6e1f8813103e2 0x128c16d82b9116d 0x110c1c142db83e2 0xfc415c8351056e) (w 0xade01882db08d6 0xadc1f880710261 0xd440a789b280e3 0x128c15a895505be))) (q (q (w 0x11ac1f8813103e2 0x1c415b803105b6 0x20cc3fd888e8063 0xc003835d05f2) (w 0x4fc018817680e3 0x11145d8407180e2 0x82c21282a1016a 0x2341c98a85057a)) (q (w 0x2252098c8cf0136 0x27343a385170a5a 0x13941f3855d005a 0x9542a389e083e3) (w 0x7c40a183c50262 0x267c09a807108ee 0x1a4077800500c6 0x157418c834706ba))))))))) (q (q (q (q (q (q (q (q (w 0x13c401f83e307ce 0xbe2031c03109ca 0x157418c8063111e 0xaac066406387c6) (w 0xc243a283b30282 0x1c602f86a480d3 0x2502077c18b0d35 0x2c7436b41318aba)) (q (w 0x2141c88467057a 0x4c41ca83af0c2a 0x332098c6c5019a 0x8b40a886a708e6) (w 0x4c62ae81310416 0x20d40fc8a5f1509 0x15743ad418b8552 0x1a9c088861483e3))) (q (q (w 0xff422888ce8557 0x8c401683af0a72 0x441d7876b056b 0xa940d685f6856f) (w 0x42c15b82ab045a 0x2f3406641318262 0x17c215cc10b056f 0xb40e280398072)) (q (w 0x33415c810b0022 0x103c0bc8672838b 0x8422882ef0596 0xe41ee88cf138e) (w 0x4401683fd0fb2 0x7143eb82c90216 0xad2010c2b9019a 0x84085876b0022)))) (q (q (q (w 0xad2010c021075e 0x56c535802d0232 0x8c400883af0a72 0x1fc1038a8282f3) (w 0xb0c2398668838b 0xe1c1a383931346 0x2a0c04d81f5036a 0xb4105822702a2)) (q (w 0x22ba103c55d0816 0x1b8c37886f702fa 0x8c6233838f0722 0x1c8c0e684fd01c5) (w 0xb4013807f1506 0xc84278823101c7 0xe5419283eb07c6 0xfc237820703ae))) (q (q (w 0x5e401081310816 0x205c3654207804e 0x188a118c61b0dca 0xad637686d3102e) (w 0xad440a88b50cd9 0x8c417b8a3302ca 0x30ec215423188de 0x111c2ae82270286)) (q (w 0xc041ff82308287 0x75c3fb839505ba 0x111c2ae8027142a 0x5e409882071766) (w 0x8c6013855d142a 0x8b415283eb03ad 0xadc10341d78462 0x55c0ad853907d6))))) (q (q (q (q (w 0xfac15b420783ae 0x8c60ab815b0a72 0x8c401688430135 0x50c215801b057a) (w 0xe540a7855d040e 0x75c0ab815b0a72 0x24d412a81fc8287 0x2f240d28499005a)) (q (w 0xfac1f183a50286 0x66c0ab815b0a72 0x5e4010855d03ae 0x183a0a1c011004e) (w 0x84412a80bd16a2 0xa5c14a890b0212 0x26c1c889a31446 0x27bc06b41d7804e))) (q (q (w 0x73400589dd00f6 0x5e42ae88870402 0xb40a18031004e 0xf8c1f58535029e) (w 0x55c0ad8539074a 0x2c0eb801a8017 0x14d41ca83eb07c6 0x55c0ad81c50a72)) (q (w 0x5e4010819b029e 0x2e01681430062 0x233c2288bb30a71 0x1ee008855d07fa) (w 0x1c4c23382e90d2d 0x1ee03d8395019a 0xf8c1d282b301c5 0x7140aa87550a6a)))) (q (q (q (w 0x1fc5418a8b044e 0x2c016817900f6 0x4c401081430062 0x2c1f580ae8017) (w 0x6c27680cc8017 0x2e0a1800b0226 0xfac141875503e1 0x6845e68a4d023e)) (q (w 0x2c066822d004e 0x8443e0400b8286 0x107416885228043 0x251c2d3407b886a) (w 0xe6c1cb8803077a 0x193a057c2a9069e 0x38e094812f0846 0x157448a87a306a9))) (q (q (w 0x50e59b86f68263 0x1b5c3648155804e 0x130443741578dde 0x15743d541a1844e) (w 0x75e15488f2838b 0x7c616a870d0199 0x1abc27f88d70985 0x4240418685136e)) (q (w 0xaa434d86e70ca6 0x1abc27f82928107 0x125c0dd8af283fb 0x1b9c329823d047e) (w 0x80615484ff0d36 0x22ac0fc856d1525 0x802103c2a9011a 0x20c37c42019306)))))) (q (q (q (q (q (w 0xde01e80368107 0xcbc01ec3b51189 0x1eb2118c6f10eb2 0x3ca141c11104aa) (w 0x24844938863068e 0x2ec3668703072a 0x17fa159c5ff10ee 0xae630e82b5958e)) (q (w 0x4c2af42b38566 0x1a6c3c486cc8027 0x1abc08886db0026 0x18741598685136e) (w 0x20ac15d42b3856a 0x1b4160898f066e 0x1b603b85ff03ca 0xacc15ac11d0bfd))) (q (q (w 0x75c1ca88428567 0xf141e383cb07fa 0x210c16c87408583 0xcb443884070062) (w 0x2ee41e089ed1616 0x42c2b785c30582 0x194c34d88230b2a 0xb6e15486db0dce)) (q (w 0x7402580f504e1 0xa442ff819b131e 0x5e403b811914c6 0x1abc12a82830c3a) (w 0x344125885b06e6 0x1c002868505b6 0x1c143668011009a 0xff200ec2b3004e)))) (q (q (q (w 0x1b428b8ab106fa 0x44430e808f0e9e 0xacc01380110216 0x744db86af039a) (w 0x97425e869a80db 0x26dc357800504aa 0x1a6c411816881eb 0x1abc03680f5127a)) (q (w 0x9c382801d136e 0x9740b4401d8566 0x1abc34d882300db 0x218207ac93d136e) (w 0x5e6003800501a2 0x5e44db80bf0d99 0x17fa0bcc0f50e0a 0x1c140bc81cd8a6e))) (q (q (w 0x44415c40f581ea 0x26dc35780f502f3 0xff441588ce8507 0x24943a282808567) (w 0x4415983e3066e 0x23c29b80370506 0x17fc088861d00ee 0x26dc35780f50216)) (q (w 0xe544c040f5800a 0x741a780f50d0a 0x3f438142838db6 0xf241ff82d505c6) (w 0xa0c1fe88cf0b9e 0x157400886cd01c2 0x46400e86db000e 0x17fc56385370e0a))))) (q (q (q (q (w 0x1c0c17182d48567 0x233c2e7826f0792 0x9c07083fd0e0a 0xa0c05d855d0022) (w 0x3d4342801d000e 0x1b342ff82b30c3a 0x2c9c0844007856a 0x24642ff401d800e)) (q (w 0x42c3b38b770d5e 0x1b3200ec007003a 0x80200ec01d011a 0x1a1449e804d136e) (w 0x17fa00ec007003a 0x4440940f58b06 0x7400380f5005a 0xf3415f88ea84df))) (q (q (w 0x26dc38286851086 0x1b9c329802d004e 0xa0e593863b0db6 0x3d2159c0330e09) (w 0x9bc1ca86cd0506 0xaca07ac01d000e 0x1b6c412830107b6 0xac4402426f8c76)) (q (w 0x1c0c0e687050066 0x18ec36d86e70ca6 0x7400686af0d9a 0xf820e6c2a9000e) (w 0xa4c180820b12f2 0x1b6c3828b250066 0x734277826f0c76 0x1b34357800d04de)))) (q (q (q (w 0xce003801d01ea 0x297416489d30689 0x8bc57083fb0fd6 0x17fa0e6c125075e) (w 0x3072117c3fb13a6 0x2c9c31d86db0a12 0x49411783d70e0a 0x8be07a80070066)) (q (w 0xe54421832d0781 0xcc4db8685045e 0x1c59386db0d9a 0x17fa019c0f5078a) (w 0x1c019802d0242 0x29ec0844033803a 0x4864db80f58d0a 0x4c0668a090105))) (q (q (w 0x484016861d009a 0x74593803316ee 0xcc5bb80f5000e 0x171a003c007164e) (w 0xaa42b640138552 0xce154856e803b 0x16ba041c2a90ea1 0xaa42b040f58552)) (q (w 0x8be15485648243 0xf4a137c2a90e31 0xaa445642838552 0xace15488e88563) (w 0x176a15ac2a91315 0xaa446642b98552 0xb7e1548a6885bb 0x2bd217cc2a915dd))))))) (q (q (q (q (q (q (w 0xaa40e342fd8552 0x74e15481d2838f 0x130a184c2a90919 0xaa42d043138552) (w 0x13e154804e862b 0x15e218bc2a90fbd 0xaa413043258552 0xcbe154854c84c3)) (q (w 0x9ca19bc2a90b45 0xaa400042738552 0x9e615482788003 0x7d2034c069099d) (w 0x307a079c52701e6 0x9c41e42a9804e 0xd7601387f486a3 0x1102132c02704c9))) (q (q (w 0x1ec45334361936e 0xe0e4b3840a86e7 0x25da19cc14d0671 0x30411f417f82fe) (w 0xf2659182928767 0x1ab434c8ab90df9 0x1bfa1e9c6ff0d06 0xf5e32c86ed0626)) (q (w 0xad21edc1350915 0xbdc519845d0302 0x7d4269838e8303 0xf8610a8087124e) (w 0xbee10982fb0a4d 0x4d40ff82e10811 0x108451186d283ff 0x266c2648135085e)))) (q (q (q (w 0x128430283430356 0x188a1f3c0cd0dee 0x2d841cf869113be 0x44c24a82ab152a) (w 0xfc628580cc87d7 0x26dc05f83eb052e 0x188a1f5c1130aba 0x2a5408884311556)) (q (w 0xfc414b8291092a 0x18444de86b28523 0x26dc05f82910d56 0x44c2ae820b1082) (w 0x1cac06640bf804e 0x188c4ef86148523 0x103638986de87e3 0xfc4042821b0222))) (q (q (w 0x44c14883eb13ca 0x2fc44081b5004e 0x9040b28c148523 0x1a9c3bf80cb026a) (w 0x1a3435586af0d66 0x22040da82911346 0x2fe2ae89b7017e 0x242406642918126)) (q (w 0x1400183390062 0x66219cc14d0aba 0x188c066825d1732 0x15743ce83390122) (w 0x32c0a68113004e 0xc2048c291017e 0x2a9c48483ff01fa 0x1a7c06681130aba))))) (q (q (q (q (w 0x9c00180910d42 0xaaa048c0bf029a 0x1a4c12e8bfd1082 0x9c4db80910dc2) (w 0x277a048c291017e 0x6940cb40bf836a 0x157406681470333 0x9ac2b440918122)) (q (w 0x2a8a0d2c8b9052a 0x3c048800b044e 0xf2c1de400f954a 0x2cdc46e409183ae) (w 0x13cc0cf84db0cae 0x10b2148c34f186e 0x25ac43689cb055e 0x15740668ba1029a))) (q (q (w 0x2e8219cc14d001e 0x3c0a683cf0aba 0xc403481770672 0xc4db8339005a) (w 0x2c342fe4003801e 0x1d9403f8209036a 0xc74365414d828e 0x1f140a641778da6)) (q (w 0x1574077806702ee 0x13f40ab80cd0466 0x50401380030816 0x15740cc4003801e) (w 0x1ca40668003028e 0xe00780cd028e 0x2b2007c4a50abe 0x2b638d88c509e2)))) (q (q (q (w 0x50635781790ecd 0x53611e81ef0211 0xa5c200825901b1 0x1be43d2890b052a) (w 0x15a20bbc6530dce 0xf1439941798242 0x7be04681128333 0x1a1219cc3c51135)) (q (w 0x1c4c00043cf9826 0x85c0f3829287d7 0x32c34641e78a0a 0x1e942f843f18d4e) (w 0x108610a8b60881f 0x14643cf83cd03c1 0x1e54537844e83c3 0xa1432043cd8942))) (q (q (w 0x108e087862a850b 0x29ba212c2d70e15 0x332216c7b50516 0x11060cd84358322) (w 0x2ec2221c4950d65 0x25da222c21b0126 0x56c21544478a6e 0x324084414f829e)) (q (w 0x11ae065806c889f 0x1032000c001186d 0x184223bc39f010a 0x2a0c036c9b700da) (w 0x11dc30a87130196 0x9c34881130a0e 0x3d40be844a8917 0x60c21785710992)))))) (q (q (q (q (q (w 0xa5c14985250336 0xe84517821b1172 0x1b1436986a50746 0x157436886130c96) (w 0xe8622480270022 0x7161cf81c50c05 0x13cc0cf88b90001 0x188430a86230c22)) (q (w 0x26dc1d081c50c12 0x122c119802703d6 0x71616083bc8003 0x180c0cf832d023a) (w 0x1b7c385865717b2 0x1d9459b894c8743 0x185431182b301fa 0xe141d0839f0c12))) (q (q (w 0x6c5418109012e 0x44224800113f2 0x6840894001804e 0x7221d0c001072a) (w 0x726066855d0e26 0x17dc0ef811d1521 0x29fc1f881c90d26 0x26dc008830f010a)) (q (w 0x401383950a0e 0x41ca81a10742 0x1b6065806c8393 0x188c03681a10c1d) (w 0x9c1ca81c90c2a 0x200c04841c98002 0x1e0c0cf83930c8e 0xcd41fe4091869e)))) (q (q (q (w 0x17dc537811d0416 0x29fc04d80910d26 0x6c22480270022 0x401383950a0e) (w 0x6c1cc839d1506 0x2c7406640918392 0xaf400d80271446 0xdec58e86ee866b)) (q (w 0xaf43b28b37019a 0xe4c19a834f0726 0x284219ac01b069e 0x3342fb803b0346) (w 0xe54048855d066a 0x60e48a830002 0x183c06682e90c35 0x188c3068595166e))) (q (q (w 0x72400d80010c2a 0x67c1694001804e 0x1b7c32b8097069e 0x2461cf8399013e) (w 0x13cc12a806f0d21 0x188c3cf834f1772 0x9c04886210c2a 0x4408583fd078a)) (q (w 0x401a8449072a 0xfc444d86a680df 0xd41e2810b0ed6 0x1bc1ca81a08123) (w 0x93c1af87d68343 0x226c3b582aa8393 0x7d40da81c9017a 0x44404881a10092))))) (q (q (q (q (w 0x42c1fe83c5006a 0x27c03783950022 0x7c2048c0010146 0x186c17888cf05c6) (w 0x2cdc1de86070c1e 0x188c1a789231772 0x9c03780910c2a 0x42c1fe83c5006a)) (q (w 0x61ca80110002 0x1a9425e821b1145 0x44c4db8003005a 0x1be000801b0da2) (w 0x5940418481083d 0xba40a281210dfa 0x122c22780cd0c06 0x1c2c3758657010a))) (q (q (w 0xe7c1ce83990dbe 0x1b5a037c02700de 0x1a62041c64d04f2 0x9c350869b0456) (w 0x686000800a8123 0x132430e406f80de 0x147c197819b0076 0x12f412a8293052a)) (q (w 0x26dc001802d0c22 0x185c00080110aba 0xe5c1cd86230c12 0x1bc30986210916) (w 0x11cc308403b804e 0x62c08d81351762 0x236430380cd0bca 0x8cc01d89f91506)))) (q (q (q (w 0x184c000855d0916 0x4005806f0c2a 0xd1c16983928077 0x145c0da81e5033e) (w 0x18fc4fc83d903ea 0x195c221810d136e 0x401386df0dd6 0x4408583fd078a)) (q (w 0xe7c051809f072a 0x68401d80350732 0x11945ca83ec80df 0xc01684bd0fc2) (w 0x30843488001136e 0x182430a86210736 0xff41e2806f0c2e 0xd41ca80110216))) (q (q (w 0x278c467409f8076 0x2f4447a861d0c0e 0xc40318b8107fe 0x4408583fd0002) (w 0xec3118615072a 0x792031c02700de 0x7d40da80a38a2e 0x40168bb107b2)) (q (w 0xe54008810b07fa 0xb0c1c9834713f2 0xd431080631716 0x1bc04f8a830076) (w 0x9542a3410d804e 0x46e105851f0542 0x7d40da84cd0145 0xe4c1a3810d0236)))))))) (q (q (q (q (q (q (w 0x2a0c0318b8b0586 0x4310809f13f2 0x42c1fe83c5006a 0x188c1ca80110076) (w 0x4005806f004e 0x2a0c1f085908003 0x197436f403b8926 0x1be10d80da80c7)) (q (w 0xa4c0848183066d 0x33204fc21b052e 0xeac07940a3853a 0x1b4a08dc215021b) (w 0x12f20d0c0271002 0x86c0d0802d1146 0x44c4db80030d4a 0xb9a0e4c01b0da2))) (q (q (w 0x19744db86e109e6 0x124c01381f18076 0x72404280010392 0x17ac37a42158002) (w 0xa8623386aa853b 0x2d2a169c4670d01 0x428383910f82 0x1362173c21b004e)) (q (w 0xb400182e71146 0xc44db82a10436 0xc400082d30002 0x854018829d010a) (w 0xa72169c0010392 0x21c10a80310236 0x21e00081c905a6 0x422189b70075)))) (q (q (q (w 0x44435a41c9806a 0x7c404e8800842b 0x9c00089b7042a 0x401d81c9006a) (w 0x119c54a403b806a 0x26dc042809d8542 0x21c01a803b0062 0x46c02441c98002)) (q (w 0xa740e48a83042b 0x21c01a803b0062 0x594519403b8002 0xfc032806907fe) (w 0x26dc352821b0342 0x1b4408986c50d96 0x2cdc385403f8036 0x7c4043c6df0dfa))) (q (q (w 0xec01f8027010a 0x66c17641a18002 0x72612e8295019a 0x1c2c0e483e50d3d) (w 0x36c34f41c98d12 0x1a240e4820b0f82 0x36e35980270e16 0x840da87150d3d)) (q (w 0x110c06d879b03ea 0xa7438581a10d66 0xec01f8085004e 0x4d40c740db8002) (w 0x180c619820b150a 0x26dc3448843057a 0xfc2ae829d01b6 0xa8206dc0010076))))) (q (q (q (q (w 0x15da0c7c21b088a 0xdbc1a3807507da 0x13c4052838f03d2 0x3742938713089e) (w 0x27c037869280eb 0x1d432686d50d4e 0x43404d406f80ca 0xfc06d818f00de)) (q (w 0xec0d080650002 0x27422280da80cb 0x401d803f00ca 0x1d6088809280df) (w 0x1bc03a810d0091 0x36c0d08065013a 0x196000803b007e 0x1f0412a84bd1501))) (q (q (w 0x192037ca830526 0xec000803f010a 0x19f4509810880cb 0x68408d80758136) (w 0x401d803f01b6 0x85403289b71506 0x36c03289b71506 0x401d803f0342)) (q (w 0x90412c85d08077 0x72c30780cb047a 0x82c10c8203036a 0x2a0c03f86210c2e) (w 0x1974018403f8076 0x1854032c4670c32 0x80c0da8290813f 0x188400084b1043a)))) (q (q (q (w 0x29601d86230c26 0xb4082803f00dd 0x1fc5418003014a 0x18540138623013e) (w 0x184422a86130002 0xbec1c7403f8076 0x4541806480df 0x185401f89b70c26)) (q (w 0x2cdc30a403f8076 0xec01f861b0c26 0x19601d80270c46 0x119c38984050301) (w 0x183a04fc2f70e42 0x1fc541806d08ca 0x1c8401985c3013e 0x1824000861505ee))) (q (q (w 0x188c032861b0c26 0x27e01f803b004e 0xfb40f280bf0c1d 0x15143de861c814b) (w 0x148c145842f159a 0x1844000855d0a4e 0x186c04f80110c46 0xfc01d80270c42)) (q (w 0x18345d881f4807f 0xd1c0f280a5036a 0x1943088001071e 0x9c30986150c46) (w 0x41401f84f10076 0x6b42f2403f813e 0x4086820b054a 0x19430686130c42)))))) (w 0x2a0c04f810b0076 0x1dc03f136e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14966521945),(1,14966775943),(3,16107331696),(5,16711934066),(6,105563586183201),(7,129204898619527),(8,1827025),(9,14942407690241203429452),(11,4464621020979015458849),(13,1491030),(14,27179368466),(16,4611978784842451255321),(18,66497856892333821558685842),(19,2072799),(20,517970588104056887),(21,2332739577933814436715941182496817),(22,122608432676978),(23,130306356682952),(24,15772475506),(25,27447803922),(26,704545),(27,5903665252851260727437),(28,105563317993505),(29,16644825240),(30,3800448163983198445643),(32,134155586650226),(33,936836693960630417),(34,16980123835),(35,8744693536428381118609),(36,12214255649),(39,247614606623436526676888199190),(40,127005874872384),(46,8855491124144945102898),(47,8633940980852282884122),(49,9150125555743046950934),(51,9150639029324297936986),(52,842273747042017394),(54,55313964620567677606559768),(55,36574249190844086058672150),(56,1053947873639006234),(57,990910677492433040),(58,100059182268438),(60,5903665252851193618569),(61,544999333499256905),(62,702645112874147868),(64,1116998272919142457),(65,8486015733747775963158),(67,9298276034508116353111),(68,102258272632858),(72,4868357728220370734428911387238458),(73,15503646784),(74,12215058583),(75,9150269670931055558678),(76,828762948695752730),(77,12215099446),(78,69520318862161009724104726),(81,15772164283),(83,8892384591956231446688),(86,68308773433764872922529879),(87,2454456318477390957416188999909394),(88,8633895944856009097242),(89,819738701172531254),(91,1949866),(93,122060287484049),(98,74962440720623204631314584),(102,174),(103,74055450753084659509764157),(106,9298280541962477576307),(107,623988277804297944960393756820),(108,1382809556954945009567326466928780366997454882),(111,58830449418317),(112,9298240005710761820247),(113,15435751459),(114,8634112156672665083962),(115,563013181447299101),(116,132506050601113),(118,547232368480420023590592848008),(119,1080964527627829306),(120,4132521061064267628578),(121,63473070155292609173970966),(122,1837523629186318408),(123,102266795638811),(124,8634112154473641828406),(125,12953518240),(126,4612231017210795745367),(127,74961592165876818852839457),(134,36574212297355938035589142),(137,1523798),(138,76171182108771461058199608),(139,106115489833113),(144,26105626642),(145,4612231017211802509372),(152,71032730835086314187382899),(153,1819509228529090594),(155,19730448423),(156,19730841639),(158,96218677125255),(160,1080985969245421601),(161,76170812655968332265775191),(162,122607291941009),(165,122059280818321),(166,2213875032562933694490),(167,130857387475121),(169,1139532766012244125),(170,69521462393670839871168599),(171,1053968771608109158),(172,824246703007891591),(180,6751801097942783492122),(181,163834346438699),(183,33853944816841031007215650),(184,589329280623054388290709930099),(186,3689592037712043761698),(187,39881586242154793436902133908132724768),(188,450388552992440338),(190,563013732679770189),(191,1085489568873054241),(192,481939042305785874),(196,16980435119),(197,34457595853724774448758806),(198,8634112118189758013490),(204,995364245246730348),(207,6107619347),(210,960679253881880512021227913248),(215,1139532212229529633),(216,10133700634),(225,11289668611578937106450),(226,283141516373685315889574127610317246840850),(227,513442246847520795),(229,102816619585650),(230,9187559534676669571186),(231,102816350888050),(233,2535600816101810032318700593831970),(234,100067571810419),(235,30226355602178709735620626),(238,132503433511087),(239,75263601827451043970506784),(240,47152719195987749615919164),(242,134154512908402),(243,921064870356476523059909754905),(246,1949929),(247,12482699287),(249,1324114369298489394),(253,1135044007845879987),(254,72542633564357355064721440),(255,559604212275131897973400461382),(256,72542633564357355266506770),(258,34760307072608531540148258),(259,35364290204922199071277074),(263,2454419177556055505889883358248978),(271,74957828291419568188260376),(272,517967839459205205),(273,105563585986593),(277,552186545419059908800668328027),(279,26374062098),(280,594280736224099930439095607376),(283,307042076882518954942866489378),(284,68727060889677),(293,842271545871089778),(303,517946396297633818),(304,170161124172583240076370522944585802842146),(305,72544035543909312361971776),(306,139101711081625),(311,309521583996802982460778840098),(312,120959970517137),(313,20771520163813724973605438880668205074),(314,307039355139028688265558638620),(316,34458186293667913147875350),(319,9150666053128802877545),(321,30226576990133590396829724),(322,9298276037809067155484),(323,515044718348641021833371558024),(332,1053947873169522752),(333,123616834470152191827386402),(336,8486367013419199496214),(337,20771621605576233774097302412956287008),(339,869295894964731965),(340,139102717714577),(341,105563317551137),(342,134155586969714),(343,15705333875),(344,309521583996843522005055995938),(345,222657211809819),(346,31888790347794),(347,16711688352),(348,307045703955143722258691358792),(352,34563173385459633361106522690157821970),(354,12027736550504988753992),(356,136905641074802),(359,62129655324743),(362,15436898419),(363,614088988508747883508341940279),(365,4868293344152406431512318366375954),(366,299613227610234533879222730786),(367,2535600817008984088945030200721442),(368,517972787932479526),(369,9298280536464919437427),(370,76170812655971631136202794),(372,15772115119),(373,4462667441652123926058495919726737),(380,213858702868503),(382,213858971303963),(385,9298194903193631940710),(387,842273746773524594),(388,307042983687595652806087106578),(389,2250768520160596983833),(391,47830903504921),(392,1139542662825287794),(393,264949393766436774370525528082),(394,30225543832837929147056160),(395,30225543832837929415491616),(396,124259646742642),(398,4612203994514123972699),(399,124259109585010),(400,134155586928754),(401,9335169523761758806131),(402,1837530777085706321),(403,9298244509318174605513),(407,170161290386944797283166628070484345298978),(409,1117019163170521208),(411,247607655078558770479090589721),(412,995358745675096090),(413,76472675203001665288863776),(414,1135043460707270770),(415,977344347165614102),(416,1085494517279613073),(421,623996742056138868812214173756),(422,76171514199768712947187827),(424,139102180843673),(426,6899902034917157068915),(427,12470512451469814947858),(428,102158438020456770957393938),(429,9298280537015010918515),(430,139102986510496),(432,12953329687),(435,112434676557185976996626482),(440,1135012671697158205),(441,1121528813265879197),(442,1139547610090455154),(443,8634112154473641459754),(444,76169041953189237910585370),(447,1099009712664731762),(448,9298276030114566692978),(449,8892366596250828931247),(451,124258908258418),(452,4612203994514123972650),(453,114906549289064),(454,1035927975759634514),(468,129204428857510),(470,1053925882802479130),(472,8892402622298062061713),(473,32989308600349),(484,9150404794861318799392),(486,343045836772220907688396159766950180216854),(487,8855274924974552252467),(489,623996741834588785449311748128),(491,623992506535341893052572844050),(493,132502896386087),(498,76171477274727327435513970),(499,138554640220284),(500,9335169525961721348211),(501,225321409567195093466133741586),(503,119305132736616),(504,105565599039515),(505,139104932995265),(513,194620672491619),(514,194621209362531),(515,194621209395299),(516,124256760512626),(518,1116958682245234710),(519,7084198309174954033184),(525,869297544232173725),(527,59380809293866),(528,4464621029226359218201),(529,837755296960430113),(530,623996741834561727563032961079),(531,16711688380),(532,846779546498056307),(534,34759015656392787813941270),(538,11812552870),(540,309519770349819128640803627040),(541,76473413581726353521352849),(542,864793393506238520),(543,35738087735325),(544,11409866801),(545,1116998270905679905),(547,1139516269311238177),(548,942181),(550,12953444505),(555,9298280511723760181363),(557,309521584144408465747216916523),(563,56630755123222),(564,9298275985029757329458),(565,6752071330963258826784),(566,8634112159971199680562),(567,15704219683),(569,8781438400284364046368),(570,122607828861103),(571,9149985928759489069081),(575,819734302857363482),(580,33853944816841031007174690),(583,623994323982949520452337795132),(584,837770698043023475),(589,8781690634856966840435),(591,1139547611097522392),(596,136904768413849),(598,9298212941231439978587),(600,517970588104065111),(604,6936818041062914310258),(607,1135044010127851635),(611,1139547061341495411),(615,842273747041992818),(616,8295815047059457006203898740097056),(622,1139547610090733682),(623,1139547610090717298),(624,97311141625888),(625,481941791085092944),(626,134155587002482),(627,70730646814484620961644594),(628,6899902032168378056819),(629,9334894770645156020338),(631,139104932790386),(638,124257364795506),(639,8855301948774091194429),(640,8486367028263948648490),(641,6936818041062712983666),(644,563008783400542234),(646,563016481593163832),(647,1139543212648243404),(648,134698563764284),(649,517973337956999210),(650,106115221545105),(653,1035891143462445098),(654,8633895941007986835498),(656,106113677058071),(660,4464630041924447559718),(664,579425458704555253046377447483),(665,7748434218219788238904),(667,16979796113),(673,136903761772567),(679,102256729079833),(681,170161124192880507379636556270046649131042),(689,563016481592983602),(692,1747451634491162658),(693,282280554353321082217820340242),(696,1842027226665943074),(701,1769969632628015138),(702,563008783401017429),(703,1805998429646979106),(704,3187043),(705,122060555886737),(706,1004405532986228875),(707,450391852064276523),(714,409875398806396960),(715,562985691509096496),(725,3285347),(726,1121530461929537689),(744,477436539572682795),(751,409875400350056518),(752,36574286196933771584348221),(753,37783396497502685851615297),(814,517963990832963606),(816,1040432681274515591),(819,517963990832963654),(821,544997684231667760),(825,136904701657263),(829,563009333223759931),(839,6494024117453442916488),(840,1116994972370542650),(864,8892402622299068825760),(903,6980165667),(905,50031738748950),(909,544999334170386520),(910,126456320278555),(911,72539681625894416395173932),(912,50032745381907),(914,563012083009585200),(915,8892389112049741201553),(921,563016481593196636),(923,1103448436743397464),(926,1139513522008596634),(929,309517654766528309329511555130),(932,16980353224),(933,1040432131183337622),(937,35738087784477),(939,1139516821147631770),(940,1080990361923018823),(942,1139547611097522381),(946,517970588104056854),(948,132506654916783),(951,127005875364010),(952,132506655121583),(954,562985690770702365),(955,8486340029205837258813),(957,1053947876390813729),(959,544997684231585830),(961,409860005374984217),(962,842274297670213779),(963,819718360006320198),(968,9150449853955188408377),(969,9298244511517399384240),(970,16040878255),(971,1116998271174115361),(972,9150639008432972570679),(975,563016481593065532),(977,1071985919098314891),(978,544971292731113504),(979,1139543212648317098),(982,292766964819165209),(986,517946946456313882),(988,864754356279836694),(989,130853629116561),(991,128100017651782),(992,562985691509096480),(993,563012083009683516),(994,130854166061201),(996,544999334170386488),(999,16711885004),(1002,8634112159971199967296),(1003,16712106200),(1010,12953551008),(1013,122060287877280),(1014,1117014767137194136),(1016,100617260679225),(1018,122060556279968),(1024,563016481593032760),(1025,30226503176130749723328530),(1029,130854769131574),(1034,563012083009732682),(1041,131953878499355),(1042,14564294809),(1046,32437740740630),(1049,130857387704518),(1050,47832447057946),(1053,101708516966422),(1056,12282175623),(1057,48384350666807),(1060,544997684231815238),(1061,544971293066715168),(1062,9150584974039846224024),(1066,1049401942277414999),(1068,16175161566),(1069,869297544366366874),(1071,8117288054694178029595),(1074,58829979664443),(1076,1499303),(1077,1071952929722081323),(1080,30226503189645946853589026),(1082,50583642390587),(1083,1121518363744641169),(1090,1121499123901980838),(1094,15772475614),(1098,1071984270166999240),(1099,1116992773347090489),(1101,517964540790104090),(1106,130853696299051),(1109,47832514355250),(1116,563016478237302816),(1118,864774697379110967),(1119,563000535318700064),(1122,56630755123282),(1123,30226503189645946920697890),(1127,14832697501),(1129,999917878492332189),(1131,292766414929133593),(1132,409875398537773085),(1134,477437642238345234),(1135,1085489570752209041),(1136,16175128798),(1139,9150404801458388541468),(1142,15089999657227778498594),(1144,122059549286545),(1146,68726658129949),(1157,562985691509030944),(1160,1085498363825406097),(1161,6899911046515867697290),(1162,1058470169796796554),(1163,999917878760439953),(1165,9298240007917839073484),(1172,563012083009781840),(1173,247615514129584100224161562642),(1180,563013732679901276),(1182,131953946189936),(1183,122106119917491674992246818),(1186,112434676561689027271131220),(1187,6241755206),(1191,1121527163595907225),(1192,58830449516621),(1195,1139516821147566234),(1205,1040432681274695830),(1209,517946396499173414),(1211,105563586428961),(1216,48384350765111),(1220,562985691509047338),(1224,9298244509317503516857),(1230,34760307054594133097775138),(1233,126456722677824),(1239,12416573610),(1242,129204428857483),(1243,1581239),(1244,58829979648070),(1249,6493974575657780330632),(1250,1139544862251368636),(1251,122607291736199),(1257,14228791441),(1260,100065759412247),(1261,544997684567400496),(1263,562999985562935346),(1264,1135035761441079388),(1265,1135039612953878729),(1266,9150422813657874776121),(1268,1085489570752692436),(1270,58830046847002),(1275,9150422813659485626426),(1277,1053947871424413722),(1278,7718191139),(1279,131955691233424),(1280,138554169589835),(1281,15503966383),(1284,15772401839),(1286,101167352037399),(1290,9298280541963954241712),(1293,16175055023),(1294,130854166069423),(1297,1135033558256771143),(1298,517972787932651562),(1299,9298276032309361516649),(1314,1053967122341159057),(1317,9150404784419448447030),(1319,517963990832963609),(1320,500184299868763656465291255862),(1322,9298023770806375309376),(1325,4464630029828476837910),(1326,136903225057464),(1328,1040432681274720431),(1329,9150666030035837517881),(1330,1071983720075288710),(1335,517946396499173398),(1336,101167352111254),(1337,100617059246230),(1338,12483526683),(1341,10200997911),(1343,102265050628118),(1344,102264782405655),(1345,12215058455),(1346,47832514355238),(1351,35738154885145),(1354,1035911484024561697),(1355,869298093920878737),(1361,837770698042949747),(1364,842269349062525062),(1368,138555110105305),(1372,4612230989720387510304),(1374,136905573728409),(1376,74958012907485140770807840),(1377,563012083009732650),(1378,1085498367919128721),(1379,122056328028305),(1380,8781690634856765448326),(1382,563013732679901244),(1383,37782879880570133077647386),(1385,132506117922991),(1391,96768768688167),(1394,127005875363883),(1396,15973351590),(1398,1328616869145706530),(1404,15973351463),(1405,1121518366965891229),(1409,116010960470195),(1410,8707921672962651586720),(1411,8375646064413279936594),(1412,15972311079),(1416,13429788193594314154028),(1421,563013181447528477),(1427,131951865233435),(1429,136904768684089),(1430,1958123),(1432,74962256253171468594249872),(1433,100615380738087),(1435,563013182521303127),(1437,477436539572723755),(1443,544997684231815255),(1444,1139514622124163105),(1449,4243165518152600313889),(1450,74962256289192566078259256),(1451,828762948696744074),(1452,136351925075995),(1454,9335137998015013798062),(1455,138550948364315),(1456,544997684231733304),(1460,136905573720217),(1464,72544183117864100659150907),(1466,122607359090854),(1469,85772108693537),(1470,1035891142120103958),(1473,1581233),(1475,74962034757124696029134880),(1476,842273747645841542),(1477,1035911485299933273),(1481,132503433502890),(1483,106114617442457),(1488,130854300278950),(1492,563012083009536042),(1495,4464630041924447559767),(1496,1116998272919207993),(1498,85771571175457),(1499,79168796885014),(1500,50583642456123),(1501,102265387196474),(1502,16174817457),(1503,16174686353),(1504,85767947296801),(1505,105563586494497),(1506,1135012669683630113),(1508,136905372475552),(1510,136902151102624),(1512,563012083009732699),(1513,74960485185570012660121622),(1525,15973351594),(1527,1974511),(1528,517963990765748250),(1533,891389672560147689193912197218),(1534,1040432123599093792),(1544,15772115115),(1552,30226540101150691603996706),(1553,116562259869760),(1554,517946396431925270),(1555,1071887501331144726),(1561,12953518225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441957 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157406687c50be9 0x2214551403f8036 0x2df410580cd0292 0x193436a86a7009e) (w 0xfc042865d0076 0x22f402740658002 0x193436a86a70cfa 0xfc042865d00ca)) (q (w 0x2c01d403f8002 0x26c016403f807e 0x11cc09a81f6809f 0xd40008a4e80cb) (w 0xec005803f0556 0x17dc1168514807f 0xec000865d019a 0xfc4db8a830036))) (q (q (w 0x1d2a01fc03b0016 0x1b430780cd03f6 0xec32e807f1506 0x12c430c80270c46) (w 0xfc30a80010c26 0x199c1e3892a80db 0x22c0808b530786 0x41a7865d00da)) (q (w 0x185430986090c2e 0x2c01f80270c46 0x1e1400440018076 0x1574239820b0b0a) (w 0x2e844b5403b8002 0x25ac0478170807f 0x11cc105876f0cc2 0x1b60a480010aba)))) (q (q (q (w 0x162a01fc149007d 0x29609c809f803a 0xae53782890055 0x2fe0df80a503f1) (w 0x1ee4031c06f00c5 0x36e015890a80df 0x124208dc08d1849 0xb8209cc001044a)) (q (w 0x6d40c6417187b6 0xf3c02e418d89e2 0x42ae894e80bb 0x6862ae8910831f) (w 0x1b6066806d00a1 0x4e606682e90271 0x1b1451281651725 0x5c42fb41ad8d96))) (q (q (w 0x5c616187650db2 0x1b84500834f0bbd 0x2cdc23586988393 0xb8459987c083d3) (w 0xb0c0f486d90d26 0x7a41f8805e83d3 0x4e40ab82c30392 0x1fc539405f804e)) (q (w 0x55c00081ad02e2 0x6b6066806d0272 0xabc001855d14c9 0x1b4c18e86cc8393) (w 0x115a0f4c6cb0d8a 0x1fc3b280670452 0x7a4070800100be 0x4e4013806d02ae))))) (q (q (q (q (w 0x7fc01d405f835a 0x1d9453986d9011e 0x1a9c16182af0002 0x4539807f0eca) (w 0x6b40ab81e90006 0x17c013813900da 0x11c562403b819a 0x2d7c06d85ef0356)) (q (w 0x42453f80f707e2 0x9c00880010aba 0xde2023c03b0892 0x11c046809b01ee) (w 0x11e01d801b004e 0x1a8202fc7710199 0x1b6370868b0b2a 0x2343d28213184d))) (q (q (w 0x6c2ae868b0d6a 0x1a0c59b867c81b7 0x1b84014868a835b 0xec09880468053) (w 0x11e22a805f05aa 0x5c4014808d0359 0x9c066804702ae 0x11e02f803b0036)) (q (w 0x18a202fc2e900d9 0x4c604d867d1636 0xe4c160832d0779 0x1a4c323834f033e) (w 0xfc453a84390232 0x4c4046883505d2 0x44000845500be 0x6c0668449004e)))) (q (q (q (w 0x19cc043405f8076 0x6c066802701b6 0x21e02f82af0076 0x18e419681190389) (w 0x11bc59b819f0726 0x44000834f11b2 0x267206dc08d0892 0x1e1c1c9892905b2)) (q (w 0x1184196832905ea 0x17dc23d814502ca 0x23406d864d0db2 0x3840668449035a) (w 0x6c023802700be 0x21c0aa40478076 0x11c37086ff0052 0xec00d802700be))) (q (q (w 0x40419c83fc8077 0x42c3338393072a 0xcfc1fe4047869e 0xef45f883c50202) (w 0x42c3708a01069e 0x9cc0818bf080bf 0x11bc0cf82c3057e 0x4e402f8449069e)) (q (w 0xec01a8047004e 0x13cc1f740878022 0x233c36f842f07fa 0x15744f1834d112a) (w 0x36e15780270022 0xb8409a81a10199 0x1b6406d81570586 0x40609c81c881b7)))))) (q (q (q (q (q (w 0xb0c20087bf0951 0x384080815700ce 0x88c2fb86d901b6 0x409c805f010e) (w 0xd408580270022 0xdac49540878076 0xf1420183bd09aa 0xe5400e83fd0b82)) (q (w 0xd3c023865d033e 0x42c37086590052 0x9ca014c049011a 0x27f432e82d10eca) (w 0x226c1de80c9069e 0x19741ca83fd078a 0x11e085834f008e 0x11540148049011a))) (q (q (w 0xec01a8449010e 0x9c2080c011004e 0x6ac1a08727119e 0x17dc11180cd0002) (w 0x1b7a098c03b0202 0x233c23c80d50e66 0xe541fe8b05078a 0x42c09882d516fa)) (q (w 0x11540148049011a 0x9c01a8449010e 0x40401d82230022 0xb8c46783fc81ab) (w 0x9c0088001075e 0x6e415881988263 0xe54455852507fa 0x1bc10984f3072e)))) (q (q (q (w 0x1934353808d0dbe 0xb541ee891a80df 0x1bc1d7813107fa 0x40411180d50db6) (w 0x42ae84550052 0x112408580270022 0xec0438049006a 0x17c22480468053)) (q (w 0x11e0088027006a 0xff40ab885506b5 0x38403783af0262 0x88c2fb86d901b6) (w 0x234014805f008e 0x4400080870092 0xec01a810b004e 0x15740018ac88053))) (q (q (w 0xa422680008077 0x11e41a80b08053 0x192014c0290199 0x974151405f8aba) (w 0x1be56685fc80cb 0xa4a043c55304c1 0x15743e240b18102 0x36e57681f281ab)) (q (w 0x28740cd890b0bdd 0x9c30280930aba 0xa4018803b148a 0x1e44109840c81c3) (w 0x23408483f100be 0x17e014804f0226 0xa400580cd01c2 0x5a406585f681c3))))) (q (q (q (q (w 0x4c2e0410184ba 0x8e41ff8407015a 0x3bc16184311092 0x1a5434f86970d42) (w 0x3be08980270052 0x212420380330b85 0x1c2c37b8705033e 0x38c01486e11446)) (q (w 0x11d2098c113004e 0x4c4405890b0336 0x3842ae8ad301de 0x3be066845503d6) (w 0x2b41b480330649 0x1bfc4f089b9033e 0x196437686f70e0a 0x1b841f38a230e16))) (q (q (w 0x9c20581130052 0x4c606a85ee815b 0x4c406a81010be1 0x38407780ad019a) (w 0x2b402f80cc815b 0x17c014800a80bf 0x2b65cb80cc80bf 0x17c06ac001024a)) (q (w 0x72c1128a6080bf 0x180a070c0290002 0x65c021819b081e 0x384027800b027e) (w 0x46402f80110aba 0x3860148001005a 0x4005822507c9 0x3be0148031004e)))) (q (q (q (w 0x2d5a070c0e10199 0x1a42058173044a 0xa400084fd0396 0x6d404081f48203) (w 0xba42058043067a 0x23400081190022 0xb4080801b009e 0xa401380e100be)) (q (w 0x10c1d7818e8087 0x10e06a80cd0002 0x291202fc0ef0201 0xee01d80290062) (w 0x29843a580ab07f9 0x8f456781b5078a 0x17f4065825d047e 0xec2fb86050bde))) (q (q (w 0x9c08580110002 0x10c04980290062 0xb5c20a826e8077 0x24416d825d0cf6) (w 0x44014846f033e 0x278402180350216 0x2dc43494091804e 0xb6c11586ac8127)) (q (w 0xc9c049819f0122 0xf8c46789e1059a 0xb40858011078a 0xd4014804f0062) (w 0x35a048c0270086 0x7940e8806100d6 0xe54558838f068e 0x42c013801107fa))))))) (q (q (q (q (q (q (w 0x10c01a8029005a 0xa4027808d0122 0xa40058043006a 0x1ae372887080c3) (w 0xee030803b0199 0x8c5ba815b05dd 0xb2c00880010276 0xb41f188cf0006)) (q (w 0x92001c03b0052 0xa04539808f0152 0x44000800307fa 0xa401680430216) (w 0x2d1c3014003804e 0x10c01a85ff0bf6 0xe00180cc8047 0xa41ec851709c9))) (q (q (w 0x2ac41564025804e 0x17ba030c02507fa 0x1a32048c0810b2e 0x181404886a91842) (w 0xc0cd81ab0bee 0xec021803501c6 0x9c46782cd078a 0x441c18029005a)) (q (w 0x57c14340918076 0x68c165804b05de 0x244011801f138e 0x44000802507fe) (w 0xf8c01d80430216 0xa401688cf07ba 0x1bd410980f28047 0xe341508467068e)))) (q (q (q (w 0x33401183fd072a 0x23401d810b0022 0xd40148003009e 0xe014800b0086) (w 0xe5442182bd0ed1 0x4419388cf07fa 0x13c01380310216 0xa4016800300be)) (q (w 0x1aa011c043006a 0x40c1df83c113da 0xa401885f708de 0x961668043006a) (w 0x271c0d180ed0971 0xf144678025003e 0x10c08580110002 0x7e0148003005a))) (q (q (w 0x43415c8bd10f31 0x17dc2ff83490c06 0xc044c08031011a 0x20cc1ff82bf104a) (w 0x4fc215842f0002 0xff41ca8843057a 0x42c0088023003e 0xb4001805f009e)) (q (w 0x15740148043006a 0x64c0f2824905d6 0xd1c09f814f1562 0x20944218981057a) (w 0x157400f83fd072a 0x9c08580110002 0xb4001805f009e 0x33402180350052))))) (q (q (q (q (w 0xe1748002803f 0x44001840b00c1 0xb4021810b004e 0x2c066801f0052) (w 0x2b400040038052 0x602180030216 0x2382001c07f007d 0xc084400b8002)) (q (w 0x460008a088007 0x7e06680011435 0x1d4a011c53714f5 0x17b43148537112e) (w 0x4440748614804b 0x9e00086a70446 0x2232014c00110b1 0x14dc2f7402d8002))) (q (q (w 0x1e4440086a08077 0x129c001403f8d3e 0xe06580028087 0xa021c0430199) (w 0x15a2001c0cd094e 0x1c4c12c825705f2 0x195c34481bf047a 0x10ea025c0cb0dd6)) (q (w 0x17bc027c11d111a 0x17e000825514ea 0x135c25383ff0935 0x3240f583eb019a) (w 0x13cc45c81070086 0x2ff4021805f0d42 0xc00586470d3e 0x29ec52d811280c3)))) (q (q (q (w 0x422035c5370c1e 0xbe416287330772 0x10dc25984af0026 0x149409985690b62) (w 0x13cc13488ed02fa 0x17bc03586a1007e 0x1a6c3d28293033a 0x191c34f86750f22)) (q (w 0x224342403f8d2a 0x18401f80918196 0xc52049c4190016 0xf242f485f904b2) (w 0x26c01240a98bda 0x35629b8a7b0157 0x1a2c32c86ed0629 0x1a2a06bc25904ba))) (q (q (w 0x35c3da809b03c2 0x24c38980a901aa 0x18401f80cb0096 0x31201fc4190016) (w 0x17dc08e82a90a6e 0x29d437083df0aae 0x2ff4021825504ba 0x17da025c0010d26)) (q (w 0x29bc37089d90a6e 0x12c33e82131572 0xfe01f86930dbe 0x1a2a025c001009d) (w 0x75c1c9404f8a6e 0xffc583822100fe 0x10b2030c0350936 0x67c46e4093811a)))))) (q (q (q (q (q (w 0x14dc3508b3701fa 0x191c34f85ef0c1e 0x128c03080cc818b 0x27f40cf88650bfa) (w 0x226c1a783c3060a 0x110a030c0cb006a 0x3560008797158e 0xf540e081210b6d)) (q (w 0xffc07e822109b6 0xc144fe84a70936 0x32c44d834f0786 0x112403080d5019a) (w 0xd408880c5021e 0x1852030c419007e 0x88c06ac5f7158e 0x401f811100c2))) (q (q (w 0x314065842c80c3 0x31601a808d0222 0x1a4c36f821314dd 0x184024808d018a) (w 0xfe01f80350832 0x1c4c02181ef0ced 0x18634683f10d4e 0x144024808d017d)) (q (w 0x1a343248419033e 0xfc03086a7006a 0x1b6c0218090807f 0x146005869b1046) (w 0x1a7a048c0011405 0xa6c0d240038006 0x22e420285c30b02 0xbdc02f86a1102a)))) (q (q (q (w 0x32c34a869917fa 0xc420c804308de 0xfc00580510006 0x97427081968007) (w 0x129c0a481890dc2 0x12c2fb40438d26 0xc02180cc8097 0x15ac04f81f28007)) (q (w 0x212c17b819d0e42 0x19d43c886990f4a 0x10e23786950d3e 0x8e341802307a5) (w 0x23404d80250d15 0x16d4202835717a2 0x1c841b280330b86 0x8c17b886513da))) (q (q (w 0x10c06587130152 0x954025402388de 0x2ae4425843d0dc2 0x1a4c36f867d0426) (w 0xc011800b0006 0xfc20c80510062 0x104c20a84b68007 0xe00180608047)) (q (w 0x342f78ac70c1d 0x40018111007e 0x974572823e804b 0x12e00081408087) (w 0x1462218ac70c05 0x10c37f405f8002 0x2b32021c1890196 0x9745e8823f08b6))))) (q (q (q (q (w 0x1eea030c0cb0c0a 0x18404fc149094e 0x17c20c81890086 0x34012802d0096) (w 0x3340058003007e 0x17dc04f80cc805b 0xfc018402d805a 0x17f4563861a8087)) (q (w 0x17e0008111001a 0xd1c0da83950a65 0x18443281f502a6 0x3408580810c06) (w 0x401a8049011a 0xf7c4e983f880c3 0x26e204fc0010622 0xd941928533070a))) (q (q (w 0x27844328033068e 0x21ac11f40a98dda 0x129c054825d0b2e 0x6f409a80cd0196) (w 0x7d4542812d036a 0x18404f84250426 0x1064012804b00be 0x23401f800d0216)) (q (w 0xb402180350092 0x3406a800b0006 0x40018111007e 0x1ad42028bd0804b) (w 0x17c4019809f0b86 0x10640cf80310d5a 0x192401f800d0216 0x9400586af0d4e)))) (q (q (q (w 0x164a001c003006a 0x332012c16b003a 0x42af40118022 0xc5c0ce8314805b) (w 0xfe0b3823a8063 0x30412d814d0ea5 0x17e04880cc8087 0xc4a030c1dd0199)) (q (w 0x19fc32281d900a6 0x304021843f105a 0x2461b8829311ce 0x27e33b8a7b17a5) (w 0x1a3431680c10111 0x2fe12d83b28153 0x416a8a0916b9 0x1c8418440c58006))) (q (q (w 0x21d4186846308ba 0x2b7c06640d588ba 0xbf436a856881af 0xbf42b440e18196) (w 0x59c241845e81db 0x18fc154860281df 0x131c0b2850f017e 0x118a079c2d50f4e)) (q (w 0xd9c11a845f1622 0x9642b885d30bba 0x32c36f40fd84ae 0x135c0e081bb0626) (w 0x117a080c6570dd6 0x2fea086c167030a 0x4342b880cd0b9a 0xa540cd810103c6)))))))) (q (q (q (q (q (q (q (w 0x12ac32b86eb01fa 0x3cc37a86fd0802 0xa4a090c69f0e16 0x484092c40101fa) (w 0x1bac25580f30dfa 0x1a7c00186f50cae 0x70400e40f38e16 0x15c409985dd06ce)) (q (w 0x1b7a00ec25704b2 0x79c269836d1772 0x14dc2ee862106ce 0x4040f186030536) (w 0x195c375801d052a 0xa4a080c4010e16 0x1bf42008101003a 0x1a7c07987030022))) (q (q (w 0xc37586570dea 0x18dc0748618803b 0xe5405d40f38002 0x3c414b41018c0a) (w 0x96407486230436 0x1a84255837104ae 0x48600086590dda 0x3a43208b3b017d)) (q (w 0xa5410c821b0c46 0x1bb435081210526 0x29ec537412d8002 0x1154062812c8263) (w 0x99c07840c5803a 0x191c34a84ab0c56 0x4b64f282970306 0x29ec13a81db03e9)))) (q (q (q (w 0x4b406e81dd0cea 0x60c0cd86470d2a 0x33401d89e5052e 0x4b601d89e481bb) (w 0x37606e81398526 0x1624161813705c1 0x185c304857b0226 0x179a09dc0f30c36)) (q (w 0x516074813f8a6e 0x86c00080030276 0x96412b825b0426 0x189431a80f08277) (w 0x52450e809a8293 0xa5c0cd84ab0262 0x51600081450942 0x3320a4c00111bd))) (q (q (w 0x95c12c813b028a 0x374062801d04b6 0x10fc0e083128277 0x186c30b86090182) (w 0xa4c10d821900fa 0x4fc45280be828b 0x514066819b0942 0x66c0ee4145852a)) (q (w 0x212c0a280cd0136 0x7406e813b052a 0x7041eb40dd818a 0x3a432080c1087e) (w 0xa4c10c821b0c46 0x31406e86a10242 0x8da062c001003a 0xa244ed84bb030e))))) (q (q (q (q (w 0x12d206ec4310432 0x15c42aa8479064a 0x67427884f709ea 0x95406e829716aa) (w 0x1a6c21886470d2a 0xc34b801d018a 0x1ac09b412188aa 0x17bc2bd85890d26)) (q (w 0xa5c5aa819d09ee 0x48434c8529025a 0x191c34b869b0272 0xc062801d0d2a) (w 0x194c37380f080d7 0x4b62e880be8243 0x9209dc4790715 0x10fc095817b0382))) (q (q (w 0x4c39b4025817e 0xf7c23c847d0ab6 0x1f44ed81130266 0x187430b86090c32) (w 0xa2409f807d8c36 0x17ea0a2c2550436 0x8c444d414f8a6e 0x19ac0aac8230db6)) (q (w 0xcc41ca8113029e 0xf7c08c835107ee 0x86c144807d028a 0x96412b825b04aa) (w 0x5d4294407d8002 0x1ddc31c86250c6a 0x47421d414589fe 0x4ec2ad41578bf6)))) (q (q (q (w 0x1f241ca84f107ea 0x4840ab843116c2 0x954098814507be 0xa5c12c825704b6) (w 0x44a090c00100fa 0x53c1ca8b6102aa 0x4641a883f70662 0x1f4090813f07be)) (q (w 0x5d203ec00104b6 0x18642008529021a 0x186c30e86170c12 0x4d429486e28243) (w 0x3340c882010626 0x9409581650382 0x4fc06080bf087e 0xa540cd82930432))) (q (q (w 0xe9c01783228263 0x464132835107ee 0x86c090813107be 0xa4c14a884b0432) (w 0x74035801100fa 0xbe0008003018a 0xdc406e81010229 0x1c1432c86ed0dee)) (q (w 0xa12035c00108aa 0x943118605158e 0x1ac14982950436 0x1a84001801d08aa) (w 0x1ae00080c5005e 0x1964376821302e9 0x1f6350825904ae 0x37606f847d0969)))))) (q (q (q (q (q (w 0xa6c1b582d101e9 0x1f414b81150f92 0x196437686a104ae 0x1bfc20088490a52) (w 0x5d203ec7050dee 0xa544258219033a 0x14a406e807d0526 0x289c03586ff0802)) (q (w 0x1bdc37686590e0a 0x31400e8003005e 0x8fc0bd80f0803b 0x235c485825d0196) (w 0x18fc07486210dbe 0x195c34f890b004a 0xbe00084ab0dd6 0xdc41ca80bb0bdd))) (q (q (w 0x14ec4f282931002 0x5ba035c001003a 0xa543cf854507a2 0x1ac07483710c56) (w 0x13cc255853b0c8e 0x7422a802f1172 0x10bc387406b8002 0xc3407984c50912)) (q (w 0x9410d8479030a 0x1f043cf85450336 0x22e4035825d1216 0x74001802f09e6) (w 0xbe24e84550956 0x87a035c21701e1 0x18fc0f580c104be 0x1ac31080e90122)))) (q (q (q (w 0x242c2008293021a 0x1bd434f86fd04ba 0x14ec00186eb0cae 0x401784ab003a) (w 0x1514241857e80d7 0x3a40e183710b32 0x1a5429d89e50426 0x1cca03ec0010c8e)) (q (w 0xd8c16e848112a2 0xa4c400852504d6 0x22e426b805b00fa 0x1a5c34c80e509aa) (w 0x122202dc4f30c8e 0x184048407d8ca2 0x314030809a818b 0x1514186818500fa))) (q (q (w 0x1e7c0cd82130432 0x12ac29d890b0526 0x1ac02d825d09e6 0xbe00e8003005e) (w 0x1bac0898337061d 0x217a02dc69f0cae 0x22fc01b823d078a 0x87c04780770376)) (q (w 0x26d4004805b0c42 0xa14344811d001e 0x14ec22a80250872 0x66c30180cd0dd6) (w 0x242c0ce825d0526 0x1072007c7030d3e 0x13e407a8433059e 0x1f0c56684d112a2))))) (q (q (q (q (w 0x3c37e847b0802 0x1a7c381825d1216 0x3e37586570dea 0x4cc012c0130225) (w 0x178c45c8485090e 0x1a5c34d871b0862 0xde27986950c8e 0x12bc09980250a45)) (q (w 0x61420a86f10c9e 0x16e3298488804b 0x1c3c1b482df0225 0x9402d84310e36) (w 0x1e7c18682930432 0x13cc12e8545030a 0x1c7a012c90b001e 0x100426a807b06ca))) (q (q (w 0x614012847b0de2 0x1e7c10c8545061a 0x974279890b0526 0xc017800f006e) (w 0x6ec189400f803a 0x76084823d00a6 0x1402012c7d50531 0x9435380d508b2)) (q (w 0xc3ea84ab0d1a 0x9600780290d5a 0x4d40cd83a90199 0x276c25a832b0efe) (w 0x1aac35986af0862 0xa60078003004a 0xefc43a82cd0409 0x1a9c2ac83c50e92)))) (q (q (q (w 0x11e435a86a90c92 0x11c4252865e805f 0xbc12a823f02ca 0xb54014847907e2) (w 0xa6001800f0d1a 0xa43ea89a304c5 0xc00786b3004a 0x3a42a78610804b)) (q (w 0x1a3435380e70c5a 0x3c01283f10002 0x2e403c85f08053 0x39c3168119016a) (w 0x42403f868d0d4e 0xfc408480a10c22 0x1c6c3e483950416 0x13cc35580290d5e))) (q (q (w 0xc00786b3004a 0x2794348833a801f 0x41ef869f01d2 0x15640678556804b) (w 0x94411813904aa 0xc34f869707be 0x1992012cb5f14ea 0x2132014c0011436)) (q (w 0x14dc08e89d306ba 0x17dc017c00107be 0x32c01480110622 0x3c5af8a75004a) (w 0x2a0401d86a0804b 0x180a014c0250212 0x42404286210a6e 0xde012870b0226))))))) (q (q (q (q (q (q (w 0x7f201dc14f0c31 0x14dc017861d0436 0x4dc3bf402f8bfe 0xbc01d80538586) (w 0xc071822f0b12 0x424045808503d6 0x3c08980110622 0xbe0128037003e)) (q (w 0xbc08988350155 0x2ec2014c0250052 0x1624029402f8a6e 0x7ac37b8659045e) (w 0xf9c38281130116 0xdc00180290212 0x1b40894025804a 0x960148025006f))) (q (q (w 0x1e4441a81c71155 0x1a6a014c00f0cea 0x27dc01dc32501d2 0x15f408384670066) (w 0x324323869509c6 0x14e3498a750002 0x15f431580330075 0x191c34a84e30a12)) (q (w 0x22c000830f0c1e 0x1a4c34c80530212 0x208a01dc1130d2e 0x242c07080e9033a) (w 0x185445c864d14ea 0x406587c10436 0x9740b480cb0dbe 0x4401280030076)))) (q (q (q (w 0x3dc0658ac08077 0x1a7c45c802880a7 0x14c41a809a8053 0xf4c08980290122) (w 0x9429d80110076 0x105c20a8544804b 0x9ac02b856a8053 0x144201dc29303ea)) (q (w 0x160c3084053878a 0xcc2da8357010a 0x27b402a8365078a 0xfc432485f113f6) (w 0x1a3435387130d5a 0x3c00880558002 0x67c057400f804a 0x1b7a012c4b10586))) (q (q (w 0x1d9202bc6f50eca 0xd437a86df020a 0x18dc5638a9480b7 0xc007810f0bf6) (w 0xe5c19740618002 0x13cc38d87c90736 0x185436d85370dc2 0x18401280270bee)) (q (w 0x1124088803501c6 0x1ae001800f00b6 0x231a036c103001d 0x1de08284670736) (w 0x231203cc0350786 0xf1c03c83b5041e 0x1ee01a819f0796 0xd2417980131289))))) (q (q (q (q (w 0x17642e083bf0782 0x4c01e407d8b56 0x170403e894700f2 0x1e2009c0350586) (w 0xb0c4f682f7128e 0xa3c4ed403d806a 0x1e638d8b610a7a 0x5e01a839b002d)) (q (w 0x3c03580510019 0x41423340518002 0xd0c1fd8395006a 0x1f6000810b02fe) (w 0xcc45b0828f0975 0xf7c0a983f9072a 0x21600084310216 0x1c3c01e8013080d))) (q (q (w 0x288c42486ed0027 0xd40258431010a 0x1f40a0403d801a 0x216000800f00c2) (w 0x1c3c01a823900ed 0xf403bc3bf0862 0x184028806d00fa 0x214001800f00d6)) (q (w 0x1b403e803d00f6 0x214218870f00d6 0xc007806100a2 0x10542f080288117) (w 0xf4042808b082e 0x184028806d00fa 0xf6001800f00d6 0x74c141836900f1)))) (q (q (q (w 0x1b8421880170472 0x17dc30a86db0a6e 0x1b7c32686d5004e 0x444087803d0d26) (w 0x1da00bc061001e 0x98c218801300f6 0xfc4012807d0d5e 0x1aa432480350d4e)) (q (w 0x5c4d186ab0d66 0x1242001c003001e 0x43406c400f844e 0x1bfa009c401024a) (w 0x5da00bc6e50872 0x2b0c32c40138026 0x96095812f0ca2 0x31c0fc81290149))) (q (q (w 0xb242d64027837e 0xfe43fa8344807b 0x82c15340518002 0x4d40b281f7047e) (w 0x42c030c197032a 0x26dc0248035011a 0x185423b842080d7 0x1c4c411871d16b2)) (q (w 0x1d94349406d8212 0x41d840778d2e 0xd242fc880280f3 0xb341e283bf10ea) (w 0x144065819f01c6 0x42c3f685f71662 0x1a7a028c001006a 0x1a5c34d860f0842)))))) (q (q (q (q (q (w 0x2a0c1ca806d00f7 0x2b1c43b80bb0226 0x17c4db809b023e 0x7bc04d406d8002) (w 0x2edc2f7407d936e 0x1b6036807d010b 0x82c13e83cd00d5 0x2a5c0d383470e3a)) (q (w 0xe34233807b0a2a 0x21dc05d8395019a 0x23402f811f158e 0x26dc04d806d006a) (w 0x2f34028406b8002 0x1ac2f780cd172e 0x14602f811f00da 0x1ae0288a750111))) (q (q (w 0x142434585371505 0x19f43148075136e 0x444db806b0d06 0x17b2036c05114ea) (w 0x1ae4db806d00d6 0x49c2f685210211 0x57434789ae80db 0x42c0668515034e)) (q (w 0x2dea03dc06b00a2 0x42c03d807d815a 0x2642028c05100d6 0x6cc0a482a507be) (w 0x17ba035c11f0686 0x33425081a900c2 0x1ac042810300c3 0x26c08f80e914f6)))) (q (q (q (w 0x402889b70022 0x1e65f7807880d7 0x11fc089407b80a2 0x1ec0358a75136e) (w 0x23403c806080f7 0x26dc03d80350092 0x1460358a7500a2 0x29d4028810b00d9)) (q (w 0x270a028c9b700d6 0x2c0c26f40618032 0x41fd406b86ea 0x1e600083f480db) (w 0x1faa03dc00107ed 0x447840858002 0x22e00088d28113 0x160a047c00113d1))) (q (q (w 0x457d40918002 0x2960008ac68143 0x3a2055c0010295 0x448b40af8002) (w 0x2e60008876816b 0x1b02062c00101fd 0x41b940c78002 0x2ee00080ba8193)) (q (w 0x5fa067c0010399 0x40a940d58002 0x3760d380cc8003 0x33206fc39508cd) (w 0x5b406640e1828e 0x39e0d180cc81cb 0x332074c7950199 0x26bc06640f186aa))))) (q (q (q (q (w 0x3d609e80cc81e7 0x33207fc9150199 0x2944066410186fe 0x44648980cc821b) (w 0x332089c3330199 0x2aa4066411589d6 0x4ae28180cc8243 0x332053c0a70199)) (q (w 0x29c4066400f801e 0x25cc5848296819b 0x1ec0d7800c825f 0xa000c10b0002) (w 0x13cc5aa413180a2 0x104426b41378d42 0x23403b4139882e 0x20d409480ec80ef))) (q (q (w 0x2245e140ed8236 0x41d787cf0072 0x4ee29b85f08113 0x6a08ec11d0171) (w 0x17ba03bc1eb00ee 0x4f608584230172 0x24e01a8b5f0125 0x4f6028813d0d19)) (q (w 0x188c108830b151d 0x95c09480da8283 0x4e4149897304b2 0xfc441a40db837e) (w 0x4a4103414580a2 0x3bc0df80350236 0x100426d835309ae 0x1bc20a3c035037e)))) (q (q (q (w 0x6fc09c86530026 0x5260df846c8027 0x52e32880310df1 0x7ac00d80e30061) (w 0x4c018c1bf0272 0x4e40a581310a32 0x1dc0a4853b037e 0x1ab2009c0510022)) (q (w 0x1ad435786a7063a 0x14401880e38d56 0x17403b80110026 0x4c2009c01103d6) (w 0x4c018c0510112 0x1a7c3c8813680bb 0x4c0f5813d00a2 0xd4c0bc413780ba))) (q (q (w 0x14c407784db09f6 0x192435a86ad0faa 0x3be0df813903d6 0x42c3bd80b90bf9) (w 0x2cdc0a386d68293 0xd407780930292 0x4dc02e813100a2 0x20d2009c0110026)) (q (w 0x4a013c08d004e 0x5945f5401380be 0x17648589890336 0x24e028813d0005) (w 0x42c5e280b90c09 0x4c0f5806a826f 0x4f4074802c827b 0xbdc13c413d8262))))))))) (q (q (q (q (q (q (q (w 0x6c046858708c2 0x9a40f5847b0d2e 0x4c428c82a304d6 0x4c34d86950c8e) (w 0x4f435080110d32 0x1d0a0a3c0510d1a 0x11ec0a38419080a 0x146415188ed0b86)) (q (w 0x1a5434c80130262 0x14434680110c8e 0x24c09e86a10d36 0x2a602880a88127) (w 0xebc05480bb0be1 0x1a9a054c0510262 0x14430880930f06 0x77c01b40a98152))) (q (q (w 0x4640528073078a 0x18940324037875e 0x190431c863b0c6a 0x4c0f58043006e) (w 0x4c428c80a90126 0x19201bc011027a 0xa430d861d0c12 0xdc0a0825d0042)) (q (w 0x2a409e81310a32 0xde00880130126 0x28405c89ff1845 0x150c0fa40a98216) (w 0xf140f181b700f6 0xa42a48acd010e 0x4dc0a4825d08f6 0x146402580250152)))) (q (q (q (w 0x7ac028800d0262 0xdc08580930026 0x362009c011027a 0x2fbc0974029807e) (w 0x3f401440378026 0xa60df81390802 0xdc0f581450035 0x61c11d403780ee)) (q (w 0x17642bf81670a26 0x1aac3ea81e306ce 0x4e432486ad09ce 0x9640158294807f) (w 0x9c07681290052 0x6fc09c811b011a 0x12ac0f5801b041a 0x6fc01b803f0026))) (q (q (w 0x14ec098851900ee 0x102c03580510022 0x9e098801103d6 0x9c3ae87cf093d) (w 0x9e01881310026 0xae3598a5509cd 0x17432c80290ded 0x36c32c81248053)) (q (w 0xa40df81390f82 0x7ac077801a8053 0x4401380510d1a 0xdc45dd80c88063) (w 0xde01380130526 0x1a4a01fc0510006 0x183c057862b11ea 0xc4009803f0422))))) (q (q (q (q (w 0x9c35080110d32 0x4c428c8028807f 0x5c0098bef0956 0x9c01f81bf0062) (w 0x2e45e040178022 0x4c409b80d513be 0xc4013801300a2 0x1dc0df80170216)) (q (w 0xc01b868c802f 0x14c047402980a2 0xebc55e803d06e2 0x82c108860f015e) (w 0x1a3400b80030052 0x4c01386a100a2 0xa602880548007 0x1902018c0170022))) (q (q (w 0x185201bc141015e 0x5340658633015e 0xdc12e80210f82 0xc401380130086) (w 0x32409840038006 0x42c00b8051001a 0x31a001c0130006 0x5e5f78343177e)) (q (w 0xe001800b0025 0xa4c0bd81d90259 0x96c05f8295047a 0x2e2c5be400b8182) (w 0x4e04b82c300ae 0x2c060825b0039 0x191433f809b0c52 0xc02886770cea)))) (q (q (q (w 0x13a007c131001e 0x17b4059800b0a12 0x26c33e80f70c52 0x14433b86750cfe) (w 0x1fc066400b8006 0x2e0058a7f044e 0x2a00ec31109b9 0x86098800b823a)) (q (w 0x9430285f900c9 0x7401085ef0bfa 0x4420585190052 0x17fa007c00f0262) (w 0x17c098800f0016 0x2441be80b48017 0x2e45e183af16d2 0x297404282ba801f))) (q (q (w 0x2841d7822913fe 0x42c02889770072 0xc00580490262 0x4c40858051001e) (w 0x7c001800b0092 0x2df41618b8a8007 0x1d9430c400b812e 0x8cc001400f8c2a)) (q (w 0x1bd41c4870a8043 0x9fc3cc850c804b 0x9e34186fd0dfe 0x48c247884b0d15) (w 0xc602280028053 0xa01bcc110005 0x924001403d8496 0x10e1228002807f)))))) (q (q (q (q (q (w 0xa022c0d30005 0x344001404f84ee 0x14e126800280a3 0xa02ac2510005) (w 0x9ec001405d849e 0x1ae129800280cb 0xa03bc1cb0005 0x73c001408581ca)) (q (w 0x23e1218002810f 0xa048c2470005 0x3c40014093860e 0x2864ab8002812f) (w 0xa054c0210569 0x43400140af81fe 0x2d61c080028167 0xa05cc4cf0005))) (q (q (w 0x10a400140bf8222 0x31e42d80028183 0xa064c93d0005 0x13a400140cb910a) (w 0x3465a48002819b 0xa069c7570005 0x13f400140a38146 0x36e08a800281b3)) (q (w 0xa072c1210005 0x106c00140ed8256 0x29e053800281df 0xa078cb890005) (w 0x840c5406980d2 0x3f6010818081ef 0xea001c73d0005 0x2ea438540218042)))) (q (q (q (w 0x234010403b8dfa 0x1abc3828a63106a 0x8634286530dce 0x23406bc0d703f1) (w 0x66c14b802a81ff 0x32a015c43507d2 0x1e4a065c22710d2 0x292c26a410d83da)) (q (w 0x14a07cc0f90d16 0x23c1f4411184aa 0xa44258684822b 0x1a041c4868a8053) (w 0x48612a80548237 0x40604785170201 0x4963788a250db5 0x4ae59687a3015d))) (q (q (w 0x4ac033c0670db5 0x2ba096c2d5069e 0x3f204bc12b012e 0x25a057c4010e42) (w 0x2ef4086409785aa 0x2fbc086412b97de 0x2fbc5de8a14821b 0x1bfc50080ae825f)) (q (w 0x100407e41318dee 0xa6014834a81fb 0x180c2ff81230c09 0x49c03041398bfa) (w 0x1ab2030c2550272 0xbc14941398a02 0x95409c802f8162 0x59408a805d01a6))))) (q (q (q (q (w 0x1b62058c011003e 0x34e36b86e10712 0x17f4098831d0bf5 0x15c52d800e827b) (w 0xa14046804f022e 0x11c1a780c301f2 0x39400380d30036 0x11e00881650162)) (q (w 0x9a027ca250605 0x1c069804705ca 0x39400880b102ca 0x2efc0408296808f) (w 0x4ac09c810d0336 0x2c40b2804700af 0x34c36d40478022 0x17406380608103))) (q (q (w 0x14042801103aa 0x17f409e812480c3 0x594040806101ba 0x13c09240618022) (w 0x20403080270a36 0x11c02b801102ca 0x11e00881650162 0x6d42f6852103f1)) (q (w 0x30cc152813500d6 0x13e5c180f3086a 0x3f43564057808e 0x95401786a70d56) (w 0x11c0668055009a 0xa2026c0570022 0x15c02680270242 0xa602381130022)))) (q (q (q (w 0xa2023c7a50d69 0x14840fa4029803e 0x15e059851c809b 0x13433e868b0d0a) (w 0x23c3f2829f0416 0xc417f833d036a 0x2140b280291706 0x18b2026c0370816)) (q (w 0xbc353867711b2 0x3b406d82550036 0x22ac10985f080c3 0x2c600d85ed0c06) (w 0x2ec454188ab00e9 0x10240da80b10a6e 0x13403080050036 0x18601480370816))) (q (q (w 0x118401d847b008d 0xcc2da83590776 0x3dc1c9812900b2 0x1a2a019c08d106a) (w 0x19dc04d86290eea 0x2e1c01980208077 0x11e04680f68067 0x11a02cc31f0201)) (q (w 0x15c34540b395f2 0x16405980578cfa 0xf407280070036 0xdc17f816501da) (w 0x2ac229403d810a 0x641058bb102c6 0x10240da80b11156 0xdc2058047026a))))))) (q (q (q (q (q (q (w 0x8402b801b000a 0x594014803d0036 0xbfc030804d0816 0x24fa002c085006e) (w 0xacc14a8297041a 0x20c09489a31446 0x20d402380330046 0xec00d8021011a)) (q (w 0x13403080050336 0x7c01b81650052 0xbc09d809e800b 0x1a2a00cc2550142) (w 0x86341862911ea 0x276c390817b0151 0x1ab423d82f7083e 0x212c35386ab0d6a))) (q (q (w 0x19f404d80208047 0x8407f801a8043 0x1aba014c06b036a 0x212c0148b830046) (w 0x6402a82550042 0x1ac0da81130022 0x2da00cc00500aa 0x16002801917de)) (q (w 0x66341811b0d09 0x20d454185370041 0x8e00d847f0212 0x14014c0bd0022) (w 0x204081889a800b 0x2b4005402f806a 0xf1401781650226 0x2345be839500f6)))) (q (q (q (w 0xd408580a70062 0x2e00880050092 0x5e085801701a9 0x9c0408a250285) (w 0x18c1ca8001002e 0x12401a8139011a 0x60058011000a 0x304032844701a1)) (q (w 0x40b2800b000a 0x2ebc0a186d6805f 0xbc01a80270096 0x40b281130022) (w 0x6002800b002e 0x6d4035805915d1 0xa94105815103ea 0x1f940188b83011a))) (q (q (w 0x2e20580350216 0x2ec05283950139 0x37c0394027806a 0x23401380c50bf6) (w 0x3402480350216 0x14024800b004f 0x1f92005c0010022 0x30ca017c10b0122)) (q (w 0x2e0c077403381e6 0x42c017803300fa 0x4013800b000a 0xe2431c4001800a) (w 0x2c9c06186410c6e 0x20400c85210212 0xadc018811f025e 0x28c027800102ca))))) (q (q (q (q (w 0x2e0378a22800b 0x6c1b083930eb2 0x1042788347024e 0x109c12a808f070e) (w 0x3a4008801f056e 0x35c2f64019805a 0x30cc013c02114f6 0x1ac0da8b83045a)) (q (w 0x4401880cf0032 0x160008005003e 0x8a00cc3f3025d 0xa4002402f817a) (w 0xe541c6801a800b 0x1740c689c48053 0x14dc46c85f68067 0x1943d6800f027e))) (q (q (w 0x6c046803304aa 0x25c0b283770272 0x3fc03a400f800a 0xa54011819b020e) (w 0x6d412a801b08da 0x25c007806b00aa 0x50c377400f800a 0x3fa019c0810eca)) (q (w 0x1540da825509c2 0x234019816500d6 0x3c00d80e30042 0x8a007c005012e) (w 0x7c00780bd012e 0x274c16487d6801f 0x1c00583928043 0x174204834704aa)))) (q (q (q (w 0x540724007870e 0xb1c0ad8095004e 0x179c52e81610232 0x7d409a820b0a72) (w 0x1c0da808703f2 0x844ff832109e2 0x20c46c807b00f2 0x6c011810700ea)) (q (w 0xb40748b2d09de 0x2e000800f003e 0xd140da883b14b9 0x13c4010831b000e) (w 0x18e200ac3190642 0x9e59386411272 0x6d42288b2b03e9 0x9c08e808b000e))) (q (q (w 0xc6419084f1002a 0x20c46c800b078a 0x6c011810700ea 0xb459680e9003e) (w 0x1e000800f09de 0x7d449c82110c35 0x1d404181b5076e 0x1d6451183870046)) (q (w 0xa840148391068e 0x741908a8309e2 0xe541d283af0036 0x2c01780068017) (w 0x7c0168b2d01d2 0x160008005001e 0x1f0a003c031097d 0x52409b8725051a)))))) (q (q (q (q (q (w 0x1c044804b01c6 0x1ec1e2806d0662 0x6400b40078216 0x40028097000e) (w 0x45e48016800f 0x2df2005c0050216 0x1c1ca83af1506 0x1e00280350002)) (q (w 0x12c30289390291 0xc6419084f1056e 0x1b403d8021078a 0x2cb4074801d0216) (w 0x47401c400f805a 0xc8429780fb1786 0x3a400783a5075e 0x42c0058007005a))) (q (q (w 0x12b2000c001000a 0x1644d8bf105ee 0xa4a003c11500ed 0x14dc5da400b8fe2) (w 0x4e4005800f81a2 0xc12a886901b2 0x102c4db800700ba 0xe0b280110002)) (q (w 0x26dc09c88690015 0xca003c25502ca 0x1c00ac035020a 0x17420580d902ca) (w 0x11a42fa40078002 0x1b2c09186d0802f 0x82c05f807f0026 0x420580d90526)))) (q (q (q (w 0xeb423d851a8027 0x9a413581330566 0x26dc09c81310026 0x406c844908de) (w 0x1a009c0110816 0x4a003c0110006 0x5400380f11082 0x21400180d90102)) (q (w 0x324008840b02ca 0x19400740038002 0x1c2208294800f 0x9540da886908da) (w 0x2e44db805500d6 0x3e00880010006 0x5c07388690869 0x2e4007806b036a))) (q (q (w 0x406580010006 0xbdc0574003803e 0x3e35586ad0d4e 0xc048801107d1) (w 0x44205800101b2 0x5e01286fc8027 0x66142826d03c1 0x14407280e10411)) (q (w 0x42403f81310032 0x20400b8139002a 0xfc0b280bd136e 0x4400080c90006) (w 0x400980b50026 0x4e00f80110816 0x3a00ac04307d1 0x1c2005c9b70016))))) (q (q (q (w 0x954434800b000e 0x2f44db801500a6 0x400880130006 0x21a40d88092800f) (w 0x26dc0038069001a 0x40098003017a 0xa4c1058098800f 0x4c00180bd0222)) (q (w 0x26dc008800701c6 0x56401c400b8002 0x26dc075800901ea 0x114028810b0002) (w 0x43c14280530006 0x4c4db80e30016 0x260088001000e 0xac1058a0d0211))) (q (q (w 0x1b2a005c9b701c2 0x19c09880050a12 0x2c0788045050a 0xc0218013017a) (w 0x440038009036a 0x158c50040058002 0x19c0968bf100b6 0x240da8005006a)) (q (w 0x1c0088003017a 0x102c0008007016a 0x4065801f0022 0xbe) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def s1640158 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1630361895557480490) (lf 141841429446674) (lf 141841429446674)) (node (lf 1450151) (lf 139104597278908) (lf 1450151) (lf 1450151)) (node (lf 102816283967642) (lf 10470162460) (lf 102816283967642) (lf 102816283967642)) (node (lf 16443416725) (lf 131953878499386) (lf 16443416725) (lf 16443416725))) (node (node (lf 7674638256168252833928) (lf 16040943847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130853696299178) (lf 3408159) (lf 130853696299178) (lf 130853696299178)) (node (lf 680003) (lf 102264782405656) (lf 680003) (lf 680003)) (node (lf 1558296054712647754) (lf 16241279062) (lf 1558296054712647754) (lf 1558296054712647754))) (node (node (lf 5838921751) (lf 1666395641519685682) (lf 5838921751) (lf 5838921751)) (node (lf 133603213631667) (lf 3440975) (lf 133603213631667) (lf 133603213631667)) (node (lf 6107537483) (lf 131951865233436) (lf 6107537483) (lf 6107537483)) (node (lf 14967054497) (lf 133057014022256) (lf 14967054497) (lf 14967054497))) (node (node (lf 1318945) (lf 2039929) (lf 1318945) (lf 1318945)) (node (lf 66524279136281) (lf 3457383) (lf 66524279136281) (lf 66524279136281)) (node (lf 16174948553) (lf 16107552880) (lf 16174948553) (lf 16174948553)) (lf 1612345848116297766))) (node (node (node (lf 13356032135) (lf 1071986469458690218) (lf 13356032135) (lf 13356032135)) (node (lf 1450121) (lf 1024121) (lf 1450121) (lf 1450121)) (node (lf 106115557187741) (lf 12886081600) (lf 106115557187741) (lf 106115557187741)) (node (lf 1540279456911376406) (lf 12885606464) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 10403111059) (lf 7584194641) (lf 10403111059) (lf 10403111059)) (node (lf 11879702673) (lf 3309867) (lf 11879702673) (lf 11879702673)) (node (lf 1745101) (lf 128653061865496) (lf 1745101) (lf 1745101)) (node (lf 1810525) (lf 16241279066) (lf 1810525) (lf 1810525))) (node (node (lf 7969822190145161560200) (lf 134156727894226) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1396146674501828630) (lf 3473751) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 14027432139) (lf 1425443) (lf 14027432139) (lf 14027432139)) (node (lf 122060556402896) (lf 138554706460786) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 10805813401) (lf 136905641238745) (lf 10805813401) (lf 10805813401)) (node (lf 16711622839) (lf 3457387) (lf 16711622839) (lf 16711622839)) (node (lf 1728595) (lf 102266795671606) (lf 1728595) (lf 1728595)) (lf 1071984270166769830))) (node (node (node (lf 11476770955) (lf 132507057873101) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 991297) (lf 1400875) (lf 1400875)) (node (lf 138551150198940) (lf 15704653930) (lf 138551150198940) (lf 138551150198940)) (node (lf 16711885013) (lf 128655746220096) (lf 16711885013) (lf 16711885013))) (node (node (lf 14161240211) (lf 132506789224625) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849681) (lf 3506487) (lf 132503030849681) (lf 132503030849681)) (node (lf 6912925767) (lf 138548666662936) (lf 6912925767) (lf 6912925767)) (node (lf 16980353229) (lf 16241279077) (lf 16980353229) (lf 16980353229))) (node (node (lf 50031738724379) (lf 2007157) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957911) (lf 3440987) (lf 101717107957911) (lf 101717107957911)) (node (lf 15906611405) (lf 12215238710) (lf 15906611405) (lf 15906611405)) (lf 120960776274080)) (node (node (lf 10805780625) (lf 136904768684216) (lf 10805780625) (lf 10805780625)) (node (lf 136902151184537) (lf 3424627) (lf 136902151184537) (lf 136902151184537)) (node (lf 14228807826) (lf 131953610063926) (lf 14228807826) (lf 14228807826)) (lf 16712016103))) (node (node (node (lf 112160656171146) (lf 138554371817676) (lf 112160656171146) (lf 112160656171146)) (node (lf 128655344099466) (lf 3449251) (lf 128655344099466) (lf 128655344099466)) (node (lf 106115490054320) (lf 16912613500) (lf 106115490054320) (lf 106115490054320)) (node (lf 14564270233) (lf 138551351017536) (lf 14564270233) (lf 14564270233))) (node (node (lf 1237015) (lf 1085498367650955440) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 3522875) (lf 132504104607889) (lf 132504104607889)) (node (lf 15638077641) (lf 105563585773596) (lf 15638077641) (lf 15638077641)) (node (lf 14967087321) (lf 138553901154406) (lf 14967087321) (lf 14967087321))) (node (node (lf 8117414157133615939732) (lf 139104933028053) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101167352037526) (lf 3318163) (lf 101167352037526) (lf 101167352037526)) (node (lf 1712209) (lf 1425498) (lf 1712209) (lf 1712209)) (lf 15705358563)) (node (node (lf 1368103) (lf 139104664527069) (lf 1368103) (lf 1368103)) (node (lf 1414163272303001626) (lf 3187075) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14832836821) (lf 105565599039546) (lf 14832836821) (lf 14832836821)) (lf 16712016073)))) (node (node (node (node (lf 1138823) (lf 130307900334251) (lf 1138823) (lf 1138823)) (node (lf 1515687) (lf 139104060407996) (lf 1515687) (lf 1515687)) (node (lf 1548349) (lf 1425552) (lf 1548349) (lf 1548349)) (node (lf 9003002018649834406036) (lf 133053390143546) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 3422773267) (lf 16040943791) (lf 3422773267) (lf 3422773267)) (node (lf 130853696299174) (lf 3440927) (lf 130853696299174) (lf 130853696299174)) (node (lf 11953940565911115726914) (lf 105563317338136) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 1558296054712647706) (lf 16643981398) (lf 1558296054712647706) (lf 1558296054712647706))) (node (node (lf 83573018345606) (lf 1666395090623021106) (lf 83573018345606) (lf 83573018345606)) (node (lf 133603213598867) (lf 3457359) (lf 133603213598867) (lf 133603213598867)) (node (lf 7181393995) (lf 133051376877596) (lf 7181393995) (lf 7181393995)) (node (lf 14832836817) (lf 136355548954736) (lf 14832836817) (lf 14832836817))) (node (node (lf 2214830105) (lf 8121131113) (lf 2214830105) (lf 2214830105)) (node (lf 12953526455) (lf 3506535) (lf 12953526455) (lf 12953526455)) (node (lf 14027399313) (lf 16241770610) (lf 14027399313) (lf 14027399313)) (lf 1071984270166999238))) (node (node (node (lf 110511187435657) (lf 1071985919098699946) (lf 110511187435657) (lf 110511187435657)) (node (lf 1908913) (lf 1024113) (lf 1908913) (lf 1908913)) (node (lf 139101174472891) (lf 1179734) (lf 139101174472891) (lf 139101174472891)) (node (lf 1540278906820018198) (lf 12885639232) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 12013723795) (lf 132507192107217) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 3359031) (lf 16174686383) (lf 16174686383)) (node (lf 14228750536) (lf 131951596797976) (lf 14228750536) (lf 14228750536)) (node (lf 68725718605853) (lf 16643981402) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1269787) (lf 134156727894194) (lf 1269787) (lf 1269787)) (node (lf 1396146674501730326) (lf 3490135) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 15906480331) (lf 12885426211) (lf 15906480331) (lf 15906480331)) (node (lf 122060556402848) (lf 138555109113976) (lf 122060556402848) (lf 122060556402848))) (node (node (lf 10805813393) (lf 136905574121688) (lf 10805813393) (lf 10805813393)) (node (lf 136901614297241) (lf 3539307) (lf 136901614297241) (lf 136901614297241)) (node (lf 50033618231379) (lf 105565330604086) (lf 50033618231379) (lf 50033618231379)) (lf 1908841))) (node (node (node (lf 13624500363) (lf 139104127639757) (lf 13624500363) (lf 13624500363)) (node (lf 1342104577746755618) (lf 925761) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1581121) (lf 16107307120) (lf 1581121) (lf 1581121)) (node (lf 14564368537) (lf 131954281152576) (lf 14564368537) (lf 14564368537))) (node (node (lf 14161436819) (lf 1085498367919587536) (lf 14161436819) (lf 14161436819)) (node (lf 12953460881) (lf 3522871) (lf 12953460881) (lf 12953460881)) (node (lf 13423403142) (lf 11678220316) (lf 13423403142) (lf 13423403142)) (node (lf 14832738461) (lf 131956831289446) (lf 14832738461) (lf 14832738461))) (node (node (lf 6107389979) (lf 139104933028083) (lf 6107389979) (lf 6107389979)) (node (lf 100617327796375) (lf 3473755) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906480269) (lf 12483674170) (lf 15906480269) (lf 15906480269)) (lf 1859683)) (node (node (lf 12953329817) (lf 1121530463204868280) (lf 12953329817) (lf 12953329817)) (node (lf 16711622809) (lf 3506547) (lf 16711622809) (lf 16711622809)) (node (lf 14564368595) (lf 133053121708086) (lf 14564368595) (lf 14564368595)) (lf 136905372803273))) (node (node (node (lf 936845489248239752) (lf 16175194347) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7315234859) (lf 3482023) (lf 7315234859) (lf 7315234859)) (node (lf 106115490054304) (lf 85772107743256) (lf 106115490054304) (lf 106115490054304)) (node (lf 16711884953) (lf 16107044931) (lf 16711884953) (lf 16711884953))) (node (node (lf 3691192343) (lf 1085497268139327664) (lf 3691192343) (lf 3691192343)) (node (lf 1466419) (lf 3375425) (lf 1466419) (lf 1466419)) (node (lf 15638143177) (lf 10469687324) (lf 15638143177) (lf 15638143177)) (node (lf 14967087313) (lf 131957099724906) (lf 14967087313) (lf 14967087313))) (node (node (lf 8117414155484147122316) (lf 136355885498580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 100617260679318) (lf 3514795) (lf 100617260679318) (lf 100617260679318)) (node (lf 16174948557) (lf 1425509) (lf 16174948557) (lf 16174948557)) (lf 16242229475)) (node (node (lf 12282355879) (lf 139104664527037) (lf 12282355879) (lf 12282355879)) (node (lf 1414163272302936090) (lf 3416479) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 16443449557) (lf 12482953274) (lf 16443449557) (lf 16443449557)) (lf 1925227)))) (node (node (node (node (lf 1204363) (lf 131407411962027) (lf 1204363) (lf 1204363)) (node (lf 1908903) (lf 1958111) (lf 1908903) (lf 1908903)) (node (lf 35738222026781) (lf 12214992950) (lf 35738222026781) (lf 35738222026781)) (node (lf 1540279456911474758) (lf 136351925076026) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 10134659219) (lf 16040911023) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 3490079) (lf 1450033) (lf 1450033)) (node (lf 1679561) (lf 10201251864) (lf 1679561) (lf 1679561)) (node (lf 1558296054712582170) (lf 16912449622) (lf 1558296054712582170) (lf 1558296054712582170))) (node (node (lf 7969822190145161576596) (lf 134706483716275) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102266796662930) (lf 3408215) (lf 102266796662930) (lf 102266796662930)) (node (lf 13691871370) (lf 136349911810076) (lf 13691871370) (lf 13691871370)) (node (lf 14832836769) (lf 138554572243056) (lf 14832836769) (lf 14832836769))) (node (node (lf 4362346525) (lf 66528305946681) (lf 4362346525) (lf 4362346525)) (node (lf 136902151184567) (lf 3391851) (lf 136902151184567) (lf 136902151184567)) (node (lf 16174948497) (lf 16644423800) (lf 16174948497) (lf 16174948497)) (lf 1071984270166999206))) (node (node (node (lf 13490069641) (lf 1941613) (lf 13490069641) (lf 13490069641)) (node (lf 1515657) (lf 1024065) (lf 1515657) (lf 1515657)) (node (lf 139100906021021) (lf 1179738) (lf 139100906021021) (lf 139100906021021)) (node (lf 1777753) (lf 12885729344) (lf 1777753) (lf 1777753))) (node (node (lf 14161207443) (lf 132507192074449) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783057) (lf 3408183) (lf 106114751783057) (lf 106114751783057)) (node (lf 1630279) (lf 133051108442136) (lf 1630279) (lf 1630279)) (node (lf 16980353237) (lf 16912449626) (lf 16980353237) (lf 16980353237))) (node (node (lf 3959660571) (lf 134156727763122) (lf 3959660571) (lf 3959660571)) (node (lf 1396146124410372118) (lf 3539287) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14832771277) (lf 16107044899) (lf 14832771277) (lf 14832771277)) (lf 122060556337312)) (node (node (lf 12953329821) (lf 136905574121656) (lf 12953329821) (lf 12953329821)) (node (lf 12953526425) (lf 3482023) (lf 12953526425) (lf 12953526425)) (node (lf 63228026216531) (lf 12214517814) (lf 63228026216531) (lf 63228026216531)) (lf 136905372803303))) (node (node (node (lf 112710479126669) (lf 139104396091597) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167055019) (lf 3162371) (lf 129205167055019) (lf 129205167055019)) (node (lf 11806208974138999439392) (lf 16241524850) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 136903762026649) (lf 133053792796736) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 117108525703317) (lf 1085498367919587504) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174817457) (lf 3391803) (lf 16174817457) (lf 16174817457)) (node (lf 1646665) (lf 100066027552796) (lf 1646665) (lf 1646665)) (node (lf 16980353181) (lf 133056342933606) (lf 16980353181) (lf 16980353181))) (node (node (lf 1286173) (lf 136905641320661) (lf 1286173) (lf 1286173)) (node (lf 101167352135846) (lf 3490139) (lf 101167352135846) (lf 101167352135846)) (node (lf 614471) (lf 12886327360) (lf 614471) (lf 614471)) (lf 63229100089443)) (node (node (lf 12953329809) (lf 8389566573) (lf 12953329809) (lf 12953329809)) (node (lf 32439015923739) (lf 3539315) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804051) (lf 136351656640566) (lf 14832804051) (lf 14832804051)) (lf 16712081641))) (node (node (node (lf 936845490254913676) (lf 16175194343) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 96768768688294) (lf 3514795) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115489988768) (lf 11678187544) (lf 106115489988768) (lf 106115489988768)) (node (lf 136903761928345) (lf 737366) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 5838675991) (lf 1990771) (lf 5838675991) (lf 5838675991)) (node (lf 63225878470707) (lf 3547567) (lf 63225878470707) (lf 63225878470707)) (node (lf 15638012041) (lf 10469720092) (lf 15638012041) (lf 15638012041)) (node (lf 14967087265) (lf 136355146301546) (lf 14967087265) (lf 14967087265))) (node (node (lf 221207) (lf 138554908754132) (lf 221207) (lf 221207)) (node (lf 1515577) (lf 3408231) (lf 1515577) (lf 1515577)) (node (lf 14027432081) (lf 15436464230) (lf 14027432081) (lf 14027432081)) (lf 16242262243)) (node (node (lf 15503581351) (lf 139104664395965) (lf 15503581351) (lf 15503581351)) (node (lf 103916399648939) (lf 3383707) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443482325) (lf 12482986042) (lf 16443482325) (lf 16443482325)) (lf 1630362445917470794)))) (node (node (node (node (lf 11208417415) (lf 1071986469458690250) (lf 11208417415) (lf 11208417415)) (node (lf 1515697) (lf 1949918) (lf 1515697) (lf 1515697)) (node (lf 68723570860061) (lf 12483428410) (lf 68723570860061) (lf 68723570860061)) (node (lf 1540279456911474710) (lf 138550948364346) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 12013707411) (lf 1080995317913796782) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 3522847) (lf 12953460911) (lf 12953460911)) (node (lf 1745097) (lf 10201284632) (lf 1745097) (lf 1745097)) (node (lf 1558295504352788506) (lf 16107044954) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 7969822190145161576584) (lf 134706483585203) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 133053390676114) (lf 3424599) (lf 133053390676114) (lf 133053390676114)) (node (lf 1679437) (lf 138548935098396) (lf 1679437) (lf 1679437)) (node (lf 14564335777) (lf 136355683172466) (lf 14564335777) (lf 14564335777))) (node (node (lf 4362346521) (lf 8121032793) (lf 4362346521) (lf 4362346521)) (node (lf 12416639129) (lf 3441003) (lf 12416639129) (lf 12416639129)) (node (lf 1080978823225868432) (lf 16912859260) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1044962122311188646))) (node (node (node (lf 13490135177) (lf 139104396091627) (lf 13490135177) (lf 13490135177)) (node (lf 1908921) (lf 991345) (lf 1908921) (lf 1908921)) (node (lf 139101174472861) (lf 15436218470) (lf 139101174472861) (lf 139101174472861)) (node (lf 66526426882073) (lf 126456722931776) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 12013756563) (lf 132507057856689) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 3424567) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839069255) (lf 136349643374616) (lf 5839069255) (lf 5839069255)) (node (lf 14832803997) (lf 16107044965) (lf 14832803997) (lf 14832803997))) (node (node (lf 6107144219) (lf 133605831098546) (lf 6107144219) (lf 6107144219)) (node (lf 101717107957927) (lf 3391835) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906513101) (lf 16241279011) (lf 15906513101) (lf 15906513101)) (lf 122060287901856)) (node (node (lf 106113677861009) (lf 136905573990584) (lf 106113677861009) (lf 106113677861009)) (node (lf 16711688377) (lf 3391859) (lf 16711688377) (lf 16711688377)) (node (lf 50033618214931) (lf 12214550582) (lf 50033618214931) (lf 50033618214931)) (lf 16175145191))) (node (node (node (lf 112159850864778) (lf 131957302051020) (lf 112159850864778) (lf 112159850864778)) (node (lf 128654538793098) (lf 3293443) (lf 128654538793098) (lf 128654538793098)) (node (lf 106115557171361) (lf 16644178040) (lf 106115557171361) (lf 106115557171361)) (node (lf 16711885001) (lf 136352327729216) (lf 16711885001) (lf 16711885001))) (node (node (lf 116558702747794) (lf 1085498367919390896) (lf 116558702747794) (lf 116558702747794)) (node (lf 16174686353) (lf 3506491) (lf 16174686353) (lf 16174686353)) (node (lf 14564270279) (lf 102265050841116) (lf 14564270279) (lf 14564270279)) (node (lf 1135028616360984732) (lf 136354877866086) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 121508719730837) (lf 139104664576213) (lf 121508719730837) (lf 121508719730837)) (node (lf 101167352135830) (lf 3539291) (lf 101167352135830) (lf 101167352135830)) (node (lf 183623811153990) (lf 1425494) (lf 183623811153990) (lf 183623811153990)) (lf 133606435250403)) (node (node (lf 352291) (lf 8389501021) (lf 352291) (lf 352291)) (node (lf 1414163272303001642) (lf 3449251) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 16443416787) (lf 138550679928886) (lf 16443416787) (lf 16443416787)) (lf 16175145161))) (node (node (node (lf 936845490254913672) (lf 16175194287) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1071953480082866342) (lf 3547567) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 106115221553312) (lf 100065759117336) (lf 106115221553312) (lf 106115221553312)) (node (lf 1117012018828214424) (lf 16107044950) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 47832447000599) (lf 1666395641519816786) (lf 47832447000599) (lf 47832447000599)) (node (lf 102816619585683) (lf 3178821) (lf 102816619585683) (lf 102816619585683)) (node (lf 1663051) (lf 126454307012636) (lf 1663051) (lf 1663051)) (node (lf 14967054545) (lf 138554169589866) (lf 14967054545) (lf 14967054545))) (node (node (lf 157232310468630) (lf 138555110105300) (lf 157232310468630) (lf 157232310468630)) (node (lf 35737953558553) (lf 3424615) (lf 35737953558553) (lf 35737953558553)) (node (lf 132505178579089) (lf 15704899690) (lf 132505178579089) (lf 132505178579089)) (lf 1612345848116297798)) (node (node (lf 15503646887) (lf 139104597410012) (lf 15503646887) (lf 15503646887)) (node (lf 103366643826842) (lf 10201727000) (lf 103366643826842) (lf 103366643826842)) (node (lf 14832803989) (lf 126456320278586) (lf 14832803989) (lf 14832803989)) (lf 1630362445917274154)))))
set_option maxRecDepth 65536 in
private def p1640158 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb821e6c05300bd 0x20c06b429b8536 0xa9a1e7c0db05c3 0x83c11942a7853e) (w 0xe64084838687a3 0x43c086837887a7 0x7cc135437987a6 0xb0e17682c287a7)) (q (w 0xada14cc299055d 0xbec15a42af853a 0xabe15782d4856b 0x4aa1eac1110235) (w 0xaaa1ebc1b1035a 0xac2155c2bb05fa 0xbdc16342bb853a 0x62417ec2a3058f))) (q (q (w 0xf6e14c82a287b3 0xa921eec2c70581 0x94c137429d853a 0xf7e0428270854b) (w 0x3e4156c2b50559 0x94c12543e1819a 0xf9617d82ce87c7 0xa241cb43e7858a)) (q (w 0xa4c1cb43e9851a 0xa6c16443eb851e 0xfb604582708537 0x940bf8057006d) (w 0x5fe042823880af 0xfbe03d80a70145 0x8621f8c2f705e1 0xfce11c8235029e)))) (q (q (q (w 0xbba14ac2f90529 0xbec16e42f985f6 0xab406642dd85de 0x44408c40cd81ee) (w 0xa7c15c40f7816a 0xae6107827e853f 0xba2155c2ab0191 0x2f407c42e985da)) (q (w 0xb9617d82e485db 0x7f417882f705cd 0x42c14042ef847e 0xb7e17b82de85e3) (w 0xbde119808b046d 0x9aa1fac1970255 0x23c13743f784ba 0xa5415f43f984d6))) (q (q (w 0x762091c1230002 0x6da14ac2250446 0x46a084c10b0212 0xfee08e82bf810e) (w 0x92a1fec1610255 0x30406d43ff83a6 0x73c0a681ca81b7 0x10060bd827e829b)) (q (w 0x100e0ad822b0256 0x4aa202c29f01f1 0x5f4124400d801a 0x102601e805e880f) (w 0xa82205c0c1049d 0x5740e642fb85f6 0x75c124440d80ea 0x8660a88218881f))))) (q (q (q (q (w 0x3d610080f50485 0x48a167c2fb059d 0x4aa091c16f02d6 0xfd20b5c1990326) (w 0x56c1fe416f8322 0x50c02781a48327 0xbee04382708333 0x17a10cc2190465)) (q (w 0xb6c17943f5809a 0xb2a1fec2d5047e 0xf6c06442bb8576 0xd9a208c05f07b7) (w 0xa3c1448361041e 0xf661ec805e8827 0x5bc1fc44158082 0x4a420cc255082f))) (q (q (w 0x10760b283028837 0x10641b2441f83a2 0xcca209c1290826 0xb6c1654419821a) (w 0x10860d583328597 0xaca211c071039d 0x23c08f42b3857a 0xaf6039811a811f)) (q (w 0x9c2212c0b50231 0xa2c1b0442781d2 0x4ac108821306ce 0x5dc1fc44138826) (w 0x10ae020805e8853 0x10a6095816f0851 0x9c2216c2c7030d 0x10be0f881e50106)))) (q (q (q (w 0x78c0f280090265 0x4ce02980fa8013 0x22218c1ed04d5 0x94c13f443383de) (w 0xa2c1b383d7086b 0x10e62098361086f 0x92221dc15d0605 0xa3c1b2425f84be)) (q (w 0x10e621c8361087b 0x56c21fc1f50465 0x13c20c83528883 0x57c181441980a6) (w 0x86c095841305ee 0xb6c16a415f8872 0xb6e20d815e85ab 0x51221cc0410191))) (q (q (w 0x4e10482070026 0x95c0a2c1ad04fd 0x111614483670887 0xb6c209815f06ca) (w 0xb6e081811882bf 0x55a209c3d704fd 0x7c400444478262 0x112e0f682328893)) (q (w 0xd54226c0750605 0x10de21b843c889f 0x394137443d86c2 0x114e013803688a3) (w 0x100a049c0770125 0x48409141c38386 0xb6414b80008243 0x48e0b081c28003)))))) (q (q (q (q (q (w 0x62a0e1c29b03bd 0x5c202ec1a700ba 0x50c22342978066 0xd9c14483648537) (w 0x92416cc25704aa 0xd82201c15f03b2 0x8ae222828f0456 0x724115842906c9)) (q (w 0x4ac201817502e6 0x57c0ec82488457 0x8ae11582868807 0x14c214c143034d) (w 0xa5e14b824a888b 0x8ac094815f03b2 0xb41e744038806 0xc404b8100879f))) (q (q (w 0x10341814447800a 0xd9c1aa81b108ab 0x8ac1b282890522 0x664167840888af) (w 0x184039831d009e 0x6cc19981a9029a 0x66605a823a829b 0x56c0a8814d04d2)) (q (w 0x57c1af835708aa 0xa341b083550456 0x115c12983670516 0x10f20a6c3590806) (w 0x10aa0a7c14f02b6 0x85417b422b809e 0x101a21ec3610807 0x5dc127440782ea)))) (q (q (q (w 0xabc07c41778496 0x42c20c8353034e 0xd9c1aa82810206 0xd92157c2890522) (w 0x9240b482af082e 0x101c0bb80bb05b2 0xd640a181d90256 0xc0a0bbc15f06be)) (q (w 0x8dc1aa82af8172 0x10dc1b38361051a 0x534142815107ae 0x97a203c177029e) (w 0x4a4130828f087a 0x986157823884bf 0xd5422681d104d2 0xd9c145828d06c2))) (q (q (w 0x92412f836504a6 0x5340af828503b2 0x5362038177029e 0x14c0c583e7034d) (w 0x111c1a883530082 0x5a40b88033079e 0x4c40bb8129029a 0xd741ab83590286)) (q (w 0xa1a0a6c15f06be 0x5120bbc361043a 0x9542184145842e 0xabe03581d084bf) (w 0x6cc0ae806b0399 0x624097812086a3 0x7c413643cf830e 0x10221f3c253022e))))) (q (q (q (q (w 0xc741998407809e 0x105e030807300da 0x3e40fe80bb07fd 0x102415082b505ca) (w 0x43c1a9833300c6 0x8621a9c1030216 0x63c216421983da 0x37416d43ff8546)) (q (w 0xd8412f836485b7 0x6b41b3828b0512 0x64412f442d82f2 0xa241b0836504bf) (w 0x1cc20f443d8516 0x10641a9831d02d6 0x8341af83570286 0xd9414883550826))) (q (q (w 0xa040af814504be 0x10f41b382d9085a 0x97e1ac814d0256 0xa2410e821906c9) (w 0xf5c21b836706c2 0x53c0a6815f02a2 0xa3c0bb421984be 0x94c1f3828085b3)) (q (w 0xa2c149836706aa 0x5340e682d906ca 0x5dc12f814f0432 0x7bc1194177829a) (w 0xa3c1b38361042a 0x97c0a7814d0512 0x74216cc177050a 0xd4c18e819b00e6)))) (q (q (q (w 0xd5412982810832 0x10dc1498367041a 0x86412f814f0516 0xd7c1ac814306ae) (w 0xd4e16c836502be 0x66c18e803d079d 0xb1c20b81d1031a 0xbac1738355054e)) (q (w 0x74c1b381fd051a 0x8cc004820d042a 0xd941a9836103da 0xd5c1ac814305b2) (w 0xd241ad8177050a 0x51c0a6815f06be 0x51e10c825f029e 0x53e11f83f10581))) (q (q (w 0xb8a0afc16d06ad 0x4c40ef81a105aa 0xb3c0d141778286 0x1cc18e804f0812) (w 0x2f4208421980c2 0xb0601e83fe84bf 0x61a16cc2f9047d 0xba416442eb807a)) (q (w 0x4c40ea818503fa 0x7321a4c16d0286 0x9641fc4353889a 0xf3e072827086b7) (w 0x6ae02781ab0345 0x9fa0d0c3fd0341 0x5e420043e784b6 0x2e408f417987ce))))))) (q (q (q (q (q (q (w 0xf4610d83d08173 0x68c090c1410241 0x4c40c24141834a 0x11c02b804887cf) (w 0x30406a40578236 0x124012803687fb 0x39408c4025808e 0x1260f9812a806f)) (q (w 0x4de0f181370011 0x6760ce81950255 0xfda1ffc0f1023d 0x7cc1fb440182fa) (w 0x84411943f7824e 0x7d417d82348823 0xf4220bc20f0436 0x5b41f344198326))) (q (q (w 0x10460c9841087cf 0x8e2216c03b00bd 0xa5c1244437810e 0x10f612c812a852f) (w 0xbca08dc0e50235 0x3cc13844478596 0x5b40c3445583e2 0x11660b6818488af)) (q (w 0x86222dc44d039d 0xd241af421982da 0x6340b7821106ae 0xa241b2828b06c2) (w 0xa4c227445d841a 0x7340cb83d688bf 0x22c08f4461839e 0x119622f81ca88c7)))) (q (q (q (w 0x75413a82770341 0xd5c1b1816d0692 0xd940c68197028e 0xd7c22d81430512) (w 0xd5410e821b06ba 0x9d6145828d06c2 0x75412882d90589 0xd741af827f07ce)) (q (w 0xd8410e821b042a 0x5b422683550526 0x7140a3835706c6 0xd9c230819702de) (w 0xd520e2c18d04ea 0x9de1b2829106a6 0x5b40bb82630341 0x662131c14303aa))) (q (q (w 0x98c1b1829704f2 0x6b41eb813b06ae 0xd7c0ec82770352 0xd8410e821b06ba) (w 0xd94148828f06aa 0xa1c13a8367038a 0x117c0e7419986b2 0x57c0d041c58332)) (q (w 0x944129836303aa 0xd741af826b0286 0xd8410e821b03e6 0x7241eb81a9038a) (w 0xa1c13a83670332 0xa44227415f86b2 0x73c0af81a186ca 0x10741b0415f8332))))) (q (q (q (q (w 0x5ba0e2c28b0333 0xd8414783650876 0x48e0e283670246 0x48c20e846506c1) (w 0x9c20e7c28702be 0xf5c09c826381de 0xd841498355039e 0x48c0e28367083a)) (q (w 0x662091c28702be 0x57c0918365051e 0x1b410c83328247 0x8cc134827e8273) (w 0x2f4202415f842a 0x2cc181419985ea 0xa4c1aa80ef023e 0x77409b835c838b))) (q (q (w 0x7d4119841108ba 0xd840c8816f037e 0x65c0a38363038a 0x73e09182850382) (w 0xd840e7815f06cd 0x7040dc816f038a 0x7160918285037e 0x51c0bc822f011d)) (q (w 0x2d411c413b8276 0xd9c1aa83610276 0xd941448291051e 0x6e40e081bf038a) (w 0x4ee1ac8123050a 0xd5422f80ef08c5 0xd5409d82630526 0x108409c41798526)))) (q (q (q (w 0x5341b1841f00da 0xd8409d81ed03e6 0xd5c146835502f2 0x5f412e413986b2) (w 0x4e40a680ef04de 0xd5413181ed03e6 0xd8409d8367051a 0xb5402e413982f2)) (q (w 0x7540ef82e30596 0x105c0b6835f0286 0xd740a6813106c6 0xd5c0f581ed03e6) (w 0x5e41b0813906b2 0x64c21b405d8276 0x536135827104b2 0x5e41b0813900ba))) (q (q (w 0x17609d8123050a 0x23e0e88231011d 0xf5a09cc05d0341 0x4ec09c808f03ee) (w 0xa441aa828906ce 0x1741b2828f06c2 0xd8409d841e811f 0x113402e8365051e)) (q (w 0x1741b2829106aa 0x4e40dd82608273 0xa3c1aa8361011e 0xa1402e83650522) (w 0x5ec12e405d8246 0x4aa091c26d011f 0x5ba09cc1b3035e 0x47a09dc1910822)))))) (q (q (q (q (q (w 0x3fa0bcc0b301da 0x1f404f40ff8186 0xb9c16f81e082fb 0x6be200826a8343) (w 0x6820d9c2dd047d 0x31412741a180f2 0x73e10f80a0838b 0x7861cf80af0141)) (q (w 0xa5a10cc0bd0481 0x52c105422f84a6 0x1040c3414b8412 0x82e043826c8413) (w 0xaa2127c2930789 0xe52000c0930002 0x282049c315015a 0x87c04f42618446))) (q (q (w 0x9d610f80a2813f 0x9de1c781310711 0x5c2018c0310499 0x20c051417182ea) (w 0x92a154c08702eb 0x64c11c42d5852a 0xb76107823485b3 0x7a216fc14302ad)) (q (w 0x8740ec42218442 0x3bc08f42e38436 0xc601880fe85cf 0x3fe0ae81630255) (w 0xf7a17ac08504d9 0x5ee17a825d02f6 0x9760c283dd02ad 0x3bc17ac10b0231)))) (q (q (q (w 0xd4e0c981c88667 0xd4e1a9828505b1 0x9b20afc15f02dd 0x6cc0ef435981de) (w 0x77e0f881e48367 0xc820f2c0e501a9 0x47a1aec385031e 0xcc063435f81c6)) (q (w 0x4a40b34247848e 0x8941434361824e 0x35401580c686cb 0xb5414340c781b2) (w 0x88e111828685ab 0x90a00bc153002d 0x90e0b68457088e 0x22c1b3c0850145))) (q (q (w 0xf7e0fa83f287bb 0xaf2200c0630859 0x1f40ec42bd81e2 0x104610e844a880b) (w 0x5f2037c06f02f1 0x86c16e4179844a 0xb76031840682fb 0x209dc21b0275)) (q (w 0x30c018400180ee 0x1de0b784508063 0xee2061c21f050d 0x7b413644078262) (w 0x10760a18200882f 0x8ea0a9c1530031 0x29c08c423b838e 0xd940ec441f81de))))) (q (q (q (q (w 0x98604a826086cb 0x115a014c0290201 0x66c0214421831e 0x5de0b68176885b) (w 0xf3a07ec0fd0231 0x22402b443b8246 0x15e039811f0396 0x1ce0768073023d)) (q (w 0xcf2044c0bd0191 0x94c13640c9809a 0x32602980c88897 0x9b4138827b0475) (w 0x109405a81f505ce 0xec192423b81de 0x13c19b403b8082 0xc7c01e836c84db))) (q (q (w 0x2f41e344258076 0x113e02080ca889b 0x98a228c04d0801 0x5b410c445b83e2) (w 0xa4c14883c28433 0xa54102809688bb 0xdb4212825e812f 0x97e0198248840b)) (q (w 0x77a22fc19b04dd 0xa341c441df80fa 0x11960fa827088c7 0x1b41cf80af0239) (w 0x87c145839e88cf 0x2b40394469850e 0x11ae1e684250616 0x3ec048828b03c1)))) (q (q (q (w 0x14c23582a1056a 0x119a0f0c469050a 0x40c083833b0516 0xc2a083c39d03c2) (w 0x41c23141e1815a 0x1b4173410786f6 0x24403c80cc88cf 0xe8a066c0a10146)) (q (w 0xffe1ff84698512 0x18c19d846708d1 0x18405383ff064a 0x5f2083c463020e) (w 0x2a4185417d83de 0x3cc1b3844a8153 0x118e149839e87ff 0xe22234c18d03a1))) (q (q (w 0xffc1d1446b88c6 0xe941c4821f0522 0xe240548463020e 0xe761e6839c87ff) (w 0xae4236c4050145 0xe7c12983e3043e 0x2a414882930746 0x11be08383a5036a)) (q (w 0xd9e10f836705b1 0xe22238c2910745 0x1e404f446f88de 0x3ec065839f0122) (w 0xa8c15a82990526 0x13420080df0542 0x2a4237833b020a 0xdec1ff8325084a)))))))) (q (q (q (q (q (q (q (w 0xe7a054c38906da 0xffe1c482930156 0x66c07981f504e5 0xa4414983a3073e) (w 0xe7c12c836688df 0x11bc14882930746 0x41c1d2838907fe 0x11be0b281d086cf)) (q (w 0x2ec05e80a90741 0x452239c36d06f6 0x37c21280a50556 0x332052c36d064a) (w 0x294149839f043e 0x5a052c36d084a 0x9c02c805b00d6 0x91c0e28005005e))) (q (q (w 0x2a41408283048a 0x41419d8103074a 0x11cc1b38389014a 0xe7200bc37b020e) (w 0xe8404482b1053a 0xc9421280df002e 0xe241b6837b06ce 0xbe0f982d8802f)) (q (w 0xe7c1eb81ad043e 0xffc14882930746 0x41c1d280170712 0xe7c0cd846e802f) (w 0x6d414882930746 0x194192830b0676 0xe9400b806100ce 0xb5200bc389020e)))) (q (q (q (w 0xa14236405984a6 0x296129828080b7 0xaa2054c1e1002d 0xa3c1cf40cd843e) (w 0x32c03c827501bf 0x13420082a30532 0x43c19d842506f6 0xe94039832501c2)) (q (w 0xe8c00b80a9020e 0x33406f40cb86da 0x2a406583a30232 0x1d418540a9802e) (w 0xa5412f40cb823a 0x94c02c8287018a 0xdb41bd82ed0742 0x41c1d281030152))) (q (q (w 0xadc14e845080b3 0xcec026836d00b2 0x29c039832508ce 0x16600b837b0152) (w 0xa841d082b505d9 0x1640e08451054a 0x1cc17380ef064a 0xcec026836d0206)) (q (w 0xe9405480a708ce 0x1661bd8017020e 0x18406e82050741 0x47408c80a5057a) (w 0x119c19d804d00b2 0x41c1d280a9014e 0x9ca02cc01706f6 0x65c13e80ef03f2))))) (q (q (q (q (w 0x41c1d2841f07ae 0xd5c02c80a9002e 0x1660f88358802f 0x8da019c0330189) (w 0x594054c20f0436 0x3c6078845e81bf 0x41611081dd03cd 0x112a083c07b018d)) (q (w 0xa341d241158116 0x7dc09541c58712 0x79e238838883c3 0x9bc13882590091) (w 0x12610a816f01d2 0x9fc1eb81b907a5 0x64c0558236840b 0xe7c024820504b2))) (q (q (w 0x7141c480170526 0x1261ab81e7050e 0xf5a0f3c21f08c5 0x79c1ab420582c6) (w 0x10aa024c0490712 0x7a20f3c04107b6 0xbf422b422183e2 0xf0c10783bc848b)) (q (w 0x6060c08452848f 0x97e1a0804f074d 0x39c05b817f01b1 0x1fc06340b7850a) (w 0x39e079846480ff 0xd60ca80350089 0x5fe12480330495 0x10ea0cac3790671)))) (q (q (q (w 0x38c040808b07fa 0x3e602980f88497 0x9ce1fa83cd0679 0xba02bc0ed00ad) (w 0x39421d402f824e 0x51612b814484eb 0xfd214ac03d07e9 0x18c180429d80c6)) (q (w 0x29c02e42a585fe 0xac610f83ee8557 0xc4a15bc2ab06bd 0x38c03f42bd80ea) (w 0xcb4031834280ff 0x41e083805c81c7 0x36a16ac075060d 0x7a06dc0c105c2))) (q (q (w 0x5b41c542e1811a 0xe44214838a85fb 0x62409883b48617 0x100c095432588ae) (w 0xd7e04380a28677 0xd9e09282130825 0xfe21b6c1d50365 0xab4176437b84a6)) (q (w 0xa241e242ad8112 0xa2c1e1439d851e 0x14c0d143a18512 0x1721dac3cd059e) (w 0x18c19143bd815e 0x19c18d43c38672 0x2d605a82e68637 0xe4a1e9c1f5084d)))))) (q (q (q (q (q (w 0xb9a1edc28b051a 0xc621f6c0ef07da 0xe741e543ef80ea 0xc6e032831a873b) (w 0xe2a0b1c1630845 0xe4a1fac3ab0522 0xcea1c9c3eb08ba 0xa3c1d343eb8436)) (q (w 0xa3c1d943fd8756 0x1640ec43ff876e 0xf2c148839880b3 0xc6c1e143cb87d2) (w 0xe761d0839c8637 0xe861d6828d0715 0x88200ec0b10039 0x77a03ec22500fa))) (q (q (w 0x93c1cc41df844a 0x21c08a422187b6 0xbc0f982fa822b 0x4aa112c197005f) (w 0x57c21f821506b6 0xc52112c22507ae 0xa341ca824f80ea 0xe521ccc2250792)) (q (w 0x8941e4828d016a 0xd7c02e40b58732 0xd7e050805c844b 0xc52131c1f504c5) (w 0xd8a05ac0b502ca 0x98a05ac0b5043e 0x8ec0fa80ef0246 0x10d410a812a8247)))) (q (q (q (w 0x7b421b841684c7 0x10fc171821103b2 0x9240c9816f05c6 0x65c0578146862b) (w 0x6160e181848733 0xe3a0e1c4070772 0x70c1468277030a 0x7ac11b8399038a)) (q (w 0x6340ec813b0422 0x5bc0c982e303a6 0x7f40a183a0830b 0xfc0c382c905d2) (w 0xc8c1c8836b0387 0xcc40e183768733 0x7141cc828d077e 0x75c106835901d2))) (q (q (w 0x61420881ed082e 0x66c0c681d30326 0xc540b4819704c6 0xddc146836a830b) (w 0xc8c14683308387 0xee4146838e84c7 0x6160c28296862b 0x65c16c80ab028d)) (q (w 0xd6410f814686b3 0x51e0c28269032e 0x51c0fa82fb06a5 0x70c0758262828f) (w 0xfe20c2c041007a 0x106c0a341c384aa 0x70c0db4147816a 0x6dc0a8843e836f))))) (q (q (q (q (w 0x6e40178139050a 0x51c05a82850376 0x87c02e4151850e 0xefa0a8c151036f) (w 0x4c40c541c3851a 0xf5c0b7802e84ab 0x6b40d8829705c6 0x2d40a3815104a6)) (q (w 0x2d60e0826e805f 0x9b2091c23d0245 0xcfa0a3c05f079a 0x5b420381310356) (w 0xba136c18b0357 0xccc1d241238246 0x1d4145831885c7 0x48c03a83130666))) (q (q (w 0xc6414583128667 0xcce0538332867f 0xf021a9c2590861 0x2fc0144359851e) (w 0x4c0d882828053 0xa1411240bf850a 0x7d41058238844b 0x1340f3420b850a)) (q (w 0x9da05ec0bd03cf 0x78e142812d03c6 0x5320cec19d01cd 0x6fc0af414d83ea) (w 0x536142814d0372 0x23e0df808f0415 0x8e40afc1650611 0x5340478271010e)))) (q (q (q (w 0xa1401781f5047a 0x74c2178276811f 0xbe4163823f0316 0x94414282a10546) (w 0xe2c1c4816d07f2 0xc2407f82ae86d7 0xdac16e8339036a 0xfe412c8253072a)) (q (w 0x8841c4803d0716 0x7f41c842af811e 0x103c090820d03a6 0x4bc21a8253052e) (w 0x6240b4839504ee 0xb94163818708ae 0xd2c1c682a10546 0xd521a5c38b0712))) (q (q (w 0x7640f8844b0552 0x10d412982970426 0xde4029830a852f 0xe2c13f82810426) (w 0x40c09983788617 0x84c0a580bf0122 0x4dc1c781d50722 0x944134823f03a6)) (q (w 0xa7c1f282f90616 0x5b422b82cd058a 0xb7419c8297072a 0x6e40b781910696) (w 0x8841ed82af031a 0xe24142803d011e 0x1c4184408f8716 0x84c103814903a2))))))) (q (q (q (q (q (q (w 0x5b40d981d50722 0xe540ed83d70256 0x94412981eb03f2 0x8841c7827706b6) (w 0x39c22a83f904e2 0x23c191819b01e6 0x23e1c58389050a 0x494094815b07d5)) (q (w 0x39e0f08418817f 0x5f4079c0ab00b9 0x4c073844303b6 0xf2c142820f017e) (w 0x1162009c08f0726 0x6cc17982670596 0x78c1c781d5047e 0xe240b682850012))) (q (q (w 0x9dc1b640098716 0x240f581ef071e 0x95c1ca81dd02da 0xe5c1c58389024e) (w 0xe4404783930796 0xb62004c2510026 0xa14009c1f701e6 0xcec04783930012)) (q (w 0xf2c14280090326 0x8e2004c08f0726 0xe4c14280bf81e6 0x13c0ca40e7811e) (w 0x5640ab40f380a6 0x74c16180e703c6 0x9fc10682e903fa 0x2415c83910286)))) (q (q (q (w 0xe2c04783cb0726 0x21404f805c8267 0x7fc04881330116 0x50c13f820d05d2) (w 0xe4c00482b90722 0x2161c5808f0796 0x7640f7815f01cd 0x5a40b683950492)) (q (w 0x3cc04282d3034e 0xae414083910286 0xf2c1c583890012 0x26047839307d2) (w 0xf5c0dd81f7017d 0xf2c1428009010b 0xeda004c08f0726 0xbbc09381d50866))) (q (q (w 0x8f40b681dd04b6 0x23e0a183a304a2 0xf1c12b80130255 0x53412383ab011e) (w 0xa441428215041e 0xa04141820d0526 0x75422483b28027 0x774092814305de)) (q (w 0x5b410682170776 0x62a047c39f0782 0x74c096823f088e 0x20c142842f03d2) (w 0x20c112409f84e2 0x5bc09581f904e2 0x29412c808f0426 0x9440098393074e))))) (q (q (q (q (w 0xa4c14282830502 0x862041c1b50012 0x3a408340a58332 0x94c1e080a506e2) (w 0xe9c1c0805304a2 0x17403e83b2817f 0xf41ec812d0262 0x6340cd832b00ce)) (q (w 0xe0402980bf07f2 0x241498393074e 0x6fc1fc407d8092 0x11341f040bf8416) (w 0x10141ba817f0082 0x2ac051807900f6 0xa1402980bf00ba 0x39e0a683848157))) (q (q (w 0x39c055814d07e9 0xa4403e80490572 0x6fc17d40ab8012 0xa140fa8233046a) (w 0x59418b40e784f6 0xa44045823701e7 0x31c0528374820f 0x2040438257078e)) (q (w 0x41c11982350326 0x39c1d5838500a6 0x1f4055825104f6 0x20c081810d0092) (w 0x6d40048291050a 0x74c12483c680fb 0x69c0fe816902da 0x4a041c3e505ca)))) (q (q (q (w 0xbda009c285010a 0x2da042c28501e6 0xc5c01c837502ca 0xb7402f822b065e) (w 0x9ec0a180830542 0x4c042820d048e 0xe8c1d58065009e 0x4e1498291068a)) (q (w 0x4a041c2cf034d 0x4e03e8009029a 0x5a40e982490781 0xb1c0d381fd08ae) (w 0xa8c0a183e505ca 0xf416e83bb0542 0x66c0b7832b0426 0xe7c1d383f9031a))) (q (q (w 0x84c0474085841a 0xecc1638254810f 0x104215809f0546 0x5bc0fc842706e2) (w 0xf040b680870256 0x214128825904a6 0x2161cf83a7050a 0x1c400580eb008d)) (q (w 0xe419583710626 0x2e02f82dd0456 0x4ac038815d03a1 0x2c195831307ae) (w 0x81c1dd400b85ba 0x8fc09f814303a6 0x11e1f282f9034e 0xb74005819b0655)))))) (q (q (q (q (q (w 0xf040b680470542 0x11e128825904a6 0x11c13f81b907f1 0xe9c1cf8065010a) (w 0x4c12f83410726 0x24149828500fa 0x7b409d84308027 0x6340c2826e808f)) (q (w 0xee40d583e70316 0xf140a8816d008e 0xeb41d283cb0526 0x11e004828d0026) (w 0xf4c217842504d9 0x81c108816f033a 0x11c128823f03a6 0x69c09f8143077e))) (q (q (w 0xa8c1f282f9058e 0x5440b682850542 0xe941e58293078a 0x241468013075a) (w 0x35c0c08044808f 0xc640cd845f00e2 0xe40c2833106ee 0x11c02f82dd0456)) (q (w 0xeb41d2834700ca 0x4c1e58009051a 0xd40c981d0808b 0x61401e833100d2) (w 0xfdc09c83a50072 0xf141e58151047a 0x4c004828d0526 0xf41228408806b)))) (q (q (q (w 0x6340cd833100ce 0xc64035846e8073 0x11401c83f70272 0xa4c1e28151047a) (w 0x4c1d683a50796 0xf1201cc009051a 0x25402e4045817e 0x2ec0ea8101077e)) (q (w 0xb1417c8241047e 0xa341dc84070316 0x11c0f6809e808f 0x5b401a804504a2) (w 0xf2c14983c502a2 0x13c1a3804b074a 0xeb401c8053070e 0xd60098009051a))) (q (q (w 0xc6402e80150039 0xd40e081bf02de 0xf2c01c804f068e 0xa4c00983c5075a) (w 0x4da004c009051a 0x5ba009c13b03ba 0x5611083cb0882 0x8441df83490741)) (q (w 0x5441dc8015041a 0xf2c0b781c5031a 0x7b400940158442 0x8840a8823d002a) (w 0x4e11081b70796 0xce400ac3510611 0x115c16682a705ba 0x6340a88009007a))))) (q (q (q (q (w 0x5bc0cd8263038a 0x4c14682210796 0x2414340138742 0xd60e18390803b) (w 0x5640b6814f05bd 0x9ac0e482510742 0x4c11e8009035e 0xc540ea81c50262)) (q (w 0x7410d8035043a 0xe61e5822102a2 0x7240d481770741 0x75401c81eb045a) (w 0x87410d8315006a 0x54400481c5003a 0x4e00983cb0442 0x761e082930729))) (q (q (w 0xe9a01ac2fd0711 0xd4149839f02da 0x13c041822a806b 0x1160cb83928073) (w 0x11e1a082930671 0x12e1c58293074d 0x19e19582930645 0x68c01a837b0039)) (q (w 0x11ac20482a107ca 0x12c1c981a90026 0x684051403580ce 0x73a034c1d5083a) (w 0x1a610f80690122 0x1c600480c300b9 0x6440048365045d 0x7ec00980710726)))) (q (q (q (w 0x1c40ef839280fb 0x9dc14983b28107 0x11ac0c6825d0536 0x2042c14300e2) (w 0x80407a809b0046 0xecc0ea83490486 0xbe416482e90736 0x61c16283e5034e)) (q (w 0xe3a000c14302da 0x414982290692 0xb241618083010a 0x7ec0ee818d030e) (w 0x11ac03e801d02da 0x19c235803d00e2 0x17403883930336 0x172000c0710096))) (q (q (w 0x2414983bb0446 0x11a011c0710002 0xb3415382dd002a 0x741c5803d08ae) (w 0x8c1c88213086a 0x19c09581b10002 0x1140cd819108d6 0x240c680710726)) (q (w 0x1ac0e540018026 0xc6c01a4015836a 0x11c02783d702c6 0x240098001002a) (w 0x8e1ad80fe803b 0x4c004801d0392 0xe2c18483930002 0x741498312803b))))))))) (q (q (q (q (q (q (q (w 0xe4c0118012806b 0xd400480010392 0xa841f281408047 0x11ac12f80650016) (w 0xebc1a683930002 0xf5c09a81ad0352 0x11c025801d0526 0x2e0098023036a)) (q (w 0xc2200ec1930465 0x282011c3170522 0x4f400d81530022 0x72411c823707ae) (w 0x87c0b280150162 0x4c004805d0046 0xae2008c00b0002 0x5840b28311087a))) (q (q (w 0x7200ac1c902b6 0x7cc1358279036e 0x1a200dc1ad07ae 0x9ac18781eb0462) (w 0xc340c9825906a6 0x72400a816500ba 0x4c004802f0036 0x6008800b0002)) (q (w 0x26139814706f9 0x47a005c175023d 0x63c175401180ea 0x5607780008027) (w 0xd7a008c0b30021 0xccc15f401b850a 0xe941d1810b05c6 0x5c1ab828b051e)))) (q (q (q (w 0x42c065401d8002 0x741cf8001015e 0xa241d24023802e 0x2541ef402f8046) (w 0x2bc05080af043e 0x5c01783a30002 0x8c00e839f043e 0xc40b8401786ae)) (q (w 0xf7200ec2f1049a 0x99410c4023843e 0xacc02082090112 0xb441f882c705ae) (w 0x10541b9402f82da 0x394125811e8063 0x62415d8088806b 0x201ec18f007e))) (q (q (w 0x22c1e8403f8226 0x117c02140458152 0x29c07e809c8087 0x406980d100ba) (w 0x11c07480d8808f 0x12c067817a8097 0x454063404b8182 0x2b408f40658102)) (q (w 0x42c01a406780ea 0x1ec02e40358236 0x11e02380d880d3 0x102a035c0e503ca) (w 0x14014802d012e 0x11c06a402981b6 0x11e1298248805b 0xa52038c1290289))))) (q (q (q (q (w 0x38401e407b80c6 0x5600a839c807b 0x7203ec1f103b1 0x4940cf401d8216) (w 0xc5c14783128107 0x1d418182b1010b 0xa3c1a04087856e 0xa3c1c2408b868a)) (q (w 0x394032408f8702 0x112c03f4065810e 0x1fe04380e503e2 0x89a04ac065023d) (w 0xa1c1b38099013a 0x10c05a80770006 0x364063802b04a6 0x21c03f80e503ca))) (q (q (w 0xfbc001c06500d2 0x21c07280948057 0xac032c3d50087 0xae145808701ca) (w 0xd41f7808105e9 0x394145802b005a 0xae15e8055010e 0x154015803500c9)) (q (w 0xd02015c08701ca 0x47a016c3470516 0xd604380e50102 0xac03a806d0601) (w 0xc0214035806a 0xe043803500d6 0xc016806d056d 0x1d405c40038056)))) (q (q (q (w 0xb61de80028057 0x21c001823b0095 0xdc11d806d0222 0x21c00182b7005a) (w 0x4440148238806b 0xf3c13a81c7085a 0xadc03680030476 0x354003802d006e)) (q (w 0x21c072803501ae 0xe043800303ea 0x16a003c28505ed 0x3c0124029814e) (w 0x1240018016801f 0x19c07f82e0804b 0xf5a016c1ad015a 0x6d4076816b001e))) (q (q (w 0xdba01ac1b1035a 0x5d402e4037817a 0x13c02983368087 0x12e064837d0093) (w 0xd600081bd0069 0x4c152802d0639 0xb4415382c700be 0x5c0d481a305ae)) (q (w 0x6f401a8003084a 0x4bc0904013836a 0xa8420a83e5034a 0xdcc196842b031e) (w 0x5b407183b1069e 0xc00b81a90026 0xed2009c1b5006a 0xd14197838500c6)))))) (q (q (q (q (q (w 0x5a41608008805b 0xc00b824d003a 0x79c1d480bb003b 0x424070837d006e) (w 0x18c1fd83ab04fa 0xcf41b7832707da 0xde0018425002e 0x3e41b480e10871)) (q (w 0xa8c05d82b50532 0x5c004801d0542 0x3400f401d8006 0x7417f400d8166) (w 0xc5c1528003084a 0x40c13e8109001a 0x6ec01b83ed07f6 0x6c40de81b9006a))) (q (q (w 0xb200ec1b5035a 0x12400983c702da 0x6a41f683fb0212 0xdc0018425002e) (w 0x6c40de81b9006a 0x400e81b5035a 0x110c0c980448027 0x64c0034017841e)) (q (w 0x760218118800f 0x7e1558001050a 0x11a41ec402d8002 0x214098807501fe) (w 0x3201ac04b07fe 0xa9407f81d10106 0x5e402e403780c2 0xad404780fb0122)))) (q (q (q (w 0xdc00480350542 0x1c1558073084a 0x95c016810304f6 0xc025802504a6) (w 0x172003c0130002 0x5fc0eb80298052 0x5bc1bd402d8006 0xf6409883fe8087)) (q (w 0x12c0c6816b084a 0x60c01a4045804a 0x5a412680c5004e 0xb1c1ff81310316) (w 0x9e00180090546 0x1094020806f0609 0x84c0218045004e 0x9401681d9002e))) (q (q (w 0x1c13f800302fe 0x59a013c0130002 0x1bc0768361001e 0xa94059801a801f) (w 0x3e03081d1001e 0x31401080050031 0x2cc008824d011a 0x5ac01b82a502e6)) (q (w 0x84c101800f037e 0xc0bf827f002e 0x1840098001000e 0xc0bf8029004e) (w 0xa92002c001000e 0x1407882e70166 0x4003802700c2 0x22416d82ec800b))))) (q (q (q (q (w 0xa8c14c82a1056a 0xdbc2108374800f 0xa8c1638003000e 0x7bc03c8104801f) (w 0xc4192844f025a 0xdcc1e3818f01c2 0xa64163800f0752 0xc031829d0546)) (q (w 0xf40aa81a68023 0xd1419a816d005e 0xc008833d0686 0xca406f82a48023) (w 0x1c01784450012 0xc7c197832d02da 0x12c0128011064e 0x1cc0018425000a))) (q (q (w 0xe2008c0010476 0x5b4031841502aa 0xe0c19b835d06d2 0x8ec008832106fa) (w 0x140258003004a 0xdfa008c00100e6 0x62c0c6813108b6 0xa8c163808f08ae)) (q (w 0xe0c19b82dd02da 0x94002832106fa 0x40398003084a 0x1c18240138022) (w 0xb9c03080750012 0xc03984250096 0x3c03d808a8013 0x109402580250012)))) (q (q (q (w 0xb9a007c00300e6 0xf0414783c7049e 0xcac147832e802f 0x4c00b8009001e) (w 0x1400080730022 0xfea002c0010556 0x14000810f00da 0x140858000800b)) (q (w 0x5ba002c001003e 0x15a004c1cb081a 0x14111400f8336 0xd8c01f80928023) (w 0x3341ac83c68027 0x93c1b1811f05ce 0xfca009c0010026 0x30a00bc21f015e))) (q (q (w 0xa3c1ba4019800a 0x6e000800306e2 0x3fc0e681b10019 0x1f4023400d8002) (w 0x48c000401f8896 0x1e003805e8043 0x22012c05107f9 0x1403a8461040a)) (q (w 0xf8c12980588013 0x9406e82ac804f 0x9600d8001023e 0x47403a821f0109) (w 0x2014c00100ba 0x17200ec029003a 0x29c00e40198032 0x17200ec00100ba))))))) (q (q (q (q (w 0x7600e8001083e 0x2008c01100b9 0x1c00040298556 0x4c06480610052) (w 0xb9c212801d021e 0x1400780030052 0xcc013400f8002 0xc077800f003e)) (q (w 0x44000801d0216 0x3c0618084801f 0x402e8067000a 0x1c40068084803f) (w 0x7400f8117019a 0x1402e800f0022 0x13400340058002 0x18400c808b0076))) (q (q (w 0x3c039801d021e 0x1400980290002 0x22c01d8024800f 0x40c003811f019a) (w 0x3c039801d021e 0x4c014800100ba 0x241824005800a 0xc00280190036)) (q (w 0xb5417340038002 0x42c001805d014e 0xc1a002c001003a 0x1404780cd0056) (w 0x17400e810b0006 0xaa407b40038002 0x1741ce821f00da 0x2a002c0030002)))) (q (w 0x1741ce80af043e 0x1600280030002 0xe740578261002d 0xc000800500ba) (w 0x14011839c800b 0xcfa002c00300ba 0x402e801500ce 0x280210006)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640158 : (runProg 5 (evenMask 217) (s1640158,get4 s1640158 0) p1640158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  intro h7 h15 h31 h39 h55 h59 h61 h79 h84 h95 h97 h103 h107 h109 h112 h123 h125 h128
  let splitF := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h64 : splitF 64
  · have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
    have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
    have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
    have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
    have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
    have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
    have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
    have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
    have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
    have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
    have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
    have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
    have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
    have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
    have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
    have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
    have u81 := (R u84 (R u82 Z901 82) 84)
    have u86 := (R u84 (R u82 Z906 82) 84)
    have u90 := (R u84 (R u82 Z907 82) 84)
    have u114 := (R u84 (R u82 Z909 82) 84)
    have u34 := Z1712
    have u98 := Z1713
    have u63 := Z3230
    have u127 := Z3231
    have u47 := (R u64 (R u63 Z3235 63) 64)
    have u2 := Z3893
    have u66 := Z3894
    have good : Claims4 f s1640158 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z2726 u55 55) u61 61),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z3226 u125 125) u128 128),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3896 u8 8),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u98 Z2163 98),Z4061,(R u98 Z2163 98),(R u98 Z2163 98)⟩⟩,⟨⟨Z405,(R u127 Z2843 127),Z405,Z405⟩,⟨(R (R Z1179 u71 71) u95 95),Z3462,(R (R Z1179 u71 71) u95 95),(R (R Z1179 u71 71) u95 95)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3924,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R (R Z2297 u47 47) u61 61),(R Z4121 u107 107),(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2935 u59 59) u61 61),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1274,Z3683,Z1274,Z1274⟩,⟨(R u39 Z1854 39),Z3957,(R u39 Z1854 39),(R u39 Z1854 39)⟩,⟨(R u112 Z2468 112),Z4162,(R u112 Z2468 112),(R u112 Z2468 112)⟩⟩,⟨⟨Z777,Z3071,Z777,Z777⟩,⟨Z1404,Z3789,Z1404,Z1404⟩,⟨(R u112 Z2054 112),(R Z4030 u23 23),(R u112 Z2054 112),(R u112 Z2054 112)⟩,(R (R Z2616 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2748 u125 125),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u64 (R u63 Z3265 63) 64),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1529,(R Z3903 u8 8),Z1529,Z1529⟩,⟨(R (R Z2195 u47 47) u59 59),(R Z4068 u107 107),(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),(R u64 Z2873 64),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 Z1214 84),Z3524,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u98 Z1739 98),Z3935,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2329,(R Z4130 u109 109),Z2329,Z2329⟩⟩,⟨⟨Z617,(R (R Z2959 u123 123) u125 125),Z617,Z617⟩,⟨(R (R Z1364 u31 31) u59 59),Z3721,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1932 98),(R Z3981 u23 23),(R u98 Z1932 98),(R u98 Z1932 98)⟩,⟨(R (R u112 Z2482 112) u128 128),Z4166,(R (R u112 Z2482 112) u128 128),(R (R u112 Z2482 112) u128 128)⟩⟩,⟨⟨(R u112 Z816 112),Z3111,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u84 Z1429 84),Z3806,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2064,Z4034,Z2064,Z2064⟩,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z2782,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,(R u64 (R u63 Z3271 63) 64),Z1023,Z1023⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z3913 u8 8),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u112 Z2261 112),Z4074,(R u112 Z2261 112),(R u112 Z2261 112)⟩⟩,⟨⟨(R u65 Z450 65),Z2904,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1218,Z3578,Z1218,Z1218⟩,⟨(R u39 Z1763 39),Z3939,(R u39 Z1763 39),(R u39 Z1763 39)⟩,⟨(R u112 Z2369 112),Z4147,(R u112 Z2369 112),(R u112 Z2369 112)⟩⟩,⟨⟨Z628,Z2965,Z628,Z628⟩,⟨Z1370,Z3737,Z1370,Z1370⟩,⟨(R u98 Z1948 98),(R Z4017 u23 23),(R u98 Z1948 98),(R u98 Z1948 98)⟩,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u112 Z821 112),(R (R Z3122 u123 123) u128 128),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1439,Z3837,Z1439,Z1439⟩,⟨(R (R (R Z2112 u97 97) u107 107) u109 109),Z4046,(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R (R Z2112 u97 97) u107 107) u109 109)⟩,(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z2804 u86 86) u114 114),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R (R Z1074 u81 81) u86 86),Z3333,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z3917 u8 8),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u112 Z2267 112),Z4078,(R u112 Z2267 112),(R u112 Z2267 112)⟩⟩,⟨⟨Z512,(R Z2910 u128 128),Z512,Z512⟩,⟨Z1228,Z3596,Z1228,Z1228⟩,⟨(R u98 Z1837 98),Z3946,(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨(R u112 Z2462 112),Z4157,(R u112 Z2462 112),(R u112 Z2462 112)⟩⟩,⟨⟨Z720,Z3003,Z720,Z720⟩,⟨(R (R Z1392 u95 95) u123 123),Z3756,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2011,(R (R Z4024 u23 23) u109 109),Z2011,Z2011⟩,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨Z917,Z3220,Z917,Z917⟩,⟨(R (R Z1470 u31 31) u61 61),Z3866,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u98 Z2154 98),Z4050,(R u98 Z2154 98),(R u98 Z2154 98)⟩,(R u84 Z2693 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z3227 u125 125) u128 128),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1500,(R (R Z3900 u8 8) u23 23),Z1500,Z1500⟩,⟨Z2166,Z4062,Z2166,Z2166⟩⟩,⟨⟨(R u1 Z423 1),(R u127 Z2847 127),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1180 u71 71) u95 95),Z3463,(R (R Z1180 u71 71) u95 95),(R (R Z1180 u71 71) u95 95)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3925,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R (R Z2299 u47 47) u61 61),(R Z4122 u107 107),(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R (R Z2938 u59 59) u61 61),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨Z1280,Z3684,Z1280,Z1280⟩,⟨(R u39 Z1866 39),Z3958,(R u39 Z1866 39),(R u39 Z1866 39)⟩,⟨(R u112 Z2472 112),Z4163,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u15 Z778 15),(R u64 Z3082 64),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u84 Z1425 84),Z3791,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 Z2055 112),(R Z4031 u23 23),(R u112 Z2055 112),(R u112 Z2055 112)⟩,(R Z2641 u123 123)⟩⟩,⟨⟨⟨Z185,(R Z2752 u125 125),Z185,Z185⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u64 (R u63 Z3266 63) 64),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1530,(R (R Z3907 u8 8) u107 107),Z1530,Z1530⟩,⟨(R (R Z2196 u47 47) u59 59),(R Z4069 u109 109),(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z446 65),Z2888,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1215 84),Z3572,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3936,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2339,(R Z4131 u109 109),Z2339,Z2339⟩⟩,⟨⟨Z618,(R (R Z2960 u123 123) u125 125),Z618,Z618⟩,⟨(R (R Z1366 u31 31) u59 59),Z3722,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1937 98),Z3987,(R u98 Z1937 98),(R u98 Z1937 98)⟩,⟨(R (R u112 Z2484 112) u128 128),Z4167,(R (R u112 Z2484 112) u128 128),(R (R u112 Z2484 112) u128 128)⟩⟩,⟨⟨(R u112 Z818 112),(R (R Z3118 u123 123) u128 128),(R u112 Z818 112),(R u112 Z818 112)⟩,⟨Z1430,Z3809,Z1430,Z1430⟩,⟨Z2065,Z4035,Z2065,Z2065⟩,Z2647⟩⟩,⟨⟨⟨(R u65 Z239 65),Z2787,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R u64 (R u63 Z3273 63) 64),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1606,(R Z3914 u8 8),Z1606,Z1606⟩,⟨(R u112 Z2262 112),Z4075,(R u112 Z2262 112),(R u112 Z2262 112)⟩⟩,⟨⟨(R u65 Z452 65),(R Z2906 u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1225 84),Z3579,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),(R Z3943 u23 23),(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩,⟨(R u112 Z2370 112),Z4154,(R u112 Z2370 112),(R u112 Z2370 112)⟩⟩,⟨⟨(R u15 Z634 15),Z2992,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1381,Z3738,Z1381,Z1381⟩,⟨(R u98 Z1950 98),(R Z4018 u23 23),(R u98 Z1950 98),(R u98 Z1950 98)⟩,Z2488⟩,⟨⟨(R u112 Z822 112),(R Z3123 u128 128),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u84 Z1440 84),Z3840,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u98 Z2145 98),Z4047,(R u98 Z2145 98),(R u98 Z2145 98)⟩,Z2690⟩⟩,⟨⟨⟨(R Z402 u71 71),(R u127 Z2834 127),(R Z402 u71 71),(R Z402 u71 71)⟩,⟨(R u18 Z1083 18),Z3335,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3918,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R u112 Z2268 112),Z4095,(R u112 Z2268 112),(R u112 Z2268 112)⟩⟩,⟨⟨(R u15 Z518 15),(R Z2911 u128 128),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1235,Z3614,Z1235,Z1235⟩,⟨(R u98 Z1839 98),(R Z3950 u107 107),(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨(R u112 Z2463 112),Z4158,(R u112 Z2463 112),(R u112 Z2463 112)⟩⟩,⟨⟨Z722,(R (R Z3015 u90 90) u114 114),Z722,Z722⟩,⟨(R (R Z1393 u95 95) u123 123),Z3763,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u112 Z2051 112),(R Z4026 u23 23),(R u112 Z2051 112),(R u112 Z2051 112)⟩,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨(R u84 Z948 84),Z3221,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3875,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u98 Z2157 98),(R Z4054 u107 107),(R u98 Z2157 98),(R u98 Z2157 98)⟩,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u127 Z3260 127),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1503,(R Z3901 u8 8),Z1503,Z1503⟩,⟨(R (R Z2191 u47 47) u59 59),Z4063,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R u127 Z2850 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1182,Z3465,Z1182,Z1182⟩,⟨(R u98 Z1735 98),(R Z3929 u107 107),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R (R Z2300 u47 47) u61 61),(R Z4123 u107 107),(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨Z614,Z2947,Z614,Z614⟩,⟨(R (R Z1282 u81 81) u90 90),Z3718,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R (R Z1900 u97 97) u103 103) u109 109),Z3959,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z1900 u97 97) u103 103) u109 109)⟩,⟨(R u112 Z2474 112),Z4164,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u15 Z780 15),Z3087,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1427,Z3803,Z1427,Z1427⟩,⟨(R u112 Z2057 112),(R Z4032 u23 23),(R u112 Z2057 112),(R u112 Z2057 112)⟩,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z2753,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u64 (R u63 Z3268 63) 64),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1536,(R (R Z3908 u8 8) u109 109),Z1536,Z1536⟩,⟨Z2223,Z4071,Z2223,Z2223⟩⟩,⟨⟨(R u65 Z447 65),Z2891,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1216,Z3574,Z1216,Z1216⟩,⟨Z1746,Z3937,Z1746,Z1746⟩,⟨(R u112 Z2367 112),(R Z4132 u109 109),(R u112 Z2367 112),(R u112 Z2367 112)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z2961 u123 123) u125 125),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3724,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1942 98),Z4009,(R u98 Z1942 98),(R u98 Z1942 98)⟩,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u112 Z819 112),(R (R Z3119 u123 123) u128 128),(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u84 Z1437 84),Z3830,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2076,(R Z4039 u107 107),Z2076,Z2076⟩,Z2678⟩⟩,⟨⟨⟨Z288,Z2793,Z288,Z288⟩,⟨Z1064,Z3317,Z1064,Z1064⟩,⟨(R Z1627 u31 31),(R Z3915 u8 8),(R Z1627 u31 31),(R Z1627 u31 31)⟩,⟨Z2265,Z4076,Z2265,Z2265⟩⟩,⟨⟨Z498,(R Z2907 u128 128),Z498,Z498⟩,⟨(R u84 Z1226 84),Z3591,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1799,Z3944,Z1799,Z1799⟩,⟨(R u112 Z2371 112),Z4155,(R u112 Z2371 112),(R u112 Z2371 112)⟩⟩,⟨⟨Z671,Z2994,Z671,Z671⟩,⟨(R (R Z1389 u95 95) u123 123),Z3739,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u39 (R u7 Z1971 7) 39),(R Z4019 u23 23),(R u39 (R u7 Z1971 7) 39),(R u39 (R u7 Z1971 7) 39)⟩,Z2499⟩,⟨⟨(R u112 Z823 112),(R u64 Z3188 64),(R u112 Z823 112),(R u112 Z823 112)⟩,⟨Z1464,Z3841,Z1464,Z1464⟩,⟨(R u98 Z2148 98),Z4048,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R Z403 u71 71),(R u127 Z2837 127),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R (R Z1176 u71 71) u95 95),Z3337,(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z3922 u23 23),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨Z2269,(R (R Z4114 u107 107) u109 109),Z2269,Z2269⟩⟩,⟨⟨(R u15 Z519 15),Z2912,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1248,Z3620,Z1248,Z1248⟩,⟨(R u98 Z1841 98),(R Z3951 u109 109),(R u98 Z1841 98),(R u98 Z1841 98)⟩,⟨(R u112 Z2465 112),Z4160,(R u112 Z2465 112),(R u112 Z2465 112)⟩⟩,⟨⟨(R u15 (R u7 Z735 7) 15),(R (R Z3016 u90 90) u114 114),(R u15 (R u7 Z735 7) 15),(R u15 (R u7 Z735 7) 15)⟩,⟨Z1394,Z3786,Z1394,Z1394⟩,⟨(R u112 Z2052 112),(R Z4028 u23 23),(R u112 Z2052 112),(R u112 Z2052 112)⟩,(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨(R u84 Z950 84),Z3222,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1478,Z3881,Z1478,Z1478⟩,⟨(R u98 Z2160 98),(R Z4055 u109 109),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R (R Z2721 u55 55) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R Z2747 u125 125),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1510,(R Z3902 u8 8),Z1510,Z1510⟩,⟨(R (R Z2193 u47 47) u59 59),Z4064,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z440 65),(R Z2855 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1213 84),Z3467,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u98 Z1736 98),(R Z3930 u109 109),(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R (R Z2302 u47 47) u61 61),(R Z4129 u109 109),(R (R Z2302 u47 47) u61 61),(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨Z616,Z2948,Z616,Z616⟩,⟨(R (R Z1286 u81 81) u90 90),Z3719,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1905,Z3960,Z1905,Z1905⟩,⟨(R u112 Z2479 112),Z4165,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u15 Z783 15),(R u64 Z3088 64),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u84 Z1428 84),Z3805,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2060 u103 103),(R Z4033 u23 23),(R Z2060 u103 103),(R Z2060 u103 103)⟩,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z2781,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u64 (R u63 Z3269 63) 64),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1542,(R Z3912 u8 8),Z1542,Z1542⟩,⟨Z2233,Z4073,Z2233,Z2233⟩⟩,⟨⟨(R u65 Z449 65),Z2898,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1217,Z3575,Z1217,Z1217⟩,⟨(R u39 Z1751 39),Z3938,(R u39 Z1751 39),(R u39 Z1751 39)⟩,⟨(R u112 Z2368 112),Z4145,(R u112 Z2368 112),(R u112 Z2368 112)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z2964 u123 123) u125 125),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1369,Z3735,Z1369,Z1369⟩,⟨(R u98 Z1943 98),Z4011,(R u98 Z1943 98),(R u98 Z1943 98)⟩,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z820,(R (R Z3120 u123 123) u128 128),Z820,Z820⟩,⟨(R u84 Z1438 84),Z3835,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2077,(R Z4040 u109 109),Z2077,Z2077⟩,(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z2802 u86 86) u114 114),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R (R Z1072 u81 81) u86 86),Z3325,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1644,(R Z3916 u8 8),Z1644,Z1644⟩,⟨(R u112 Z2266 112),Z4077,(R u112 Z2266 112),(R u112 Z2266 112)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z2909 u128 128),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 Z1227 84),Z3595,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u98 Z1827 98),Z3945,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨(R Z2380 u109 109),Z4156,(R Z2380 u109 109),(R Z2380 u109 109)⟩⟩,⟨⟨Z716,Z2997,Z716,Z716⟩,⟨(R (R Z1390 u95 95) u123 123),Z3741,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z4023 u23 23) u107 107),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩,Z2525⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R u64 Z3191 64),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3861,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u98 Z2151 98),Z4049,(R u98 Z2151 98),(R u98 Z2151 98)⟩,(R u84 Z2692 84)⟩⟩,⟨⟨⟨(R Z404 u71 71),(R u127 Z2841 127),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R Z1177 u95 95),Z3339,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3923,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R Z2273 u107 107),(R Z4120 u107 107),(R Z2273 u107 107),(R Z2273 u107 107)⟩⟩,⟨⟨Z522,(R (R Z2933 u59 59) u61 61),Z522,Z522⟩,⟨Z1273,Z3632,Z1273,Z1273⟩,⟨Z1852,Z3955,Z1852,Z1852⟩,⟨(R u112 Z2466 112),Z4161,(R u112 Z2466 112),(R u112 Z2466 112)⟩⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z3017 u90 90) u114 114),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1400,Z3787,Z1400,Z1400⟩,⟨Z2053,(R Z4029 u23 23),Z2053,Z2053⟩,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u84 Z952 84),(R (R Z3224 u125 125) u128 128),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3895 u8 8),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z2161 98),Z4059,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R (R Z2724 u55 55) u61 61)⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p1640158 ok1640158)
  · have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
    have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
    have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
    have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
    have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
    have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
    have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
    have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
    have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
    have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
    have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
    have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
    have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
    have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
    have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
    have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
    have u81 := (R u84 (R u82 Z901 82) 84)
    have u86 := (R u84 (R u82 Z906 82) 84)
    have u90 := (R u84 (R u82 Z907 82) 84)
    have u114 := (R u84 (R u82 Z909 82) 84)
    have u20 := (R u84 Z970 84)
    have u34 := Z1712
    have u98 := Z1713
    have u48 := (R u112 Z2435 112)
    have u63 := Z3230
    have u127 := Z3231
    have u2 := Z3893
    have u66 := Z3894
    have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
    have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
    have u205 := (R u191 Z3880 191)
    have u206 := (R u205 Z3881 205)
    have u208 := (R u191 Z3882 191)
    have u210 := (R u191 Z3883 191)
    have u212 := (R u191 Z3884 191)
    have u214 := (R u191 Z3885 191)
    have u207 := (R u208 Z3331 208)
    have u209 := (R u210 Z3333 210)
    have u211 := (R u212 Z3335 212)
    have u213 := (R u214 Z3337 214)
    have u140 := (R Z3432 u206 206)
    have u142 := (R Z3451 u206 206)
    have u143 := (R Z3465 u213 213)
    have u155 := (R Z3575 u209 209)
    have u157 := (R Z3591 u207 207)
    have u160 := (R Z3614 u206 206)
    have u166 := (R Z3671 u206 206)
    have u167 := (R Z3684 u211 211)
    have u171 := (R Z3719 u209 209)
    have u173 := (R Z3735 u207 207)
    have u179 := (R Z3787 u209 209)
    have u181 := (R Z3803 u207 207)
    have u184 := (R Z3826 u206 206)
    have u185 := (R Z3835 u207 207)
    have u188 := (R Z3858 u206 206)
    have u190 := (R Z3873 u206 206)
    have good : Claims4 f s2441957 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1389 u95 95) u123 123),Z2499,(R Z3915 u8 8)⟩,⟨(R u15 Z513 15),(R (R Z1548 u86 86) u90 90),Z2761,Z4044⟩,⟨(R u15 Z725 15),Z1905,Z2989,Z4162⟩,⟨(R u18 Z1083 18),(R u98 Z2163 98),Z3493,(R u18 Z1083 18)⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1425 84),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3938⟩,⟨Z575,(R (R Z1655 u95 95) u128 128),(R u127 Z2841 127),Z4064⟩,⟨Z820,(R u98 Z1948 98),Z3091,Z820⟩,⟨(R u84 Z1213 84),Z2239,Z3602,(R u84 Z1213 84)⟩⟩,⟨⟨(R Z400 u71 71),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2679,Z3960⟩,⟨(R u15 Z621 15),(R u39 Z1752 39),Z2904,Z4099⟩,⟨(R u84 Z951 84),Z2056,Z3197,(R u84 Z951 84)⟩,⟨Z1254,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3773,Z1254⟩⟩,⟨⟨(R u65 Z440 65),Z1507,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4020 u23 23)⟩,⟨(R Z694 u142 142),(R u98 Z1829 98),Z2948,(R Z4132 u109 109)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2117,Z3317,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u18 Z1299 18),(R Z2380 u109 109),Z3866,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1393 u95 95) u123 123),Z2525,Z3920⟩,⟨(R u15 Z524 15),Z1617,Z2776,Z4048⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u34 Z1916 34),Z2994,Z4166⟩,⟨(R u18 Z1095 18),Z2179,Z3500,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1430,(R Z2644 u123 123),Z3944⟩,⟨Z595,(R u34 (R u1 Z1663 1) 34),(R Z2855 u103 103),Z4071⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 (R u7 Z1962 7) 39),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1217,Z2265,Z3635,Z1217⟩⟩,⟨⟨(R Z404 u71 71),Z1490,(R u84 Z2683 84),Z3987⟩,⟨(R u15 Z631 15),(R (R (R Z1794 u97 97) u103 103) u107 107),(R Z2910 u128 128),(R Z4118 u107 107)⟩,⟨Z961,Z2065,(R (R (R Z3201 u61 61) u64 64) u190 190),Z961⟩,⟨Z1273,Z2336,Z3797,Z1273⟩⟩,⟨⟨(R u65 Z447 65),Z1513,Z2733,(R Z4028 u23 23)⟩,⟨Z702,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z4147⟩,⟨(R (R Z1044 u5 5) u23 23),(R u34 Z2128 34),Z3323,(R (R Z1044 u5 5) u23 23)⟩,⟨(R u18 Z1308 18),(R u112 Z2466 112),(R Z3898 u8 8),(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1400,(R u34 (R u18 Z2551 18) 34),Z3925⟩,⟨Z546,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2782,(R Z4054 u107 107)⟩,⟨(R u15 Z783 15),(R Z1929 u166 166),(R (R Z3013 u90 90) u114 114),(R u15 Z783 15)⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3521,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),(R u84 Z1440 84),Z2652,(R Z3950 u107 107)⟩,⟨Z612,(R u34 Z1719 34),Z2875,Z4076⟩,⟨(R u18 Z894 18),Z2011,Z3117,(R u18 Z894 18)⟩,⟨(R u84 Z1227 84),Z2269,Z3651,(R u84 Z1227 84)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1497 u95 95) u125 125),(R u84 Z2693 84),Z4007⟩,⟨Z650,(R u34 Z1801 34),Z2921,(R Z4122 u107 107)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2077,Z3223,(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2349,Z3813,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z455,Z1520,(R Z2748 u125 125),(R Z4032 u23 23)⟩,⟨Z713,Z1852,Z2965,Z4154⟩,⟨Z1065,(R u98 Z2145 98),Z3328,Z1065⟩,⟨Z1355,(R u112 Z2474 112),(R Z3903 u8 8),Z1355⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z1407,Z2594,Z3934⟩,⟨(R (R Z564 u79 79) u107 107),Z1644,(R (R Z2804 u86 86) u114 114),Z4060⟩,⟨(R u112 Z816 112),(R u98 Z1938 98),Z3071,(R u112 Z816 112)⟩,⟨(R (R Z1181 u71 71) u95 95),Z2227,Z3559,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1455,(R Z2670 u20 20),Z3956⟩,⟨Z616,(R u98 Z1739 98),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4083 u109 109)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R u112 Z2052 112),(R (R Z3122 u123 123) u128 128),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1239,Z2285,Z3745,Z1239⟩⟩,⟨⟨(R u1 Z424 1),Z1502,Z2710,Z4015⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1813 34),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4128 u109 109)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2089,(R (R Z3227 u125 125) u128 128),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u18 Z1290 18),(R u112 Z2368 112),Z3847,(R u18 Z1290 18)⟩⟩,⟨⟨Z498,Z1530,Z2753,Z4036⟩,⟨Z720,(R Z1877 u5 5),Z2971,Z4158⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2157 98),Z3447,(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R u112 Z2485 112) u128 128),(R Z3910 u8 8),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1390 u95 95) u123 123),Z2511,(R Z3916 u8 8)⟩,⟨(R u15 Z518 15),(R (R Z1551 u86 86) u90 90),Z2762,Z4045⟩,⟨(R u15 (R u7 Z726 7) 15),(R u34 Z1906 34),Z2990,Z4163⟩,⟨(R u18 Z1087 18),Z2166,Z3495,(R u18 Z1087 18)⟩⟩,⟨⟨(R u84 Z187 84),Z1426,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3939⟩,⟨Z584,(R (R Z1656 u95 95) u128 128),(R u127 Z2843 127),Z4065⟩,⟨(R u112 Z821 112),(R u98 Z1949 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u112 Z821 112)⟩,⟨(R u84 Z1214 84),Z2243,Z3604,(R u84 Z1214 84)⟩⟩,⟨⟨(R Z401 u71 71),Z1478,(R u84 Z2680 84),(R Z3981 u23 23)⟩,⟨(R u15 Z622 15),(R u39 Z1763 39),(R Z2906 u128 128),Z4101⟩,⟨(R u84 Z952 84),(R u112 Z2057 112),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u84 Z952 84)⟩,⟨Z1256,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3774,Z1256⟩⟩,⟨⟨(R u65 Z441 65),Z1509,(R (R (R Z2726 u55 55) u61 61) u181 181),(R (R Z4023 u23 23) u107 107)⟩,⟨(R Z695 u142 142),(R u98 Z1836 98),Z2958,Z4141⟩,⟨(R u84 Z1021 84),(R u34 Z2119 34),Z3318,(R u84 Z1021 84)⟩,⟨(R u18 Z1303 18),(R u112 Z2462 112),Z3868,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1394,(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z3922 u23 23)⟩,⟨(R u15 Z525 15),Z1618,Z2778,Z4049⟩,⟨Z777,(R u34 Z1917 34),Z2997,Z4167⟩,⟨Z1156,Z2185,Z3505,Z1156⟩⟩,⟨⟨(R u65 Z237 65),(R u84 Z1437 84),(R Z2645 u123 123),Z3945⟩,⟨Z601,(R u34 (R u1 Z1666 1) 34),Z2859,Z4073⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 (R u7 Z1965 7) 39),Z3111,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1218,(R u112 Z2266 112),Z3637,Z1218⟩⟩,⟨⟨Z405,(R Z1494 u95 95),Z2690,(R Z3995 u107 107)⟩,⟨(R u15 Z634 15),(R (R (R Z1798 u97 97) u103 103) u107 107),(R Z2911 u128 128),(R Z4119 u107 107)⟩,⟨Z962,Z2067,Z3220,Z962⟩,⟨Z1274,Z2337,Z3799,Z1274⟩⟩,⟨⟨(R u65 Z449 65),Z1515,Z2736,(R Z4029 u23 23)⟩,⟨Z703,(R u98 Z1840 98),(R Z2962 u123 123),Z4149⟩,⟨(R (R Z1046 u5 5) u23 23),(R u34 Z2131 34),Z3324,(R (R Z1046 u5 5) u23 23)⟩,⟨Z1341,(R u112 Z2468 112),(R (R Z3900 u8 8) u23 23),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1401,(R u34 (R u18 Z2557 18) 34),(R Z3929 u107 107)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1629 u31 31) u64 64) u160 160),Z2787,(R Z4055 u109 109)⟩,⟨Z789,(R u98 Z1932 98),(R (R Z3015 u90 90) u114 114),Z789⟩,⟨(R Z1177 u95 95),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3524,(R Z1177 u95 95)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),Z1447,Z2653,(R Z3951 u109 109)⟩,⟨Z613,(R u34 (R Z1729 u2 2) 34),Z2878,Z4077⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u39 Z2014 39),(R (R Z3118 u123 123) u128 128),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1228,(R Z2273 u107 107),Z3670,Z1228⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1499 u95 95) u125 125),(R Z2694 u114 114),Z4009⟩,⟨Z652,(R u34 Z1802 34),Z2922,(R Z4123 u107 107)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2080,(R (R Z3224 u125 125) u128 128),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z2351 u48 48),Z3817,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R Z483 u2 2),Z1521,(R Z2750 u125 125),(R Z4033 u23 23)⟩,⟨Z715,(R u39 Z1854 39),Z2966,Z4155⟩,⟨Z1069,(R u98 Z2148 98),Z3375,Z1069⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R u112 Z2479 112),(R Z3904 u8 8),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z1413,Z2597,Z3935⟩,⟨Z565,Z1649,(R (R Z2805 u86 86) u114 114),Z4061⟩,⟨Z817,(R u98 Z1942 98),Z3085,Z817⟩,⟨Z1182,Z2231,Z3560,Z1182⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2671 u20 20),Z3957⟩,⟨Z617,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4093⟩,⟨(R u84 Z948 84),Z2053,Z3177,(R u84 Z948 84)⟩,⟨Z1242,Z2294,Z3756,Z1242⟩⟩,⟨⟨(R u1 Z426 1),Z1503,Z2719,(R Z4017 u23 23)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1826 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4129 u109 109)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2100,(R Z3229 u128 128),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u18 Z1293 18),(R u112 Z2369 112),Z3848,(R u18 Z1293 18)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z1536,Z2755,(R Z4039 u107 107)⟩,⟨Z721,Z1888,Z2972,Z4159⟩,⟨(R u18 Z1077 18),(R u98 Z2158 98),Z3488,(R u18 Z1077 18)⟩,⟨Z1369,(R (R u112 Z2486 112) u128 128),(R Z3912 u8 8),Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1391 u123 123),Z2512,(R Z3917 u8 8)⟩,⟨(R u15 Z519 15),(R (R Z1552 u86 86) u90 90),Z2767,Z4046⟩,⟨(R u15 (R u7 Z729 7) 15),(R u34 Z1910 34),Z2991,Z4164⟩,⟨(R u18 Z1089 18),Z2172,Z3496,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u84 Z1428 84),(R Z2641 u123 123),Z3941⟩,⟨(R Z588 u140 140),(R (R Z1657 u95 95) u128 128),(R u127 Z2847 127),(R Z4068 u107 107)⟩,⟨(R u112 Z822 112),(R u98 Z1950 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u112 Z822 112)⟩,⟨(R u84 Z1215 84),(R u112 Z2261 112),Z3613,(R u84 Z1215 84)⟩⟩,⟨⟨(R Z402 u71 71),Z1479,Z2681,Z3983⟩,⟨Z628,(R Z1770 u3 3),(R Z2907 u128 128),(R (R Z4114 u107 107) u109 109)⟩,⟨(R u84 Z953 84),(R Z2060 u103 103),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u84 Z953 84)⟩,⟨Z1259,Z2329,Z3793,Z1259⟩⟩,⟨⟨(R u65 Z443 65),Z1510,Z2727,(R (R Z4024 u23 23) u109 109)⟩,⟨Z700,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z4143⟩,⟨Z1023,(R u34 Z2122 34),Z3319,Z1023⟩,⟨(R u18 Z1305 18),(R u112 Z2463 112),(R Z3895 u8 8),(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1395,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3923⟩,⟨(R u15 Z531 15),Z1620,Z2779,Z4050⟩,⟨(R u15 Z778 15),(R u34 Z1922 34),Z3003,(R u15 Z778 15)⟩,⟨Z1159,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3506,Z1159⟩⟩,⟨⟨(R u65 Z238 65),(R u84 Z1438 84),(R Z2646 u123 123),Z3946⟩,⟨Z606,(R u34 (R u1 Z1668 1) 34),Z2871,Z4074⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 (R u7 Z1971 7) 39),Z3112,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u84 Z1225 84),(R u112 Z2267 112),Z3639,(R u84 Z1225 84)⟩⟩,⟨⟨Z406,(R (R Z1495 u95 95) u125 125),(R u84 Z2691 84),(R Z3997 u109 109)⟩,⟨Z637,Z1799,Z2912,(R Z4120 u107 107)⟩,⟨Z963,Z2070,Z3221,Z963⟩,⟨Z1277,Z2339,Z3800,Z1277⟩⟩,⟨⟨(R u65 Z450 65),Z1516,Z2739,(R Z4030 u23 23)⟩,⟨Z705,(R u98 Z1841 98),(R Z2963 u125 125),Z4151⟩,⟨Z1063,(R u34 Z2134 34),Z3325,Z1063⟩,⟨Z1343,(R u112 Z2470 112),(R Z3901 u8 8),Z1343⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1404,(R u34 (R u18 Z2560 18) 34),(R Z3930 u109 109)⟩,⟨(R (R Z561 u79 79) u107 107),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2793,Z4057⟩,⟨Z814,(R u98 Z1936 98),(R (R Z3016 u90 90) u114 114),Z814⟩,⟨(R (R Z1179 u71 71) u95 95),Z2223,Z3546,(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨Z275,Z1452,Z2655,Z3953⟩,⟨Z614,(R u98 Z1735 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4078⟩,⟨Z917,(R u39 Z2017 39),(R (R Z3119 u123 123) u128 128),Z917⟩,⟨Z1235,Z2281,Z3706,Z1235⟩⟩,⟨⟨(R u1 Z421 1),Z1500,Z2700,Z4011⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1810 34),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4125 u109 109)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2083,(R (R Z3225 u125 125) u128 128),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2355 u48 48),Z3823,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R Z484 u2 2),Z1525,(R Z2751 u125 125),Z4034⟩,⟨Z717,(R u39 Z1855 39),Z2968,Z4156⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2151 98),Z3415,(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R u112 Z2482 112) u128 128),(R (R Z3907 u8 8) u107 107),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z1415 u20 20),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3936⟩,⟨Z571,(R Z1653 u95 95),(R u127 Z2834 127),Z4062⟩,⟨(R u112 Z818 112),(R u98 Z1943 98),Z3086,(R u112 Z818 112)⟩,⟨Z1197,Z2232,Z3581,Z1197⟩⟩,⟨⟨Z392,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2673 u20 20),Z3958⟩,⟨Z618,Z1746,Z2898,Z4095⟩,⟨(R u84 Z949 84),(R u112 Z2054 112),Z3194,(R u84 Z949 84)⟩,⟨Z1247,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3765,Z1247⟩⟩,⟨⟨(R u65 Z434 65),Z1504,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4018 u23 23)⟩,⟨Z671,(R u98 Z1827 98),Z2946,(R Z4130 u109 109)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u127 Z3260 127),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u18 Z1296 18),(R u112 Z2370 112),Z3849,(R u18 Z1296 18)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z1542,Z2756,(R Z4040 u109 109)⟩,⟨Z722,(R (R (R Z1900 u97 97) u103 103) u109 109),Z2977,Z4160⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3489,(R u18 Z1081 18)⟩,⟨Z1370,(R (R u112 Z2487 112) u128 128),(R Z3913 u8 8),Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1392 u95 95) u123 123),Z2513,Z3918⟩,⟨Z522,Z1606,Z2768,Z4047⟩,⟨(R u15 (R u7 Z735 7) 15),(R u34 Z1911 34),Z2992,Z4165⟩,⟨(R u18 Z1094 18),Z2174,Z3498,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u84 Z1429 84),(R Z2642 u123 123),(R Z3943 u23 23)⟩,⟨Z593,(R Z1658 u128 128),(R u127 Z2850 127),(R Z4069 u109 109)⟩,⟨(R u112 Z823 112),Z1955,(R (R (R Z3094 u59 59) u64 64) u188 188),(R u112 Z823 112)⟩,⟨Z1216,(R u112 Z2262 112),Z3632,Z1216⟩⟩,⟨⟨(R Z403 u71 71),Z1481,(R u84 Z2682 84),Z3985⟩,⟨(R u15 Z630 15),(R (R (R Z1793 u97 97) u103 103) u107 107),(R Z2909 u128 128),(R Z4116 u107 107)⟩,⟨Z960,Z2064,(R (R (R Z3200 u61 61) u64 64) u190 190),Z960⟩,⟨Z1260,Z2335,Z3795,Z1260⟩⟩,⟨⟨(R u65 Z446 65),Z1512,Z2732,(R Z4026 u23 23)⟩,⟨Z701,(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125),Z4145⟩,⟨Z1032,(R u34 Z2125 34),Z3321,Z1032⟩,⟨(R u18 Z1306 18),(R u112 Z2465 112),(R Z3896 u8 8),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1398,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3924⟩,⟨Z541,Z1623,Z2781,Z4051⟩,⟨(R u15 Z780 15),(R u34 Z1924 34),(R Z3012 u114 114),(R u15 Z780 15)⟩,⟨Z1168,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3517,Z1168⟩⟩,⟨⟨(R u65 Z239 65),Z1439,Z2647,Z3947⟩,⟨Z607,(R u34 (R u1 Z1669 1) 34),Z2872,Z4075⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3113,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u84 Z1226 84),(R u112 Z2268 112),Z3641,(R u84 Z1226 84)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1496 u95 95) u125 125),(R u84 Z2692 84),Z4005⟩,⟨(R Z643 u5 5),(R u34 Z1800 34),Z2920,(R Z4121 u107 107)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2076,Z3222,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1280,Z2348,Z3810,Z1280⟩⟩,⟨⟨(R u65 Z452 65),Z1519,(R Z2747 u125 125),(R Z4031 u23 23)⟩,⟨Z706,Z1850,(R (R Z2964 u123 123) u125 125),Z4153⟩,⟨Z1064,(R u34 Z2137 34),Z3327,Z1064⟩,⟨Z1344,(R u112 Z2472 112),(R Z3902 u8 8),Z1344⟩⟩⟩,⟨⟨⟨Z172,Z1406,(R u34 (R u18 Z2561 18) 34),Z3932⟩,⟨(R (R Z563 u79 79) u107 107),(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z2802 u86 86) u114 114),Z4059⟩,⟨Z815,(R u98 Z1937 98),(R (R Z3017 u90 90) u114 114),Z815⟩,⟨(R (R Z1180 u71 71) u95 95),Z2226,Z3553,(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨Z288,Z1453,Z2664,Z3955⟩,⟨Z615,(R u98 Z1736 98),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4081 u107 107)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R u112 Z2051 112),(R (R Z3120 u123 123) u128 128),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1236,Z2283,Z3742,Z1236⟩⟩,⟨⟨(R u1 Z423 1),Z1501,Z2707,Z4013⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1811 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4127 u109 109)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2088,(R (R Z3226 u125 125) u128 128),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u112 Z2367 112),Z3842,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z486,Z1529,(R Z2752 u125 125),Z4035⟩,⟨Z719,(R u39 Z1866 39),Z2969,Z4157⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2154 98),Z3417,(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R u112 Z2484 112) u128 128),(R (R Z3908 u8 8) u109 109),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z185,(R Z1418 u20 20),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3937⟩,⟨Z572,(R (R Z1654 u95 95) u128 128),(R u127 Z2837 127),Z4063⟩,⟨(R u112 Z819 112),(R u98 Z1944 98),Z3087,(R u112 Z819 112)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z2233,Z3582,(R (R (R Z1205 u8 8) u20 20) u23 23)⟩⟩,⟨⟨Z395,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2678,Z3959⟩,⟨(R u15 Z619 15),(R u39 Z1751 39),Z2901,Z4097⟩,⟨(R u84 Z950 84),(R u112 Z2055 112),Z3195,(R u84 Z950 84)⟩,⟨Z1248,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3771,Z1248⟩⟩,⟨⟨(R u65 Z437 65),Z1506,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4019 u23 23)⟩,⟨Z687,(R u98 Z1828 98),Z2947,(R Z4131 u109 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R (R Z2116 u97 97) u107 107) u109 109),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u18 Z1297 18),(R u112 Z2371 112),Z3854,(R u18 Z1297 18)⟩⟩,⟨⟨Z512,(R (R Z1547 u86 86) u90 90),Z2757,Z4042⟩,⟨Z723,(R (R (R Z1904 u97 97) u103 103) u109 109),Z2978,Z4161⟩,⟨(R u18 Z1082 18),(R u98 Z2161 98),Z3491,(R u18 Z1082 18)⟩,⟨Z1381,Z2488,(R Z3914 u8 8),Z1381⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
    exact refute (finish_target 6 217 checked2 prog3 ready3)
