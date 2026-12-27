import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2546101 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1089970077883973778) (lf 121510733389981) (lf 3391835)) (node (lf 114909770817679) (lf 43435608825863) (lf 1080992018976014504) (lf 15369109520)) (node (lf 6509830161) (lf 44535523139599) (lf 8389566579) (lf 133052584837166)) (node (lf 102816082649227) (lf 16443416787) (lf 3490073) (lf 16913309820))) (node (node (lf 11208351879) (lf 1515577) (lf 53332555800609) (lf 3211625)) (node (lf 14161436819) (lf 1035945575462789254) (lf 62129722712141) (lf 1875992)) (node (lf 1482921) (lf 1712209) (lf 7852597337) (lf 1876035)) (node (lf 15906218125) (lf 1777753) (lf 3359023) (lf 15906218125))) (node (node (lf 13624254603) (lf 102816351084699) (lf 827491) (lf 3424627)) (node (lf 85232590957988797898440714) (lf 15638143177) (lf 9298226494919463764140) (lf 131951865233436)) (node (lf 783718705347707014) (lf 132505178579089) (lf 139104597410012) (lf 14362083414)) (node (lf 1450033) (lf 51133398212635) (lf 3440955) (lf 1450033))) (node (node (lf 5301723147) (lf 1441952) (lf 128108608413863) (lf 3359103)) (node (lf 720662262378037388) (lf 1053955576194228362) (lf 132506722107568) (lf 16107044899)) (node (lf 12416524425) (lf 118211795902611) (lf 3260675) (lf 827488)) (node (lf 16174686377) (lf 53332555817045) (lf 3162443) (lf 16174686377)))) (node (node (node (lf 1204363) (lf 3557187605) (lf 995415378645057692) (lf 3318163)) (node (lf 1812111379) (lf 98530627489893313900199942) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 319523) (lf 100948774286038799349235726) (lf 8389566517) (lf 117660227125306)) (node (lf 8633913991695816810658) (lf 9003002018649834406036) (lf 3408159) (lf 138553901154406))) (node (node (lf 7305658333200028598407) (lf 466985) (lf 106390194929471084095537184) (lf 3457387)) (node (lf 10330573028833030774804) (lf 7047028807) (lf 68727060930637) (lf 16241279000)) (node (lf 1876149) (lf 62128917192783) (lf 1693423836420964408) (lf 16241279043)) (node (lf 1360113478899417126) (lf 6510288983) (lf 3506479) (lf 1360113478899417126))) (node (node (lf 11476885643) (lf 102816283967642) (lf 1876195) (lf 3252619)) (node (lf 120407060603019) (lf 50033081278475) (lf 62129722695729) (lf 11678277678)) (node (lf 3288670247) (lf 1728595) (lf 1056863) (lf 128657222615126)) (node (lf 11216124826914660876304) (lf 12765570287405265141786) (lf 3244349) (lf 11216124826914660876304))) (node (node (lf 81605370723237347941498886) (lf 680003) (lf 1908841) (lf 3473791)) (node (lf 2214813711) (lf 7315497035) (lf 64329148424243) (lf 16912449571)) (node (lf 1400875) (lf 981902380739747986) (lf 3416479) (lf 16107044960)) (node (lf 1466419) (lf 68725718605901) (lf 3457359) (lf 1466419)))) (node (node (node (lf 1105927) (lf 12416622771) (lf 794719) (lf 3514795)) (node (lf 5570256915) (lf 113812943986823) (lf 130307900334251) (lf 1335320)) (node (lf 1368227) (lf 114912858300615) (lf 139104664330421) (lf 126456320278586)) (node (lf 3288703019) (lf 1540282755513507922) (lf 3522847) (lf 133057014022256))) (node (node (lf 109960827576454) (lf 33539064487979) (lf 63229100089443) (lf 3244397)) (node (lf 1946378251) (lf 5436416009) (lf 139104396091627) (lf 102265050841116)) (node (lf 6912548903) (lf 62127843418129) (lf 68727329366109) (lf 13825253454)) (node (lf 97318524510375) (lf 6510288981) (lf 3309875) (lf 97318524510375))) (node (node (lf 918828891648401546) (lf 68723570860061) (lf 1892455) (lf 3506553)) (node (lf 837755303000948874) (lf 120410416455883) (lf 13577380161132188794928) (lf 14362632278)) (node (lf 7046832169) (lf 63227623530515) (lf 8658067553) (lf 14630518874)) (node (lf 97318524493969) (lf 120410684874907) (lf 3178821) (lf 97318524493969))) (node (node (lf 113811198713999) (lf 1679561) (lf 7047274569) (lf 85771570872336)) (node (lf 157236471267342) (lf 14832738507) (lf 1666395090623021106) (lf 117659421818926)) (node (lf 32438747488267) (lf 5973385299) (lf 3547567) (lf 15436914790)) (node (lf 3959840787) (lf 68725987057741) (lf 3277139) (lf 3959840787)))) (node (node (node (lf 2617368583) (lf 170428060811302) (lf 6376054863) (lf 3342691)) (node (lf 10403111059) (lf 118211393151111) (lf 129758144315562) (lf 14362001432)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 1990887) (lf 138550948364346)) (node (lf 7315267629) (lf 14564384967) (lf 3211559) (lf 7315267629))) (node (node (lf 5033287691) (lf 1414163272303001642) (lf 1053968771944571042) (lf 3457393)) (node (lf 6107127827) (lf 15638012103) (lf 130307900154029) (lf 10469769244)) (node (lf 88859811084653856798556166) (lf 114912858316945) (lf 14020102025498824900668) (lf 131955220676686)) (node (lf 96768768688294) (lf 6510288921) (lf 3473719) (lf 96768768688294))) (node (node (lf 3154255887) (lf 12416589985) (lf 1612345848116068390) (lf 3375485)) (node (lf 51129505521691) (lf 120410416439435) (lf 132507057660081) (lf 1876003)) (node (lf 12416524455) (lf 63228026183699) (lf 3162371) (lf 128657491050586)) (node (lf 132503030849681) (lf 120960977551514) (lf 3293509) (lf 132503030849681))) (node (node (lf 927837190347636870) (lf 1876181) (lf 108807456308923179341512744) (lf 113259361976336)) (node (lf 2214830097) (lf 15906513101) (lf 16309313715) (lf 15369355310)) (node (lf 90068884478223274941366282) (lf 7852499029) (lf 3178773) (lf 16108003440)) (node (lf 102816485367955) (lf 105181121517887267174711324) (lf 3424599) (lf 102816485367955))))) (node (node (node (node (lf 1138823) (lf 1482805) (lf 139103053766813) (lf 3490139)) (node (lf 114910844690577) (lf 56630687948871) (lf 1925227) (lf 126453501706256)) (node (lf 53328528744465) (lf 44535523106831) (lf 7852679253) (lf 138550143057966)) (node (lf 129205167055019) (lf 14832836821) (lf 3522841) (lf 128658296356966))) (node (node (lf 13355835527) (lf 3825639449) (lf 53332555735073) (lf 3359083)) (node (lf 10182981059645553156114) (lf 1646665) (lf 62129722712109) (lf 15435874328)) (node (lf 1876137) (lf 53331750412365) (lf 7852597305) (lf 15435874371)) (node (lf 1433647) (lf 53332287348821) (lf 3408175) (lf 1433647))) (node (node (lf 10403045515) (lf 12550815914) (lf 860261) (lf 3473779)) (node (lf 102814874558611) (lf 15638012041) (lf 9298240007367613317292) (lf 133051376877596)) (node (lf 1035923583082487970) (lf 132505178546321) (lf 16980541676) (lf 14362124374)) (node (lf 62125695688749) (lf 12765570287955625001034) (lf 3473723) (lf 62125695688749))) (node (node (lf 3154239495) (lf 12349472928) (lf 127008828350631) (lf 3383707)) (node (lf 990879889489084564) (lf 1053962173263995018) (lf 1085497268139327664) (lf 16107462768)) (node (lf 15637881001) (lf 133605361377491) (lf 3293443) (lf 1876064)) (node (lf 132503030800529) (lf 53332555817037) (lf 3244363) (lf 132503030800529)))) (node (node (node (lf 1335435) (lf 7852171315) (lf 6510338139) (lf 3375457)) (node (lf 3422724115) (lf 98531217785703672605851654) (lf 1630362445917470762) (lf 138548129792016)) (node (lf 352291) (lf 12322848423588720623630) (lf 112434676543674628493180980) (lf 119859250413626)) (node (lf 8633859947400709554314) (lf 1761367) (lf 3440927) (lf 131957099724906))) (node (node (lf 40133852274697) (lf 466969) (lf 106390194929471084095471648) (lf 3506539)) (node (lf 10330573028833030774792) (lf 4899528713) (lf 68727060930605) (lf 16912449560)) (node (lf 1026919682631073954) (lf 53331750412305) (lf 1693423836420833336) (lf 117661569302606)) (node (lf 1360113478899417102) (lf 53332287348761) (lf 3522863) (lf 1360113478899417102))) (node (node (lf 13624369291) (lf 102816283967642) (lf 1908965) (lf 3375481)) (node (lf 120409073885339) (lf 99739700883462732043010058) (lf 62129454063665) (lf 12482723875)) (node (lf 3825541159) (lf 50033618231379) (lf 25636634718) (lf 131955757547606)) (node (lf 11879702701) (lf 121510733439179) (lf 3309885) (lf 11879702701))) (node (node (lf 113809185431691) (lf 811075) (lf 7584161895) (lf 3506559)) (node (lf 157232310468622) (lf 6241787981) (lf 1666395641519816786) (lf 16912769148)) (node (lf 32438747504683) (lf 1089988771796639890) (lf 3449251) (lf 16241279072)) (node (lf 3959857203) (lf 68725718605853) (lf 3490127) (lf 3959857203)))) (node (node (node (lf 1006706695) (lf 16443154611) (lf 6376087639) (lf 3539297)) (node (lf 5570453523) (lf 118210990497927) (lf 130307900137643) (lf 11677319192)) (node (lf 1400995) (lf 114912858300559) (lf 1135041812513980628) (lf 128655343566906)) (node (lf 4094009387) (lf 1540282755513507910) (lf 3178789) (lf 138554572243056))) (node (node (lf 109962438189190) (lf 33539064487963) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 3959660571) (lf 7047159881) (lf 132507057873069) (lf 113260167282716)) (node (lf 3154436103) (lf 62128917192777) (lf 68727329235005) (lf 15369617486)) (node (lf 97318524510351) (lf 53332287332377) (lf 3359031) (lf 97318524510351))) (node (node (lf 918828892453707914) (lf 68723570745373) (lf 57731273482311) (lf 3539321)) (node (lf 981870491076804746) (lf 129206509478091) (lf 13577380161131920359472) (lf 14630469667)) (node (lf 7046897705) (lf 63228026216531) (lf 1056881) (lf 14630559834)) (node (lf 132503030849705) (lf 120960977617098) (lf 3195205) (lf 132503030849705))) (node (node (lf 113811198697611) (lf 1745097) (lf 7047274537) (lf 10939924496)) (node (lf 157236471218190) (lf 15906480331) (lf 16443662563) (lf 119858445107246)) (node (lf 58827831894059) (lf 6241820755) (lf 3383707) (lf 15704342629)) (node (lf 7718002739) (lf 53332555702301) (lf 3342675) (lf 7718002739)))) (node (node (node (lf 4764852231) (lf 20804206642) (lf 778327) (lf 3424615)) (node (lf 12013723795) (lf 127007486173319) (lf 129207784521898) (lf 14630469656)) (node (lf 1417379) (lf 114363102478478) (lf 1990871) (lf 13825065027)) (node (lf 11879686315) (lf 14430134471) (lf 3309863) (lf 11879686315))) (node (node (lf 2885902347) (lf 1414163272303001626) (lf 1089997568963535010) (lf 3482023)) (node (lf 3959644171) (lf 14564335817) (lf 139104396091597) (lf 10469810204)) (node (lf 96218610196615) (lf 132505178595529) (lf 14020102025498824769596) (lf 133054732320846)) (node (lf 96768768688270) (lf 1794139) (lf 3506487) (lf 96768768688270))) (node (node (lf 5301739535) (lf 12349472928) (lf 1612345298024710182) (lf 3391869)) (node (lf 51131384602653) (lf 129206509461643) (lf 132506990739664) (lf 15435874339)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3187075) (lf 131956025983066)) (node (lf 11879686289) (lf 990912328639266970) (lf 3342661) (lf 11879686289))) (node (node (lf 1187857) (lf 125358554317000) (lf 132506789404873) (lf 117657408552976)) (node (lf 6509830173) (lf 15906611405) (lf 133605898215603) (lf 126455514972206)) (node (lf 102816082665643) (lf 6241820693) (lf 3277077) (lf 16241279077)) (node (lf 133603213615283) (lf 139103053766869) (lf 3490135) (lf 133603213615283))))) (node (node (node (node (lf 1204359) (lf 3825639475) (lf 139103053717661) (lf 3244381)) (node (lf 7674566190327676371080) (lf 47834057990151) (lf 59930565173323) (lf 128652524994576)) (node (lf 10805813393) (lf 43435743043599) (lf 7852679221) (lf 12482797626)) (node (lf 129205167022219) (lf 16443449557) (lf 3244315) (lf 131956831289446))) (node (node (lf 11208417415) (lf 466997) (lf 53332287299617) (lf 3391851)) (node (lf 117108525670547) (lf 5436416071) (lf 68726792478797) (lf 15704342552)) (node (lf 1482925) (lf 62127843434573) (lf 7047159865) (lf 15704342595)) (node (lf 26941189316623) (lf 5973401685) (lf 3440943) (lf 26941189316623))) (node (node (lf 11476787339) (lf 12550815898) (lf 893029) (lf 3539315)) (node (lf 120407060603027) (lf 1663051) (lf 1974385) (lf 138548935098396)) (node (lf 1035920284480454790) (lf 941365585509941392) (lf 16980541660) (lf 15369683030)) (node (lf 62125695688745) (lf 12765570287955625000986) (lf 3506491) (lf 62125695688745))) (node (node (lf 5301723143) (lf 581699) (lf 15503777959) (lf 3408255)) (node (lf 990879889489084556) (lf 5436448843) (lf 1990771) (lf 16241279011)) (node (lf 15637749897) (lf 120410953375891) (lf 3326211) (lf 15435874400)) (node (lf 16174686353) (lf 68725987057755) (lf 3342667) (lf 16174686353)))) (node (node (node (lf 1335443) (lf 4094107701) (lf 6510338135) (lf 3440993)) (node (lf 5570207763) (lf 118211393167559) (lf 1630362445917274154) (lf 10469212184)) (node (lf 417827) (lf 12322848423588720590862) (lf 139104664576213) (lf 12483035194)) (node (lf 8633913990596238000266) (lf 48934106587207) (lf 3473695) (lf 133056611369066))) (node (node (lf 9740205152083120300038) (lf 12416614568) (lf 106390194929471083827036192) (lf 3539307)) (node (lf 1269787) (lf 5973352521) (lf 110016824868412175078228012) (lf 10469269532)) (node (lf 1368103) (lf 62127843434513) (lf 1693423835615526968) (lf 119860592590926)) (node (lf 1360113478899384334) (lf 5973401673) (lf 3178801) (lf 1360113478899384334))) (node (node (lf 13624500363) (lf 68723570860085) (lf 1941733) (lf 3424633)) (node (lf 120409073868947) (lf 99740291179273090748661770) (lf 13577380161132188991568) (lf 13825064995)) (node (lf 3825606697) (lf 63227757764691) (lf 1056893) (lf 133055269191766)) (node (lf 132503030849709) (lf 121510733439131) (lf 3350935) (lf 132503030849709))) (node (node (lf 96216999387271) (lf 630857) (lf 62129454243913) (lf 3539327)) (node (lf 157236471267354) (lf 7315628109) (lf 1666395641519816754) (lf 11677491246)) (node (lf 58827026571307) (lf 1089990970819895442) (lf 3482023) (lf 16912449632)) (node (lf 7717953587) (lf 68725987057749) (lf 3539279) (lf 7717953587)))) (node (node (node (lf 2617319431) (lf 16443187381) (lf 6376087631) (lf 3162467)) (node (lf 12013707411) (lf 127007083520135) (lf 129758144512202) (lf 12482723864)) (node (lf 1466531) (lf 114912858267791) (lf 1135041812513980596) (lf 131953878499386)) (node (lf 7315234859) (lf 1540282755446358086) (lf 3309861) (lf 138554706460786))) (node (node (lf 1812062219) (lf 33539064422427) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 6107144219) (lf 7047028745) (lf 139104127639757) (lf 117658213859356)) (node (lf 6912598055) (lf 62128917192721) (lf 68726792364093) (lf 126457662455886)) (node (lf 97318524477583) (lf 6510288969) (lf 3408183) (lf 97318524477583))) (node (node (lf 1171471) (lf 11658617006051033448476) (lf 1612345848116297798) (lf 3187075)) (node (lf 1286173) (lf 129207314784459) (lf 132507057856721) (lf 786467)) (node (lf 7046766601) (lf 50033618214931) (lf 1056865) (lf 15369715802)) (node (lf 11879702673) (lf 990912328639266970) (lf 3227973) (lf 11879702673))) (node (node (lf 113811198697607) (lf 1876169) (lf 7584161865) (lf 95667175669776)) (node (lf 1318945) (lf 13758980237) (lf 16443662515) (lf 11677728814)) (node (lf 58827026554891) (lf 5704933397) (lf 3211529) (lf 15705350250)) (node (lf 7717937171) (lf 68725987057693) (lf 3359063) (lf 7717937171)))) (node (node (node (lf 4765048839) (lf 20804206630) (lf 778319) (lf 3457383)) (node (lf 12013756563) (lf 963883583378350214) (lf 1941613) (lf 786456)) (node (lf 1482915) (lf 114363102445710) (lf 1892567) (lf 14362001475)) (node (lf 15906218155) (lf 14430134423) (lf 3309867) (lf 15906218155))) (node (node (lf 5033385995) (lf 1414163272302936090) (lf 1089999767986790562) (lf 3359091)) (node (lf 6107127819) (lf 15638077641) (lf 139104396091565) (lf 126454307012636)) (node (lf 127005338443943) (lf 114912858284177) (lf 14020102025498287898684) (lf 138552290541646)) (node (lf 96768768655502) (lf 51133398278219) (lf 3522871) (lf 96768768655502))) (node (node (lf 43433863553039) (lf 1507504) (lf 15638257891) (lf 3416479)) (node (lf 121506840682651) (lf 129207314768011) (lf 132506990739632) (lf 15436374118)) (node (lf 12416589993) (lf 102158438020455122562727954) (lf 3195139) (lf 133055537627226)) (node (lf 16174686381) (lf 120410617757850) (lf 3162439) (lf 16174686381))) (node (node (lf 44532435656719) (lf 1630279) (lf 132506789404841) (lf 119856431841296)) (node (lf 2214797329) (lf 15906480269) (lf 1099011914909499570) (lf 128654538260526)) (node (lf 129204361732267) (lf 7852433429) (lf 3375385) (lf 16242221170)) (node (lf 133603213598867) (lf 121510733455517) (lf 3539287) (lf 133603213598867))))) (node (node (node (node (lf 1335431) (lf 4094074931) (lf 139103053652125) (lf 3342685)) (node (lf 7674638247921714299016) (lf 56630151012359) (lf 59930565173291) (lf 131951059927056)) (node (lf 10805805200) (lf 12322848423588720623686) (lf 8389566549) (lf 113262180548666)) (node (lf 6862972516324592599178) (lf 16443482325) (lf 3359007) (lf 133056342933606))) (node (node (lf 13356032135) (lf 3825541145) (lf 106390194929471084095537232) (lf 3441003)) (node (lf 116560313360530) (lf 5973286983) (lf 68726792478765) (lf 16107044888)) (node (lf 1876141) (lf 53331750412361) (lf 1693423836420964440) (lf 16107044931)) (node (lf 25841409253391) (lf 53332287348809) (lf 3457327) (lf 25841409253391))) (node (node (lf 13624270987) (lf 12550750362) (lf 958565) (lf 3309941)) (node (lf 102814874558603) (lf 58829979639883) (lf 62129722695761) (lf 11677319203)) (node (lf 1384489) (lf 1080978823225868432) (lf 16980476124) (lf 126458199326806)) (node (lf 62125695688721) (lf 12765570287955624935450) (lf 3522875) (lf 62125695688721))) (node (node (lf 5301985295) (lf 614467) (lf 1044962122311188646) (lf 3441023)) (node (lf 990878240020267148) (lf 6241755211) (lf 64329148555347) (lf 16241680498)) (node (lf 8560118009301034123400) (lf 133605361344659) (lf 3350935) (lf 15704342624)) (node (lf 8855234388183685070992) (lf 53332555816989) (lf 3440975) (lf 8855234388183685070992)))) (node (node (node (lf 89070240874630) (lf 7852204085) (lf 6510338127) (lf 3490145)) (node (lf 3422773267) (lf 127007486189767) (lf 1630361895557480490) (lf 286744)) (node (lf 811043) (lf 12322848423038629232654) (lf 139104664576181) (lf 12483076154)) (node (lf 1417261) (lf 12617996333166656897094) (lf 3490079) (lf 138554169589866))) (node (node (lf 110510650499207) (lf 1531963) (lf 1859683) (lf 3178861)) (node (lf 1946378259) (lf 7047094345) (lf 110016824881924623227781164) (lf 95667980976156)) (node (lf 3154452519) (lf 62128917192781) (lf 2072701) (lf 13825212494)) (node (lf 1360112928808026126) (lf 5973401625) (lf 3162419) (lf 1360112928808026126))) (node (node (lf 95118293082253) (lf 68723570860077) (lf 2007269) (lf 3449251)) (node (lf 120409073868939) (lf 99740291233316286277107722) (lf 13577380161132188991536) (lf 14362001443)) (node (lf 3288670217) (lf 63228026200147) (lf 8658067569) (lf 138552827412566)) (node (lf 11879702697) (lf 121510733373595) (lf 3547567) (lf 11879702697))) (node (node (lf 113809185431687) (lf 11953940565911115726914) (lf 62129454243881) (lf 9663873040)) (node (lf 1288081172622163982) (lf 14027432139) (lf 1666395641519685682) (lf 113261375242286)) (node (lf 58827831877675) (lf 1744981) (lf 3514795) (lf 15435874405)) (node (lf 63225475784723) (lf 53332555767837) (lf 3162451) (lf 63225475784723)))) (node (node (node (lf 4764803079) (lf 3825623079) (lf 778331) (lf 3309923)) (node (lf 14161191059) (lf 127008023109831) (lf 129758144512170) (lf 13825064984)) (node (lf 1859747) (lf 113813078204559) (lf 1103514964915290292) (lf 133053390143546)) (node (lf 4094042157) (lf 14564384979) (lf 3326245) (lf 4094042157))) (node (node (lf 2885804043) (lf 32439015923739) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 3959644179) (lf 14027399367) (lf 139104127639725) (lf 119857237147676)) (node (lf 6912532487) (lf 132505178595533) (lf 14020102025498824900700) (lf 128656685744206)) (node (lf 792729753094504590) (lf 53332287234073) (lf 3424567) (lf 792729753094504590))) (node (node (lf 1140973575) (lf 11658900734476825231388) (lf 1612345848116297766) (lf 3219847)) (node (lf 33537319477275) (lf 129207314800843) (lf 132507057856689) (lf 1335392)) (node (lf 11879653543) (lf 63227757748243) (lf 8657969249) (lf 126458467762266)) (node (lf 16174686383) (lf 120960977617050) (lf 3260741) (lf 16174686383))) (node (node (lf 783705509597364358) (lf 1745101) (lf 7584161833) (lf 102264245534736)) (node (lf 2214830105) (lf 14832771277) (lf 134706483585203) (lf 11677769774)) (node (lf 90067113590792198824411146) (lf 6241853525) (lf 3244303) (lf 16107044965)) (node (lf 92487031319405306755432466) (lf 105180088500219139439820828) (lf 3408215) (lf 92487031319405306755432466)))) (node (node (node (lf 10134610055) (lf 20804157478) (lf 53332555800657) (lf 3539303)) (node (lf 14161240211) (lf 1035941177416278150) (lf 68727060930667) (lf 827416)) (node (lf 1417385) (lf 113813011087502) (lf 16242229462) (lf 786499)) (node (lf 15906250925) (lf 972895731106496662) (lf 3326251) (lf 15906250925))) (node (node (lf 5033517067) (lf 1414162721943142426) (lf 1876069) (lf 3391859)) (node (lf 6107389979) (lf 14027399305) (lf 8855504637150434525356) (lf 128653330300956)) (node (lf 127005338427527) (lf 132505178595473) (lf 139104664527069) (lf 119861129461846)) (node (lf 96218677297294) (lf 51133398278171) (lf 3391803) (lf 96218677297294))) (node (node (lf 3154239499) (lf 1507488) (lf 15638257863) (lf 3539325)) (node (lf 121506572230797) (lf 981897982156300426) (lf 132506990543024) (lf 15704342563)) (node (lf 15637815465) (lf 120410953392339) (lf 3227907) (lf 138553095848026)) (node (lf 11879653521) (lf 1810525) (lf 3211591) (lf 11879653521))) (node (node (lf 97317584773263) (lf 47834058006599) (lf 1049465172316979368) (lf 9664462864)) (node (lf 6509830169) (lf 1695823) (lf 2007157) (lf 131953073193006)) (node (lf 129205167038635) (lf 14832804051) (lf 3424537) (lf 16912449637)) (node (lf 1089973376486105250) (lf 139103053766861) (lf 3359067) (lf 1089973376486105250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e5e33f81c70de9 0x1e66194840f060d 0x1e6e084810f08ad 0xc6a3cec2bb04f5) (w 0x6aa3cfc31f056e 0x198c2c347a180b2 0x1e9632785a48f47 0x1a8a3d3c46b0ec9)) (q (w 0x1eae23587a98772 0x1eb63b483b90d4d 0x1da3d7c0bf01d9 0xce418d47b1808a) (w 0x1ea63d487648f67 0x19323dac0ad0489 0x2fc38647b78c9e 0x14ac2b886528f73))) (q (q (w 0x198c2d047bb8b22 0x1934327860c8b43 0x1936295842d0c1b 0x149a3dec4110859) (w 0x2fc38847bf88d6 0x1e8c30547c18eae 0x15cc330854a8f87 0x1f1e331864a8f8b)) (q (w 0x19823e4c6630c15 0x152c30586618cc6 0x1a0a3e6c42d0f97 0x18723e7c785066a) (w 0x1f4622d861d8ada 0x152c330c6610c95 0x14a23eac7bf0fa7 0x1f1c2d947d78c96)))) (q (q (q (w 0x1f661dc86988f8f 0x1e723edc2d707a5 0x198c31b47dd85de 0xce419e827a8fbf) (w 0xc4c15f80288673 0xafe2b885908053 0x12b42ea86490c61 0x60c0df44ad84de)) (q (w 0x1f8609a81a88b23 0x18da3f1c169048d 0xebc34e45a18b42 0x1f9e335854a8fcb) (w 0x16323f4c58f0ade 0xc7a2c6c5a70c76 0x105c3a847eb84fa 0x5cc0d547ed8822))) (q (q (w 0x149629284d28fdf 0x1fc608a81fd001d 0x11fa2d7c6550b5d 0x14e2230c2b908c2) (w 0x1fce2a68509049a 0xadc14f833704f5 0x1fd607f80f0853f 0x136a3fbc19d0a85)) (q (w 0x19242ea47f98962 0xfde1fb826f0c0a 0x3a3fdc4b10929 0x184430747fd8da2) (w 0x17a631d85e88c1f 0x16a42f5c6110bd5 0x20062b585b68fff 0x200e06280c9001d))))) (q (q (q (q (w 0x17fe30586630bfd 0x3a402c65d0b7d 0x1b5c00748078dd6 0x9bc2b385da9013) (w 0xa5c18c480b8b2e 0x199e333854a901b 0x203e1ff82d107b1 0x16ca408c56d0b4d)) (q (w 0x1f1c10e48138cc6 0x16ea40bc52b102b 0x163c10e88198ade 0x113422785409037) (w 0x17e632785f8903b 0x20861c9881f8b16 0x192c2fac6630be9 0x208e3ef85868cc7))) (q (q (w 0x19a2412c8010b15 0x169e2a585a70c76 0x15c42d54827835a 0x20a61ff827a8b57) (w 0x196a415c5f50c15 0x15bc2c7482d8cba 0x1d14368812a8adf 0x20be2e8826e8da3)) (q (w 0x20c6226844f0a85 0x1bae3c086eb0255 0x159e08c85670b2d 0x165e12e819b0485) (w 0x20ce12280490485 0x97241ac1830371 0x1974300483783ae 0x3aa2fbc5f71073)))) (q (q (q (w 0x1e942db483b904a 0x20f60ee82608f4b 0x3c241fc41b0de1 0x210e37888419042) (w 0x1162422c2d907a5 0x1b24007484788d6 0x106c20887408d93 0x212e20887649093)) (q (w 0x1dac426c4310ecd 0x10443b1484f8822 0x214e20886d690a3 0x215635c80b50ea1) (w 0x3c242bc5550ec9 0x138242cc1ad0b1a 0xaf423f429f853e 0x1af242dc4df09ba))) (q (q (w 0x19aa42ec7110166 0x163e2c7866b8c22 0x1da242fc7e901e1 0x1382430c5530aaa) (w 0x18e2160c2bb0582 0xea4378456d8ada 0x1db41f5875090c7 0xbe426148658d72)) (q (w 0x9dc1a34867889a 0xa6c18e486984e6 0x47c092822c90d7 0x7cc122870c90db) (w 0x274100486f83d2 0x133a438c243048e 0x193c32045a18b42 0x8ec27685c110e7)))))) (q (q (q (q (q (w 0x130243ac25103e6 0x13740dc82f9033a 0x4d43b486f509c2 0x86423487a7025a) (w 0x15a432585b50a52 0x13b431e863f0ae6 0x1d9421887630a92 0x21de3b685010ece)) (q (w 0x21e63f680cb020d 0xc7418f82ef05c5 0x21e603d887890f7 0xf4440b83a1073d) (w 0x6f418f812d004a 0x1cbc40480710532 0x21b420e80cd0316 0x12443c867f0fda))) (q (q (w 0x7cc38682450486 0x152412c887703d2 0x140428e86d70442 0x106c3a0851b0ed6) (w 0x75c37a48798eda 0x1e9c43ec1350ed2 0x192c2da85290432 0x18f431f85730ad2)) (q (w 0x10c42a484ed10ee 0x1db428087670eca 0x133c3ef862290ff 0x1da424f87a70916) (w 0x5a4024818b03ae 0x15240e082450486 0x21b413087670dae 0x1db43b387650862)))) (q (q (q (w 0x7cc38681e910f2 0x1dac110851d10fe 0x1f7e20d87410a36 0x130243cc49d09b9) (w 0x58c27084dd05f2 0xa6418e487f8246 0xf7417882e09103 0x4d43ab488387ae)) (q (w 0x18fc32e85b4910b 0x7cc2768219110f 0x5a40f482429113 0x223614c831e9117) (w 0xe7a3efc4110fbd 0x192c296488f8706 0x224e190831c9123 0x1e1a260c44d0981))) (q (q (w 0x1d3244ac51d0a36 0x225644a87470a32 0x1bd244bc2110489 0x22660968135037a) (w 0x226e0d787a50431 0x226a44ec7a5035d 0x156244fc1f302e6 0x42c988a18caa)) (q (w 0x5b40ba88a38232 0x165c0c5824282db 0x227c38682450086 0x1543ef86d70ed6) (w 0x14aa0bac1e90346 0x10440ba48a58a06 0x229e208876682eb 0xee4295417582ea))))) (q (q (q (q (w 0x22ae28d88489153 0x114443b417582ea 0x21dc455876a90ef 0x15ac2d281ad0382) (w 0x1540ba82190b6e 0xc4e18984e082eb 0x9120bac41102e9 0x205c1d0839f0136)) (q (w 0x152406683dd062e 0x1cbc28d876b0a02 0x18fa43bc365083a 0x222438648ab8cba) (w 0x1d4039880910ee 0x1dac20e85010e5e 0x213c208876d0dea 0x5d442487ed0a36))) (q (q (w 0x13b4443821a82eb 0x1dac3b6850110de 0x212428d884f0822 0x1ae443a870c90df) (w 0x21bc0568803019a 0x1cbc03a80731012 0x1bd43b5841d0a02 0x146c42784110eda)) (q (w 0x4d442487ed10a6 0x1474425417582ea 0x6ba0bac1751092 0x8ac34e486f82e6) (w 0x5d6208817510eb 0x15662ad85590001 0x8722adc2b70541 0x140427748778456)))) (q (q (q (w 0x8743e3852c910f 0xc7c2ad831a9113 0x22b60cd818c8ab7 0x1bd2457c65d0b45) (w 0x22b40de48b1837e 0x44c0df48ad837e 0x50a456c8ad0222 0x1f8c24741438222)) (q (w 0x13b4320856b0c4e 0xf74162824503d2 0x122424f87689167 0x15ac13d86270676) (w 0xc7432082c505a2 0xe6c1af84eb063e 0x146c3b585010692 0xe8443a852a916b))) (q (q (w 0x6fc02c86f4916f 0x22c245cc02501d6 0x3ac40b8059025a 0xe7c1d0869d0456) (w 0x1cbc14c85491172 0x4d410e43a1883a 0x8ac458c6f5102f 0xe7c012869d037e)) (q (w 0x15ac32585b7116e 0xe842c3858b0ae6 0x1da419f867f01f2 0x123c2448169093e) (w 0x146c3b585010a92 0xa6418f82c5063a 0x22621d0c41d0e5e 0x14a410e87a710fa))))))) (q (q (q (q (q (q (w 0x192c2da869d0456 0x188c31285730ad2 0x33c35c88090742 0x22cc05680cd0196) (w 0x1dac280851d0a92 0x107439788b50a36 0xa64012839e8743 0x1bd440180c9115a)) (q (w 0x8fc12881730d72 0x7cc3b380ad0476 0x94628d876b0e1a 0x5cc3b488370de9) (w 0xb1429b848f093e 0x15241eb83dd07be 0x161c45b82508b0f 0x192c32c85c10c4e))) (q (q (w 0x18f432085730ad6 0xe8438681f309da 0x140420e872f116a 0x15243b687670ed6) (w 0x21443f681750fbe 0x212c28d884f10a6 0x5d620888490a3a 0x130c128c33b04f5)) (q (w 0xe6c1af82fb0632 0x3a1d0c3dd07b2 0x8fa2b9c01f0132 0x4d40d7458783e6) (w 0x15c62b885c68b83 0x14ea2e3c65f0b0e 0x8ac45446238a02 0x190609a845a8c7b)))) (q (q (q (w 0x197e08b84490875 0x126a3efc3f50a6d 0xc7a43ec0490096 0x14043b5489985ae) (w 0x171c29b48a98a36 0xf4c06683df0e1a 0x152414c839b1012 0x1dac3b688a9015a)) (q (w 0x127424d816910fa 0x107439782d7092a 0x104428d865f0fda 0x171e0ba88490a3a) (w 0x9ec1af888f07a5 0x15cc17c88670676 0x6742e3831f0632 0x21f416b849b092a))) (q (q (w 0x146c20e865f0e5e 0x1b5c0ba88490a3a 0x15ce3f684110ec6 0x126c24a819d0741) (w 0x147428d865f05ae 0x171e20e872e8743 0x1d8c3f685730742 0x126a0bac41102ea)) (q (w 0x21221d0c045008e 0x11ac448417582ea 0x1b5e25884968ae7 0x6bc3cb81690ed2) (w 0x16dc2b585a5035a 0x5d437a81350432 0x16de20885c68ad7 0x15022e3c7ed05ae))))) (q (q (q (q (w 0x60c0dd486789fe 0x22460f9870c911f 0x1512454c22b0d2d 0xcd426948b389fe) (w 0x1a6245bc46b116b 0x104434e48b98456 0x13c245ec22b1177 0x45c21d48bf83e6)) (q (w 0xc6c14683468877 0xfec4144347863e 0x6aa460c3d31053 0x152437a87970b42) (w 0x3341b283dc8a93 0x1bc0c3800f0b43 0x9ea3cbc04500e2 0xa3425a83d307f6))) (q (q (w 0x10ec18f84950736 0x21442db851d0a36 0x1fb42e381751092 0x7a4208856a9187) (w 0x3c03a8187048a 0x22f41ee83650f2e 0x16dc42980550fda 0x230c24d80451096)) (q (w 0x214421d8495096e 0x171c424851d0a36 0x1e9c2a444b782ea 0x1bc03a84110ed2) (w 0x126c0b485b700aa 0x1254258849d1186 0x147428d88510876 0x15260ba85c71092)))) (q (q (q (w 0xe7a2b5c853001d 0x9ec14683190576 0xd9404c83d307f6 0x12d425b85490ad6) (w 0x10ec24d8495008a 0x21442db851d0a36 0x171c3f688c31092 0x145c3fb42bb82ea)) (q (w 0xfec0c6843b824a 0x12de1ee83d3019a 0x4943fb83850a2d 0x33404c818d073e) (w 0x150a2a4c3650a36 0x145c1cf82c1097e 0x6cc122809b03f2 0x9ec21d818d0316))) (q (q (w 0xc5c2a483d707f6 0xaec0ba84b705a2 0x146c2db885310a2 0x12de42487ed06ca) (w 0x15ac25b80cd048d 0x200c1eb44b78fda 0x20ec10d45c78806 0x7cc05987978456)) (q (w 0x1dac38686b901ee 0x20ee09a889e9007 0x22ec401c4111005 0x171c02a851b096e) (w 0x214c2b5884906ca 0x1e7225bc1750fda 0xf4c18c83fb07fe 0x171e115883a87ff)))))) (q (q (q (q (q (w 0x804092818b048d 0xf3c2018803048a 0x214c3f682bb02ea 0x1512401c8490a36) (w 0x90c438883b8426 0x21c40ce818a90e3 0x214c15d889f8a8e 0xffc45d88030a36)) (q (w 0x1d40ba88510532 0x15425b80050b6e 0x22f63f68849072e 0x1dac38681f30f2d) (w 0x3f433f47978822 0x2b445e84110f2e 0xffc45d880307ae 0x21443f68175072e))) (q (q (w 0xa6400280550a36 0x12dc03a806f1092 0x171c37a43978b6e 0x10443b3876b0e1a) (w 0x171e457863e87ff 0x7cc0b984f10b82 0x1d9c3b5870d0dea 0x87a3cbc84f0822)) (q (w 0x13c431f85690b6a 0x5a41214803826a 0x13ac24e8866917b 0x189431f848b10cf) (w 0x22f42e085a30ad2 0x200c0f48245079a 0x10443b3876b0dea 0x1e5c42787ed02ea)))) (q (q (q (w 0xa641cb839f0692 0x16dc25b8075003e 0x146c28e884b00aa 0x62a1cbc2bb1092) (w 0x91c3cb44b78876 0x1cc02383dd0692 0x1541cb8043008a 0x146c2db87ed0576)) (q (w 0xe5e424851d1096 0xb641e584b710e1 0x146c1cd835f063e 0x150419d84be8ad3) (w 0x1bd231fc51704f6 0x16433f47978822 0xf7c45948038822 0x230e06683d690e3))) (q (q (w 0xa6413d856b07f6 0xc6c18e82d1051a 0x21443f6884902ea 0x15aa462c3970b6e) (w 0xf7418f80cd0532 0xe5c2db87ed1092 0x91c1fd84b6918f 0xf3c44f44b787ae)) (q (w 0x15a428d88c7096e 0x214442985b7072e 0x5d415d88490fda 0x33c16c83dc896f) (w 0xaec0ba8569096e 0x214c42887ed1092 0x211225bc3970b6e 0xc7c1cd828d1052))))) (q (q (q (q (w 0xa34414456985b2 0xffa422c31f07a6 0xc7419e88bb1006 0x146c1fd827b051a) (w 0x147442587970576 0xe5c42282d1096e 0x1fb40ba884910a2 0x18ec31443ff8b6e)) (q (w 0x161c24785c30c53 0x10443b5870d02e6 0xb141ff83d7015a 0x21443f68175108a) (w 0x1474425884f0b6e 0x229c42483970a36 0xffe25b87970576 0x50c08f81210c7d))) (q (q (w 0xb441e5827b0052 0xd7c18f831d0ad6 0xffc1ce839b06ca 0x15a428d851d0576) (w 0x1fb442885b7072e 0x151a014c1751092 0x50e13d833b097e 0x145c0dd819f0a81)) (q (w 0xc740a181250876 0xe6c1af83cb0287 0x50a1b2c2d10a36 0x50e28d827b051a) (w 0x151c0ce819f0375 0xf2e2a38174873b 0x942a28385073d 0x6ec0de85490ad6)))) (q (q (q (w 0xc441e584bf09b2 0xd941eb856910a6 0x16dc3f682d10286 0xe7415d884910a2) (w 0x50e0ba83970052 0x5141c2c1570375 0x231414c88ad031a 0x214c1ce8143063a)) (q (w 0xa41b285690a3a 0x1fb442885b7072e 0x50e0ba82bb1092 0x6fc0ab80250289) (w 0x84c28b439d8376 0x12fc0c682450a86 0xcec1cf839d0876 0x9ec146831d0fba))) (q (q (w 0xd940a183fb079e 0x147442982bb05a2 0x16dc1cb85690a36 0x5d442487ed10a2) (w 0xe6c42240298052 0x16dc1cb8029063e 0x5d442487ed10a2 0x50e0f9823a8053)) (q (w 0x16d40bac65d0c49 0xd9627f85428577 0x12fa1cbc38106d5 0x12742a3439d89b2) (w 0xffe2b882388797 0x119a21dc47b09b5 0x22bc31244b7825a 0x152624e84da8a83)))))))) (q (q (q (q (q (q (q (w 0x17ba2b4c3870a8d 0x161e2e8856b8caa 0x17442dac6550bc1 0x1cf22dbc26f0596) (w 0x7040de45c38a02 0x17be16b83dc8bc3 0x14f2312c1c109a1 0xd8c1ee463f893e)) (q (w 0x1f7624f84d08f2f 0x14a230dc64f0c35 0x57c23f47ed902a 0x6a2401c4db09be) (w 0xebc29548158f4a 0x1222424c501108b 0x18a4246484b90ce 0x1a46348800e909f))) (q (q (w 0x982428c1c104c5 0x214e090812503ce 0x9bc00088a10ba1 0x7ac0f888a28ba3) (w 0x227e0ae822c90cf 0x462450c26104be 0x205410f480b9016 0x10e62248438902b)) (q (w 0x3b2453c3350859 0x118c32f48af8836 0x162632e858888c7 0x19862a586610a55) (w 0x1f2c21448bb8a02 0x231e41c8664918b 0xb82464c54b0786 0x232e1eb83d30096)))) (q (q (q (w 0x233610d882501e1 0x233e10984f70a2d 0x1222468c1e109b9 0x20ac21648d3893e) (w 0x1624300482b8726 0x2fc1e387af0b13 0xd541a585d08c03 0xd56334854a8697)) (q (w 0x11a4270463b8c76 0x235610982428cd3 0x3b23e1c7c30859 0x3e434648d78166) (w 0xe140df48d98cde 0x12c021831a870b 0xf142ff842891b7 0x152c2c780ee8bff))) (q (q (w 0x237625a84948b1f 0x11b623683330999 0x17ea46fc0ff0d25 0x3c240cc21b1032) (w 0x3b2470c391103e 0x208407647c38f86 0x238e193842c9043 0x152a472c7e901d9)) (q (w 0x197632e86658cca 0x19ac2fd465b8cb6 0x239e1c9866b8a96 0x23123f4c7e90f5d) (w 0xf9446248e987ea 0x23b646f88c491d7 0x14da477c3b90d25 0x176c137465b8cb6))))) (q (q (q (q (w 0x16ce3e485b28bb7 0x19b22fdc6110bf5 0x1f262a5823f0ae2 0x19b42dec5cf0b79) (w 0x8ac478c54b0436 0xc6c011831891e7 0x23de3e5842691eb 0x1bc4141886311cd)) (q (w 0x23ee110826291f3 0x87a31cc63b0c71 0x23d4150463b8b7a 0x1f4c29648fd8632) (w 0x176430486468fa7 0x115247fc26f0a16 0x1754137490188d6 0x23de19488f68bab))) (q (q (w 0x8f42dfc65d0b7d 0x5a416284988cbb 0x241605f823e9207 0x12b22ecc5d904dd) (w 0x1f2c21544ad8332 0x161e2c3826e920f 0xf72301c6110c05 0x1f5437f4909819e)) (q (w 0x16fc11d490b8df6 0x2436110825e8b7f 0x231e2a588c70789 0x3ba487c16304b9) (w 0x45c21c491180b6 0x50608881408873 0x145a289c44f0a25 0x45c21e4517889e)))) (q (q (q (w 0x80608a8200887b 0x6220c3c113030d 0x44c0c641898226 0x62e089818a831b) (w 0x11820a2c1110289 0x113c28a44618896 0x7fe08a81fe8a2b 0x120225fc44d097d)) (q (w 0x113426144818896 0x11fe225847e8987 0x5e2467c44f119d 0x154c3df41798216) (w 0x11e622184788f7f 0xb3a285c4470a15 0x99c16642cf84ce 0xb2e13382ca859b))) (q (q (w 0x12ba0fbc10d03ed 0x9a41ae44af888a 0xd6e134835a86bb 0x4e20bbc10b02ed) (w 0x99414541398212 0xa2613282888517 0x10ca21ac10f0869 0x43c21b4433821e)) (q (w 0x1fd620887f4886f 0xe7231ec5550c79 0x105c3d7439d889a 0x229e2ab88a68f5f) (w 0x20aa0b6c10b02d9 0x102c475440d881a 0xd2e134834a9057 0x17fa208c4110f85)))))) (q (q (q (q (q (w 0x20fc42145ff8816 0x158e2b180008f87 0x22b2c5650001 0x157c000455d8aba) (w 0x62b080008abf 0x4622b0c5930231 0x174c13741198b2a 0x9be2eb826e8b27)) (q (w 0x15fa2a5c66d0a95 0x18442c0457f8c9e 0x160e2e785828b03 0x17722cac6550c29) (w 0x195c2ae45cf8caa 0x164e32b85928abb 0x17522afc6490abd 0x18d400045d38c92))) (q (q (w 0x9be31a826e8003 0x17622b1c6090ac5 0x17342cf45d58c12 0x15962e685648b3f) (w 0x3a088c111001d 0x45c007411d823a 0x44e089800e822f 0x3a08ac115001d)) (q (w 0x1b74007411b8236 0x175e373800e8b9b 0x3a2ecc6e3001d 0x1c095400f8ce6) (w 0x2e005812a800f 0x10d2006c00d0255 0x9ac219412b84d6 0x10d613584368867)))) (q (q (q (w 0x10ca095c4410255 0x110421a44338882 0x10de224843c886b 0x233a21ec15b08c1) (w 0xbe41ce44618702 0x177620b8600873b 0x239a300c5511055 0x9f418c46098836)) (q (w 0x47c23f84e08c23 0x45230ac4c1033e 0x199231ac00b000e 0xb1c46446499072) (w 0x1956156880a8c9f 0x134232bc0490315 0x158c2d846398c72 0x19b62b788ae8b63))) (q (q (w 0x198c1c846738fce 0x19ac1c846638a56 0x1b7628685448cd7 0x19b610d866d0b75) (w 0xc64023c04705c5 0x67c26046e3863a 0xd52373c4db09c2 0x1bf437f88d30c52)) (q (w 0x20fe022818a9057 0x1982421c5650be5 0x15407748c98456 0x234e110825c919f) (w 0xc6a31cc49f0c71 0xd241eb48e785a2 0x70413048eb815a 0xf142fb83909227))))) (q (q (q (q (w 0x18922fbc353075e 0xe042a24625893a 0x245e0ce84c2922b 0x234a48cc4950936) (w 0x65c405491b8382 0x14e43f9847508ee 0x18dc32c84cd09a2 0x247601081108fe7)) (q (w 0x2382331c22b0cc5 0x163a48fc3af01fa 0x147437d458f80b6 0x236c47a86c89243) (w 0x12a440543d187a2 0x2b41eb49238956 0x246616b8918924b 0x249e05a83eb0789))) (q (q (w 0x12ba464c8c90d25 0x24a62478489032a 0x11e2495c3df0a8d 0x24b6293847982a6) (w 0x10c4273892f8cc2 0x18c449486670f6e 0xd3c2c985d30c42 0x19940ba82c70c9e)) (q (w 0xb1c218848889cf 0x24a624e84b10dfa 0x9ea498c1e509bd 0x18ca203c405080e) (w 0x24c433a46338ace 0x109c498c3210656 0x2482499c7e70c1e 0xc8c27349299252)))) (q (q (q (w 0x14a2273c427064e 0x24d623b84d3029a 0x13b4294846b0865 0x24d408c8207041a) (w 0x12ac25485d50c2e 0xed41d885370a76 0x21cc3db882d0ada 0x199c332835511ee)) (q (w 0x14da103c3290a02 0x14041038937893e 0x81e332882d07ca 0x10b249cc8ef11ed) (w 0x134249dc0f511de 0x15b42a3849d1226 0x1f9c307893b06aa 0x1c0c49c83df0652))) (q (q (w 0x1bdc37686c7040e 0x1c0c2588932840f 0x14dc23485489227 0x1edc48985010a4e) (w 0xc84332882d0cce 0x15263f3860f084e 0x8340a984a70231 0x175429385370a76)) (q (w 0x139c1a785011176 0xc8c2a486fd0c9e 0x20b44778427064e 0x199c332860f0f6e) (w 0x1b1c37686f70fce 0x9821a7c2070dfe 0x40c33a84e783ca 0x24a4381453b81ea))))))) (q (q (q (q (q (q (w 0x14ec498842c8a93 0x1f9c30785490d26 0x193e1a983908a93 0x17ec0ba85490de2) (w 0xd3c1f287e70cca 0x81e47782070dfe 0xd3e26f82bd09b9 0x1a4a2a4c1e509c1)) (q (w 0x23bc476453b8a76 0x244e142839291db 0x142e296820f0a15 0x81c494c51b0e01) (w 0x142e28585269263 0x1e661c783bd0f31 0x24ce38085190df5 0x17e42f587990506))) (q (q (w 0x1c023ccc6670fce 0x81c49949398a32 0x12c424686fc9277 0xd2c01b8547093a) (w 0x244c183830f064e 0x5d42f5838f077a 0x199c33287e70bf2 0x1e6437f893b0506)) (q (w 0x1b1c37b89310de2 0xf9438183e307be 0x81e477820711da 0x149a3ccc53b0859) (w 0x79427084691166 0x199c3db867507be 0x24b445d49138642 0x164c31089330a02)))) (q (q (q (w 0xcac489870307da 0x1bb437b83270646 0x1edc47c84c510c6 0x183c3cc48f98cce) (w 0x1e6643188f90fce 0x188433387b7125d 0x11e429548f98b26 0x41413044798a4e)) (q (w 0x164c31084789227 0x13440cb853888f3 0x13b410281190956 0x11d42ea86170866) (w 0x140445d89350a4e 0x20b433387b710e6 0x18861aa856d0cca 0x1fcc106819704a9))) (q (q (w 0x95628088bb0a72 0x1fce11080f504bd 0xe44496c4e90435 0x152c2de87f30cc2) (w 0x183c21686670bf2 0x1bfc49c83290fce 0x1e6637888630f32 0x18162e9860507f1)) (q (w 0xe4a3ccc7990df5 0x218c37887990506 0xd6a3ccc6670bf2 0xd6e27684eb0126) (w 0x98a497c51d0f31 0xcac33a810503ca 0x24c611083f50d5e 0xc341838039059d))))) (q (q (q (q (w 0x24c41ad84530862 0x174c41785e30ad6 0x22ec280852708e2 0x1edc43986ed0dee) (w 0xfc43f385eb0cce 0x108c076445387da 0x24c446f842c9263 0xf7c1b183d7015a)) (q (w 0x23e422986fe9263 0x1bb437b83270652 0x23e628083ed07e2 0xe2c49784530df5) (w 0x1f9c30789310e02 0x1bcc3cc854b057e 0x9542684453840e 0x18842e9849f0b92))) (q (q (w 0x114c37f87bf08ea 0x1c04280852711f2 0xfd41f883ed1262 0x1bcc36386ed0dee) (w 0x1f143cc838b040e 0x199c3db854b057e 0x1f9c3078665105a 0x3ba12ac3550ada)) (q (w 0x2b429d842d0602 0x10c424482c507b2 0x12c437e851d0df6 0x1e641ef8547093a) (w 0x19940ba854b057e 0x95438187e70c1e 0x1982103c2070de6 0x1f9c307842d0fe6)))) (q (q (q (w 0xca438183df1166 0x24a412a82070dfe 0xbb425642078f32 0x95623584cd09a6) (w 0x95437f84b10a8d 0xf7c37686f70906 0xb9c24444538e06 0x23bc10344ad85da)) (q (w 0x1bfc29d88c4840f 0xd6a103c20711ee 0x140449b453b8b0e 0x81e47782068b93) (w 0x912310c3cf0489 0x91a27bc54509ee 0x1efe0c28799818e 0x1fce1ec809f06d5))) (q (q (w 0x1332103c2070de9 0xc9619284a98952 0xf62459c4bb0a8d 0x2404f82e185c2) (w 0x9ea465c8cb06d6 0x245a1fec40107fa 0x23e624a849b05f6 0xf641a482c51095)) (q (w 0x1240c3484b87ae 0x12e624a849b0972 0x245e1a48925115d 0x1e761c182f70f39) (w 0x23723f9c7f307a5 0x27410042d585aa 0x9ea46ec243048e 0x12f42a1492585ee)))))) (q (q (q (q (q (w 0x184616286109253 0x246447c82770fe5 0xfe01f85b6925f 0x3ba136c26d0515) (w 0xe3c1a483dd015a 0xc6418d827d00aa 0x24c60ce81868b6f 0x24ce037806b0d91)) (q (w 0xb3641785b50599 0x16d61c383810fb5 0x233a497c2d7125d 0x11418d4935815a) (w 0x24e616d849b126f 0x24ee16b893507b1 0xf641e8c09f07a1 0x1faa49ec2d70fb6))) (q (q (w 0xd24056838f119e 0x1fae16b87db07b2 0x122a306c60d0851 0x46425184cf0322) (w 0x14b422b85d50296 0xccc19785030a0a 0x1bdc37f890b08d6 0x18dc21886c70dda)) (q (w 0x199c30d87c50c96 0x140e37d866502ea 0x10222c9c5930bbd 0x4c422b46c784e6) (w 0x23b437a447388e6 0x24fe162831a91db 0xa2a4a0c10504bd 0xb6c18d49438036)))) (q (q (q (w 0xa4416dc9330d92 0xa46499833d063a 0x24cc13d82d30f65 0xa22148c6f90522) (w 0x136a19ec457003a 0xcdc12847b385e6 0x2034023831c84a3 0xbcc30a4047852e)) (q (w 0x1ece3d986e68c2b 0x234230ac6151005 0x1754323480d88fa 0x122c236803e8c8f) (w 0xd5441581750ada 0x1bb437b84310cca 0x1bf437f849f040e 0xe4c4a1885e807f))) (q (q (w 0x20bc2e786670bf2 0xfc41f6841f0666 0x15447386e69057 0xe2c20687c30642) (w 0x15413e8892881b 0x183c0788393085a 0x192c32882bf0bea 0xaa420646538ca6)) (q (w 0x194c23c852708d2 0x81c37786ed0dee 0xfc490440d898a 0x197c25c891888f3) (w 0xb5c1ec80cb0a3a 0xfc41f683df08f2 0xf9437983f50d5e 0x1bbc37a88ed0e06))))) (q (q (q (q (w 0xc7a23cc701040e 0x21a436489330536 0x1fcc32f809f0192 0x1f6c16b892f07b2) (w 0x20ac21644b9927a 0x1bd447686ed0dee 0x218c3e2860b040e 0x11e437884b9007e)) (q (w 0xf7c10386ef0dfe 0xf9437983f107da 0x1bd447683f50d5e 0x1faa01fc7030e02) (w 0x184c30582bf0bea 0x24f419086f5085a 0x81c37788ed07be 0xd7c378886308f3))) (q (q (w 0x1f6c19b833b04f6 0x1bcc1ef86f9127a 0x1bbc37a88ed07ca 0xabc2c3435f840e) (w 0x10b4280852706b6 0x1994305864b1156 0x147437d84310f8a 0xfc41f686ed0dee)) (q (w 0x1c0c37a88ed07ca 0x14ea25cc6f10dfa 0x19944558501076a 0x12e428e86fb0862) (w 0xfb437686f70de2 0x1bd447683e507e2 0x103225cc6fd0e06 0xfc41f684510a02)))) (q (q (q (w 0x1bd447683e50de6 0xfc381835f0972 0x2b4472440d8e02 0x14c4275834907ae) (w 0xc842db82c50912 0x17ec0ba88ab085a 0x1f9c332860b0ade 0x103437d84310f8a)) (q (w 0x23b41f286f307be 0x1bf410386ef0dea 0xfc381835f0972 0x12e41c588630e02) (w 0x1c0437a803f06be 0xe4201fc51b0e06 0x1f9c2b785fb122e 0xf94379803f0de2))) (q (q (w 0x23b41ef86f50e06 0x1bd401f86f10752 0xd7e28e86f0807f 0xb6e16d89331101) (w 0xe2e02a87f50d25 0x242c27f83990711 0xa3413d8361014a 0xe2c18d831d05a6)) (q (w 0x1abc1ef86f905b6 0x81c37788ed07ce 0x10b419087e70ade 0x1f1430588a70cea) (w 0x1bd2052c6f50dfe 0x29437e42d38a06 0x1f14305842d05a6 0x24aa052c6f10dea))))))))) (q (q (q (q (q (q (q (q (w 0x12ec49542d38962 0x233c18d42db8dc6 0x127424482c50782 0x9f422a846909b6) (w 0x186c216832105b6 0x199c305856f02ea 0x10c43e287e70cca 0x1bec05282d30dfa)) (q (w 0x1bd4379870106be 0x81c37788ed007e 0x19aa052c6f511de 0x1bcc38080a506a6) (w 0x29637a80a50752 0x2b428e86730de1 0x23b41ef834907ae 0x55c0a042d3814a))) (q (q (w 0x147433586f08283 0x1bd428e886305a6 0x131c26d86fe82af 0x127413e845508d2) (w 0x24d42448321063a 0x15bc0ba861b085a 0x1f9c33286670c16 0xb1437e84310f8a)) (q (w 0x1bd41e983d70fb6 0x81c37788ed07be 0x1c040ab86fb014a 0x212c19083d085a7) (w 0x182c0ba88ab085a 0x1bf421887c50cca 0xc7c15f893485b7 0x1bc4216839b0c26)))) (q (q (q (w 0xb5c23c832107b2 0x23b41ef86f5127a 0xb4c05282070dde 0xf7c37a82d305b6) (w 0x1bbc052803f11da 0x1c040ab86fb040e 0x114c411893a85a7 0x9ec14882a3068e)) (q (w 0x12c42a285b5072e 0xb541ec8495013e 0xf7c37c87db05ae 0x29410386ef0a5e) (w 0x55c32f86fb007e 0xb4c1bb86f5083e 0xcf422a429191da 0x173c2b5835b0a42))) (q (q (w 0x1bb437b83b5105e 0x22ac30d84ad0752 0x10c4332866702ea 0xeec37a82910dfa) (w 0x55c37d80a5040e 0x23b416983770e02 0x55e13b84be814b 0x1512052c51b0149)) (q (w 0xfe01f88ed07be 0x218c01f84ff1191 0x1bd446f86f5014a 0x2963f88244807f) (w 0x15ca103c35311c1 0x143c2a242918f8a 0xb4e28785428547 0x87216ac5eb0c55))))) (q (q (q (q (w 0x155401f42db8b7a 0x2841b5403f8dea 0xd6e0cf8542867b 0x248a1afc1c104b9) (w 0x1421b0c5090a0e 0x60c125405185ea 0x11d423b892285eb 0xe2e19f831a8713)) (q (w 0xe5e05b80bb0ac9 0x5021ccc0cb048d 0x6f20a0c021036a 0x60c123406d80da) (w 0xe140a281be836b 0xf4627284628737 0xf4e1ec809f07a5 0x982206c1d90379))) (q (q (w 0x13f428f445381ea 0x7ec12144638872 0x125c17982de88f3 0x191c28542df8936) (w 0x32c27b83d6895b 0x76c13044b98806 0x13de0fe8244898f 0x512281c0710379)) (q (w 0x148429b450b82b6 0x91c04e82428a43 0x2d420b80ee8a77 0xa64037831c8ad7) (w 0xa6641483d680df 0x216a2b9c2130401 0x4522c3c11f039a 0xdfc49245b58136)))) (q (q (q (w 0xadc2dbc3dd07b2 0x64e0c988a28c8f 0x4460898111037d 0x194e24d89310929) (w 0x4d42e087a5043d 0x19ae20186b48b83 0xc6a339c27d08b5 0xa22323c31f0c8e)) (q (w 0x13ba144c2650b26 0x16ac0d444ef9156 0x19d60f982188b27 0x1e42357c1dd04b9) (w 0xdfc1ec46c9866a 0xdaa371c90906d6 0x4d43b246ef86fe 0x1b9c15c831c8de7))) (q (q (w 0x245414c42b98676 0x19a214cc27307f6 0x93411c46698642 0x10c4276424d83d6) (w 0x125c179849a8dcf 0x19c02c86788def 0x1bee141830c8df3 0x217a2d3c5a7035d)) (q (w 0x4d441346fd80ce 0x1c0e07f869a8dff 0x1e9638a80b30d81 0x125a3e1c3f50851) (w 0xca418544b38966 0xffe1ff854a8fd7 0x5de0bb85630b39 0x175a2cec1d50d11)))))) (q (q (q (q (q (w 0x175e3be800b000e 0x1fce0e781cb000d 0x6ec0dc80431239 0x209e123853b1047) (w 0xdb61e6837f06d9 0x151c2a183870a2d 0x138417c84c09057 0x1834295484b89ba)) (q (w 0x218e05083dc8c1b 0x21a60ae81590371 0x145a1b4c37f06d1 0x84412145698ad2) (w 0x14562b485149103 0x15a619583350e71 0x228e1f283e70d89 0x1a6a464c3b90d19))) (q (q (w 0x12c426e48cf8772 0x237e30c812a91a3 0x912470c2c7060d 0x1d7a473c8970402) (w 0x228e45186b707ea 0x12fa2e1c5c30e75 0x150c0c188ed85f6 0x85444088ef8a8a)) (q (w 0xb7e0c182de9213 0x118a485c1830935 0x10dc23349158a32 0x228c43249178a32) (w 0x60c28c843890cb 0x13dc04f853b09fa 0x150c4768544923b 0x97a490c21511db)))) (q (q (q (w 0xf341b449099212 0xf3627e851b06d3 0x6f2492c13b00d9 0x102200fc01f004a) (w 0xe1c20382f71052 0x8341758654804b 0x14dc2668197029a 0x5362a784cf0a72)) (q (w 0x10aa17bc2770689 0x1140c645378652 0x47c4348655837a 0x133a495c15d02b2) (w 0x942a3492f88d6 0x195c44b40258a86 0x24ce25885429263 0xf1a49ac33f020d))) (q (q (w 0xd0c13d493b858e 0x250e06583d6927b 0x198a4a2c1730915 0xb5c18d4663875e) (w 0x15342aa876c928f 0x10c43e883549293 0x252e1d786948fa3 0x1f924a6c2bd0901)) (q (w 0x1f643a047e58752 0xeac39547d98fca 0x72c12e494f8d2e 0x6f402281b892a3) (w 0x57c0ad81bc808b 0xae613882b882b7 0x254e13882e30f3d 0x15924aac0f701d9))))) (q (q (q (q (w 0x9ea4abc5db00be 0x67c1ce49598a22 0xdb604f836c873b 0x1f72028c04100a1) (w 0x3431a47dd8a9e 0x188e2a686228c6b 0xe4231fc54f0c7d 0x104c327495b8836)) (q (w 0x249e20b89268c9f 0x3c2488c41d1221 0x155c29b495d8836 0x104e20985f68a6f) (w 0x5da166c2670599 0x9e414c41778216 0xa66092890884f3 0x22ea2fbc5530fa9))) (q (q (w 0x155c47b47d58a9a 0x23de20d891e9177 0xe22484c4451245 0x11141b043898886) (w 0x81e20b820686c3 0x11b220bc41b1081 0x153c192446d8aae 0x1fae20787ea864b)) (q (w 0x247229bc40f0a6d 0x154c2e441fd83fa 0x161e09385868b93 0x952420c40f1175) (w 0x67425f42558aa6 0x157c2bb80689177 0x15de10a825c80d3 0xb8a48ec86d04b9)))) (q (q (q (w 0x1b1248fc04b079e 0x342491c76d01f6 0xf5a068c003000a 0x10c422b495f87be) (w 0x1cf4195868a92c3 0x1140ce818c92c7 0x9c426040458372 0x259e141845892cb)) (q (w 0x1544b4c12d0379 0x112c22684dc92d7 0x11fe4b2847e92db 0x1e22150c9530541) (w 0x1340c3495388d6 0x1cba0c3c497092a 0x130a4b2c67f065a 0x1e1a37bc4970dee))) (q (q (w 0x34088496f88d6 0x72c0e787f30016 0x1d4432787408223 0x14043a749718ed6) (w 0x60c41349738e9a 0x25de06e810692eb 0x1d424bcc2fd00a5 0x26412244138826)) (q (w 0x25ee32b82448133 0x24a2275c35309d5 0x1e02494c4bd0a2a 0x175a3c0c77d0a02) (w 0x2c00688070a02 0x45a3c0c781000e 0x1124003800b001a 0x1e4c2808790900f))))))) (q (q (q (q (q (q (w 0x91c02580d292fb 0x11ac294497f8a76 0x33443182449303 0x2c4057856490c7) (w 0x260e06583d88163 0x145a490c1251241 0x55e476882b02ae 0x25fa4c2c3350c99)) (q (w 0x67c24b4987879e 0x11fc42549898dee 0x262e16283dc88ff 0x208a4afc34912bd) (w 0xb5c47e498d819a 0x8ac1d78888931f 0x26460f9821a9113 0x264e4408869100d))) (q (q (w 0x1a424cac51d0d31 0x1c350800b001a 0x1c08949978d42 0x4d439a4999801a) (w 0x267605986b69337 0x171e27685c70351 0x26724cfc4310ead 0xaec10c499d817e)) (q (w 0x7cc2188135128a 0x26862aa89068577 0x2c00680071011 0x26962aa87cc9347) (w 0xc010818d0375 0x269e05a86b0831b 0x19fa0c6c18d0289 0x3a4d4c0fd01fe)))) (q (q (q (w 0x1d8c4d149ab8016 0x3400385cc9347 0x175a2e6c7710016 0x1ffc18545d7801a) (w 0xb1424647718356 0x164c2a549ad893a 0x26be19f84e08b27 0xd523ddc7bb12a9)) (q (w 0xdc0c949b18a9e 0x255201bc1ad0352 0x5a40d441938166 0x26d60f8821e9367) (w 0x46217ec2fd0985 0x83e223814b041e 0x25c2261c0670e5d 0x9443fc49718bf6))) (q (q (w 0x100c2a245138a26 0x26de24f89448ff3 0x6f24dcc1d504c1 0x153429e49bb8276) (w 0x26f61f685d48a7b 0x12a24dfc32f0bb5 0xfb42ed44a9865e 0xed447143ed87e2)) (q (w 0x26f61f889bc91c7 0x109a4e0c6170255 0x8942b345218a42 0x25cc29449c38452) (w 0x133c2918538938b 0x24fe02a893e8a47 0x14d626885350855 0x10aa4e3c6290915))))) (q (q (q (q (w 0xb5c1e949c987ca 0x27364e185da9397 0x23d246dc8db0ff9 0x2ec2ac49cf85ae) (w 0x127c4e389b093a3 0x21e6234887893a7 0x19ea4eac1d704c1 0x75c0ea874b116e)) (q (w 0x25ac3fa48b78382 0xafc45b869910ee 0xd542b6854b0b7a 0x153428c87470e82) (w 0x167c0bc48b78052 0xfc415984ab0bb6 0x134c268823906ee 0x15c43e689070fba))) (q (q (w 0x152c19a80bb0ada 0xa43a085bf1362 0x19ec2a787430e3a 0x7040eb81d50e96) (w 0x1c243a681f30346 0x15409681b682f3 0x5a434c87f5043e 0xafc2de85710472)) (q (w 0xa43a085510a96 0x3aa2cfc74d03e6 0x5e42cf49d780aa 0x183c29a41798e12) (w 0x26c43f383350ada 0x19ec2a780290e82 0x7040eb81d50e96 0x1d042a888f08a6b)))) (q (q (q (w 0x14d412e82210052 0x1c243a681f302f2 0x3fc34c4179916e 0x19ec07e86988a6b) (w 0x3d4130859f83aa 0x1f644c2417982f2 0xcd44e448b78e82 0x75448949858a9e)) (q (w 0x26c610888369227 0x142a4e4c47d11a1 0xa8c36849d98042 0x16fe0f985be93b7) (w 0x8ac45385b31321 0x276c34c87d90e9a 0x75c3a581cb039e 0xa42cf81d50cf6))) (q (q (w 0x13fc45b45b38e82 0xf7c4d048b78a8a 0xa43a083350b66 0x75c3a581d50cf6) (w 0x5e43a787090b3e 0x16ce10a85448b3f 0x23460b188d11255 0x1b4446888b70e95)) (q (w 0x884436867b0b66 0x1d3c130825d020a 0x14d42aa802902f2 0x16cc12e48b78e82) (w 0x1a643ec87ba93b7 0x2cc2aa854509fe 0xa43a088b70d6a 0x88438481790e9e)))))) (q (q (q (q (q (w 0x26022cfc59f04ba 0x19ac39f47bb8aa6 0x184c15f87af0326 0xf7c34c87d90852) (w 0x14d43a085550052 0x167c0bc874f0e12 0x11a44d741798e82 0xb0417d827a8a6b)) (q (w 0x79429a42fb89be 0x167e0f2867a8a6b 0x862335c1e5135d 0x1d1a45bc229025e) (w 0x2dc4e849dd8a32 0x4cc097856113a3 0x8e4126821f049e 0x152c2b885bd0f92))) (q (q (w 0x2786082890c93bf 0x219a4f1c1a7043d 0x5ac0b88133025e 0x279e45c821c93cb) (w 0x10ca1ffc17307fd 0x279a4f4c5610b2a 0x279e2a585bd026a 0x19d24f5c55513ba)) (q (w 0x141427649ed9172 0x27be30b81190866 0x4cc4f780b70ac5 0x22dc0b8816b13da) (w 0x7cc0a183ff0472 0x22ac2de89eb0e9a 0x279c332854b100a 0x1c2436787430e3a)))) (q (q (q (w 0x155401481790de2 0x17c2b141438e82 0x234c40b43ff80c6 0x8c40d4c1a90382) (w 0x16ac2de821f026a 0x1d0401485550a96 0x1bc40a18709026a 0x16f44c8414382f2)) (q (w 0x1d3445c85550a96 0x8c6282856682f3 0xa438489dd02f1 0x137a0a1c1430e82) (w 0x4d444a41798962 0xbee1c182fa8a0b 0x27e27e809f0799 0xe0e33d805901d5))) (q (q (w 0x126c1d080490c8d 0xd061a0893c8743 0x23421e6c1730471 0x8542a1456783a6) (w 0x18ce31984ae8e13 0xd0e23d834309c1 0x7da40bc93f0919 0x5ec42545b18b62)) (q (w 0x1e660c0879891a3 0x30249ec47d135d 0x6ba060c55f0b0a 0x91a2c2c0f10b1a) (w 0xc84043458d833a 0x277603a81bc927f 0x279e13282690729 0x4b40d281bd007d))))) (q (q (q (q (w 0x16c20d2c1c100aa 0x19022d8c10d011e 0x1d40df46418506 0x19e4194868693d7) (w 0xcac39645698ad2 0x27b6214842d07ca 0x3c2259c17f0965 0x2c4cc49ef80ce)) (q (w 0x3400580d29333 0xb9403189568017 0xf1c2b5835906e2 0x20e415682bf078a) (w 0x1994483854b118a 0x1a121acc0b507ce 0xe422b5c6870962 0x231447285fb077e))) (q (q (w 0x62c29d43918fce 0x90a1dfc2010012 0x1df42eb495792f6 0x134249818a8baf) (w 0x151c230858d07b6 0x100c0658545048a 0xf9433e44618732 0x10c069458d8d16)) (q (w 0x2664005824a81a7 0xfcc1f785da8017 0xfbe11a81aa8497 0x3921f9c3210109) (w 0x18d4005404f809e 0x1c00689aa8017 0x361098634800f 0x87a072c1e31279)))) (q (q (q (w 0x4d44b341e3913a 0x1f8e3f1848c913b 0x91249ec28308b5 0x127c39c496783f6) (w 0x1c9c405497b8e6e 0x87a405c6e10eee 0x27c612189ab83d2 0x24121a6c34d0ba1)) (q (w 0x66c4cc490582e6 0x27d609a896093e7 0x27de07d81010ce1 0x79a4fcc12511d9) (w 0x1c1a4fdc121024a 0x40433c49fd80ce 0x280602e867a93ff 0x265a1c8c3ab0721))) (q (q (w 0x40407f866f03b6 0x3fc07d868c8757 0x2816258880c9407 0x1f32503c3b90d2d) (w 0x26641214a098652 0xcac1dc866e9417 0x2836214842b140e 0x1aaa003c681000d)) (q (w 0xfd439e4a0f8772 0xf944b14a118d66 0x1b02216c42d0852 0x283a4b1c79307ea) (w 0x10b62168a0d07ca 0x1eb2509c10504c5 0x10a42158a070652 0x3fc33747ad8f96)))))))) (q (q (q (q (q (q (q (w 0x25ec39e47cb8202 0x3bc2c4893a942b 0x4140ed825a8b13 0x194e16b86529277) (w 0x12b250bc10509cd 0xccc17587b706f2 0x2314333846b0bee 0x16410344ad934a)) (q (w 0x24a60928928840f 0xf641ee84fb11f1 0x91413c833c89f7 0xcf606584031286) (w 0x16343af88cf13d9 0x1d7a216ca0d085a 0x131a38cc719017e 0x2fc33b4943820a))) (q (q (w 0x3c407680590cfa 0x258e194896293db 0x28363c987d50f21 0x23b21e5c3cb0915) (w 0x414071435b86b6 0x78423e884a81c7 0x67c0f34a19823e 0x1ac405a870a83cf)) (q (w 0x1a1c24f892e8d63 0x1b9a345c68b0d0a 0x1b9e3c8878b12fa 0x286e46b87af0d6d) (w 0x1f7250ec1130935 0x18fc3ad47dd8f9e 0x247e178891e8c7f 0xbf24bcc1a112f1)))) (q (q (q (w 0x42410741a18342 0xbf620c86fa841f 0x26220ac41511c1 0x153c25440998136) (w 0x103e20788e28137 0x24ba20cc5510fbd 0x102c4c244a98aa6 0x1f7e4b6885a8df7)) (q (w 0x279242dc41b1199 0x106c41048e1821a 0x18ce22286328837 0x193214fc96d053d) (w 0x113c289464d8aaa 0x208608688668a27 0x91a37ec41d0df9 0x10742c74867930e))) (q (q (w 0x14862aa8520883b 0x103a1acc40b06b1 0x153c31c440b8aaa 0xbee4b682fa881f) (w 0xc2a1acc0fb06b1 0x9cc17b432b8656 0x163e373878485ef 0xdac1bf827705c1)) (q (w 0x6744cc42e19106 0x18e631a8a0a86d7 0x20a42a288b312b1 0x66c0c546e78252) (w 0x238e24f87669167 0x254a497c0cb0489 0x19c24acc7d30faa 0x3dc360467181fa))))) (q (q (q (q (w 0x236407b8670930b 0x193c14187568ce3 0xcb417e48d98726 0x261e4f3871c865b) (w 0x25663e9895912dd 0x283223fc47f0fbd 0x275401f495992b2 0x1db41d4874e92df)) (q (w 0x26164c286a693cb 0x7622b801d0511 0x1632144c0f70d71 0x6cc18d49e7866a) (w 0x244648886869417 0x6e20a6c9090299 0xea44d146558caa 0xea43b44a0d8da2))) (q (q (w 0x4b44564a1f8e96 0x288e08088a69443 0x1a2a512c17b1331 0x1e0a345c46b116a) (w 0x1f7634587890fba 0xbf245ac1130ded 0x23e41e94a278652 0x100c1eb4a2985ae)) (q (w 0x43408784f09457 0x24de0268936945b 0xd32517c2510631 0xb5c323434d86ae) (w 0x6fc0ae8a2486af 0x33c3714a25837a 0x112c3d946e38012 0x113426d46158c2a)))) (q (q (q (w 0xafc075444b8896 0x28c616c86e281d7 0x1a82519c1d709c1 0x6cc03b4a358456) (w 0x28de0ee899880ef 0x1de49c80770935 0x126a3e3c7c71321 0xebc34b4a3992fe)) (q (w 0x45c08d88b49477 0xe6e0c0839a8237 0x226204bc097014d 0xbe424a40a78536) (w 0x1f1601487c485f3 0x22d62a9854d0f25 0x1f9a31fc63f0eb1 0x28f630787e78052))) (q (q (w 0x28fe3e589a90d39 0x2312324c0290c91 0x4d42d34a418052 0x233c46245a78052) (w 0x290e09b8846918b 0x291611481310439 0x1da2483c029120d 0xca43ad48e391c6)) (q (w 0x23143a84a478e5a 0x206c07648c58052 0x7641a14a498052 0x2936258834e9497) (w 0x1cba363c2710d8d 0x15544d14a4f8aaa 0x294e0f081dd14a3 0x5cc52ac5550ecd)))))) (q (q (q (q (q (w 0x1d4252bc029007e 0x7742714a598aaa 0x3d44dc8a3e89c7 0x138e25e84e294b7) (w 0x1d442aa80ff1189 0x249c35948c58d36 0x297609a8682924f 0x297e0fd817b0c69)) (q (w 0x912052c7990149 0x1b252fc24714be 0x44c411406d827e 0x1622530c0c70186) (w 0x74c4dd45898052 0x2996061811694c7 0x1cf439b897b0915 0x30c089824292f7))) (q (q (w 0x2963cc80a50fe2 0x1db23ccc0c714c9 0xa44f74a6591c6 0x29a60c0811294cf) (w 0x98412f8853113d 0x227e0e089b290a7 0x1a524d9c1350f09 0xa43334a6b81fe)) (q (w 0xa440d89ee8ccf 0x27be1d8880a9037 0x24723d6c0290f59 0x231a536c8ed06b6) (w 0x78451b48c78052 0x1836014860c946f 0x3c2076c02901d9 0xa41c740f18052)))) (q (q (q (w 0x10a60148428871f 0x3ca077c02901dd 0xa41e340f38052 0xf1601483c4878f) (w 0x10aa1e1c0290785 0xa4213442b8052 0xe4e0148392884f 0xf221cac0290729)) (q (w 0xa418543c98052 0xc36014830c8617 0xc1a184c0290611 0xa418743078052) (w 0x217e014885e861f 0x233242cc02910b1 0xa445348cd8052 0x1f5601487d4914f))) (q (q (w 0x23c246bc02911ad 0xa447948f18052 0x1986014866091e7 0x19922a5c0290a95) (w 0xa41aa46658052 0x198e014866286ab 0x23923e4c0290f91 0xa401f48e58052)) (q (w 0x1f3601487cc807f 0x19323e8c0290fa1 0xa42fb464d8052 0x255601489548bef) (w 0x196a3b8c0290ee1 0xa40c9465b8052 0x269601489a48327 0x274a4d0c0291341))))) (q (q (q (q (w 0xa420749d38052 0x277e01489de881f 0x164a290c0290a41 0xa437f45938052) (w 0x69601481a48dff 0xe4232ec0290cb9 0xa42df43918052 0x12b601484ac8b7f)) (q (w 0xa424acc02912b1 0xa42c242918052 0x236601488d88b0b 0x286a195c0290655) (w 0xa44f64a1b8052 0x1f0e01487c293db 0x25ba216c0290859 0xa43e9496f8052))) (q (q (w 0x23a601488e88fa7 0x28224c3c029130d 0xa43f44a098052 0xa60148a228fd3) (w 0xfa42cc13510b1 0x17ec1c94a238376 0x206640c895a94df 0xfa538c99b043d)) (q (w 0x207c1ca4a73837a 0x6ec0108144903f 0x6e44ec81ba94eb 0x1cb41a9892693b3) (w 0x269a493c72b0e7a 0x1d1a4d3c0ed0f5e 0x16433d485990b2 0x16a42b780f094ef)))) (q (q (q (w 0x49446e4a798356 0x29f602d80f094f7 0x3c251cc1831471 0xedc2ed4a7f80b2) (w 0xbb426843b78766 0xcbc30586370856 0x2a0602c8a7885db 0x2a0e1b980910ba1)) (q (w 0xdee1bd80890ba1 0x226054808901d9 0x15541d48a3d084d 0x28f607f86a88ba3) (w 0x3ca042c0df0109 0x28f43b54a85815a 0x2a1e15f854a947b 0x240c0d54a8981e6))) (q (q (w 0x20b433249038616 0xe160c183849517 0x1e82546c1730f91 0x1cc08a47a1838e) (w 0xd4c4634a8f93d6 0x2a4e1a983c89523 0x17b254ac1d3007d 0x25e2075c30b01d6)) (q (w 0x10618d80870082 0x24dc1718a0b0315 0x220446e49378336 0x29d653a81b89417) (w 0x1b8a54bc1bf007d 0x171a371c18b009a 0x6ba2e3c13503e6 0x7cc40c47ff8ffe))))))) (q (q (q (q (q (q (w 0x2a660f9821e9033 0x62254dc591007d 0x2b407741898dc6 0xf161a983c48dc7) (w 0x239254ec05510bd 0x269c3854a9f815a 0x12c401249a79436 0x2a862fd83949437)) (q (w 0x1992545ca8b0a71 0x43c24744ef89de 0x19c0794aa38216 0x2a9e2f48354954b) (w 0x209a554c33f09bd 0x1d02555c18303ae 0xd52556c69901fe 0xf94214484f909e))) (q (q (w 0xfce02a83f2955f 0x209a558c47d09c1 0xa72559c17b0396 0x18a41aa40238046) (w 0x127c2a78a8a853b 0x2ad60cd891c9517 0x239255bc19f12e9 0x41435a8ab9816a)) (q (w 0x239255dcaad04be 0x152a057caad015e 0x22f42c94abd8b7a 0x70c55e821f03d2) (w 0x89c05783ff0232 0x1c7436787430446 0x1a6408286b5026a 0x227c12340af84be)))) (q (q (q (w 0x2b42dc881104ba 0x29dc0578a49043a 0x4d455681430aae 0x217a057c7410de2) (w 0x2bc55687410aae 0x23740b48a78815f 0x29dc0e3825d13f6 0x1bc42628aad0cf6)) (q (w 0x2bc3a381430a32 0x19c4a3872a815f 0x5a41098a7913f2 0x2a7c5568247048a) (w 0x76c041807f0da2 0x2ab412e81c103be 0x1d042ab825f098a 0x18c05889be80ff))) (q (q (w 0x239448382ad0766 0x1d3c1fa88e910be 0x1ad455d873f00fe 0x1d0408286990aae) (w 0x1d0c0a180af04be 0x1bc4556871d0d9e 0x2be050820080ff 0x1ff2111c3350855)) (q (w 0x2b444b42278536 0x77c2a986d111ca 0x1fc5568261098e 0x155c55c42ad8286) (w 0xab408287410d6a 0x5a450542ad955a 0x2ab442c8a790a32 0x71c53b814300fe))))) (q (q (q (q (w 0x20aa1d9c6f10cf6 0xeca367ca0b033a 0x218421442ad855a 0x151c1ef87d90e82) (w 0xce402a89471176 0x91c13c880f01e2 0x16ec056856f0c1e 0x206c10e8a490e56)) (q (w 0x14643a381350766 0x1bc42628745155a 0x1cfc0a1807f0442 0x218c1134339855a) (w 0x62416b88990a3e 0x154033872b1462 0x154c42f86f10286 0xab439f8aad10da))) (q (q (w 0x50c03f83391416 0x89e16d854a8313 0x1d3c2a7807f0442 0x1f643ea42ad8312) (w 0x14643a6807f0442 0x4d40c4874f0e8e 0x27aa03fc2ad0de2 0x14944534189827e)) (q (w 0x7040ea867b066a 0x1d041108aad04ba 0x1f9c2b6860f044e 0x89e2a9807f06aa) (w 0x154c4f5841d0e55 0x19ec05680430ffa 0x6e40ea81b50a76 0x1fc55681830b22)))) (q (q (q (w 0x10e113812d0286 0x2b4556855311c9 0x8842a988f0844f 0x1d1452f81cf04ba) (w 0x1fc113824503d2 0x84c0ab42ad8286 0xce60bd82db91da 0xd241de83db0e7d)) (q (w 0xb142e4888707be 0xce43a7849f091a 0x199c32c862910e6 0x1d342a987c506aa) (w 0x91c0f48169055a 0x1fc2628227048a 0x10e02187490286 0x6f4270831508cd))) (q (q (w 0x89e384882a80ff 0x1f643e686690fa5 0x9741108aad0e82 0xab6021874b03ae) (w 0xab41d9c5550e81 0x119c15b8022855b 0x11f409e8ab1037a 0x10c0eb874a8047)) (q (w 0x14963e287d6883b 0x49423f818314e9 0x25dc122454f8242 0x20ac12e821303ca) (w 0x151c2a1822704be 0x1d2c21b81430962 0x8ac330473f8086 0x1d2c22e84da8e8b)))))) (q (q (q (q (q (w 0xe0a22ec65f0086 0x25cc2768645057e 0x97405681e903ca 0x124450582470486) (w 0x1d34021874b155a 0x10dc21782ad0de2 0x19323ebc1430e7e 0x1d0434c87d90456)) (q (w 0x2b41c1464d955a 0xc844b9864c8d33 0x117639f87d708ba 0x2ab43a087d90f99) (w 0x12dc3a3464d8642 0x1a665568698896f 0x7040d5805d0b3d 0x1b5c0bc81690b3f))) (q (q (w 0x1bc422e80430e96 0x8844e2473f855a 0x13843a3c46904ba 0x1f14325859f0faf) (w 0x1d2c0b4854b0b56 0x152c2d5873f0086 0x193439582ad0de2 0x1d1e26b874690b3)) (q (w 0x9f40d686ff096d 0x152450044b7861e 0x1d1c27081c1096e 0x216424d8497058a) (w 0x192c2d585eb0e7e 0x1d2c3e2854b0fce 0x1cac326845d0086 0xe0a25bc2ad0de2)))) (q (q (q (w 0x5b40fa88870122 0x80c0d6812f0266 0x167c33d86d100ba 0x7040ee81e503c2) (w 0x1d2c556871d0e86 0xafc2d5874d0086 0x1bc433388730a96 0x1d2c3a787d7055a)) (q (w 0x192c3a4864d0086 0x17639584b70f8a 0x282c0b189310459 0x6b649484e104ba) (w 0x167c0b48699048d 0x50c02e81ad03ca 0x16ac32680430e96 0x1cac25b854b057e))) (q (q (w 0x236a02ec2ad0de2 0x20fc1c1c2470a76 0x50c3d9831b11ea 0x136c0cf805d055a) (w 0x1934021874b09c2 0x50418e44b78906 0x24dc1c1414188ce 0x504147829b0dce)) (q (w 0x11740f086d10a3e 0x12ec0a184e1033e 0x12dc021874b09b6 0xe0e326805d0906) (w 0x14ec24980770635 0x147c0a0829b0ffa 0xe0c3a4866b1272 0x136c02e845d0286))))) (q (q (q (q (w 0x1934021874b09c2 0x11a44b9852480bb 0x1de02e825d0442 0x137c03b84b10359) (w 0xab4021874b0286 0x14442a140778c9a 0x192c45c8528835b 0x150c4b942ad8f8a)) (q (w 0x1dc26b82ad09fe 0x10c3a5805d08d2 0x225c258865680bb 0x17203bc7091102) (w 0x21c4330405d8766 0x1d043ec85551482 0x1b440f0825d0442 0xab6021874b155a))) (q (q (w 0x1d2c1c1c86d0d5d 0x7f41b443b38086 0x124258818b122a 0x90c12285430a8a) (w 0xecc15681fb0a1e 0x50c02e80430e96 0xda6163884e855b 0xece27285050de1)) (q (w 0x29241d985190a9d 0x8841168897015a 0xab402e8aad04ba 0x243c0a180430e96) (w 0x117609a85928767 0x7ec1218169112a 0x139425bc1dd0da2 0xab43a7854d00ba)))) (q (q (q (w 0x7040a180430e96 0xfa0afc3b302be 0xecc0af84db83ae 0x12da0afc0430e96) (w 0x153402e84e503c2 0x10c3a582ad0e9e 0x107437881c10286 0x107631d854a8767)) (q (w 0x4d4156874f0a9a 0x15342a544b783d2 0x299a282c2ad0e9e 0x1d2c335872b155a) (w 0x912292c15f0086 0x141415f85250d32 0x139444a84b70286 0x2344413405d80ba))) (q (q (w 0x1534556885e896f 0x60c0dd80550e9e 0x10c3a5815f096e 0x50c02e86f10766) (w 0x20441aa4043855a 0x50e17282ca80bb 0x57e1d183a70bb5 0x98412f815d13e5)) (q (w 0x15441fa8906855b 0xe9e14186088747 0x29221d9c5010cb5 0x24840ab4505826a) (w 0x1e3c1f586be8a4b 0xa7614e848e87d7 0x153e3ad80bf0e29 0x1a7219ec4b90679)))))))))) (q (q (q (q (w 0x9140f484b991e6 0x19362a680cb0b3f 0x7043b488e30951 0x9c417782610c2a) (w 0x1f1417180f50c6e 0x167c056804b11ca 0x1d942a6852f0c9a 0x19241e3459f8a32)) (q (w 0x1db44a4859f10ca 0x247c17182f30a8e 0x1d4416280ad0096 0xd5431487e28097) (w 0x200c3b6894911c6 0xbc417782f30a8e 0xb143b182e304e2 0xb8e02587670a32))) (q (q (w 0x12c171804d048d 0xb8e27a82448097 0x1f7c4a48a65109d 0x5a40cd819d0fee) (w 0xbbe3b38519023e 0x252437a81350839 0x91c1e785451566 0xb140f484f505de)) (q (w 0x12e02585190eca 0x1bd411080f50a09 0x2b40bd8597055a 0x49402582450486) (w 0x12e28c8765024e 0x14a41d283ad1399 0x12842a184ff0bee 0x192c314848d14ca)))) (q (q (w 0x21843d387c506aa 0x66c0ce87df0ed2 0x1c7c0c7811f02d2 0x146c3a087610daa) (w 0x63e3b385190eca 0x12a4294836514c9 0x14643b287690f4e 0x1bd40b9845c85df)) (q (w 0x7040cf82ef0b0e 0x1f14325863710ea 0xbbe3b385190eca 0x16f41778a751161) (w 0xb140c7811f0a96 0x14643b2870d10ea 0x31f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,810742502202146832),(5,68916815340722098231640220),(6,1103507265045233832),(7,657604719695413264),(14,487301631484064890391735115939970007236679),(15,96768768532615),(17,596756922740528242234702028969),(18,1139540463399346376),(20,1585329197751664657),(27,3367548648892260790728930442054176270729756678),(31,1425454),(32,586846450401634976841080094856),(33,1753174),(34,8744810635517526139046),(35,70730683825120790760251596),(37,8966171573748627775584),(39,8117346603139205382289),(40,111611974123661),(46,2482304),(52,1582191371073917348503010435743750),(54,1040428282691068039),(55,968388282986668167),(59,76473450263543670596026540),(63,596757225156504630374375481510),(66,547232367410423296172934414472),(68,86448526675474819022266387),(75,116562393989269),(76,12550594707),(77,13577366650333038387277),(79,9003105606939358675099),(82,1094477525533565062),(83,8671010166567827783815),(87,133055068405939),(88,15089733908563463725062),(96,1825580289944514897476308764278790),(104,102265051635847),(105,981870491076804751),(113,990878240020267153),(114,1085494517682217105),(117,2951834876848168452110),(118,19193397274),(119,157232310468622),(120,19193397262),(121,19193348110),(136,1026919682966675598),(137,94018043199622),(138,98416089710726),(139,124804368777350),(140,14905419600110310195234),(141,9298240006262598221958),(142,99515601338502),(149,194621209362531),(156,10847144907794660253702),(160,70126220951338424833982641),(161,12175256457150223441930),(162,126455112851590),(166,2329668603827925542803029412029136331589442111276283396130),(171,9335142504363957059756),(173,128104850071694),(175,123314123386405015691821122),(182,2170465435547780508135207559380998),(186,3416427),(187,163425616307353245215308726278),(188,1139543212648169648),(195,8707921672960638042284),(196,1040445325121503367),(197,1053937981860438154),(198,579425458483167335003517681831),(199,73450877532148208982032480),(201,157234122432537),(208,138554573168781),(210,3288653839),(212,11438341469415391182886),(214,139104060350645),(218,129205167055002),(241,225205822710661134),(243,8855504605810728960144),(251,11289920815357093109778),(254,1099011912291967123),(255,133053390684339),(256,133052988022930),(259,34759975017706603029987345),(263,1819518574713471015),(273,106390195001530327400448017),(275,139104463192249),(280,123616982111678016830898210),(293,123314123386407213708361757),(294,1414199006430928938),(296,1085492868750647503),(298,500916249433730844048614312445708524388418),(310,12027736546106740891654),(311,14794739153262386675778),(316,139102919499930),(324,85768349687833),(325,12027736546106405347334),(328,576522881623326776),(332,9335133468024087371936),(334,576519582752784426),(335,72846340956976084891861126),(336,4746653365566915461945481910894726),(337,139104530170037),(342,125356406562976),(348,9298244509316563935374),(349,34760602292582298973306927),(351,3547423),(352,132505715417264),(357,12175256455500821782538),(358,262473514573395310948597170186),(359,12175328519691929477130),(361,139104530301109),(362,2974031),(365,9335142504363957051564),(367,71032730812578761746538634),(368,599233709255209296722970951818),(369,134706483388570),(374,124524082295749764014538784),(378,1058448728716075162),(379,117112015798416),(380,1058470171273437386),(381,1085489020795486384),(382,12322888959833724805134),(387,1504246261309063238),(388,12322785372643846045710),(389,1504246261309063182),(390,1504246261309030414),(391,1504245711217672206),(393,8892375592454631850127),(402,13577366650333038239821),(405,12322861933837510909966),(406,100949475365900790123339790),(412,626470808745980204673767170219),(414,1139531116610805917),(416,1085492868750647441),(417,1085494517279621265),(419,72543482209186732198461582),(421,2028466291749516060052333485178886),(422,19109680895795185690677187267669344262),(423,132506990485680),(426,3473536),(427,8670996655768945770638),(428,2596433185703174020308357112676381),(429,1139544862251368625),(430,12470512453668838203410),(431,1507377),(432,309520375071023889232731373602),(436,4722852930459380867114),(437,1067478468093370536),(438,133055739748507),(445,16617236399593237087901235419493253126),(449,1974445),(450,1058448728514699406),(452,309519165997612314212440637474),(453,1085481323206942862),(455,1540279456911474758),(456,4722803382067117948953),(457,188022394642502),(458,188022327492678),(459,15089733922307694616582),(460,120409073991837),(461,8486344543253510054022),(462,130307833077937),(464,71032804635591001771688075),(465,563003285104230429),(467,576517383058546767),(469,810745250980831265),(473,576529479498563676),(475,123314123386405014953541657),(479,73148646005183659518574764),(481,1558296054712647754),(482,12765664863547799822362),(483,1558296054712582170),(484,1558295504352788506),(485,13356582241024900612138),(486,11585037196439035723823),(488,124807925784691),(489,120960977551507),(501,9298212941231439978587),(502,123315045737123898500644930),(503,91276150149420264703877134),(505,5903611202507966652431),(507,2028478672963555933725056765018140),(510,1026942225773822109),(511,14942159963120948363279),(515,1139536064882999453),(517,1585320400450560032),(518,1085463728604979342),(519,563012083009585200),(520,4722803380417380745242),(521,65890700352530390819487769),(522,12322906976431257542726),(523,396364600662294542),(524,14020088509751603503133),(525,396364600662294554),(526,8590344230),(531,12987084341976316444752),(532,12987084341976316444704),(533,12987084341976316379168),(534,871585958027251672001020698656),(537,194620672491619),(538,194621209395299),(539,16242262243),(540,15705358563),(541,1085497268072218825),(542,15637995687),(549,16175112400),(553,1441825),(560,1139531114798760093),(561,9003065076741266096306),(566,13577312604388663763017),(569,196819494387753),(572,133603213615274),(575,76171219020333934464827560),(576,131957033337000),(596,1657386792527913008),(598,21270163233633991685543990853955502112),(599,13429788193594314162220),(601,1085496717980688557),(603,76171219020335034714685615),(604,8590721074),(607,1080994218401956012),(608,1135037413930401964),(609,113256140496911),(611,11611144337),(621,16174686254),(625,1139543212446843053),(627,16174547089),(629,13651113095330339184727),(631,576524531696025650),(635,133603213394067),(637,623995230898868868974619549850),(641,932341891634348177),(645,128108541042822),(649,74055635761024430757281999),(650,134706416681140),(651,134706416484532),(656,940940819941187561208723243088),(657,7708226811946787223634977770381360),(658,9335142504363957100716),(666,132505043869801),(667,12987016787981905813536),(669,12550750355),(670,1711436585126035516),(672,2973999),(676,132506722107537),(677,3539072),(679,1080983769819512859),(684,14351864145614343323654),(685,8486466158039661658246),(686,14499438098204019736582),(687,14647012050793696149510),(688,14315123789751604543522),(689,14942159955973048975366),(690,15089733908562725388294),(691,9335137971074227364009),(692,1080977169931051089),(693,9335119933581074186256),(694,3481969),(695,3514655),(696,3547451),(697,134706416214162),(699,16443154608),(703,3449113),(704,3514649),(705,3547417),(706,211692274780995598),(708,32342160285471891928596494),(710,9298140877039728304144),(711,916151800327122249307646722098),(712,1058448728514674830),(713,576487143736950822),(714,3187043),(718,1089968428347703312),(720,986406529451647123),(723,576517380306714638),(725,3547439),(727,3186995),(728,282270278373146871828672757766),(729,139102986379445),(730,98416425255046),(731,8412701700842472407194),(734,3547447),(735,576523978249035802),(736,463898252564316174),(737,1135040160829710414),(739,287236849531992808751834193962),(740,14020088509202183315548),(742,1035926881885814886),(743,3187015),(744,53332488675408),(745,14647165200672710262850),(746,14942313105852063088706),(747,1089970077414260850),(748,1080944184179867760),(749,15052993570294320398402),(750,414381198463688736),(752,96218408665137),(756,3481935),(757,3514703),(759,1058466323049865370),(762,3383639),(763,63779258556504),(764,3449175),(765,3514711),(767,316941969902793790644325449754),(768,563003285842886688),(769,3514715),(770,2515266406971510306941989988876316),(772,70374650470470),(774,38689906309192981502427168),(775,3514721),(776,114363101438023),(778,76171219020333936612565192),(781,3449191),(782,3481959),(784,995415927796752562),(785,1711436585595797564),(786,13577871088677286715472),(788,3481963),(793,307042983687456028022492430370),(794,1026919683100868776),(796,1026923531458674856),(797,29058547750),(798,206715971444761),(799,940906974040123966614305194044),(800,13208332681419566997551),(803,8412701699742960402574),(807,1540294300586934359),(809,71032730817082911062605962),(810,8633913992795529773222),(813,576529479565672540),(814,576493741612023834),(815,16242229475),(816,70376529526840),(817,576524529816977433),(818,3408000),(819,3440768),(820,132502963167313),(821,132506722099345),(822,391843957262516250),(824,10470162465),(825,1612398074918617126),(826,1396179110363332646),(837,61149599567608196705190763348494131248),(840,80273610948632),(855,16174743725),(856,981886983817609243),(867,121510666248348),(868,8929305058264664907793),(871,9335142475223610589357),(872,963869287847886934),(875,1139543212648317098),(878,139104530170069),(881,157240564908046),(883,1139543211574362293),(885,1135006073687965820),(887,1089992620221554834),(889,126450280030247),(891,9298240006267967209642),(892,113259361722383),(893,106390084321065885076029457),(894,70374046162976),(895,576517380373864462),(897,119853277724705),(900,139104060121269),(908,1135026965348057115),(930,70376529526809),(952,24181431311148993462222862),(960,9298248983227028275317),(971,1094495120404332698),(972,1022419930287661190),(973,196819561537571),(974,125359158403281),(975,113813011112078),(976,1360149213027319825),(977,3383583),(978,1080966175620202523),(979,126451421356128),(980,15435874393),(981,1035890043749408857),(982,8855364967279077589024),(983,157236270161952),(984,783720353071489158),(986,12550815771),(987,3449209),(988,102261024579611),(989,1693417239149862968),(990,12987084341976047943712),(991,129205166907531),(992,1035947773545725979),(993,106390195055573522660458525),(994,3383424),(995,207265659838520),(996,576493191252230170),(997,9664471073),(998,576514084523606048),(999,8855473062466563088465),(1000,4722884455657577693222),(1001,70375724220472),(1002,68727194976312),(1004,1753177),(1005,1058466873409683663),(1006,61149599567608199878102809867583234096),(1007,1085497268004847784),(1008,1360143715536330794),(1010,729175),(1011,3506304),(1012,70374851567648),(1013,12322934001327489499150),(1014,576524530957615142),(1015,11142315338119512449038),(1016,1094477525801844870),(1017,1026919682966675591),(1018,157236672536590),(1020,139104597270685),(1021,1139543212648317130),(1023,1508731716511252494),(1024,3449143),(1026,3416379),(1027,124806650757288),(1028,80273610948704),(1029,594245071879327059109264850984),(1030,132506990731433),(1031,1139531116141191322),(1032,3481903),(1033,3383607),(1034,225206372802052134),(1035,109415461452963107158966287),(1036,4243147501554664693816),(1037,355815160042274848),(1038,16980418780),(1039,157785757728838),(1040,247607957310045204831870730246),(1041,792729753094414482),(1042,2547999),(1043,102816149790890),(1044,1139536064883155144),(1045,139104463192244),(1046,3416445),(1047,14315123807345938333762),(1048,2072805),(1049,12550815883),(1050,1058448728581857446),(1051,16174743727),(1052,3416411),(1053,139102986346675),(1054,16174653600),(1056,508960090381549647),(1057,12507189738243388162054),(1058,13872528067959399579673),(1059,1612350795918393382),(1060,113643749973271193246433305),(1061,9298244509318241452204),(1062,1053905541636317280),(1064,12349341745),(1065,131953073586320),(1066,119857237196827),(1067,15436095590),(1069,391843957262516238),(1070,1035930179346415643),(1071,8590196750),(1072,1966209),(1073,120410080764051),(1074,138553096110173),(1075,995407130629849244),(1076,101716571013289),(1077,1040445877024571527),(1078,1515693),(1079,11142315338119445266446),(1080,16979501149),(1081,3449203),(1082,786489),(1083,20804059161),(1084,132502963200105),(1085,8634058125027579117706),(1086,129207784136843),(1087,76171219020309195453202601),(1088,102816753819818),(1089,8634062630277010899082),(1090,1035947767102824487),(1091,1666400589322010674),(1092,576517932746850329),(1093,12549775403),(1094,968387732895285383),(1095,1058448728581857422),(1096,102262299689011),(1097,113812742193233),(1099,102816753819802),(1100,1058466322848465038),(1101,2066260542078180442126),(1102,13208337187767973437487),(1104,1474720),(1105,1135026963334570077),(1106,13872528067409711112248),(1108,13825065017),(1109,3416435),(1110,8633913992245169733770),(1111,157236001505306),(1113,1053939631262097546),(1114,16913399937),(1115,170427658133545),(1117,1080994218401956011),(1119,1666395090623021115),(1120,9335079442422691348680),(1121,990912328639144083),(1122,14630486106),(1123,576511335945879578),(1124,85768417255452),(1125,599233709292125307270466224332),(1126,30789681283086),(1127,119853277724761),(1129,1441849),(1130,134702725243050),(1131,157234122457117),(1132,103371644061172647422779471),(1134,133053457793194),(1135,224308023312483),(1136,30225580726323877744304167),(1138,8590196762),(1139,1089973926577258642),(1140,4722929486155286315037),(1141,120960976576539),(1142,1139544862251368620),(1143,76473561182699992212930731),(1144,8590393394),(1145,8590344217),(1147,391858249235832846),(1148,9298240006267967611082),(1149,11812470841),(1150,8486466158589753508040),(1151,2515308503280075497729613917339700),(1152,1612350795918622790),(1153,6775072594738679978593589918031886),(1154,11585037213481465954351),(1156,2535581007851665260734022372622370),(1157,1058470170803527855),(1158,1310777),(1160,86447051188181290870636570),(1161,11745337489),(1162,9003105611336935686322),(1163,1053969871657287846),(1164,76171182131347190535807180),(1165,466993),(1166,1441965),(1167,128657693171867),(1169,138548935098401),(1170,792729753027223687),(1171,856730677555863171585989828686),(1172,139104463233197),(1173,1053944579802652841),(1174,1396180213633278008),(1175,120409074057373),(1177,139104597450987),(1178,1085482423054246044),(1181,101166680875153),(1182,13208332681419566997542),(1183,6493907013966452818001),(1184,12349317265),(1185,11611119761),(1186,13355929156955920621615),(1187,1058466322915647630),(1188,2064513),(1189,102260554784826),(1190,131957033410728),(1191,963883576465236046),(1192,12349464749),(1193,1135033558256984169),(1194,157232109142041),(1195,1053945129088696492),(1196,76171255940843676426240056),(1197,188022394642514),(1198,157236001505294),(1199,120406858768467),(1200,13208386729564038815782),(1201,76171181775491893016797263),(1202,927820695659610193),(1203,133603213615258),(1204,96768768458791),(1205,96768767614991),(1206,16175112368),(1207,16174546990),(1208,15828396406213748457560),(1210,129205167063215),(1211,121506840666256),(1212,130302598029450),(1213,896344759624742151614636867626),(1214,1135040163111411824),(1215,981896331747737756),(1216,13872528067961144795192),(1217,990912328102273181),(1218,131951865233441),(1219,22952984643),(1220,9298240006267967250602),(1221,120410617364555),(1222,8080516174183870578843),(1223,71032878391039350506381512),(1224,170432020308024),(1225,8375664084311025746090),(1226,15502852120),(1227,98967590600728),(1228,1026919682631098536),(1229,1035941169227751463),(1230,119857236893723),(1231,8486484121854260568154),(1232,53332488618016),(1233,98967590600800),(1234,53332220182560),(1235,1288149352678916128),(1236,9663946777),(1237,20805214246),(1238,1630433370859986986),(1239,1085495067438088337),(1240,132503299317935),(1241,1080990361922691111),(1242,170428262039571),(1243,109412398870107956040917039),(1244,11745362065),(1245,792729753027199111),(1246,122408351372412926619615298),(1248,222109000056931),(1249,1842027227001487394),(1251,1914089222441812010),(1252,9335137998015349260457),(1253,1058466873409659027),(1255,1058466322915647623),(1256,14351864159359312551942),(1257,563012083009732650),(1258,16174669984),(1259,157239759601690),(1260,1049465168827113642),(1261,139102986346672),(1262,932341891634348167),(1263,2596457944502815885657300934148130),(1264,10537279545),(1265,1396143375430017039),(1266,138552827412569),(1267,76170370064718250629636177),(1268,262474119626695491017844785186),(1270,10552519497144875737120),(1271,4868055632764935815341953088061480),(1272,170436853055526),(1274,13208386729564038815791),(1275,85771571437601),(1276,1139544862251368629),(1277,1080963428250927248),(1278,927843781712404495),(1279,927820694585720865),(1281,10469777441),(1282,1139543212648358057),(1283,113256207949902),(1284,4722875442959758254112),(1285,133053457834154),(1286,963869287847886937),(1287,138546787393625),(1288,9298086840441269624910),(1289,101166882201745),(1290,9298240005716868702286),(1291,16174522513),(1292,1135039612953878697),(1293,9335137998015148204232),(1294,8670987639219748421766),(1295,131955757547609),(1296,8633913992243559088167),(1297,96768432914478),(1298,68915671633582329186009230),(1299,100949475365906288218857486),(1300,76171182131347190535807123),(1301,1139531116342124698),(1302,203417369329699),(1303,8892357580805170086086),(1305,132506722107567),(1306,1876025),(1307,1085492866602901675),(1308,8670987648018593210524),(1309,113255671062606),(1310,16241279009),(1311,1179681),(1312,576514084792107040),(1313,1612350795918393351),(1314,20804591657),(1315,8855419053355559501905),(1316,30788875976730),(1317,1085494517279613073),(1318,1139543212648112304),(1319,13825482830),(1320,98967590600833),(1321,132503232192641),(1322,15704531050),(1323,1053937978973839403),(1324,14630789210),(1325,1433633),(1326,1035907082286850064),(1327,8966144543353965183130),(1328,6899875013319594303622),(1329,1085463728806281351),(1330,1135039063197065312),(1331,157235464757280),(1332,842269349062525062),(1333,102261091418145),(1334,139104597442794),(1335,235851150450758),(1336,11438017266869149777967),(1337,96768164479022),(1338,1035924683063902376),(1341,133053457735850),(1342,157235464634385),(1343,157233317150737),(1344,216198623455870993),(1345,16617236416925606785221221818539524102),(1346,19194404878),(1347,2351232),(1348,8590147598),(1349,563013732679901244),(1350,4722848400468722704410),(1351,62568515887658852229988495),(1352,4722884447410435317786),(1353,12765664862997775466522),(1354,132503030800430),(1355,93469629595694),(1356,170432020308006),(1357,1058448727910498350),(1358,9597616160),(1359,10402922528),(1360,235851083300934),(1361,199018785882147),(1362,157235464757274),(1363,2744448),(1364,1085497266461343889),(1365,132506923262127),(1366,14362001441),(1367,106390195055573522862243872),(1368,1085494517749383337),(1369,12550791341),(1370,1417387),(1371,1067482316853862573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546101,get4 s2546101 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546101 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218425e81dd0fbd 0xbbe28c811f1292 0x2182025c04b031e 0x9720c7c9491252) (w 0x7cc4784365845a 0x117646e870d10ea 0x24740cd818f0ed6 0x29ea025c1250096)) (q (w 0x77453244a189ca 0x19942a18175128a 0x1c34092818f0a2a 0x13940cf819b0942) (w 0xc7c397419f8ece 0x15422d864104fa 0xd5437f81350c3a 0x146c17787650e82))) (q (q (w 0x12c0cf876b0a32 0x139422e404b8382 0x7743b4419f824a 0x1d943f084870952) (w 0x20440cf876b0a32 0x66c0e083550ada 0x12e3b386f50096 0x72c02582ef031d)) (q (w 0x7cc3e4404b923a 0x66e14a8466831f 0xb20cfc22b0cdd 0x1244121402d829e) (w 0x13cc27c84390a86 0xdc41ae414f8a32 0x1aa214ac393072a 0xb5c1d0445d8fea)))) (q (q (q (w 0x57410a85d68743 0x1e7a243c26104be 0x5a43b844f385ae 0x34e04e80d289f3) (w 0x141612f82110559 0x2572042c0dd0109 0x1e7417d4515903e 0x161e0e6863485f7)) (q (w 0x165e3b280ff0d45 0x256a2cfc84d0ec9 0x199c2fc8a4112be 0x190646c872c8baf) (w 0x15a62b489650ed1 0x1832324c183092d 0xb1c075460d8aaa 0x1f742c740eb8ece))) (q (q (w 0xd54333856d10e6 0x195e2aa870c8c9b 0x225c4cc469994ae 0x9c43d46f182b2) (w 0x20ec06e88668deb 0x92395c243048e 0x1cfe3cf831b073a 0x247c2a382f31175)) (q (w 0x44410982450e7e 0x2acc0c188ed037a 0x1d1e02c885e8e7f 0xe3a3a6c5550cfd) (w 0xea4214474f8692 0x1e7e12884e08f3b 0x1f0a1b5c44d06d5 0x155c111444d8aa2))))) (q (q (q (q (w 0x1ece2a88aae8447 0xbb23e1c54d1091 0x2adc32442ed8aae 0xbee4b682fa8f93) (w 0x1da012c8310049 0x3fc1c84077824a 0x1f5e2a888e88723 0x8a3eec2691505)) (q (w 0x9a41a6402383a6 0x1a2e2aa868a869b 0xce23f1c8b512b1 0x155432643398306) (w 0xa462a982908c9b 0x28221d9c54d0765 0x49436745578aae 0xd662aa83588d9f))) (q (q (w 0x1452171c2e309f9 0x26ea3fbc28300b6 0x53c04f47fd80ea 0x183204fc2450a8a) (w 0x15040d7414f8752 0x100c0834803891a 0x18e64188638903f 0x1a7241fc5530e29)) (q (w 0x18d2144ca030512 0x26240dd46359076 0x1cb405f87069093 0x5f60be8a74909b) (w 0x1cbc3b38a6506d1 0x217a427c8b50ea2 0x1eac294485981fe 0x198633387b70cc2)))) (q (q (q (w 0x9723d5c63d0d4d 0x1cba312c5470c4a 0x1f9a075c75101d6 0x219e077856f0aaa) (w 0x12ec1a082b70689 0x1d121a0c4dd09c2 0x25921a2c5550772 0xc2a43ac30b0fd6)) (q (w 0xf9439e42d585aa 0x225603387388e7b 0x227e4d48a7d0cfd 0x161a39ec73d0e59) (w 0xa0c1c7458783a6 0x6fe54781be871f 0x134c26783291429 0xf6437783dc914f))) (q (q (w 0x22c613e84588ddf 0x1c5245cc27d14dd 0xc9c1f648bb8652 0x10a45ec4290f7a) (w 0x90a468c3530a3a 0x1ac2069c24701a6 0x5cc32e46b1933a 0x236e0f08ab091b3)) (q (w 0x162c40088d31321 0x56e0ad803e91a7 0x15e2471c15904b9 0xac051828b0b9e) (w 0x2a405583750412 0x23dc2c580930afe 0x2aa015c3af01e2 0xac2c580170afe)))))) (q (q (q (q (q (w 0x8ac1d788cd01e2 0x7600e84548057 0x256a104c22b0d19 0xdd62fa8813125a) (w 0x54e0a9814b08ad 0x196a202c4050db9 0x10c438845f58aa2 0x5cc3f0465b8e26)) (q (w 0x23a6158837a9027 0xbd247ac5eb061d 0x13ac3a149078fe2 0x111c22087530ef6) (w 0x1f9c3e6897089d7 0x19bc1c8867e8e87 0x1d0233dc67b0cfa 0x19fc3a8876b040e))) (q (q (w 0x1440d084948e83 0x6862fd895a80a3 0xe00180730735 0x12021cdc03d0b61) (w 0x1af2161c2c302ca 0x1f1432589810a3a 0xebc35a85010aa6 0x82610487d50d1a)) (q (w 0x2912346c7c90ded 0x1ad62a9854b0b7a 0x1fbc3f083ff1381 0x169c09547c982e6) (w 0x158408c859507fe 0x26dc3e481c3038a 0xd4c40c459582e6 0x8fe0b4823e8f93)))) (q (q (q (w 0x44442484790cbd 0x20660c1888f03ae 0x26c41228949153d 0x12dc41b8163045a) (w 0x12de13080f50a5e 0xfb2424c8890d39 0x243e52089a50666 0x1a320dcc1b9007d)) (q (w 0x154544468d8306 0x1dac2aa88f0923f 0x248635481e90456 0x24843dac7b511c9) (w 0x15543b54921947a 0x1512490c921125b 0x28f43f44487890e 0x1d744908717125a))) (q (q (w 0x19c2aa88588ebb 0x21663b587010d52 0x194a498c92d0a95 0xafc49843a18742) (w 0x28f4380805901e2 0x4144a184868ca7 0x9342ca44878806 0x2dc36184870f2a)) (q (w 0x204431488050166 0x154c1aa866511ca 0x1dec39486e50f22 0x121e3c68173147a) (w 0xd5442f8629102d 0x41427384868dcb 0x2b402a86c306ae 0x1df407680f10326))))) (q (q (q (q (w 0x1a244968a87147a 0x248438b87010ca6 0x1aa442c873b0eba 0x121e05c88e48327) (w 0x194e14183a90725 0x1fa361c1d70379 0x1fe23e813d03a6 0xe8a0e9c1d7096d)) (q (w 0x60c46a44b78652 0x1c5e5268a1a8e03 0xd3e1a7802509bd 0x29ea0bcc71702f1) (w 0xf7c520471782f6 0x16740eb86c88e53 0x13443d459d8326 0xee4354404d863e))) (q (q (w 0x1b262aa8a3d0f9a 0x9f423288470f0d 0x1c4281831d025a 0xca419a873b0d12) (w 0x1f4a232c3210326 0x97411086a90772 0x167427084690aaa 0xca43c886c90642)) (q (w 0x1172281c6c90e76 0x11943c8445d80aa 0x6f418e843d09c2 0x199c30d819300e2) (w 0x1b242ce83210aaa 0x10f418e44658a06 0x138422e843d837a 0x119434483350f22)))) (q (q (q (w 0x1b24190859d0a06 0x15540c987e70ade 0x10f621e84e08327 0x242c010850b0625) (w 0x1daa010c835111e 0x17cc14a41938326 0x117626b89d88627 0x1f9a232c34911ed)) (q (w 0xd4427844d79172 0x18c42ac85d303de 0x132425786330c5e 0xe400d819902a2) (w 0x25840d785930552 0xd5430e854b0b56 0xa7417486651156 0x35c31141518862))) (q (q (w 0x14640c940d781b2 0x6662808a8a81b3 0x14040f7c51b0325 0xd46553841485d3) (w 0x10561f083e3105d 0x1652257c17313bd 0x18a40f981eb03e2 0x152c1aa84af0b56)) (q (w 0x63c47584ee8993 0x77c1d5450383e6 0x9842a283ab842a 0x142e07a84031282) (w 0x3d412f83ab04c1 0x88428086608757 0x146c28e825f0326 0x1a74355855101ea))))))) (q (q (q (q (q (q (w 0xe2429045958d4e 0x14a421284210762 0x192c30585010faa 0xe262a887c50cb2) (w 0x139c34e850b0b29 0x1a745018a3f01ea 0x142e1068560884b 0x1a44268802f07e5)) (q (w 0x127420380df0356 0x15143df81690186 0x22040e088970e12 0xeac34988ed0d4e) (w 0x139c12f82611142 0x280c51f8a5b098e 0x1a742aa86a101ea 0x37e2aa869c805f))) (q (q (w 0x55c03f851d0045 0x8e21b86cf045a 0x225c05688af1329 0x122c21886a30046) (w 0x152c1aa82bf0c52 0x282c352849d02d2 0x64c12e8975044e 0x25dc2a2407f81be)) (q (w 0xa640ea81b50e02 0x75c0e581cf0c72 0x3d406f88e482af 0x84c12280ad0532) (w 0x18e40eb815706b6 0x1fa0abc1cb039e 0x1fe0ab826101ea 0x41c065886701d5)))) (q (q (q (w 0x1384190808104a2 0x854286822d02c6 0x20c413080f5013e 0x904056805504ba) (w 0x2112075c975104e 0x8842c587b710c2 0x25d407588ed09fe 0x3bc12e8ab30086)) (q (w 0x154056826101ea 0x1a9c2a98a8882af 0x146c05680eb02ae 0x7a442d40eb80aa) (w 0x98407a851b0086 0x3ac122825d0442 0x143c04f40eb80aa 0x1bc40ac82410c72))) (q (q (w 0x3ac0de41579062 0x974559882702ae 0x11e428788ee81d7 0x75c0e781cb0c72) (w 0x25dc0da415781d6 0xa640ea854511da 0xd6e0eb81cf0c72 0xa6407a886111c9)) (q (w 0x75c1098245015a 0xd6e0e7863906b6 0x104a1d5c8310e7d 0xd0c37388e50aaa) (w 0x3d40c98043020e 0x2b42a283df01ba 0x9840118897042a 0x282c0c1852500fe))))) (q (q (q (q (w 0x147c0ab835b04ba 0x1fe0ab871702ae 0x24720abc1251141 0x25dc08f854703ce) (w 0x1fc12e86af03b6 0x21b455a824702ae 0x76e44588cc82af 0x162c0b4880113e1)) (q (w 0x79e09a80f10b0a 0x854108809f0a3d 0x12e21adc25f1142 0x27a1f9c3df1482) (w 0x212204fc50f03f6 0x1bcc3b2876908d6 0xfcc2a241fb90c2 0x3d43ec851f09ea))) (q (q (w 0x1ed443081e906b6 0xfce430835b01ea 0x5a42ba802d0fc1 0xd402c82470aba) (w 0x5c52481e7015a 0xe4c4ad808d0556 0x16042fd80a90156 0x8742dc85bb1022)) (q (w 0x1b5438f869d0456 0xfc07a86f30eca 0x1fc02187d906b6 0x41c19e867a802f) (w 0x155444484690cd6 0xfcc01f8135002e 0xb603f804306b6 0x9740b180770c71)))) (q (q (q (w 0x1a0a046c1e50cd6 0x55c03f808d005a 0x92c214402d87e6 0x29242dd80b10c1e) (w 0x18c3598471043a 0x79c08288890456 0x1cd438d86cd0e62 0xb44cd8679149e)) (q (w 0x1f641ad803f01ea 0x5e00b807f0086 0x105a016c05903cd 0xb4015c0590056) (w 0x5c03d810701aa 0x1f641ad803f01ea 0x1bf200bc07f0086 0x299a016c03f10ae))) (q (q (w 0xa0c1c985fd057e 0xfc07a8017005a 0x1fc02187d906b6 0x1a5c046866e802f) (w 0x1a8c0f3806700b2 0xfc07a8157002e 0x5e03f835b07e6 0x1ef2016c2db12ad)) (q (w 0x9f448b407b8aaa 0x86c2dd85fb0726 0x2364e4895703d2 0x255c47684f50a49) (w 0x124426b84668163 0x2c428c8a0b044e 0x5640b1808d10c2 0x2c60ef825d0442)))))) (q (q (q (q (q (w 0x18d2113c4930e55 0x2b442a82450e52 0x1bba155c83111ca 0x18e404f824503f2) (w 0x1f641558a9f02ae 0x1022155c15710c2 0x6b417882130c42 0xaac11385470a86)) (q (w 0x2c431c809f005a 0x1fc00b80f50fb2 0xb608281570086 0x9720d6c3750c15) (w 0x18e401681e500ee 0x1fc02187d90162 0x19f2016c01702ae 0x19ba015c3910056))) (q (q (w 0xaa058c69b040e 0x1d0405885550dfa 0x41c01f80d508c2 0x5c228807f0086) (w 0x64c3ec802d01ea 0x564046402b813e 0x78423e825d0442 0x1fc021802b0c72)) (q (w 0xae3ec801702ae 0xfc43087470cf5 0xb403f802b01ea 0x1fc016810708c2) (w 0x1edc234852c8057 0x9f42c5812d08ce 0xa2420d88af1492 0x253448f8084805b)))) (q (q (q (w 0x21605684670586 0x9840e08593007d 0x44c0cd8406811b 0x234096808508be) (w 0x1f64430802d0186 0x88400b88310086 0x1dc429816902ba 0x1fc4598491015a)) (q (w 0x220444b804904c2 0x228410a85450e12 0x15ca00bc02b04be 0x1d32015c09d09ea) (w 0x12601f86991502 0x18e203bc1a30d31 0x97c130888102ba 0x1dc430883d1292))) (q (q (w 0xac123408582d2 0x5a445a8a6d0486 0xae52a8173107e 0x3d402c81db00ed) (w 0x1aaa046c22b010a 0x147442b409d8a9a 0x23404e801703ce 0x1dc04280f500b2)) (q (w 0x9740f2819e811b 0x162c400821b0442 0x91c0f480ad01da 0x1dc04680f50486) (w 0xae0b480850056 0x68c12f80f50091 0x7940e080170422 0x7840ee894914a2))))) (q (q (q (q (w 0x205409a88570a3a 0x1260e081e90056 0x2182006c44f0019 0x1b3c1df40498092) (w 0x94203bc21103fe 0x58c2708935080a 0x19c527822d1062 0x1dc28d804310b6)) (q (w 0x98407a81e90346 0x12412e82110442 0x19b2024c94910c2 0x3c203bc6b10442) (w 0x68c4ab40858ce2 0x64c28d8042811b 0x9ec2888544813b 0x207425e84bb14a2))) (q (q (w 0x138421b8140813f 0x294423d828f0546 0x236c2a384bd013e 0x122c21881928163) (w 0x151c528849d0546 0x200a0abc1e103ba 0x11a424e84590c22 0x186c0ab84e109be)) (q (w 0x6bc2d185a502ea 0xac0588857026a 0x2c6527894914aa 0x1b740c984310795) (w 0x4d40d785a302ea 0x16452a802b10ae 0xc20abc9490e9a 0x88423381670536)))) (q (q (q (w 0x28fc0f1885b025a 0x10c00b865703e6 0xe7426a809f0a3a 0xac0c984370a8e) (w 0x2c412881570676 0x252440e874d00b2 0x9440ab8519149e 0x1d3402c881d0162)) (q (w 0x151a018ca4f1292 0x7944ed40b1813e 0x1020abc0311292 0x250407a858500aa) (w 0x59442b813504c6 0x55c52880e502c6 0x19ac554833f097a 0x2524015803103ca))) (q (q (w 0x14d44fa4031949e 0x18ec02c861f0e9a 0x3960f981350b82 0x3d408286e700ed) (w 0x794273834304ba 0x2a0448d88cc80ef 0x1dc3a68a3f00b2 0x39442b851d0086)) (q (w 0x68c4ab865703e6 0x293c52a80490056 0x2524272892914a2 0xa3c0a084e080ef) (w 0xfec414825108f6 0x55e28d801681cb 0x17f42d585bd0351 0x4d4231834912b6)))))))) (q (q (q (q (q (q (q (w 0x215c02187d90a1e 0xbbc28c851b14a2 0x64c4a480490056 0xdfc3cf407780ee) (w 0x14fc12e846302c6 0x118a0b3c1e10246 0x137c128838706fe 0x48c28d851902ce)) (q (w 0x7841a7416783c2 0x1f643e48a588337 0x215c28e80e50086 0x255c11086570576) (w 0x29540cd849d04ba 0x64c0f08123023e 0xc403b8167086e 0x68c0248949149e))) (q (q (w 0x1de272882a8063 0x97407a82211035 0x215c09a81e104c2 0xe3a072c031101a) (w 0xbf20b3c3490fb2 0x146c021889d0cd2 0x16942d4861b0bd6 0xc40158067035e)) (q (w 0x215a0cdc13503c2 0x12320cdc19b0a32 0x238c48b41a985aa 0xe0454283da83b7) (w 0xfec2f68545057e 0xbfc13e8341061a 0x122a0f3c1e10246 0x4d421881af0a82)))) (q (q (q (w 0xb1c0f38a5883ff 0x76c19081a9058a 0x7fc42b847d1562 0x12740cd819300ce) (w 0xc401581e101ca 0x27a072c94914aa 0x9641880251052 0x195c11081f31135)) (q (w 0x1474096801704ba 0xadc0ff8857122e 0x6a41638a59004a 0x2954018802b0642) (w 0xbf20cdc94901ca 0x146442b81350ffe 0x66c0c9851b0086 0xc40158321073a))) (q (q (w 0x4b454c86568337 0x215c28e8467002e 0x20040c9843703fe 0x6ac52885a50a1e) (w 0x150c1a781c103ba 0x296401282b70336 0xac19081a9058e 0x25240728a550062)) (q (w 0xb1c52c8025057a 0xc401583210352 0x964a480e514aa 0x2944287816709f9) (w 0x10c44e846909c6 0x16942fc861b0a36 0x4d40ff81af0326 0x124015843910ae))))) (q (q (q (q (w 0x25240728a550062 0x100c0424167804a 0x147452c85191196 0x5d42b7848d058e) (w 0x7040d585a30b52 0x9cc23d84e10a92 0xc417f802b04e2 0x59c012894914aa)) (q (w 0xf7c1a983c2810b 0x137c28e809f0086 0x16ac30181ab0382 0xb1c246862d0c56) (w 0x296441480b0813f 0x2954018802b013e 0x112c04280e51292 0x59c06c802502ce))) (q (q (w 0xf7c46883c2804b 0x296416381930a8e 0x295421d82d30dce 0x195a042c1dd14a2) (w 0x150c27f89570b8e 0x68c04288570862 0x168c41c8a550092 0x64c01581c10356)) (q (w 0x12740ee8a5105a6 0x3940188067004a 0x255c32b40859292 0x150c27f84ed03e6) (w 0x2141908771090a 0x168c45582d30326 0x7040ee81ab14a2 0x2954024802b0346)))) (q (q (q (w 0x3940338025093a 0x2942015c9490062 0x139449485430aee 0xb4c1c18a508093) (w 0x127401580490326 0x25240728067004a 0x208411c40258062 0x29740e389b28057)) (q (w 0x1eba018c1af0356 0x143c4fc404991a6 0x960128860810b 0x13e204fc0fd1501) (w 0x2c624a8497058a 0x37a072c51d002d 0x7943a681c1013e 0xbc424c816902f2))) (q (q (w 0x20c4499838704f6 0x252443084b10a8e 0x17a4481409f804a 0x70432286430b56) (w 0x293c033843b0642 0xe1c04f847b0a26 0x77452882d30a8e 0x24cc258883102f2)) (q (w 0x21844a48025140a 0x7cc072865681bf 0x64c49984ff09da 0x5e40ee8a5105a6) (w 0x25242588a051062 0x37e06f8861004a 0x19c06f842f0161 0x10ec2898321149e)))))) (q (q (q (q (q (w 0x2944169809f08f6 0x24cc0e081dd070e 0x2814418854702f2 0x218401289490962) (w 0xf3c1e38a58813f 0x168c1228839015a 0x7843f0800d030e 0x24cc1ef81c103ba)) (q (w 0x68c418854702f2 0x5a404f88570962 0x21843fd82c50dae 0x294a006c0251292) (w 0x112432f817905a6 0x2524258809f001a 0xd3a006c02510c2 0x3401f886103ae))) (q (q (w 0x195c3e48192804b 0x10c00b87d9122a 0x11c2c48a4e813f 0xfc0eb808700aa) (w 0x25a2023ca55001a 0x14c52480470102 0xcc1228833015a 0x64c024806d0cae)) (q (w 0x296404f851b020e 0x9ec414840706fe 0x3d4110896d02f2 0x26c425d81d704c2) (w 0x12f45288837042a 0xf7c430800d007e 0x177432b4033804a 0x1b1c16380dd048a)))) (q (q (q (w 0x295413080f514b2 0x26c40eb896d02f2 0xf7c430800d007e 0x138419d8a4f103e) (w 0x9840198a4b08f6 0x9425e8a5103ae 0x1514430800d007e 0x12f45288837042a)) (q (w 0x2184006803f004a 0xfc0c680448067 0x9c1cf4045801a 0xfc0eb8145003e) (w 0x275c3614047801a 0x122c31682bf008e 0x2b41b682fb0862 0x55c12285450326))) (q (q (w 0x29d40b4804500fe 0x26c410a803310ae 0x98407a883714a2 0x75c4b6817914aa) (w 0x12f424e800d007e 0xbda019c861004a 0x2bc1cf829f062a 0x239c12280050132)) (q (w 0x1fc41b82fb12ee 0x984270808102ae 0x116006803f03ae 0x27741228a61020d) (w 0x145c27682f703d2 0x21cc022854509fe 0x215c218848b0c4e 0x28940c980230102))))) (q (q (q (q (w 0x5640ab84e102d2 0x4842b3816310d2 0x2954012849d0066 0x20dc4b6826102f2) (w 0x3401f886103ae 0x8e02d832c801b 0x8f42e2856f01d9 0x360068948804b)) (q (w 0x2a7a019c221106d 0x3454e4045801a 0x126006854a808f 0x1b610f80538b7a) (w 0x1f9a040c2291211 0x4240f14087801a 0x107204cc10b021a 0x340c781f3034e))) (q (q (w 0x1d144388a40813f 0x1832057c00d0772 0x8ac05785c31422 0x130c0338a070d2e) (w 0x2c637c80f5020a 0x64a06ec3630325 0x139421b40df8fe2 0x486272820081fb)) (q (w 0x14aa0abc00d0851 0x342964159801a 0x59e006852682c7 0x64a0c3c00d0a51) (w 0x34268418d86ce 0x66e00684cc831f 0x14e20d3c00d099d 0x3421541a9801a)))) (q (q (q (w 0x76e0068426838f 0x134a0eec4e50a3d 0x3442f41e3801a 0x7fe3cb819283cf) (w 0x2292100c4e50cbd 0x345204207801a 0x89e00688f08423 0x1042116c00d11e5)) (q (w 0x342ff423d801a 0x9c6006860884a3 0x199a139c00d0f89 0x34332428f801a) (w 0xa8e0068354853f 0x2392155c00d0cc5 0x13941b642b7801a 0xb0e00687d08577))) (q (q (w 0x64a169c4f70325 0x13944be41fd83fa 0xb6e272878085ab 0x1bfa177c00d0b25) (w 0x3437e42f1801a 0xc36006865c85ef 0x16fa18ac4e511b9 0x34256432d801a)) (q (w 0xcf627287e28677 0x24a21a0c4fb0325 0x34216434389ca 0xd6e272858e86ab) (w 0x1fa21b1c00d0fa5 0x2940c94367801a 0xdb600685a6814b 0x231a1baca5f0325))))))) (q (q (q (q (q (q (w 0x34548437f801a 0xb8627282e08703 0x15ca1c3c4e51415 0x3402e438f89ca) (w 0xe4600683a680bb 0xa721cec00d0fd9 0x341b4429d801a 0xce6272833886d3)) (q (w 0x175a1d3c00d0f39 0x3454443bf801a 0xf2e00684ee8787 0x1932171c2e30325) (w 0x343d643db89ca 0xfee0068a8c87e7 0x12e2202c00d0e89 0x3445e4407801a))) (q (q (w 0x104600688a68813 0x64a209c00d0c49 0x11e40c9441792ce 0x107600688d88837) (w 0x13aa213c00d1091 0x241c0c9442989ca 0x10b6006890e8857 0x10de00684e50e85)) (q (w 0x121a21dc00d0dc9 0x340a84449801a 0xd46006835082a3 0x2a9a227c00d0a45) (w 0x342574459801a 0x118e00684c888c3 0x149223cc00d0a05 0x3ac0c9447b89ca)))) (q (q (q (w 0x36006802c81d7 0x2c2016c0850325 0x47c43f408589ca 0x64e507876c8163) (w 0xb4e1698a69048d 0x89a14cc9d50531 0x10c44e3447d83e6 0x1cd439b84858546)) (q (w 0xda44cf848a890f 0x1d421b4c2a30c52 0xb0c38844918752 0x11ac4b044958e26) (w 0x126602a8892892f 0x12b638989f50e21 0x7ba257c1f307f5 0x3ca15dc39f0576))) (q (q (w 0x17e414744b180ca 0xfa25dc64f0973 0x85c27644bd9226 0x131e30e82a2842f) (w 0x5ec53a44c988ae 0xf7c20944cd823e 0x133e15189a10ada 0x3e4048101001d)) (q (w 0xf0a268c3a90521 0x1474379409f813e 0x1a02269c5bd043a 0x40e3b186a10206) (w 0x135635b80fb0ea1 0x135e219820f09d9 0xaaa26fc1690909 0x21cc14744e18a02))))) (q (q (q (q (w 0x13964a7872e89c7 0x1a82273caa1010d 0x101435044eb875e 0xeb4112814c89df) (w 0x10fc2fb87bb074a 0x1edc23587210db2 0xa8c2b6829f105a 0xa420a6c28f0d6a)) (q (w 0xe02275c4eb146a 0x127c24240b5816a 0x17d4106808089eb 0x107c1d887bb0c46) (w 0xa7c2fb87b7105a 0x1c8436c82db051e 0x49c09188310dd6 0x112c3bc83330252))) (q (q (w 0x113a040c7630642 0x14cc4e1848d0322 0x10b40ba882d0ada 0xa8c0a684d10422) (w 0x263c3ba849f053e 0x23f430082c50eaa 0x2040f786d1141a 0x1b6421f82750b9a)) (q (w 0x48c41886eb0e42 0xca43998129024e 0x1d8c190844b0ef2 0xb6c50684ee8103) (w 0x2040a6c0d90a3a 0x4a409381231062 0x26941dc86a08103 0x1a82040c0810ec6)))) (q (q (q (w 0x20c40a641918c7a 0x53609481270246 0x2044b681e50205 0x20427587788103) (w 0x49c0a685cd0da2 0x642040c1290246 0x7bc16d828f0f6e 0x48c41887630102)) (q (w 0xfa040c129024e 0x29fc34241038c92 0x19fc2c681c68247 0x4a6040827a824f) (w 0x16da0a6c08107f9 0x20432341918102 0x9d604088c0841b 0x44213dc0810fe5))) (q (q (w 0x2044cc41118102 0xff60408a2e85b7 0x28da1bac08106e9 0x204005443f8102) (w 0xab604082ac8017 0xd5a225c0810b0d 0x20440c43578102 0xe8604083a0889f)) (q (w 0x5e2275c0810a09 0xa6444840818102 0x14743d44179805a 0x1f5402187bb0533) (w 0x1d92277c7c30a02 0x1da40e084a901b2 0x1db453284ef04c2 0x101c3db863702f2)))))) (q (q (q (q (q (w 0x1da434e828f04e6 0x12c4d141798442 0x574130404b82f2 0x704254404b8096) (w 0x2754025825e82bb 0x1ae43fc87508097 0x4b452480b3017e 0x24ac4d182150caa)) (q (w 0x8840eb80f50e1a 0x5e61c1804b106e 0x5e403fc51d00fd 0x8540e9876c842b) (w 0x10c174839c83a7 0x1954234812d084e 0x8543b682211096 0x21b40e9883703ae))) (q (q (w 0x67423f41d3906e 0x24ac0bc87df14ea 0x5e60e9883703ae 0x137a058c0b108fd) (w 0x3ac1a78827093a 0x1d940bc84cd0162 0x1d9c0eb883703a6 0x3ae23d80ea82f3)) (q (w 0x44203839b056d 0x209c0b48a69091a 0x13fc284850103fa 0xa7c3db81750f76) (w 0x3ac3b68a65051e 0x5e43b480f50e3e 0x8843b2822f0ece 0x964266804b04b2)))) (q (q (q (w 0x3ae12e80118096 0x18dc3b28a650951 0x1eea0e9c76904e6 0x13fc2cf8497042e) (w 0x21cc0e988ed005a 0x268c14787b70c36 0x254407581c1039e 0x1d9c0bc87690022)) (q (w 0xf0415b40118eca 0x7b408c825307ee 0x1b5417385d50436 0x200407a87610e3e) (w 0x5a41c3402d851e 0xddc23b802d091a 0x6643ea81870566 0xa3c3db85010766))) (q (q (w 0x8843b4829f02ea 0x1db4025876704ba 0x4406c817914ca 0x139c13e8140805b) (w 0x257401a8057069a 0x3f428e8043115e 0xc84157833101b2 0x103c33f856908d2)) (q (w 0xb40e081d5034e 0x21c139856f0c6e 0x12c07a87610daa 0x1db400887670ed2) (w 0x21d2016c17914ca 0x3ae397867f00b6 0x46008807f0059 0xb64456812d10ed))))) (q (q (q (q (w 0x1a7444f872f041a 0x1d4402a86b9020a 0x15bc40080ad0166 0xa3c15b836703ce) (w 0x4438680f5010e 0x210c1ae40118096 0xe4427383710122 0xadc01a80650506)) (q (w 0x23a4055402d83ce 0x261a025c2eb0152 0x1fe04385fb0a3a 0x138c134826b117d) (w 0x9a413284e68123 0x2440a0c1ef0e3a 0x192422e8a3282f3 0x8040bc87050306))) (q (q (w 0x1c120bcc07f0282 0x116418340918122 0x192426c80210e36 0xc84100826704ca) (w 0x126c056823e8043 0x2420c8c2d70322 0x1fc0a081790042 0x4d4263845a8043)) (q (w 0x99401080918dda 0x8603f872304d6 0x11a424e81d709b9 0x186c31484550912) (w 0x99c132828f0546 0x1c8c010872504d6 0x1fc391809100fe 0x2402010c26b04ca)))) (q (q (q (w 0x9ac132828f0c36 0x1fc39180210e4e 0x18405e80ee8043 0xb5c17c89ce80ff) (w 0xe140a240919232 0x20ec09041418b22 0x5e616b81fe828b 0x5f20e9c3b90421)) (q (w 0x1f744ad417d823e 0xf8c1f088fe83fb 0x9c402141ff8042 0x59a10ac27d052e) (w 0x85e2388455054e 0x1b6a11fc46b02c5 0x94e084810f127a 0x107c20a82a706a1))) (q (q (w 0x209407642598042 0x255435342658436 0x1b0405680870ade 0x3fc3b440c5818a) (w 0x1d2c06286a7077e 0x99e0f78a1f0ed2 0x9a613883031349 0x8b635381e90459)) (q (w 0x87c10781370ac5 0x1fba135c0210436 0x11f4133405d80ba 0x99e353822b0e2a) (w 0x99c062822d0489 0x8b6218878a818b 0xf0a133c13510ed 0xabc0ff4297912a))))))))) (q (q (q (q (q (q (q (q (w 0x58c0ab87b30416 0x1e8c3db860b02b2 0x3b411e82650b16 0x5b6010816c82b3) (w 0x2159c0210abd 0x842b140018042 0xbe6010856485d3 0x181212ac02104a9)) (q (w 0x8413743038042 0xcc601085d484df 0x176a1aec021105d 0x842ac43718042) (w 0xe16010855c8707 0xe5a1b0c02106c1 0x840bb43978042 0xe6e01089bc82ef))) (q (q (w 0xfb201bc021006d 0x841ff439d8042 0xfb6010882087c3 0x23821fbc02113a1) (w 0x8412543ff8042 0x30601080c08497 0x16c21acc02106b1 0x8419d440f8042)) (q (w 0xede01083b68677 0x57a1bdc02106f5 0x84034415f8042 0x1026010840880d3) (w 0x118a20fc0210859 0x840a844278042 0xae010802a82a3 0xe2220ac0210829)))) (q (q (q (w 0x8423043898042 0xb6010802c885b 0x89a010c0210095 0x1cc2ec404b83d2) (w 0x1156262868a80e7 0x28fa16cc2d90419 0xb6402382d900d6 0xb661a4851480d7)) (q (w 0x11403580c90511 0x272c50e406b80d6 0xf4c035811700d6 0xf4e2ab87928193) (w 0xd7206ec0dd07ad 0x86c10381f50706 0x5de0ca8176840f 0x6820cac4c712c1))) (q (q (w 0x1014113808709d2 0xbac3ee41a18456 0x9a40f34405854a 0x8e401d823a84d3) (w 0x4c1f1837a88b3 0x2a40ab807b0562 0x16ec2c0860f0156 0x233410d8265006a)) (q (w 0x2f4010437b81fe 0x1fd40ab807b0026 0x15bc30780ab01da 0x942009c0ff0b02) (w 0x7dc05e83e309d2 0x15ec2d7838304de 0x22c1be80a30af2 0x2ac05482b5002a))))) (q (q (q (q (w 0x103a045c20b01fe 0x641f182af040e 0x1fd40ab807b017a 0x160c3d1861301da) (w 0x874105808b0afa 0x19442dd863d02c6 0xee407f837b0026 0x22e1c185608027)) (q (w 0x2f634e81d50f95 0x1f6a0fbc1010d0d 0x12120a6c349029a 0x10841c0415182a2) (w 0x21a103c0e90c9e 0x992105c28311ea 0xdf60f982518456 0xc8c18582e71341))) (q (q (w 0x10521f1c0870bd6 0xc2c00d82a70706 0x1fc05c83c1060e 0xc1e1f283b28173) (w 0xc2e0f9890d044d 0x250c4cb81df08a5 0xf0651f80ff1406 0xf965018941147d)) (q (w 0x27c01f81d508a5 0x1a6c05f81ef147e 0x1aaa210c0ff084a 0xe2431b85ab005e) (w 0x285c35382730092 0xf94110842114d6 0x280c0f783c10406 0xbe07f868f147e)))) (q (q (q (w 0xc340b5817107d9 0x5c602485710476 0x25d4386830b03dd 0x3d451f801103aa) (w 0x1bcc036423b805e 0x8ac269804880db 0x8ec017803f0d3a 0x8ee1c285de805f)) (q (w 0x82636282090d81 0x13b21c4c3f50765 0x4621e0c8b713d2 0x17438643e58736) (w 0x6dc01f405d8ece 0xfd6038803e836f 0x14f20ecc1d9007d 0x69c08c8423032e))) (q (q (w 0x26c1b083310336 0x14c40cd41198a0e 0x59c08c83330ba2 0x18dc3258229044a) (w 0xa7c1398363105a 0x3fc35241198752 0x66e28483e482cf 0x89615985e3059d)) (q (w 0x8a61ae85cf0515 0xe5a167c3b90d49 0x288410f435d80ca 0x1240f385bd00aa) (w 0x1a1419a89a486c3 0x59c0eb81d50f16 0x2694334836287cb 0xa44210c78b06c7)))))) (q (q (q (q (q (w 0x8ac0b3878307ca 0xa4628e82cf0d4a 0xdf6056837d0e25 0x138427f85450f1d) (w 0x32155c6a50556 0xf5c056837d0196 0x8ac0b382ab0692 0x36407e82910e92)) (q (w 0x53a006c6a5059e 0x341ef8157035a 0x8ac167816701b2 0x3635282910e92) (w 0x1e0c1f284d10841 0x59c1488749001a 0x36352822b059e 0x1a940b3822b06c5))) (q (q (w 0xcd43c581d70f16 0xf9c35f89130d0a 0x1d640b38211134a 0x562006c2cf001a) (w 0x4c1bd80bf03e6 0x8ac0b387730dbe 0xc0a0a7c6a50772 0xde415782eb0a66)) (q (w 0x182c31e816302ae 0x162c3d180250f6e 0x99452480ed07fe 0x961dc822b047a) (w 0x15f20acc3450d49 0x15e405180a904e6 0x59c36f806307ee 0xee4115800d007e)))) (q (q (q (w 0x820d6c0b70d4a 0x87403d8157002a 0x15fc400860b0156 0xee4115858b0f46) (w 0x142428381ac802b 0x54078878f02b2 0xfc0a780250176 0x1a9436f8773001a)) (q (w 0x25c071402182ce 0x84515840304f2 0x2b405d80150246 0x59c3b986df004a) (w 0x1d6435f800d007e 0x30200ac6a5029e 0x18c2c0856f0112 0x86c46685bb006a))) (q (q (w 0x1c4c49781e904a2 0xfc0b386df002a 0x1a941dc822b001a 0x560a787590d7e) (w 0x28c113808f0619 0x66c299857b02d6 0xde40aa830304de 0x18f40b182b105d6)) (q (w 0x2a4055807b02ae 0x8ac2be860b0c96 0x1b7c1dd82730772 0x3401f81670ee6) (w 0x3600a82030d4a 0x58c15a847d03fd 0x2ac3d981570c7a 0x9cc2be860b0c96))))) (q (q (q (q (w 0x59c3b9800d0eb2 0x80c35283b90456 0x4c3ac400d802a 0x1a9411587730dbe) (w 0x54025892e802b 0x1a94115800d0e26 0x2bc3c7400d8d7e 0x341dc81670fae)) (q (w 0x6c161400d8d4a 0xf414e40158032 0x2acc01f40218076 0xee0bd803e804b) (w 0xfa025c4030d71 0xbac0fe4089836a 0x17ec152801b006a 0x9c415b81e70422))) (q (q (w 0x1d4c21b8751010e 0x1012047c4bb0da6 0x8444d287310d9a 0x79c01a801b04d2) (w 0x21c2fd895b056e 0xe442fd872f0726 0x9a43b24097810e 0x1cba04bc0970e6a)) (q (w 0x12ec32040a38722 0x2ae0e5817c8153 0x166a057c90b007d 0x1d42071c13905d2) (w 0x73426641238f72 0x1cd42ab8784829f 0x42c08481ae82ab 0x5661d4833a82af)))) (q (q (q (w 0x25a0b1c46b0231 0xbe430c40978752 0xe94114417b886a 0x12ec07982a70036) (w 0x12415f8aa509ce 0x21c30183c905ce 0x1ca0bec38106a6 0xfc40e3407380ea)) (q (w 0xa04184419b8646 0xba41cd8065064e 0xb1427884330c2e 0xf7c1eb83d90692) (w 0xca44d041ad8906 0x6d6383870d0e2a 0x102c1b883b10811 0x15416c41c78336))) (q (q (w 0xff418d83d504fa 0x9dc16883370802 0xadc05683be8397 0x79c1ae82b6839b) (w 0x7fe11b821e83fb 0x10c114c3a90399 0x94606e8042847b 0xcaa132c369090d)) (q (w 0xed412a405b80b6 0x6d42ab86370762 0x1c1c194870f04e6 0x287c3a741b58e2a) (w 0x223413a827d0086 0x1cc2ec84f31132 0x95616b806b018a 0x251c2fe85710321))))))) (q (q (q (q (q (q (w 0x314039825509e6 0x5bc253848a80e7 0xca405c8536818b 0x64651586b88173) (w 0xc3c172803d0449 0x11140d4422585fa 0xeb41a541a9888e 0x82c03280610722)) (q (w 0x9560178aad0792 0xfa412a83bd09cd 0x2ab414180870c06 0x644234255805e) (w 0xeb41c680f30696 0xbc1c88aac84d3 0x2ab419282c904d2 0x15bc1398637005e))) (q (q (w 0xa3c30d846b0f36 0x21c30183c706fe 0x24c17c831284d3 0x3cc258839500c2) (w 0xa52030c5fb0ade 0x8942f985e70bf2 0xa0c07480b7072e 0xfe2049c02f155a)) (q (w 0x1a52112c60707c6 0x22ec383426f876e 0x19603280f084eb 0xa1c224807f0705) (w 0xd444d0856f04b2 0x9d43898087134a 0x1c3c36587110e0e 0x96647c83d880ff)))) (q (q (q (w 0x186c129802d0e21 0xddc1124253851e 0x1b7c4e986e8844b 0x38a085c10b021e) (w 0x22a2071c14b0212 0xe142cc813905ee 0x2a6408480190296 0xadc4008035016e)) (q (w 0x7cc113828f03ce 0x1a544a581a08273 0x114428e80430272 0x1ec3d98a468273) (w 0x269c489867c80f7 0x4401f414b8f5e 0x1d7c0fe81c684eb 0x182c1b386d30ea6))) (q (q (w 0x7cc203427784e6 0x4e406c42798e1a 0x2dc071821e8273 0x2692071c1f31322) (w 0x1a52140c1e70932 0x854140428790ee 0x8541d48042842b 0x36413c851d0272)) (q (w 0xa7417c88de8273 0xa7c0ba81731546 0x8ac3e3863c84f3 0x8ae34d875f0a02) (w 0x1763f7816700b9 0x4e4140c0f50615 0xa44535870c8523 0xd4c24841398272))))) (q (q (q (q (w 0x75451f429189ce 0xaae07a8263054b 0xa144ad82e70fb9 0x17ec138884104fe) (w 0xf2a01ec03d010e 0x186426b427f89fe 0x2dc1cb816b05d2 0xcb41e684590472)) (q (w 0x15c4147887303e6 0xa1609981090092 0xa1404f80e907dd 0x1242d580f510a2) (w 0x2a640f982270442 0x1d9a04fc28f1002 0x142c10d416782ce 0x4cc1f6802b07ee))) (q (q (w 0x21bc35d81490386 0x2cc05d80990356 0x16ac147880101d2 0xae0b980490ae2) (w 0x96c1f682210435 0x7040e281c30266 0x153c02e886f0ea6 0x3d407480bf0176)) (q (w 0x1242d5828f1002 0x4e406c405d82ce 0x100c01589848273 0x4cc13c82c507b2) (w 0x3a405d80b710de 0xae02485ab015a 0x8720a4c8fb044d 0x6f4096821b91f6)))) (q (q (q (w 0x360068766850b 0x4d43b7842d0f11 0x20040f9821f0212 0x100c2a342af851e) (w 0x1a0c02784be8563 0x1af43d084030562 0x2cc4d98135101e 0x7cc257821f015a)) (q (w 0x16ac147880102e6 0x13e09c82af0092 0x1af43d081050d05 0x87c05989b3026a) (w 0x5cc02781f3095e 0x16ac1478801001a 0x892027c1390092 0x7f40aa853700ce))) (q (q (w 0x1bcc4d981351336 0x12bc10f80b30212 0x9cc305804f03e6 0xabc297828f1002) (w 0x13e1dd8139001a 0x27e04f81351531 0x24140aac885043d 0x15c404f804f03e6)) (q (w 0x4e414780491002 0x109c3c4404f801a 0x6a43bf41fd8ede 0x70c10f823307da) (w 0x7f44098135038a 0x1da20d4c0bb0216 0x196400681a90452 0x16ac147880104e6)))))) (q (q (q (q (q (w 0x257403188af0092 0x6a601f80870ade 0x100c15889ad07b1 0x7140e183ec844b) (w 0x4d410f87a5038b 0x89435e86bb1026 0x2b405d80630352 0x5cc457895d11ae)) (q (w 0x13c0f78043001a 0x2004043856f007e 0x5d402485ab051e 0x1e120d4c139053e) (w 0xdb404c81fd83fa 0x70410d423382e6 0x7f410dc813026a 0x8cc07483fb021a))) (q (q (w 0x1242d5828f1002 0xdb401541fd81ea 0xb2a015c17301d2 0x177c13c829504da) (w 0xe1410d85f10bc6 0x4340f880010566 0xf0c1fd806300be 0x3d40fe802b154a)) (q (w 0x17ec40085ab0352 0x21c14780490ade 0x4e41dd81ef0086 0x601f804f001a) (w 0x712015c8af0139 0xdb43a9821f00c6 0x2ec2a78813026a 0x20040b987c1017e)))) (q (q (q (w 0xac02485ab051e 0x3409c80870ade 0x6a6000803f009e 0x3ec4a284a304ad) (w 0x172c3b287850256 0x14bc1f0821b0c2e 0x7c440085ab02ea 0x7f41e1810d03d6)) (q (w 0x10741478049053e 0x6a407a805d07f6 0x4e401f804f0002 0x5bc2424001801a) (w 0x10c4276820f0946 0x87c00c82e901c6 0x68c08581e71322 0x2ec14788731002))) (q (q (w 0x7cc1ad81f3016e 0x6609c828f10e6 0x7bc02182290021 0x66000800d0032) (w 0x14dc11a81430919 0x17941ce863f1342 0x5d413986590c16 0x13e24f8753053e)) (q (w 0xe5c0f380570295 0x1b4c24f846d009e 0x643e0854f0e32 0x4400680bf0176) (w 0x15bc13986370002 0x6615b8139010e 0x1f3c25f886d0825 0xac448983d905e6))))) (q (q (q (q (w 0x18dc3c2885d0806 0x13e056813904e6 0xb14247816f04d5 0xd2451583dd0d5a) (w 0x7cc21884f109da 0x5d414788731002 0x7bc11e405d853e 0x2dc05d805d01c7)) (q (w 0x13e02780ad0166 0x104c27f82210f75 0xcd411183df0a8a 0x153c35889130cfa) (w 0x182c05f804f0f82 0x4e4139864b0c6e 0x440068019056e 0x88426840198002))) (q (q (w 0x1a9c0178aad0556 0x64008859701fe 0x14da000c1390002 0x96416b8735035a) (w 0x2ec056820103e6 0x1e1436d876f016e 0x21c2f582730c16 0x663c4828f10e6)) (q (w 0x13e2a2834904fd 0x7cc00c84031456 0x1f0442e80ad01c6 0x409c87650272) (w 0x11e429981928033 0xfcc2b483df134a 0x7cc0b482391226 0x2cc10480490ae2)))) (q (q (q (w 0x96416b80ab0dee 0x409c8201015a 0xfca02ec0bf0456 0x8f40bc80dd07be) (w 0xed41d8801c81bb 0xe5c30c841f086a 0x1b4c147861b04ee 0x11ac04d80bf0ea6)) (q (w 0x211a00ec2730c6e 0x186c09b81e70036 0x57c20f401b851e 0x26c00d8397003a) (w 0x1c64369875308d6 0x2b424180dd0a9e 0x9cc31b8019017e 0x133a00ec00100ba))) (q (q (w 0xd5c0de81d50ad2 0x87c02a8221025a 0xa3c40081e71322 0x16a02ec1f3015a) (w 0x244c1ec856b058a 0x1cc20182b10e72 0x17ac241805d0f4a 0x80400e80ad010e)) (q (w 0x16e0f980010272 0xcd426782211321 0x153c35889130cfa 0xa3c40080bf00b6) (w 0x1d4c0ac405b803a 0x7bc02180dd0a9e 0x400e852f00b6 0x7600c80bf015a)))))))) (q (q (q (q (q (q (w 0x158411081310ce9 0x194127825b07ee 0x93411c81d5020a 0xb5c0b480eb0e5e) (w 0x1db412c86f7058a 0x1da436a8761015a 0x16e0f980b30d72 0x16c025804f0321)) (q (w 0x2b4055820103e6 0x21c2f5856f0166 0x1242b8828f1002 0x1541ab872e8097) (w 0x10c4ae802d009f 0x21c2b7804b03de 0x4e400e86d50246 0x6405f80ad0002))) (q (q (w 0xbdc5384019856e 0xfc00083a1003b 0x80400c828f1002 0x552016c1f30272) (w 0xa3c400803f017e 0xb415b81f30272 0x7143f0402d8032 0x1cc439c804b846e)) (q (w 0x18c1ab801d0e6a 0x2ec0f382f700aa 0x16ac1478801015a 0x21c2b7802b0092) (w 0x87c031804a80b7 0x153c442875303ce 0x200405f80bb0f82 0x4e402485ab051e)))) (q (q (q (w 0x176087817a8097 0xb402d804b0055 0x21c2b7803f0002 0x52200cc1390032) (w 0x7cc07f80f5017a 0xfc029809e805b 0x1faa016c02d0097 0x1e1439a83a9007a)) (q (w 0x1a5a01ec76f0db6 0x17ac0178aad144e 0xe4439c405b810e 0x2ab401e805b143e) (w 0xbc04385eb01fe 0x634007403d81d2 0xd5c2f7807500e2 0x2b401e800f80d6))) (q (q (w 0x2ab44f084d0807b 0x27fc3598739005e 0x17ec07d85970ca6 0x16e0178aad010e) (w 0x9f4068814d09cd 0xd5c27988990ab6 0x15402d807385ae 0xbc556803d0786)) (q (w 0x409c8019005a 0x26e09c8596807b 0x27e09a81ff06d9 0x200401f80e90136) (w 0x26e00c803d051e 0x26d402e846b08ad 0x200414b87351336 0x15bc552828f0c36))))) (q (q (q (q (w 0xf0c02f8063010e 0x26c1e1805500e6 0x120c016803d007e 0xbc55681390002) (w 0xa0c521402d8032 0xf60178aad0126 0x2b401e800f0e5d 0x3e36a83bb0906)) (q (w 0x18433f81d50291 0x17ac36a82830046 0x17840f14023810e 0x22642ad8321004e) (w 0x8c39782d7128e 0x1e9c00783c300aa 0x1d941dd8aad01ea 0xa3c30d82730c6e))) (q (q (w 0x3a404f400f805e 0x17433988988047 0x154031805f0986 0x1bcc0f880230786) (w 0xa04007803f00da 0x1da414788010c36 0x4241802d0eca 0x62007c0190272)) (q (w 0x2fc38140278502 0xa12016c019001e 0x2ab201ec28f1002 0xf2030c02f02c6) (w 0xf0c02a80f5054a 0xfb40cb803680e7 0x13240a9844302e2 0x26d408681eb00ba)))) (q (q (q (w 0x165c09a821f043a 0xfc01bc06300be 0x9c01683c300e6 0x124400861b0b56) (w 0x4e40008483051e 0x1f40f1402d8032 0x7040ea87a70cfe 0x9cc31b80f5007a)) (q (w 0x54c1f6403d80aa 0x874177805d02d6 0x18c02f81c503e2 0xf401f806d0de6) (w 0x9c1e188010c36 0x1d943b48123051e 0x120c007802d0ec2 0x600c81390002))) (q (q (w 0x3e09680330439 0x20040f38055037a 0x400cc1d7051e 0xb643c8484804f) (w 0x200402a800f0819 0x10f2007c28f03ce 0x1e22019c33f00e2 0x1dbc42e842d044a)) (q (w 0x87c0848885026a 0x12bc0f980ad017e 0x5d4147880102e6 0x27b201ec139053e) (w 0xf4043856f01c6 0x38c4264071807e 0xf4043856f14ce 0x2aa424e843a80e7)))))) (q (q (q (q (q (w 0x7940b98073067e 0x15bc01e80710056 0x34013803f010e 0x25ac10f40278002) (w 0xae147880103ce 0xf600081d703e6 0xd5c19084911349 0x10c02a8097087a)) (q (w 0x9c01e81ef03ce 0x2b409c800103ae 0x221201ec2b7017e 0xfc00e821f0742) (w 0x80405f828f1002 0xf401382b703e6 0x14d422b401d8272 0x1f0442688850cfa))) (q (q (w 0xd5c27283be80e3 0x79c02a804305ee 0x18c02c805d00e2 0x4e414781e70c36) (w 0x7bc05682f70906 0xfc05f80bb016e 0x4013803d003a 0x75c015401d856e)) (q (w 0x9c036803e804f 0x400e81f30272 0x2aa449d84c0804f 0x19fc11081c10396) (w 0x1bcc10e8813044a 0x5d4261805902e6 0xfc02188010b56 0xa3c024829f03ce)))) (q (q (q (w 0x4006801103de 0x2cc35c81390eca 0x7405680270246 0x19fc02a8464807b) (w 0x1cbc01983570bde 0x1a743ec80430722 0x4e43b281d703de 0xbdc02781e680bb)) (q (w 0x48c01e805d007e 0x9c00e8001015a 0x75c0a4401d856e 0x740f9804b01ea) (w 0x3d44ea40278002 0x72409580c4807b 0xe5c3c485ad0c32 0x4bc099822507ee))) (q (q (w 0x6ac437885d0f82 0x2b407480230132 0x16ac147880102e6 0x4e414f81750092) (w 0x1cd4162838a8097 0x17c10d82790d06 0x2a940f8805500c6 0x16ac02583fb0786)) (q (w 0xa3c024856f1002 0x3401e803f010e 0x4e407a8001098a 0xf6013801d0202) (w 0xcc3ec83910d2d 0x2ab40eb8597147e 0x8c2cb404b805e 0x12c01f828f1002))))) (q (q (q (w 0x74000813901fe 0x186c2d58036809f 0xa3c02483c31002 0x12c01f804f006f) (w 0x3fc013803d0906 0x9e00e80010272 0xfc40085ab0435 0x34008828f0092)) (q (w 0x172008c76501ea 0x8a01ec13903ba 0x48c01e803f00a6 0x1d940178001015a) (w 0x4e400e80270022 0x1f9401980a28047 0x2ab40eb804b1352 0xda01ec765005e))) (w 0xf401f806d03e6 0x9c00884830046 0x60008139003a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523771),(1,1035941726299480203),(3,810742502202146832),(5,8043622688235273388188),(6,1917034),(7,132502896386080),(9,247617327665770370719444860953),(10,517972787932028935),(11,16980295867),(12,16174669856),(13,62129319444487),(15,96768768532615),(16,58830448975883),(18,12550774830),(20,1585329197751664657),(21,96768767705120),(22,72844274403668141605183530),(23,1761313),(24,91282754853966965561966606),(25,1085481321462358161),(29,102815948431406),(31,1425454),(32,586846450401634976841080094856),(33,1753174),(34,1269792),(35,1171488),(36,432),(38,8634058125027579355278),(40,76171182131347187381174413),(41,311),(45,1080990368231333921),(48,37783101291043563778621473),(50,157235464634375),(52,193132550029904561722414415878),(53,14698537099),(55,968388282986668167),(59,139104060080243),(61,871582331249792817666055667744),(63,4868357730335621983838402091892768),(64,139104396075184),(66,927830041642262543),(67,428),(68,129205166882862),(69,247603725516224686323537100806),(70,1053945129088679983),(71,8043744249685446680608),(72,76171182131347190535807111),(78,933974),(82,842269348122902642),(83,8671010166567827783815),(84,103371644061222677013790807),(87,1058470170803527726),(88,76171219020333935068840108),(90,517964540790104093),(92,3925385819705789055910756245440643864077795355),(96,222846737750257574251306500102),(100,8670960626971927199878),(105,981887534513750159),(107,14020088509196813967387),(108,1892466),(111,842271545871089778),(113,120404174446624),(114,16980435131),(118,19193397274),(119,157232310468622),(120,19193397262),(121,19193348110),(126,15705333875),(129,1062978719843835950),(136,98967926202510),(137,94018043199622),(138,98416089710726),(139,124804368777350),(140,309519165813122362625442988065),(141,9298240006262598221958),(142,99515601338502),(144,98968060182643),(147,106394770266964405961097232),(148,14228750536),(156,1892538),(160,8671005645373866885254),(162,1139531664017473651),(167,1085493966584275117),(168,20605366676720917908702815054700265506),(171,166029410197518),(172,307043588298061411508531421216),(173,128104447197230),(174,1657421977235587175),(179,15704342561),(182,264949393471234821048244518918),(186,3416427),(187,32945368614000418885812230),(190,34760380900121621876301850),(195,206715971502136),(196,1040445325121503367),(197,1053937981860438154),(199,1657386792527724592),(201,16912449625),(202,517972787999858726),(204,563013182924087356),(205,12987070831176561827872),(207,9664143376),(208,63227824889881),(210,3288653839),(211,1657386792527921200),(218,4868288392392212360469327200600096),(219,792727004046802990),(220,96768433111086),(223,7637758287067730985106),(227,123323420671525002857275424),(230,986341650614378528),(233,53332488224793),(236,132503030603822),(237,1585320401323098192),(238,15436791923),(243,262158),(247,1761394),(251,1080943082923106337),(253,1080990360849276975),(256,15436898419),(259,103367400765086945106993167),(260,1135039057962623004),(261,463918595677175822),(262,986402131404865678),(264,53332488683552),(266,1040445319886340128),(267,13873563895874768879689),(273,12987016787981905428497),(275,458802),(276,120403033514016),(278,8855491060922825105507),(280,123616982111678016830898210),(285,1472695771055865862),(286,120410885333024),(287,1693415589211209784),(293,15052993577442286829597),(296,990912324880449622),(297,569508637328150027316519976992),(298,2535556246331128585964474056581146),(306,579425459663894030720105799722),(307,170431214903321),(308,2535581006038866917208175570853914),(311,123317296239900890797539386),(312,5906292806),(313,413),(314,15704260654),(317,98967926202503),(323,170436785029158),(324,1277985),(325,12027736546106405347334),(327,420),(328,981847946658766918),(332,14429241433),(334,58830449360938),(335,416),(336,4746653365566915461945481910894726),(337,424),(342,12080996512),(347,262170),(348,9298244509316563935374),(349,8154433776309922652310),(351,3547423),(352,132505715417264),(353,517972787932479526),(358,262473514573395310948597170186),(361,842269347921576050),(362,1135039055345377392),(365,98967590625448),(367,71032730812578761746538634),(368,579422134970316159343226077299),(369,8338874180054748971122),(374,15200626076826045120544),(375,26391433527334),(376,56628070440974),(378,1058448728716075162),(380,1841990940500246534),(381,132505983983792),(387,563013182588461147),(394,102816418185331),(408,1824012830304206920),(412,76473413370052224239362163),(414,9298240003511738368056),(416,623994324019964650324212531314),(417,139104395567219),(419,72543482209186732198461582),(422,2332724718724998253256490438705158),(423,139104396083376),(426,106394770266998495117058080),(427,1058466322848104590),(428,34760307099634525471522845),(429,916151800253308249208303517746),(431,1507377),(432,8633913992243289931808),(434,12081037480),(437,130304208887976),(438,56628003291150),(440,1837523629186318408),(442,842269348861263986),(448,517964540790104090),(449,1751918947952836614),(451,102816753729651),(452,563013182588461085),(455,134702188085363),(457,188022394642502),(460,120409073991837),(465,563003285104230429),(467,1585320401323089952),(469,626470203065373612714256285838),(473,68727195140188),(480,4126059831139285923338622190640939315199574050),(481,213006),(482,12765664863547799822362),(488,124807925784691),(489,76171181631376704605380640),(493,5111761502069724527677946787676208),(501,9298212941231439978587),(505,1080977166776893472),(506,113809185431598),(515,786482),(517,1585320400450560032),(519,34456525915544701768908806),(520,7464550728467797728579036809797680),(522,14315123814493904920648),(523,102816485163122),(524,14020088509751603503133),(525,102816485294194),(532,1666451723256750181),(533,71031291772857637833588850),(537,194620672491619),(540,15705358563),(542,8892267506061763010702),(543,132503232192683),(548,6107168787),(549,1085466478256726191),(550,12987070831177165439005),(551,9298217485518434066574),(554,911200039874400410935493402672),(569,196819494387753),(573,9335133493862879035507),(575,76171219020333934464827560),(576,131957033337000),(578,517973337956999210),(584,119852807954519),(586,70730646787462470421659686),(587,13208386732862775025702),(592,102815948423283),(596,1657386792527913008),(598,886435798775119739300476305455),(601,1085496717980688557),(603,4612194978516896579613),(604,343),(605,63228026224727),(606,10537279534),(609,113256140496911),(615,9334881225757386473504),(618,119857237147681),(621,16174686254),(629,12013887648),(634,4612203994514123972650),(667,12987016787981905813536),(669,12550750355),(683,508960090113040416),(692,131955220938833),(695,3514655),(715,15435874337),(720,986406529451647123),(729,139102986379445),(730,98416425255046),(734,3547447),(740,14020088509202183315548),(742,1035926881885814886),(757,3514703),(765,3514711),(768,563003285842886688),(769,3514715),(775,3514721),(778,76171219020333936612565192),(781,3449191),(782,3481959),(788,3481963),(807,1540294300586934359),(809,1540287703919812687),(813,8634112156672665083962),(821,132506722099345),(824,10470162465),(838,9298240006267967332527),(855,16174743725),(881,157240564908046),(883,1139543211574362293),(889,126450280030247),(890,70730204160208885702017159),(892,113259361722383),(893,106390084321065885076029457),(926,9298140911124588765262),(972,1022419930287661190),(979,126451421356128),(981,1693485409072185441),(984,783720353071489158),(991,129205166907531),(993,13872514556610761654297),(1004,1753177),(1008,1360143715536330794),(1010,729175),(1019,3800421137437027467281),(1022,932341891634372743),(1024,3449143),(1027,124806650757288),(1029,594245071879327059109264850984),(1032,3481903),(1041,792729753094414482),(1043,102816149790890),(1051,16174743727),(1054,16174653600),(1063,76171182126839191988600874),(1064,12349341745),(1073,120410080764051),(1074,138553096110173),(1077,1040445877024571527),(1081,3449203),(1085,8634058125027579117706),(1086,129207784136843),(1088,102816753819818),(1089,8634062630277010899082),(1090,1035947767102824487),(1091,1666400589322010674),(1099,102816753819802),(1105,1135026963334570077),(1108,13825065017),(1110,8633913992245169733770),(1112,1612398074985766950),(1113,1053939631262097546),(1121,990912328639144083),(1122,14630486106),(1124,85768417255452),(1127,119853277724761),(1142,1139544862251368620),(1148,9298240006267967611082),(1152,1612350795918622790),(1160,86447051188181290870636570),(1163,1053969871657287846),(1165,466993),(1169,138548935098401),(1170,792729753027223687),(1171,856730677555863171585989828686),(1175,120409074057373),(1183,6493907013966452818001),(1190,131957033410728),(1193,1135033558256984169),(1197,188022394642514),(1200,13208386729564038815782),(1201,76171181775491893016797263),(1207,16174546990),(1212,130302598029450),(1213,896344759624742151614636867626),(1215,981896331747737756),(1217,990912328102273181),(1218,131951865233441),(1221,120410617364555),(1222,8080516174183870578843),(1225,8375664084311025746090),(1232,53332488618016),(1234,53332220182560),(1237,20805214246),(1239,1085495067438088337),(1240,132503299317935),(1241,1080990361922691111),(1244,11745362065),(1259,157239759601690),(1262,932341891634348167),(1265,1396143375430017039),(1266,138552827412569),(1267,76170370064718250629636177),(1271,4868055632764935815341953088061480),(1274,13208386729564038815791),(1275,85771571437601),(1276,1139544862251368629),(1277,1080963428250927248),(1278,927843781712404495),(1287,138546787393625),(1288,9298086840441269624910),(1289,101166882201745),(1291,16174522513),(1292,1135039612953878697),(1295,131955757547609),(1297,96768432914478),(1300,76171182131347190535807123),(1302,203417369329699),(1308,8670987648018593210524),(1309,113255671062606),(1311,1179681),(1326,1035907082286850064),(1329,1085463728806281351),(1330,1135039063197065312),(1332,842269349062525062),(1333,102261091418145),(1337,96768164479022),(1342,157235464634385),(1353,12765664862997775466522),(1354,132503030800430),(1355,93469629595694),(1357,1058448727910498350),(1362,157235464757274),(1364,1085497266461343889),(1365,132506923262127),(1366,14362001441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546101 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa7424481f502ed 0xf641a482c509e2 0x14dc38583df07ae 0x182c386870700fe) (w 0x5d4147887304e6 0x5432d8715053e 0x4388871303ce 0xaa412540118272)) (q (w 0x30424a89610446 0x7d4096806905f2 0xeec0358361115a 0x9cc30586cb0e1e) (w 0x840d1828f0c36 0x79c00a80550cb6 0x7617f87110e26 0xa411183b50829))) (q (q (w 0x1124011c0690706 0x4417f801d0e16 0x196c01081e7002a 0x1c3438886cb0e1e) (w 0x4e4139860b0e26 0x2b40d180010e2a 0x1c2c12982508023 0x155c29b80b907be)) (q (w 0x182c365870f0e0e 0x21c2f5856f04e6 0x1c3200ec0ad0e2a 0x1a2010c00101c6) (w 0x9cc30586fb0036 0x7bc0ac8042804f 0x843858449004e 0x79c01a801d05fe)))) (q (q (q (w 0x1c44365870f0022 0x438a81390e1a 0x542008c2b70346 0x7b40b6402189ea) (w 0x79c10f806303ea 0x84013c28f1002 0x1c3c256849508de 0xa3c30d87130d96)) (q (w 0x8609c8711026a 0x17c01bc205081d 0x79c10f821d00c6 0x4d4010803d856e) (w 0x20043888011007e 0x438a8139051e 0x46000870d14d6 0x200438881350079))) (q (q (w 0x8609c8001051e 0x15c01bc0370439 0x3c0de8677025a 0x79c0158055006a) (w 0x8401f81d7056e 0x3e000828f1002 0x19ac33b40218022 0x12b44fe805908d2)) (q (w 0xb44b0403d8272 0x6f40dd812d02d2 0x15401e803f03ae 0x1c4c388802103ce) (w 0x4e4000828f0c36 0x43868a6b0022 0x18c01b821e8023 0x8a010c035026a))))) (q (q (q (q (w 0x1c2c22480210036 0x15401a82ff06ae 0xadc0f380ad003a 0x9cc147860b1002) (w 0x1c44365870f0e2a 0x44000870d0272 0x43868a6b001e 0x6e0e381b4801f)) (q (w 0xbe4176826f0051 0x1c3c09b81a500d2 0x1c3409c87110d96 0xa1c0d1860b0002) (w 0xa3c40082730e2a 0x1c2c22482ff006a 0xadc056801106ae 0x7600081e700aa))) (q (q (w 0x7401f8135050d 0x414788010e22 0xbe400d401d8272 0x19dc0ea802b03ea) (w 0x27f453e8065007e 0x79c01a801d0e0e 0x1c44365870f056e 0x3c00884830e1a)) (q (w 0x21c2b782730c16 0x1c3453581390002 0x4600c800f8002 0xcfc23488b10639) (w 0x27f402c86770cd6 0x154008803f026a 0x1c44147861b03ce 0x29ac00780010272)))) (q (q (q (w 0x3c2000c0010e1a 0xafc2de80ed0042 0x22a451d823e801f 0xfa008c7390e6a) (w 0xbc0ee4019906e 0x760cf821c8037 0x1e22010c9b9007d 0x4d452e89b30df6)) (q (w 0xea403d83d28047 0x283a014c3a70e7a 0xa72015c9a50746 0x21cc27883491316) (w 0xa643ec402d851e 0xde1d781a0806b 0xf6133846b0d4d 0xfa025c1d5007d))) (q (q (w 0x1d401f404f8306 0x17609f803e80af 0x1ec2032c13b007d 0x68c0c540698346) (w 0x1c60c0803e80db 0x1e2039c1cf007d 0x6cc01f40758346 0x1ee09e803e80f3)) (q (w 0xfa03ec1d1007d 0x9ec01f407f8362 0x25e413803e8127 0xfa04cc823007d) (w 0x44401f409b85be 0x7e00f803e813f 0xfa051c993007d 0x26c401f40ab931a)))))) (q (q (q (q (q (w 0x2de0d189fa8167 0xfa052c0a5007d 0x28e401f40b986ea 0x2f617a803e8177) (w 0xfa05fcaab007d 0x68c45940c18672 0x346531803e818b 0xfa06ec189007d)) (q (w 0x1ff401f40e38756 0x3ae0df803e81d3 0xfa076c44b007d 0x10ac01f4101924a) (w 0xe001803e8213 0xfa085c68d007d 0x277401f410d889e 0x44621e803e821f))) (q (q (w 0xfa091ca69007d 0xb4c01f412b829e 0x4c60a0803e825f 0x2ab2019c033007d) (w 0x1104276403f805e 0x23e40644133888e 0xca048c2d70122 0x8b43c2403383b2)) (q (w 0x4de150887a8193 0x2a209cc4a71015 0x2054c0870bf6 0x704055413b845e) (w 0x1ce439a84a9048e 0x126c16b8103093a 0x91a081c001009e 0x82c01f80010dc6)))) (q (q (q (w 0x126c162813100aa 0x4c6000804f0402 0x91c1e781450485 0x126c0858131000a) (w 0x41008103009e 0x3ec1c384ce8263 0x1e143b286bd0652 0x18dc15f81030262)) (q (w 0x42c1cc82730092 0x40e000804f0402 0x4c600081ef002d 0x42405e82dd0681) (w 0x1cc0dc80ab00ca 0x13c012841b100e 0x40c09880010216 0x133c488873880cb))) (q (q (w 0x12c03f80e30ad2 0x91412e80ad00f2 0x9d401d80c108f6 0x1fe0008017005e) (w 0x90c29d838f11d9 0x1fe000807f0942 0x1fa05ec30501e1 0x19403fc049057e)) (q (w 0xf7c16289828183 0x1e2424f83b3091a 0x7a41ad802d0862 0xa8c31480cb125e) (w 0xb6000828f10e6 0xc7c2d080570225 0xa7448082c504fa 0x5a4151861d0862))))) (q (q (q (q (w 0xe22071c00100e2 0x8f40718789093e 0x129c10b89ee81c7 0x113423981ed094a) (w 0x3241ad848505aa 0x82407187850f26 0x182c0068275005a 0xa8c30e82730c96)) (q (w 0x6c0b4828f10e6 0xa7405e89008037 0x12415f843112f6 0x2f615186290c3a) (w 0x38e3c484b70e69 0xc0407840bd817a 0x1e4c06483a3053a 0x12415f80bd0e72))) (q (q (w 0xb410480fb017b 0x6c0b4800d04ea 0x1d9453284848037 0xfd40e08454805b) (w 0x125c0968a970372 0x10641cc820881e3 0x3c43c4849f0a02 0xb543d541038002)) (q (w 0x196432586370206 0x40e151861d04e6 0x6da084c3990001 0x104409681c1008e) (w 0x9cc31b846b092e 0x38e07182a30c3a 0x7b420c83b10271 0x66c205844d08e6)))) (q (q (q (w 0x1e4c064835b05aa 0x182c07187390f0a 0xa8c30e82730cb2 0x82407d828f10e6) (w 0x3413a81030212 0x6e03280c10036 0x1d9a060c2470001 0x7e4000402d805a)) (q (w 0x40e0bf800081c7 0x209cc1850001 0x37c000404f809e 0x33e067800081bf) (w 0x2066c0cd0001 0x90400040cb8196 0x31e0638000827b 0x2061c0c30001))) (q (q (w 0x924000413f8486 0x50e12280008283 0x201dc03b0001 0x225c000407180e2) (w 0x5263df8000828b 0x20a5c8c30001 0x25c000414d8a76 0x26e04d8000812f)) (q (w 0x20a7ca9b0001 0x25fc00041539102 0x566431800082ab 0x2051c0a30001) (w 0x29400040ab8156 0x57e3cc8000814b 0x205cc0b90001 0xe1c000400b8016))))))) (q (q (q (q (q (q (w 0x5ae18a800082c7 0x205dc0bb0001 0x2fc00040898112 0x2360468000817f) (w 0x2012c0250001 0x12cc00040af815e 0x5c6171800082df 0x2069c0d30001)) (q (w 0xc0004173882e 0x42e08580008007 0x2086c10d0001 0x5c0004177925e) (w 0x48e0918000802f 0x2095c12b0001 0x394000412f825e 0x4e09d80128003))) (q (q (w 0x3a2007c13b001d 0x2940b980b90126 0x1f408040a58196 0x10c114827480fb) (w 0x396032801b03de 0x27da080c02f002d 0x3d4052813b8042 0x19413a80e50036)) (q (w 0xd243f2895a8037 0x4ea052c0711106 0xfc07a80a50196 0x6c03284b904ea) (w 0x1aec030401b81ca 0x261449186bd0d5a 0x9d400b810901f6 0x394032801b005e)))) (q (q (q (w 0x19654a80e88037 0x29602183a912b5 0x16ca072c4db08fd 0x6400f82c10576) (w 0x44c373829309b6 0x6c0ee8071019a 0x3464eb80d0803f 0x6c095801f05b6)) (q (w 0x3340898049057e 0x34200fc0ad00e2 0x7c0728049057e 0x334089801b0256) (w 0x50c02780ad00e2 0x9d425c80a4803f 0x7c0f781710692 0x7e022804f0872))) (q (q (w 0xe7c18b83110221 0x220c07681dd05f6 0x28407181590296 0x1c400d81230b6a) (w 0x286027801f027a 0x28400280b30241 0x19fa050c01f0036 0x2943b2872f0fee)) (q (w 0x7bc1a480430972 0x2e403e80651106 0x7c09e80a101be 0x7e00d804f00e2) (w 0x6c06084db0155 0x3d44b7401f803e 0x6e00d801f00cb 0x7e02b86f5021d))))) (q (q (q (q (w 0x64a03ec08900fd 0x279a03fc03509ea 0x269410882211426 0x842044c07f067a) (w 0xb404488a300fe 0x7a41ad8169001a 0x42c14788730286 0x12c1ed407f8402)) (q (w 0x50c0f4807f0382 0x42c0b4802d0036 0xc1a03fc07d0402 0x2263ab8789093e) (w 0x9f443d807904b5 0xea419e83930442 0x17ec03f80f5007e 0xb4038801b010e))) (q (q (w 0x80403e810b02d2 0x82425e835480ff 0x42c139860b017a 0xea405440a18402) (w 0xb400680a1007e 0x5a403f82010216 0x22203ec01b00fa 0x1f4060407f81e2)) (q (w 0x4ba044c13100fb 0x5cc16d8073003e 0x13c01d80030036 0x272050c0c100fa) (w 0x9cc305807d0052 0x1f6050801b0112 0xfc2cb86530021 0x21c32585fb00fa)))) (q (q (q (w 0x213a03ec0a104e6 0x30404ec169009e 0x6c04480a100fa 0x132044c04500fb) (w 0x9c4079827d00aa 0x12415f83a9009e 0x6c04480ad007e 0x15c37a404d80fa)) (q (w 0x4fc0a680df01d6 0x12c03f81f68143 0xa8c13086370c3a 0x5c085800d04e6) (w 0x1fe01780f50402 0x15c1fa815f0ce1 0x296098810b021a 0x1fc052801b0141))) (q (q (w 0x6c001804d0112 0x21f404d404d80fa 0x13402d808880ff 0x4dc0ae801e809b) (w 0x18dc02a810d14ca 0xbc08082730786 0x1f405680030112 0x6c02687650ed2)) (q (w 0x154096814e8007 0xafc30e80ef08ae 0x1fc21780490546 0x1e9c3b280ad04ea) (w 0x954134401f8ed2 0x1cbc00f81010eda 0x1d8436a87510006 0x2b402687690eca)))))) (q (q (q (q (q (w 0x50a001c01b00fa 0x2fc001401f83d2 0x1d5c00986a2809b 0x121406a86db0ede) (w 0x88424e8169020e 0x3412e834f012e 0x136c13a896f0262 0xcc001804d0036)) (q (w 0x2c400c40138006 0x66001812b09b6 0x992009c04d0026 0xd3c04b849d02d2) (w 0x4c00d8003001a 0x4c400184db009a 0x1d62001c04d0032 0x4e3ab875f09ea))) (q (q (w 0x1d6a00cc14504b9 0x8433840138026 0x288a00dc0cb01ea 0x5a406040218096) (w 0x2a4c16383ea8067 0xa441c9404d8702 0x16e04385fb0086 0x1ec039804714e5)) (q (w 0x56c240404785b6 0x15c18e8467057a 0x245a02bc05d0536 0x48c14d886b129a) (w 0x1e4039809f01c6 0x87c110812d04ba 0x7a402485bd044e 0x17602780030286)))) (q (q (q (w 0x21c307802904e9 0x1c428e804305c2 0x13c02e80030002 0xa407180468053) (w 0x36400181430076 0x3d427540298006 0xa606081430052 0x286416d80b30285)) (q (w 0xec01480030002 0x117c18e4029809e 0xa601480c08077 0x40014047808a) (w 0x3ec027827480bb 0x48c061805d0412 0x13c07e800300ae 0x3fc103869a809f))) (q (q (w 0x6c1e1809d007e 0x13c04385fb0002 0xa40568003008e 0x6c03280468037) (w 0x2ba00dc00301b2 0xb5c06680cf022e 0x31c08e816a809f 0xf4418f40578186)) (q (w 0x534069815501d6 0x13c02b80bb027e 0x9d2027c00301ba 0x13c02b820901f6) (w 0x6c00180dd00ba 0x97a027c029008e 0x4012810b0146 0x11c00d80f50006))))) (q (q (q (q (w 0x24c0a9825e804b 0x15e06180570132 0xf0c33e80550041 0x2b449380f9009a) (w 0x21c301803f005e 0x2ac02586708043 0x6c02b82090042 0x11c027800101ea)) (q (w 0x25bc0018029004a 0xc06c804701ea 0x23241f388ce8007 0x61a00dc9a1134a) (w 0x70c26583710462 0x26cc1b7832f0666 0x55c0d581af0252 0xc6c18c8055051a))) (q (q (w 0x974110801b0642 0xbc08281df080e 0x9cc3258147002e 0x21cc09982a31022) (w 0xd1a010c003051e 0x5a4001802100d2 0x860ac8005002e 0x97400d8161127d)) (q (w 0x4140ef840712f2 0xc200dc017005e 0x9615188110df2 0x56401080750036) (w 0x6740368493096a 0x5a4001807706d6 0x7a40908009000a 0x50a002c14309d6)))) (q (q (q (w 0x414156401b8242 0x231434783588043 0x824432828903a6 0x7a409984070042) (w 0x28a414788730286 0x8c10f40298402 0x3d41ef8407118a 0x21c30780e101ce)) (q (w 0x50c0f4828f1002 0x221401186f28063 0xbbc48d82188047 0x183c01886710046) (w 0x7a41478801010e 0x1440a180950286 0x8040818a290052 0x47c1b2402382d2))) (q (q (w 0x2401180c500da 0x6e00280030036 0xfcc01589631421 0x1d94261836c8047) (w 0x8e10480230053 0x82401180fb0051 0x5a401080248047 0x5a401180028043)) (q (w 0xc002801b0042 0x254c4fa40058182 0x1b200dc7890f1e 0x10fc09080810012) (w 0xc06081430686 0x5940204009800a 0x26bc19f8aa90016 0xd5c00e800b942e)))))))) (q (q (q (q (q (q (w 0x87200ec28f1002 0x70400e80671152 0xdb43f0805500b2 0xa3c40082a31022) (w 0x5bc0198003026a 0x1a0c1ab800a803b 0x15403380590e6a 0x79c2e681e10006)) (q (w 0x14100816f003a 0x11cc01381508017 0x1dfc3c784310586 0x4d4151861d0dd2) (w 0x10c400f84ec803b 0x14041478873001a 0xc6a00ec003003a 0x1a0c15c833f0c2a))) (q (q (w 0x15403380590e6a 0x76001801d03ce 0x5425380390115 0x561b68485053a) (w 0x24002800b0039 0xc8419f81268013 0x5b400a400b863a 0x3d442882f0802b)) (q (w 0x784003401d8442 0x164357826303ca 0x4d410e8221003a 0xc147880101ea) (w 0x1a8c11087c2800f 0x1e242e681e104c6 0x192c0038017107a 0xbc07a800504e6)))) (q (q (q (w 0x212002c009007e 0x97c0d5808300de 0x5c12e81c1016e 0xd7c3f0400782d2) (w 0xcc2004c2a31022 0x185c23a837305d6 0x10cc0c781a70766 0xf0427681c30956)) (q (w 0x9cc31b8501110e 0xa3c43981331002 0x2436d87850f12 0x38c08a80070406) (w 0x50c0b4813903d2 0x204400280c1028a 0x1e24180030546 0x494046821313f1))) (q (q (w 0x7627a800c8013 0x740b489ab0281 0x2004151861d0036 0x6e09a8009051e) (w 0x11cc0fa80630029 0x3243c5835b03ce 0x6c37087770f26 0x21cc151861d0406)) (q (w 0xb200ac009051e 0xb141ec8013060e 0x127c1518629091a 0x1e243c185c907be) (w 0xcc13986590f0a 0xc0038009002a 0x4d41774007800a 0x4e0e080188013))))) (q (q (q (q (w 0x16434181e50031 0xc003800503ce 0x4c0198008800f 0x1e0018005000e) (w 0x1c07a814504bd 0x1e0228005800a 0xdc34b40018002 0x19c003851d0086)) (q (w 0x1aaa004c1e70006 0x4e28e8043006e 0x11241458a2d0475 0x16c24882a7071a) (w 0x10c1478873011e 0x2b41ab851d002b 0x15417f8451056e 0x240f3806300be))) (q (q (w 0x123200cc0070006 0x50c16281e913c6 0x16f402a8003041a 0x5414f81750092) (w 0x17c17f8451093e 0xadc00680ad00c6 0x4c0f380190a3a 0xc00380010012)) (q (w 0x1da450f8214801b 0x1c004851d001a 0x1d7c4f2864e801b 0xcfc01d866a8027) (w 0x54114867e802b 0x10c0f3805500b2 0xc00380090a3a 0x9f40054015801a)))) (q (q (q (w 0x16c305805500b2 0x5428e827303ce 0x240008003001a 0x33408d4001800e) (w 0x2003c06b06ae 0x13ac08440098202 0x3607a800b82ee 0x1aac06b8aa50d2d)) (q (w 0x24006820901ee 0x21c139856f0cb2 0x302004c0030002 0x2b4006c14309d6) (w 0x5f4396401581ea 0x21cc2148015154a 0x24043828f0ade 0x1144000803f005e))) (q (q (w 0x285c51f40098006 0x2400080158512 0x192c03380108013 0xc01f82730786) (w 0x40048005015a 0x1a004c001002a 0x36c2e44007814e 0x15400381670332)) (q (w 0x9cc32c80d70786 0x5c4c282091246 0x2c0048001005e 0x1d92003c00101ea) (w 0x82407d86f3092e 0x186c017801702ce 0x2440658985051e 0x5c0038201000a)))))) (q (q (q (q (w 0x24000802f0006 0x219405a8208800f 0x32005c03f09aa 0xfc41a6401181ea) (w 0x4644ad81db08ea 0x1b4c3ad87510922 0xc7c19082c51526 0x15402f806310d6)) (q (w 0x2b406183c30236 0x180c00181490022 0x21c2fd80130c1e 0xa3c4398429002e) (w 0x312008c02f007e 0x97c0068163018e 0x16c13e801104c2 0x5c005800901ea))) (q (q (w 0xc0008007005e 0x1d6c03087508017 0x652006c6d30eae 0xb343b287a70de6) (w 0x287c153837707d2 0x12ec1e28a93040e 0x17ec02d8013001a 0x21cc21480870c06)) (q (w 0x17c0178017051e 0x14056803f0786 0x400180070016 0x400a800905fe) (w 0x99a002c0d90003 0x4098400780a6 0x1d9430087568013 0x1d92005c789006a)))) (q (q (w 0x10c3ec800f039a 0xc024800103de 0x3c005400d800a 0x40018049001a) (w 0x462000c0050012 0x1a3c35586a7007a 0xa3c00388010d3e 0xc002859703f6)) (w 0x285c01f802f002e 0x8289147e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h11 h15 h27 h31 h55 h59 h60 h61 h76 h79 h94 h95 h96 h97 h112 h123 h124 h125 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546101 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1285 u91 91),Z2364,Z3735⟩,⟨Z388,Z1753,(R Z2699 u124 124),Z3911⟩,⟨(R u15 Z786 15),Z1962,(R u60 Z2966 60),Z4031⟩,⟨Z1063,(R u98 Z2151 98),Z3437,Z4152⟩⟩,⟨⟨(R u65 Z126 65),Z1394,Z2448,Z3794⟩,⟨(R u65 Z452 65),(R Z1796 u97 97),Z2756,(R Z3933 u76 76)⟩,⟨(R u82 Z907 82),Z2011,(R u60 Z3085 60),Z4088⟩,⟨(R u82 Z1121 82),Z2223,Z3536,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1490,(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z643,(R u98 Z1839 98),Z2804,Z3957⟩,⟨(R Z964 u91 91),Z2053,(R (R Z3224 u125 125) u128 128),(R Z4115 u112 112)⟩,⟨Z1182,Z2285,Z3593,Z1182⟩⟩,⟨⟨(R u15 Z315 15),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z2630,Z3880⟩,⟨(R Z718 u94 94),(R Z1901 u97 97),(R (R Z2910 u119 119) u128 128),Z4009⟩,⟨(R u82 Z1010 82),Z2094,Z3323,(R Z4133 u112 112)⟩,⟨(R u96 Z1226 96),Z2330,Z3661,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1296 18),(R Z2377 u112 112),Z3756⟩,⟨(R u1 Z411 1),Z1768,(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),Z1980,(R u60 Z2978 60),Z4054⟩,⟨Z1071,Z2166,Z3462,Z4157⟩⟩,⟨⟨Z139,(R u60 (R u27 Z1403 27) 60),Z2458,Z3806⟩,⟨(R Z588 u11 11),(R u34 Z1802 34),Z2767,(R Z3937 u76 76)⟩,⟨(R u82 Z914 82),Z2019,(R u60 (R Z3093 u59 59) 60),Z4097⟩,⟨(R (R Z1151 u31 31) u55 55),(R u60 Z2229 60),Z3542,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1498 u94 94) u125 125),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨Z653,Z1867,Z2872,Z3982⟩,⟨(R u18 Z971 18),Z2064,(R u63 Z3235 63),Z4119⟩,⟨(R Z1208 u32 32),(R Z2302 u61 61),Z3601,(R Z1208 u32 32)⟩⟩,⟨⟨Z323,(R u34 (R u1 Z1668 1) 34),Z2647,Z3884⟩,⟨(R u15 Z726 15),(R u34 Z1911 34),Z2922,Z4015⟩,⟨Z1023,(R Z2112 u97 97),Z3331,(R Z4137 u112 112)⟩,⟨Z1235,Z2337,Z3684,Z1235⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1316 82),(R u63 (R u15 Z2392 15) 63),Z3763⟩,⟨(R u1 Z424 1),Z1779,Z2733,(R Z3921 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1985,Z3010,Z4059⟩,⟨(R u18 Z1077 18),(R (R Z2193 u11 11) u59 59),Z3467,Z4162⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1452,Z2499,Z3813⟩,⟨(R u15 Z620 15),(R u34 Z1812 34),Z2781,Z3945⟩,⟨(R u27 Z926 27),Z2027,Z3194,Z4106⟩,⟨Z1156,(R u60 Z2235 60),Z3560,Z1156⟩⟩,⟨⟨(R Z296 u66 66),Z1510,Z2594,Z3863⟩,⟨(R Z665 u79 79),Z1880,(R Z2883 u55 55),Z3996⟩,⟨(R u18 Z983 18),Z2074,(R u63 Z3267 63),(R Z4124 u112 112)⟩,⟨Z1214,Z2320,Z3632,Z1214⟩⟩,⟨⟨Z336,(R u98 Z1735 98),(R u60 Z2655 60),Z3896⟩,⟨(R (R u15 (R Z749 u11 11) 15) u31 31),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z4023⟩,⟨Z1037,(R u34 Z2119 34),Z3339,Z4142⟩,⟨(R u27 Z1247 27),Z2343,Z3703,(R u27 Z1247 27)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R u27 Z1363 27) u31 31) u59 59),(R u63 Z2399 63),Z3774⟩,⟨(R u65 Z443 65),Z1790,(R (R Z2750 u119 119) u125 125),(R Z3929 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),Z4064⟩,⟨(R u18 Z1089 18),(R u123 Z2204 123),Z3500,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1469 u31 31) u61 61),(R Z2537 u97 97),Z3829⟩,⟨(R u15 Z631 15),(R u98 Z1828 98),Z2789,(R Z3952 u112 112)⟩,⟨Z940,Z2041,(R Z3199 u61 61),Z4110⟩,⟨(R (R Z1177 u95 95) u119 119),(R u60 Z2242 60),Z3577,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z308 15),(R u96 Z1649 96),(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨Z675,Z1893,Z2901,Z4002⟩,⟨(R u82 Z998 82),Z2083,Z3317,Z4128⟩,⟨Z1218,(R (R Z2326 u111 111) u125 125),Z3639,Z1218⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1742 98),Z2670,Z3906⟩,⟨(R u15 Z779 15),(R u98 Z1943 98),(R u123 Z2953 123),Z4027⟩,⟨Z1046,(R u34 Z2134 34),Z3412,Z4146⟩,⟨Z1267,Z2354,Z3719,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1288,Z2365,Z3739⟩,⟨Z399,Z1763,Z2700,Z3912⟩,⟨Z795,Z1965,(R u60 Z2968 60),Z4033⟩,⟨Z1064,(R u98 Z2154 98),Z3439,Z4153⟩⟩,⟨⟨(R u65 Z127 65),(R u27 Z1397 27),Z2450,Z3801⟩,⟨(R Z484 u2 2),Z1799,Z2757,(R Z3934 u76 76)⟩,⟨(R u82 Z909 82),Z2013,(R u60 Z3086 60),Z4091⟩,⟨Z1129,Z2224,Z3538,Z1129⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3839⟩,⟨Z650,(R u98 Z1841 98),Z2805,Z3958⟩,⟨(R Z965 u91 91),Z2056,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4116⟩,⟨Z1186,(R Z2297 u61 61),Z3594,Z1186⟩⟩,⟨⟨(R u15 Z317 15),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2636,Z3881⟩,⟨(R Z720 u94 94),(R Z1903 u97 97),(R Z2911 u128 128),Z4010⟩,⟨(R u82 Z1011 82),Z2102,Z3325,(R Z4134 u112 112)⟩,⟨Z1227,Z2331,Z3665,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1297 18),(R u63 Z2385 63),Z3758⟩,⟨(R u1 Z414 1),Z1769,(R (R Z2722 u55 55) u61 61),Z3917⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1982 u55 55),Z2990,Z4055⟩,⟨Z1072,Z2170,Z3463,Z4158⟩⟩,⟨⟨Z159,(R u60 (R u27 Z1404 27) 60),Z2459,Z3808⟩,⟨(R Z590 u11 11),(R u34 Z1803 34),Z2768,(R Z3939 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2020,(R u60 (R Z3094 u59 59) 60),Z4103⟩,⟨(R (R Z1153 u31 31) u55 55),Z2230,Z3543,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨Z654,Z1874,Z2878,Z3985⟩,⟨(R u18 Z972 18),Z2065,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4120⟩,⟨(R u96 Z1210 96),Z2307,Z3603,(R u96 Z1210 96)⟩⟩,⟨⟨Z330,(R u34 (R u1 Z1669 1) 34),(R u60 Z2652 60),Z3885⟩,⟨(R (R u15 (R Z745 u11 11) 15) u31 31),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z4016⟩,⟨Z1025,(R Z2114 u97 97),Z3333,(R Z4138 u112 112)⟩,⟨(R u27 Z1236 27),Z2339,Z3686,(R u27 Z1236 27)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1323 82),(R u63 Z2394 63),Z3764⟩,⟨(R u1 Z426 1),Z1781,Z2736,(R Z3922 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1988,(R Z3012 u124 124),Z4060⟩,⟨(R u18 Z1081 18),(R (R Z2195 u11 11) u59 59),Z3488,Z4164⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1453,Z2511,Z3817⟩,⟨(R u15 Z621 15),(R u34 Z1813 34),Z2783,Z3949⟩,⟨(R u27 Z934 27),Z2028,Z3196,Z4107⟩,⟨Z1158,Z2236,Z3572,Z1158⟩⟩,⟨⟨(R Z298 u66 66),Z1520,Z2597,Z3864⟩,⟨(R Z666 u79 79),Z1881,(R Z2884 u55 55),Z3997⟩,⟨(R u18 Z985 18),Z2076,(R u63 (R u60 Z3269 60) 63),Z4125⟩,⟨Z1215,(R (R Z2323 u111 111) u125 125),Z3633,Z1215⟩⟩,⟨⟨Z342,(R u98 Z1736 98),(R u60 Z2656 60),Z3899⟩,⟨(R (R u15 (R Z750 u11 11) 15) u31 31),(R u98 Z1937 98),(R u123 Z2940 123),Z4024⟩,⟨Z1038,(R u34 Z2122 34),Z3341,Z4143⟩,⟨(R u27 Z1248 27),Z2344,Z3706,(R u27 Z1248 27)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3787⟩,⟨(R u65 Z446 65),Z1791,(R (R Z2752 u119 119) u125 125),(R Z3930 u76 76)⟩,⟨(R u82 Z902 82),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),Z4079⟩,⟨(R u82 Z1103 82),(R u123 Z2210 123),Z3505,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1470 u31 31) u61 61),(R Z2538 u97 97),Z3830⟩,⟨(R u15 Z632 15),(R u98 Z1836 98),Z2793,Z3953⟩,⟨Z949,Z2043,(R Z3200 u61 61),Z4111⟩,⟨(R (R Z1179 u95 95) u119 119),Z2276,Z3578,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z309 15),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨Z687,Z1894,(R (R Z2906 u119 119) u128 128),Z4005⟩,⟨(R u82 Z1000 82),Z2086,Z3318,Z4129⟩,⟨(R u96 Z1222 96),(R Z2327 u125 125),Z3641,(R u96 Z1222 96)⟩⟩,⟨⟨Z353,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,Z3907⟩,⟨(R u15 Z781 15),(R u98 Z1948 98),Z2958,Z4028⟩,⟨Z1051,(R u34 Z2135 34),Z3417,Z4147⟩,⟨Z1268,Z2361,Z3722,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1290 18),Z2374,Z3745⟩,⟨Z401,Z1764,Z2706,Z3913⟩,⟨(R u96 Z817 96),Z1971,(R u60 Z2969 60),Z4051⟩,⟨Z1069,(R u98 Z2157 98),Z3445,Z4154⟩⟩,⟨⟨(R u65 Z128 65),(R u60 (R u27 Z1398 27) 60),Z2453,Z3803⟩,⟨Z492,(R u34 Z1800 34),Z2761,(R Z3935 u76 76)⟩,⟨(R u82 Z910 82),Z2014,(R u60 Z3091 60),Z4093⟩,⟨Z1135,(R u60 Z2226 60),Z3539,Z1135⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨Z651,Z1852,Z2859,Z3960⟩,⟨(R Z967 u91 91),(R Z2059 u112 112),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4117⟩,⟨Z1189,(R Z2299 u61 61),Z3595,Z1189⟩⟩,⟨⟨(R u15 Z318 15),(R u34 (R u1 Z1663 1) 34),(R u123 Z2640 123),Z3882⟩,⟨(R Z721 u94 94),(R u34 Z1906 34),Z2912,Z4011⟩,⟨(R u82 Z1012 82),Z2103,Z3327,(R Z4135 u112 112)⟩,⟨(R u96 Z1228 96),Z2332,Z3670,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1299 18),(R u63 Z2388 63),Z3760⟩,⟨(R u1 Z415 1),Z1777,(R (R Z2724 u55 55) u61 61),(R Z3918 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1983 u55 55),Z2997,(R Z4056 u112 112)⟩,⟨Z1074,Z2172,Z3464,Z4159⟩⟩,⟨⟨(R Z164 u2 2),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2460,Z3809⟩,⟨Z618,(R u34 Z1810 34),Z2778,Z3941⟩,⟨Z917,Z2021,(R u60 (R Z3096 u59 59) 60),Z4104⟩,⟨(R (R Z1154 u31 31) u55 55),(R u60 Z2231 60),Z3545,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1507,(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨Z663,Z1875,(R Z2880 u55 55),Z3993⟩,⟨(R u18 Z981 18),Z2067,(R u63 (R u60 Z3265 60) 63),Z4121⟩,⟨Z1212,Z2309,Z3613,Z1212⟩⟩,⟨⟨Z332,(R u34 Z1719 34),Z2653,Z3886⟩,⟨(R (R u15 (R Z747 u11 11) 15) u31 31),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z4020⟩,⟨Z1027,(R Z2115 u97 97),Z3335,(R Z4140 u112 112)⟩,⟨(R u27 Z1239 27),Z2341,Z3688,(R u27 Z1239 27)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1329 82),(R u63 Z2396 63),Z3765⟩,⟨(R u65 Z440 65),Z1782,(R (R Z2747 u119 119) u125 125),(R Z3924 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1991,(R Z3013 u124 124),Z4061⟩,⟨(R u18 Z1083 18),(R (R Z2196 u11 11) u59 59),Z3495,Z4166⟩⟩,⟨⟨(R u1 Z205 1),Z1455,Z2512,Z3823⟩,⟨(R u15 Z622 15),(R u34 Z1815 34),Z2787,Z3950⟩,⟨(R u27 Z935 27),Z2031,Z3197,Z4108⟩,⟨Z1161,(R u60 Z2240 60),Z3574,Z1161⟩⟩,⟨⟨Z300,(R Z1521 u32 32),(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨Z671,Z1886,Z2897,(R Z3999 u112 112)⟩,⟨(R u18 Z986 18),Z2077,(R u63 (R u60 Z3270 60) 63),Z4126⟩,⟨(R u96 Z1216 96),(R Z2324 u111 111),Z3635,(R u96 Z1216 96)⟩⟩,⟨⟨Z345,(R u98 Z1737 98),(R u60 Z2664 60),Z3900⟩,⟨Z777,(R u98 Z1938 98),(R u123 Z2942 123),(R Z4025 u112 112)⟩,⟨Z1039,(R u34 Z2126 34),Z3352,Z4144⟩,⟨(R u27 Z1251 27),Z2345,Z3716,(R u27 Z1251 27)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3789⟩,⟨(R u65 Z449 65),(R Z1794 u97 97),Z2753,(R (R Z3931 u76 76) u112 112)⟩,⟨(R u82 Z903 82),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3061 123) 127),Z4081⟩,⟨(R u82 Z1109 82),(R u123 Z2212 123),Z3524,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1471 u31 31) u61 61),(R Z2539 u97 97),Z3833⟩,⟨(R u15 Z633 15),(R u98 Z1837 98),Z2794,Z3955⟩,⟨Z950,Z2044,(R Z3201 u61 61),Z4113⟩,⟨(R (R Z1180 u95 95) u119 119),Z2281,Z3579,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z310,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R u123 Z2622 123),Z3875⟩,⟨Z701,Z1898,(R (R Z2907 u119 119) u128 128),Z4006⟩,⟨(R u82 Z1007 82),Z2089,Z3319,Z4130⟩,⟨(R u96 Z1223 96),(R (R Z2328 u111 111) u125 125),Z3642,(R u96 Z1223 96)⟩⟩,⟨⟨Z362,Z1746,Z2680,Z3908⟩,⟨(R u15 Z782 15),(R u98 Z1950 98),(R Z2963 u125 125),Z4029⟩,⟨Z1053,(R u34 Z2137 34),Z3432,Z4148⟩,⟨Z1280,Z2362,Z3724,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1293 18),Z2375,Z3749⟩,⟨Z402,Z1765,Z2707,Z3914⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R Z1979 u55 55),(R u60 Z2977 60),Z4053⟩,⟨Z1070,(R u98 Z2160 98),Z3460,Z4155⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1402 27),Z2456,Z3805⟩,⟨(R (R Z509 u66 66) u76 76),(R u34 Z1801 34),Z2762,(R Z3936 u76 76)⟩,⟨(R u82 Z912 82),Z2016,(R u60 (R Z3092 u59 59) 60),Z4095⟩,⟨Z1141,Z2228,Z3540,Z1141⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨Z652,Z1866,Z2871,Z3981⟩,⟨Z970,(R Z2063 u112 112),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4118⟩,⟨Z1192,(R Z2300 u61 61),Z3596,Z1192⟩⟩,⟨⟨(R u15 Z320 15),(R u34 (R u1 Z1666 1) 34),(R Z2643 u119 119),Z3883⟩,⟨(R Z722 u94 94),(R u34 Z1910 34),Z2920,Z4012⟩,⟨Z1021,Z2109,Z3328,(R Z4136 u112 112)⟩,⟨Z1231,Z2333,Z3683,Z1231⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1303 18),(R u63 Z2390 63),Z3762⟩,⟨(R u1 Z423 1),Z1778,(R (R Z2726 u55 55) u61 61),(R Z3920 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1984 u55 55),Z2998,Z4057⟩,⟨Z1076,(R Z2191 u59 59),Z3465,Z4161⟩⟩,⟨⟨Z174,Z1447,Z2488,Z3810⟩,⟨(R u15 Z619 15),(R u34 Z1811 34),Z2779,Z3943⟩,⟨(R u27 Z922 27),Z2025,Z3177,(R Z4105 u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u60 Z2233 60),Z3553,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z287,Z1509,(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨Z664,Z1877,(R Z2881 u55 55),Z3995⟩,⟨(R u18 Z982 18),Z2070,(R u63 Z3266 63),Z4123⟩,⟨(R u96 Z1213 96),Z2311,Z3620,(R u96 Z1213 96)⟩⟩,⟨⟨Z333,(R u34 (R Z1729 u2 2) 34),Z2654,(R Z3895 u76 76)⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61),Z4022⟩,⟨Z1032,Z2117,Z3337,Z4141⟩,⟨Z1245,Z2342,Z3697,Z1245⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u27 Z1343 27),(R u63 (R u15 Z2398 15) 63),Z3773⟩,⟨(R u65 Z441 65),Z1789,(R (R Z2748 u119 119) u125 125),(R Z3928 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1997,(R Z3015 u124 124),Z4062⟩,⟨(R u18 Z1087 18),(R u123 Z2199 123),Z3496,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1464,Z2513,Z3826⟩,⟨(R u15 Z630 15),(R u98 Z1826 98),Z2788,Z3951⟩,⟨(R u27 Z937 27),Z2040,(R Z3198 u61 61),Z4109⟩,⟨(R Z1176 u95 95),Z2241,Z3575,(R Z1176 u95 95)⟩⟩,⟨⟨(R u15 Z305 15),(R Z1526 u32 32),(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨Z674,Z1892,Z2898,(R Z4000 u112 112)⟩,⟨(R u82 Z997 82),Z2080,(R u63 Z3272 63),Z4127⟩,⟨(R u96 Z1217 96),(R (R Z2325 u111 111) u125 125),Z3637,(R u96 Z1217 96)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1739 98),(R u60 Z2665 60),Z3902⟩,⟨(R u15 Z778 15),(R u98 Z1942 98),Z2948,Z4026⟩,⟨Z1044,(R u34 Z2128 34),Z3385,Z4145⟩,⟨Z1260,Z2351,Z3718,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),Z2446,Z3792⟩,⟨(R u65 Z450 65),(R Z1795 u97 97),Z2755,(R Z3932 u76 76)⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),(R (R u123 (R Z3068 u91 91) 123) u124 124),(R Z4085 u112 112)⟩,⟨(R u82 Z1115 82),(R Z2218 u111 111),Z3525,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1473 u31 31) u61 61),Z2541,Z3835⟩,⟨(R u15 Z634 15),(R u98 Z1838 98),Z2802,Z3956⟩,⟨Z962,Z2047,Z3220,Z4114⟩,⟨(R (R Z1181 u95 95) u119 119),Z2283,Z3591,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z314 15),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R u123 Z2628 123),Z3879⟩,⟨Z706,(R Z1900 u97 97),(R (R Z2909 u119 119) u128 128),Z4007⟩,⟨(R u82 Z1009 82),Z2091,Z3321,Z4132⟩,⟨(R u96 Z1225 96),Z2329,Z3644,(R u96 Z1225 96)⟩⟩,⟨⟨Z387,Z1751,(R Z2697 u124 124),(R Z3909 u112 112)⟩,⟨(R u15 Z784 15),Z1958,Z2965,Z4030⟩,⟨Z1058,(R u98 Z2148 98),Z3434,Z4151⟩,⟨(R Z1283 u91 91),Z2363,Z3733,(R Z1283 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
