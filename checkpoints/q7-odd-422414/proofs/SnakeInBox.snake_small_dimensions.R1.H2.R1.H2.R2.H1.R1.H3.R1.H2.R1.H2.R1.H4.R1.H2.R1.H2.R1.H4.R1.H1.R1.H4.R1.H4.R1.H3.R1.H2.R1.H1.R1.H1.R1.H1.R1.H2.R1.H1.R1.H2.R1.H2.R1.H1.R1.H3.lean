import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2083030 : Store4 := (node (node (node (node (node (lf 90119) (lf 1466419) (lf 6510321693) (lf 123157516910646)) (node (lf 1187857) (lf 35738222026805) (lf 15906726093) (lf 1187857)) (node (lf 2080612379) (lf 5302214667) (lf 3293443) (lf 2080612379)) (node (lf 12282355879) (lf 133604958691475) (lf 102264782405656) (lf 12282355879))) (node (node (lf 13355835527) (lf 7852171315) (lf 1008927826794610844) (lf 13087801408)) (node (lf 3025491222364862709779) (lf 16980123837) (lf 1704112) (lf 3025491222364862709779)) (node (lf 121506840682651) (lf 14027432139) (lf 3350935) (lf 121506840682651)) (node (lf 15772115115) (lf 14564368533) (lf 10469531676) (lf 15772115115))) (node (node (lf 13624270987) (lf 100617327796375) (lf 15101206689) (lf 16241279043)) (node (lf 47830836387863) (lf 811075) (lf 2007157) (lf 47830836387863)) (node (lf 53330676293663) (lf 14027448523) (lf 3162467) (lf 53330676293663)) (node (lf 61026184060971) (lf 972895731106496662) (lf 15033171998) (lf 61026184060971))) (node (node (lf 43432789811215) (lf 12953526425) (lf 59930564976683) (lf 128657893703776)) (node (lf 88520954929301) (lf 14430052551) (lf 68727329235005) (lf 88520954929301)) (node (lf 106113677861009) (lf 14027448521) (lf 95667175669776) (lf 106113677861009)) (node (lf 96218677297294) (lf 15101272277) (lf 102266258800686) (lf 96218677297294)))) (node (node (node (lf 1204359) (lf 63225878437907) (lf 68725987057741) (lf 138550679928886)) (node (lf 114908697059465) (lf 68723570860085) (lf 15906726093) (lf 114908697059465)) (node (lf 32437673615371) (lf 129206509478091) (lf 3178789) (lf 32437673615371)) (node (lf 3288670247) (lf 5973385299) (lf 117657945423896) (lf 3288670247))) (node (node (lf 7305658333200028598407) (lf 7852236853) (lf 1843407) (lf 12885729344)) (node (lf 10403111059) (lf 35738154893360) (lf 531488535422451794) (lf 10403111059)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 3260741) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 1761367) (lf 123155772080156) (lf 129205167022219))) (node (node (lf 7453250302387237781643) (lf 100617260679318) (lf 16309379299) (lf 117661569302606)) (node (lf 118207768879251) (lf 1859779) (lf 16980549875) (lf 118207768879251)) (node (lf 53328528777233) (lf 13893197967) (lf 3285391) (lf 53328528777233)) (node (lf 61026049777679) (lf 53332287348809) (lf 11677319203) (lf 61026049777679))) (node (node (lf 25840603750407) (lf 32989308665882) (lf 495455339819909162) (lf 16241279077)) (node (lf 119307817394325) (lf 7896134315035445444742) (lf 68727262117948) (lf 119307817394325)) (node (lf 1008911880453062808) (lf 14027432081) (lf 9664225296) (lf 1008911880453062808)) (node (lf 35737416622097) (lf 123709622395033) (lf 113261375242286) (lf 35737416622097)))) (node (node (node (lf 1597587) (lf 133602945163411) (lf 139103322218709) (lf 113262180548666)) (node (lf 7674566190327676371080) (lf 68723839311901) (lf 16980484301) (lf 7674566190327676371080)) (node (lf 102814874558603) (lf 1053954476615417994) (lf 3309861) (lf 102814874558603)) (node (lf 1400875) (lf 7852466261) (lf 133051108442136) (lf 1400875))) (node (node (lf 110511187435657) (lf 65424767508519) (lf 53332488683600) (lf 13825065027)) (node (lf 14161240211) (lf 106115490054320) (lf 531487984525656114) (lf 14161240211)) (node (lf 18144022470673) (lf 8707854109071898132620) (lf 3293515) (lf 18144022470673)) (node (lf 1941675) (lf 531473140380483606) (lf 138548935098396) (lf 1941675))) (node (node (lf 9731940491) (lf 35737953558553) (lf 958565) (lf 133054732320846)) (node (lf 118209782145171) (lf 1745091) (lf 7986896983) (lf 118209782145171)) (node (lf 53330676293657) (lf 53331750412365) (lf 3342709) (lf 53330676293657)) (node (lf 495422350444249102) (lf 53332287234073) (lf 1597475) (lf 495422350444249102))) (node (node (lf 113809185431691) (lf 103916399583387) (lf 129758144512202) (lf 138554706460786)) (node (lf 119309428007049) (lf 14027399367) (lf 139104597409980) (lf 119309428007049)) (node (lf 352291) (lf 8265082710607389065360) (lf 123154966773776) (lf 352291)) (node (lf 1450159) (lf 6174687306) (lf 128654538260526) (lf 1450159)))) (node (node (node (lf 9597689991) (lf 133053390676114) (lf 139103322218653) (lf 128655343566906)) (node (lf 7674638256168252833928) (lf 12685107357) (lf 15906513073) (lf 7674638256168252833928)) (node (lf 3394471143134332141588) (lf 7315529805) (lf 3162419) (lf 3394471143134332141588)) (node (lf 12550791339) (lf 16443416787) (lf 95667980976156) (lf 12550791339))) (node (node (lf 9597722763) (lf 531454995955236886) (lf 15101305049) (lf 15033172035)) (node (lf 116558434312338) (lf 1597507) (lf 134156727894226) (lf 116558434312338)) (node (lf 35736342749209) (lf 495439944778072134) (lf 3211609) (lf 35736342749209)) (node (lf 1941693) (lf 14564384967) (lf 12885426206) (lf 1941693))) (node (node (lf 112710479126669) (lf 11511025036863824265240) (lf 1622182) (lf 128657222615126)) (node (lf 963870385950048390) (lf 116561924391106) (lf 1999032) (lf 963870385950048390)) (node (lf 123705863938201) (lf 53331750363153) (lf 83572547584016) (lf 123705863938201)) (node (lf 792729753094504590) (lf 15101272279) (lf 15704342563) (lf 792729753094504590))) (node (node (lf 113811198697607) (lf 103366643826842) (lf 1941613) (lf 113811198697607)) (node (lf 7969822190145161576584) (lf 1663051) (lf 974959) (lf 7969822190145161576584)) (node (lf 1368103) (lf 5839151123) (lf 85772107743256) (lf 1368103)) (node (lf 12953460881) (lf 1810525) (lf 105565330604086) (lf 12953460881))))) (node (node (node (node (lf 155655) (lf 32439284441139) (lf 8389369885) (lf 12214640694)) (node (lf 2951623176328392572936) (lf 35738222026781) (lf 1941739) (lf 2951623176328392572936)) (node (lf 3959660571) (lf 58829174300683) (lf 3326211) (lf 3959660571)) (node (lf 11745419399) (lf 133605092909203) (lf 105563317338136) (lf 11745419399))) (node (node (lf 11208417415) (lf 4094107701) (lf 1135030266232471708) (lf 113262583201856)) (node (lf 10403094675) (lf 139101174472861) (lf 15839396016) (lf 10403094675)) (node (lf 121508719763613) (lf 14832738507) (lf 3178821) (lf 121508719763613)) (node (lf 15771984011) (lf 16443482325) (lf 13087506460) (lf 15771984011))) (node (node (lf 11476885643) (lf 101167352135846) (lf 1013430876934635680) (lf 16241942642)) (node (lf 47832447000599) (lf 1630403) (lf 68727329415221) (lf 47832447000599)) (node (lf 35736342732825) (lf 14027448519) (lf 3342691) (lf 35736342732825)) (node (lf 61026184060967) (lf 1777753) (lf 15704342558) (lf 61026184060967))) (node (node (lf 43433863553039) (lf 105565532897432) (lf 61030076604459) (lf 133055940280416)) (node (lf 101715094462613) (lf 13490512007) (lf 68726792364093) (lf 101715094462613)) (node (lf 123705863905425) (lf 15101206735) (lf 100065222246416) (lf 123705863905425)) (node (lf 1450033) (lf 123709622493337) (lf 105564793733166) (lf 1450033)))) (node (node (node (lf 1597575) (lf 92487031301390908245950482) (lf 53332555702301) (lf 105565599039546)) (node (lf 114909770817679) (lf 68723570860061) (lf 16980484301) (lf 114909770817679)) (node (lf 2080595979) (lf 129206375243915) (lf 3195173) (lf 2080595979)) (node (lf 3825541159) (lf 7852433491) (lf 123155503644696) (lf 3825541159))) (node (node (lf 13745036271623) (lf 7852171285) (lf 1761487) (lf 128655746220096)) (node (lf 12013723795) (lf 35738154893344) (lf 531488535422451762) (lf 12013723795)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 3293509) (lf 8117414157133615890572)) (node (lf 1450155) (lf 65426915254355) (lf 10469810204) (lf 1450155))) (node (node (lf 15944059559947) (lf 1515577) (lf 133056612294850) (lf 123159127523406)) (node (lf 100615582834823) (lf 11953940565911115726914) (lf 16443662549) (lf 100615582834823)) (node (lf 53330676293661) (lf 13893165199) (lf 3195253) (lf 53330676293661)) (node (lf 216198623455920142) (lf 53332287348761) (lf 12214255651) (lf 216198623455920142))) (node (node (lf 43432789794823) (lf 32989308600346) (lf 495454789460115498) (lf 16912449637)) (node (lf 119309428007061) (lf 5973286983) (lf 68726725247036) (lf 119309428007061)) (node (lf 1008911880453062800) (lf 15101206729) (lf 13087408144) (lf 1008911880453062800)) (node (lf 35737416572945) (lf 15101272217) (lf 117659421818926) (lf 35737416572945)))) (node (node (node (lf 106662426919046) (lf 133603213598867) (lf 123709890928797) (lf 117660227125306)) (node (lf 7674638247921714299016) (lf 11658900734477227950108) (lf 7449960527) (lf 7674638247921714299016)) (node (lf 85772310036618) (lf 1679437) (lf 3326245) (lf 85772310036618)) (node (lf 32438747488267) (lf 7852433429) (lf 138548666662936) (lf 32438747488267))) (node (node (lf 109960827576454) (lf 65424633258023) (lf 53332488683552) (lf 13826023502)) (node (lf 14161436819) (lf 106115490054304) (lf 134706483716307) (lf 14161436819)) (node (lf 35736342749213) (lf 1695823) (lf 3211601) (lf 35736342749213)) (node (lf 1548465) (lf 531473140380385302) (lf 11677319198) (lf 1548465))) (node (node (lf 10537246859) (lf 31339772715033) (lf 15235342503) (lf 138552290541646)) (node (lf 118209782145159) (lf 1679561) (lf 7986896951) (lf 118209782145159)) (node (lf 53330676293649) (lf 53331750412361) (lf 3252619) (lf 53330676293649)) (node (lf 495421800352890894) (lf 12691760790363645214744) (lf 13825064995) (lf 495421800352890894))) (node (node (lf 96216999387271) (lf 102816351084699) (lf 129758144512170) (lf 96216999387271)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 139104597278908) (lf 7969714099905612644488)) (node (lf 417827) (lf 1728595) (lf 128652524994576) (lf 417827)) (node (lf 106114751783057) (lf 6174687258) (lf 133052584837166) (lf 106114751783057)))) (node (node (node (lf 11208302727) (lf 3825639475) (lf 139103053717661) (lf 133053390143546)) (node (lf 1204243) (lf 16980091067) (lf 1933520) (lf 1204243)) (node (lf 3394471143134332141580) (lf 5436448781) (lf 3211577) (lf 3394471143134332141580)) (node (lf 11745452171) (lf 14295916693) (lf 100066027552796) (lf 11745452171))) (node (node (lf 10403029131) (lf 101717107957927) (lf 15101305041) (lf 15033983072)) (node (lf 116558702747794) (lf 581699) (lf 134156727894194) (lf 116558702747794)) (node (lf 53328528793625) (lf 495439944778072078) (lf 3277145) (lf 53328528793625)) (node (lf 1941645) (lf 14564384919) (lf 1597470) (lf 1941645))) (node (node (lf 13758603405) (lf 106115288719513) (lf 15168225446) (lf 133055269191766)) (node (lf 1253401) (lf 1630279) (lf 16376332472) (lf 1253401)) (node (lf 106113677893777) (lf 12396576851988690042896) (lf 85771570872336) (lf 106113677893777)) (node (lf 96768768688294) (lf 14564384969) (lf 16241279011) (lf 96768768688294))) (node (node (lf 927820697673220230) (lf 103366643761306) (lf 68726792478797) (lf 927820697673220230)) (node (lf 7969822190145161560200) (lf 5302231115) (lf 966766) (lf 7969822190145161560200)) (node (lf 30239724216359) (lf 7718199315) (lf 10200793112) (lf 30239724216359)) (node (lf 1581233) (lf 6510321749) (lf 13087719478) (lf 1581233))))) (node (node (node (node (lf 9518817198302440800262) (lf 32439284424723) (lf 68725987057749) (lf 128655075131446)) (node (lf 2951695242168969052172) (lf 68723839311931) (lf 139104127639757) (lf 2951695242168969052172)) (node (lf 32437673615379) (lf 7181262859) (lf 3350935) (lf 32437673615379)) (node (lf 12282290311) (lf 963886882651390098) (lf 13087473688) (lf 12282290311))) (node (node (lf 13355901063) (lf 3825639445) (lf 1135030266232406172) (lf 117660629778496)) (node (lf 12013707411) (lf 16980091037) (lf 1990771) (lf 12013707411)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 3195205) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 14832803989) (lf 113260167282716) (lf 102816082649227))) (node (node (lf 13624369291) (lf 101167352135830) (lf 1859683) (lf 16912449603)) (node (lf 47832447049751) (lf 1663171) (lf 13724904574675183108148) (lf 47832447049751)) (node (lf 53328528777241) (lf 114912858267791) (lf 3244397) (lf 53328528777241)) (node (lf 61026049810471) (lf 53332287348821) (lf 16241279006) (lf 61026049810471))) (node (node (lf 25840603750411) (lf 1531963) (lf 495455339820105802) (lf 138553498501216)) (node (lf 119307817394327) (lf 13893165191) (lf 68727262249052) (lf 119307817394327)) (node (lf 123708011454617) (lf 14027448465) (lf 102264245534736) (lf 123708011454617)) (node (lf 35737416622121) (lf 14564368537) (lf 11677491246) (lf 35737416622121)))) (node (node (node (lf 1204363) (lf 102816619585683) (lf 68725987057693) (lf 12482797626)) (node (lf 114909770817673) (lf 35738221977629) (lf 2072813) (lf 114909770817673)) (node (lf 3959676955) (lf 129206509461643) (lf 3227941) (lf 3959676955)) (node (lf 3825606697) (lf 5704933397) (lf 10201374744) (lf 3825606697))) (node (node (lf 40134926082057) (lf 1499191) (lf 15034138830) (lf 133053792796736)) (node (lf 14161207443) (lf 35738154827808) (lf 531488535422320690) (lf 14161207443)) (node (lf 1318945) (lf 15906611405) (lf 3342661) (lf 1318945)) (node (lf 1548459) (lf 65426781003847) (lf 128653330300956) (lf 1548459))) (node (node (lf 1207006483456303114) (lf 35737953558581) (lf 827491) (lf 13825253454)) (node (lf 118207768879239) (lf 1646787) (lf 16980549845) (lf 118207768879239)) (node (lf 35736342700049) (lf 936862535504150670) (lf 3277173) (lf 35736342700049)) (node (lf 495422350444281894) (lf 48934106505241) (lf 12482723875) (lf 495422350444281894))) (node (node (lf 43433863667727) (lf 32438948806682) (lf 130307900334251) (lf 133056611369066)) (node (lf 101715631349897) (lf 5973352521) (lf 139104664527069) (lf 101715631349897)) (node (lf 1008911880453030032) (lf 14027399313) (lf 113259361976336) (lf 1008911880453030032)) (node (lf 12953460911) (lf 14564270233) (lf 123156980039726) (lf 12953460911)))) (node (node (node (lf 1105927) (lf 102266796662930) (lf 139103322218701) (lf 123157785346106)) (node (lf 7674638256168252850316) (lf 12953559227) (lf 7449960495) (lf 7674638256168252850316)) (node (lf 102264984453258) (lf 5436448843) (lf 3211559) (lf 102264984453258)) (node (lf 58827831894059) (lf 14564368595) (lf 10469228572) (lf 58827831894059))) (node (node (lf 109961364447366) (lf 531455546046693398) (lf 53332488618016) (lf 14362001475)) (node (lf 86321931657363) (lf 106115489988768) (lf 134706483716275) (lf 86321931657363)) (node (lf 53328528793629) (lf 61028331806795) (lf 3162451) (lf 53328528793629)) (node (lf 1450125) (lf 531472590289027094) (lf 12214255646) (lf 1450125))) (node (node (lf 13758472331) (lf 35737953542169) (lf 1851590) (lf 123159664394326)) (node (lf 819738705199775878) (lf 1745097) (lf 7986667575) (lf 819738705199775878)) (node (lf 88521223381137) (lf 53331750412305) (lf 3187075) (lf 88521223381137)) (node (lf 97318524510351) (lf 14564384981) (lf 14362001443) (lf 97318524510351))) (node (node (lf 113809185431687) (lf 846779546229620890) (lf 129758144315562) (lf 113809185431687)) (node (lf 7969822190145161576596) (lf 14564335817) (lf 139104060407996) (lf 7969822190145161576596)) (node (lf 811043) (lf 5839167571) (lf 133050571571216) (lf 811043)) (node (lf 12953460911) (lf 6174621722) (lf 138550143057966) (lf 12953460911)))) (node (node (node (lf 10134610055) (lf 4094074931) (lf 139103053652125) (lf 138550948364346)) (node (lf 5570256915) (lf 139100906021021) (lf 1933488) (lf 5570256915)) (node (lf 88521223397525) (lf 6241755149) (lf 3277117) (lf 88521223397525)) (node (lf 15772016811) (lf 14832836821) (lf 102265050841116) (lf 15772016811))) (node (node (lf 10403045515) (lf 101717107957911) (lf 15101272273) (lf 1597541)) (node (lf 17044108140563) (lf 614467) (lf 134156727763122) (lf 17044108140563)) (node (lf 35736342749201) (lf 495439944778039310) (lf 3244381) (lf 35736342749201)) (node (lf 1062952877965000844) (lf 14430134471) (lf 13825064990) (lf 1062952877965000844))) (node (node (lf 1171471) (lf 12953526455) (lf 1925227) (lf 138552827412566)) (node (lf 48932092846101) (lf 12027664485213765386246) (lf 1769656) (lf 48932092846101)) (node (lf 123705863938193) (lf 14027448525) (lf 9663922192) (lf 123705863938193)) (node (lf 96768768688270) (lf 119311441666201) (lf 16912449571) (lf 96768768688270))) (node (node (lf 927837190414786698) (lf 102816283967642) (lf 1639370194860933196) (lf 927837190414786698)) (node (lf 1269787) (lf 5167996939) (lf 3162371) (lf 1269787)) (node (lf 30239724199943) (lf 102158438002440724053245970) (lf 95667712540696) (lf 30239724199943)) (node (lf 1450129) (lf 6510321741) (lf 113261912113206) (lf 1450129))))) (node (node (node (node (lf 1138823) (lf 63225878470707) (lf 53332555767837) (lf 133053121708086)) (node (lf 2951695242168969052168) (lf 33539064504349) (lf 16980484331) (lf 2951695242168969052168)) (node (lf 2080595987) (lf 99740291179273090748661770) (lf 3326221) (lf 2080595987)) (node (lf 100067236438150) (lf 1744981) (lf 113259898847256) (lf 100067236438150))) (node (node (lf 13356032135) (lf 7852204085) (lf 1843415) (lf 123158187999296)) (node (lf 14161191059) (lf 1581121) (lf 65428660052019) (lf 14161191059)) (node (lf 8117414157133615939724) (lf 13758980237) (lf 3227973) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 16443416725) (lf 117658213859356) (lf 129205167055019))) (node (node (lf 13624500363) (lf 101167352037526) (lf 13060772240729089523746) (lf 16913031292)) (node (lf 100615582834835) (lf 1728707) (lf 13724936101521842143284) (lf 100615582834835)) (node (lf 35736342732817) (lf 14027448463) (lf 3309933) (lf 35736342732817)) (node (lf 61026049810447) (lf 48934106603545) (lf 16912449566) (lf 61026049810447))) (node (node (lf 43432789794827) (lf 32989308665898) (lf 495455339820105770) (lf 15704342629)) (node (lf 101715631349909) (lf 14430036103) (lf 68727262249020) (lf 101715631349909)) (node (lf 1008894837687255184) (lf 15101206733) (lf 105562780467216) (lf 1008894837687255184)) (node (lf 26941189333009) (lf 15101272265) (lf 13087653934) (lf 26941189333009)))) (node (node (node (lf 1597579) (lf 133603213631667) (lf 105181121531399715324264476) (lf 13087752250)) (node (lf 6493974569610265067656) (lf 68723839311925) (lf 1941709) (lf 6493974569610265067656)) (node (lf 102814874558611) (lf 927853687049044106) (lf 3260709) (lf 102814874558611)) (node (lf 3825541129) (lf 6241853525) (lf 128653061865496) (lf 3825541129))) (node (node (lf 84122371432583) (lf 65424767508531) (lf 1843297) (lf 138551351017536)) (node (lf 12013756563) (lf 35737886392352) (lf 522480785270915122) (lf 12013756563)) (node (lf 18144022470681) (lf 15906480269) (lf 3162439) (lf 18144022470681)) (node (lf 1400973) (lf 531473140380483654) (lf 133051376877596) (lf 1400973))) (node (node (lf 86321394720907) (lf 35737953558569) (lf 893029) (lf 128656685744206)) (node (lf 118209782161559) (lf 1679555) (lf 138554908754132) (lf 118209782161559)) (node (lf 53328528744465) (lf 1712209) (lf 3309941) (lf 53328528744465)) (node (lf 495422350444281870) (lf 53332287332377) (lf 12885426211) (lf 495422350444281870))) (node (node (lf 96216999387275) (lf 103916399648923) (lf 130307900137643) (lf 138554169589866)) (node (lf 119309428072601) (lf 5973286921) (lf 139104597410012) (lf 119309428072601)) (node (lf 319523) (lf 15101206673) (lf 117657408552976) (lf 319523)) (node (lf 11879702673) (lf 6241804363) (lf 11677769774) (lf 11879702673)))) (node (node (node (lf 4765048839) (lf 133053122240658) (lf 123709890863261) (lf 12483076154)) (node (lf 7674638256168252850312) (lf 106115557187741) (lf 7449731119) (lf 7674638256168252850312)) (node (lf 1286173) (lf 6241755211) (lf 3162411) (lf 1286173)) (node (lf 10994736881380117200906) (lf 14832804051) (lf 10469269532) (lf 10994736881380117200906))) (node (node (lf 2730307288387953983499) (lf 531455546046595094) (lf 53332220182560) (lf 14362894422)) (node (lf 117108525703317) (lf 106115221553312) (lf 133605898215603) (lf 117108525703317)) (node (lf 18144022437905) (lf 61028197556295) (lf 3277139) (lf 18144022437905)) (node (lf 1941681) (lf 119311441748167) (lf 12482723870) (lf 1941681))) (node (node (lf 10537279629) (lf 35737953443865) (lf 1851558) (lf 14362124374)) (node (lf 963853893275631750) (lf 1745101) (lf 1999064) (lf 963853893275631750)) (node (lf 106113677893785) (lf 53331750395921) (lf 3219847) (lf 106113677893785)) (node (lf 97318524477583) (lf 119311441764505) (lf 15033172003) (lf 97318524477583))) (node (node (lf 113811198697611) (lf 103366643826858) (lf 129207784521898) (lf 113811198697611)) (node (lf 7969822186296669536392) (lf 14027399305) (lf 1139544861982818492) (lf 7969822186296669536392)) (node (lf 1315106070263562274) (lf 7718232147) (lf 138548129792016) (lf 1315106070263562274)) (node (lf 11879702673) (lf 5503533082) (lf 102266795671606) (lf 11879702673)))) (node (node (node (lf 11208351879) (lf 3557187605) (lf 1135030266232471756) (lf 12885450816)) (node (lf 5570453523) (lf 12953559197) (lf 15839396016) (lf 5570453523)) (node (lf 103914654638235) (lf 7315496973) (lf 3309885) (lf 103914654638235)) (node (lf 12550758539) (lf 16443449557) (lf 105563585773596) (lf 12550758539))) (node (node (lf 11476787339) (lf 101717107859607) (lf 15101272225) (lf 15705071722)) (node (lf 30238650343447) (lf 680003) (lf 133605831098546) (lf 30238650343447)) (node (lf 53328528793617) (lf 495439394686681102) (lf 3318163) (lf 53328528793617)) (node (lf 1433647) (lf 14430036119) (lf 14362001438) (lf 1433647))) (node (node (lf 25840603766799) (lf 12416639129) (lf 61030211084363) (lf 15033213024)) (node (lf 3246879176145877778440) (lf 13893181639) (lf 2072701) (lf 3246879176145877778440)) (node (lf 123708011454621) (lf 114912858316945) (lf 9663963152) (lf 123708011454621)) (node (lf 96768768655502) (lf 14564384921) (lf 100067235512366) (lf 96768768655502))) (node (node (lf 927837190414786694) (lf 1548349) (lf 16980484331) (lf 927837190414786694)) (node (lf 32437673631771) (lf 7181295691) (lf 3187075) (lf 32437673631771)) (node (lf 10846928731713944436742) (lf 133605092925651) (lf 100065759117336) (lf 10846928731713944436742)) (node (lf 12953460881) (lf 8389402717) (lf 117659958689846) (lf 12953460881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73a339c2f505b1 0x7a4157467580be 0x19e622484548cef 0x10da1eec3dd05b1) (w 0xb24238467b8282 0x19fe12582448cfb 0x10da340c153086d 0x83c13b4683869e)) (q (w 0x1a1e0ca81ce8d0b 0x1a260a0813d0ae1 0x1462345c2130025 0x5dc10585090aaa) (w 0x146614282a88417 0x1272346c35d05b1 0x10423a468f83e2 0x6740f8848303ba))) (q (q (w 0x6b40d884f08d23 0x1a5614282aa8d27 0x115a34bc47f0935 0xf7c26e46998302) (w 0x1a7626484bc8d37 0x1a7e31782970c39 0x1a7c151829d0c15 0x1a8631b80128d3f)) (q (w 0x4a351c6470025 0x18ec00946a58c42 0x1aa630780128d4f 0x144c16585050a59) (w 0x105420882d88d57 0xf761eb83dc882b 0x9a2356c18103b5 0x13542fc46af8402)))) (q (q (q (w 0x13542df46b18c4a 0x17ec00946b38b6a 0x1ade0f682b48d6b 0x92235cc4d50c11) (w 0xf7c26d46bb8302 0x146c2ab850a8d7b 0x148c165451b82ee 0x5dc28285128d7f)) (q (w 0x144e01e81e08a0b 0x9dc057823b0026 0x136a360c19904f6 0x10c13b46c38992) (w 0x134431646c584f2 0x7d415846c78c4a 0x1b2e22484728d93 0x135a366c37707e5))) (q (q (w 0x7ec15a46cf8992 0x1b4e0c084588da3 0x170a36ac18103c1 0x16c236bc5bd0926) (w 0x186a36cc2850506 0x18b236dc5af0506 0xa4433746dd86ee 0x125c31146df8b5a)) (q (w 0xb2422d46e18bc6 0x6c40ed46e38586 0x96628d82588dcb 0x144e0d2851304f5) (w 0x16a228dc6330025 0x6940ee46e78202 0x123c24d407780ee 0x31c10682448dd3))))) (q (q (q (q (w 0x1bb617a84a08dd7 0x3c02284750895 0x17b424a86608ddf 0x16a420186648de3) (w 0x6b40dc84748de7 0x1bde14882aa8deb 0x13a237cc20704d1 0x81c25546fb8522)) (q (w 0x1bfe14584ea8dfb 0x9f2380c19103a5 0x13f2381c279035a 0x5dc00285090aaa) (w 0x1c1e13f82788e0b 0x12384c1e9039d 0x99a27ec4ff09fa 0x78c15644ff840e))) (q (q (w 0x1c3613f82aa8e17 0xb62387c1e3055d 0x81c136471186c2 0x1c5623c84ea8e27) (w 0x1c5e021804508ed 0x13ba38cc2830555 0x2fc11a471b88fe 0x6b40d981dc8e3b)) (q (w 0x1c8613f82ac8e3f 0x148e29185550a69 0x139229ac3e705b1 0x133c26b472388f2) (w 0x1c9e10384ac8e4b 0x1ca610182050e09 0x922395c36b05b1 0x83c13e4249841e)))) (q (q (q (w 0x1aae35581768e5b 0x13ba397c4c109d1 0x13242774731873e 0x108c16b84248e67) (w 0x10961d184b88847 0x158a39ac3cb0865 0x10ca39bc5df00be 0x83c25f473987f2)) (q (w 0x1cf614282688e77 0x12e239fc2f108b1 0x55c15947418892 0x1d1614286088e87) (w 0xb623a3c10d07e9 0x14d21f1c3e907c6 0xd9c39543e987c2 0xbfc08083f48a6b))) (q (q (w 0x1d260db849a8e57 0xbfc235474b8942 0x127424782d88e9b 0xd5421b474f8dda) (w 0x25400c80348ea3 0xffc1fa47538132 0x1d5e24b84fa8eab 0x12f23acc20f0975)) (q (w 0xcea3adc4c10402 0x1d7e030875d86aa 0x10ca1d9c0c50765 0xffc21947618802) (w 0x1d9620684328ec7 0x1d0a296c52d0595 0x9c22b47678546 0x1dae0a882aa8ed3)))))) (q (q (q (q (q (w 0x10c23b6c34f0869 0x4fc21b476f87fe 0x1a2e0d4868a8ee3 0x1cf23b9c1510865) (w 0x5941594775821a 0xace1e1843282cb 0xfc23bbc10d07e5 0xad42f1477985f2)) (q (w 0x1dca3bdc12d0282 0x1df62be85e30796 0xba2293c5270595 0x1dfe22a8457004e) (w 0xfca3c0c10d04d5 0xffc21a478381fa 0x1e1e086826c8f0b 0x97c12347898bc2))) (q (q (w 0x14ae29582ca8f17 0xcf23c6c1ab093d 0x148c165478f80c2 0x178c0ff85608a47) (w 0x8d23c8c141027e 0xbe43a34793818a 0x1e5e3b6849e8f2b 0x11cc2388047061d)) (q (w 0x104620884ee8f33 0x1e223cdc3f90869 0x8040c885b30342 0x120c3658449097e) (w 0x1e7608083f28f13 0x90a3cfc251055d 0x2ea3d0c2450046 0xb1c1c240a5814a)))) (q (q (q (w 0xba616182e88177 0xc42187c2c5061d 0xaec16e4311858a 0xc1e15e830685bb) (w 0x131a0b8c171032d 0x1144262419788a2 0x11f6227847c870b 0x5fa1bec2bf06f9)) (q (w 0x5d4223417f82de 0x82e0b9820a82eb 0x12223c4d509f5 0x140c00244c58a02) (w 0x131e2848176800b 0x5da280c50b02ed 0x143c0bb45038a1a 0x5de28881768a13))) (q (q (w 0xb2a285c5250595 0x15542a042cb8a52 0x143e2aa852e8a1b 0x152a288c5550a2d) (w 0x155c28045178aae 0x142e2ab850a8a03 0x149a281c5530a05 0x152428445258aa6)) (q (w 0xb2e2a482ca8a13 0x1312293c53f0a61 0x14fc29544c58a7e 0x141e29085068a53) (w 0x5d2002c5210009 0x4a0bac44d0582 0xae400942c18592 0x148631e80128573))))) (q (q (q (q (w 0x4a295c5bb0025 0x18fc009452f8c86 0x14fe2b580128a63 0x1d422a0c0430ddd) (w 0x10a43bf4549827e 0x152e2f38449084e 0x12e405d80b30975 0x1556196849e8aa7)) (q (w 0x9a22abc2850559 0xbfc1fb456b821a 0x30e06183b08ddf 0x12fa212c3970849) (w 0x13ea3a8c4bb0732 0xb6c19c47a38926 0x1e8e3d185f08673 0xad23d2c4cb09ad))) (q (q (w 0x100c39547a7853e 0x1eae3d282d88f53 0x138c1fa47ad8bce 0x104408682690bea) (w 0x119410784790bc2 0x111410084470bbe 0xe541cf84b9097a 0x16cc24982ff0f5a)) (q (w 0x109c21485eb0bd2 0x152c2f885e705b2 0x10441b3874a8823 0x11960c282468823) (w 0x12f2271c1fb0941 0x124427a454b86e6 0x19fe100867e8f5b 0x82a3d7c70b0941)))) (q (q (q (w 0xbe419d47b184ae 0x1ed61f087a48f67 0x13ea3cec3770f39 0x109c2f547b789a6) (w 0x1eee08183f28f73 0x4a3dec47908e1 0xa5436847bf803e 0x1f0e26084a88f83)) (q (w 0x14a42a347c5888a 0x534157454788fa 0x135c3e2877e829b 0x17ac1bb84d10852) (w 0xf8420885f3084e 0x13ea208c5e705b2 0x120c24e47c589a2 0x1f2626084da8f8f))) (q (q (w 0x1f2e080840307e5 0x13d23e6c2a50b31 0x1f4624587cf854a 0xdf23e9c14b0865) (w 0x1de423845238a46 0x120c0d084728ef3 0xfc419a84308fab 0x11fc3e747d789f6)) (q (w 0x1f5e1bb87d68f9f 0x1f6620d841d05b1 0x16642f182a309ea 0x1f6e2f381350282) (w 0xd5424f81fd0ac1 0xdcc3bc47dd869e 0x1cc23bcc7890892 0x11f42724731873a))))))) (q (q (q (q (q (q (w 0x11f62a2847c8fbf 0x16623f0c2e108a9 0xfca3f1c5e3053e 0x15143ef47e586e6) (w 0x7fc15a45458a4a 0x1f9e0ba84aa8fbf 0x1f823f4c2a30bc5 0x2741be47eb8892)) (q (w 0xdf6178849a813b 0x14dc3aa809d07e1 0x17bc272847b0596 0x128204ec2ff0bca) (w 0x1124238447b83fe 0x1fb60d9849c8a6f 0xaaa3f7c1410555 0xc8c3cc47f18496))) (q (q (w 0x10b23f9c4490a6e 0xbd434b47f58666 0x1fe6088827a8fef 0x3405d47fb8352) (w 0xdac3a547fd861e 0x1ffe0d0827a86d7 0xcea400c20f0485 0x1db43d7480385fe)) (q (w 0x201612e82b08f5f 0x115c22a8027030d 0x20261e184da900f 0x127424d81fd06e1) (w 0x203624084709017 0x203e1ed83d505b1 0x204622a82f30efd 0x204e1f683e505b1)))) (q (q (q (w 0x1c9240ac261056d 0x19ca40bc4d70746 0x1c92339c39d0652 0x120424d481985aa) (w 0x20763f684f49037 0x1f6c341481f88fe 0xf0c23f87f70936 0x9ec05782168fb7)) (q (w 0x202a411c2771043 0x1c9426082d70e46 0x1282412c5f509ae 0x20644124827869e) (w 0x17b42fa83ff0666 0x20a612f84dc904b 0x15842f181530869 0xca4405836d03f6))) (q (q (w 0x127424d83f9069e 0x17b4199847f103e 0xb5c392480b904a 0x207e40588190822) (w 0x20ae16a82d70821 0x12a40d6844508e5 0x13d4416c4ef0982 0x179c2088415090a)) (q (w 0x121c22287988823 0xb4c26b84c10952 0x202c19985e70822 0x17cc1bb84d1103e) (w 0x17ac213880a8823 0x12163d184118822 0x126c22a834f0671 0x135c26682d90922))))) (q (q (q (q (w 0x13442f587e10bce 0x179c22585f3090a 0x10442f882ff0926 0x13443dc4339904a) (w 0xce619c85f3090a 0x178c2b0836908f5 0x15f43b18151029e 0x1f5c2f5880f07be)) (q (w 0xce41e185f30bce 0x544159441187fe 0xf7c2be847b0bc6 0x10c41a783550ac2) (w 0x104426885eb090b 0xce41e185f307fe 0x17d43ed83388823 0x1152208c5b30822))) (q (q (w 0x104422588110772 0x17b419c83330bce 0x1e6629a881a8823 0x10442f383e91056) (w 0x17ac26887a30672 0x17cc19c841107b2 0xffc24187788673 0x20441db87888823)) (q (w 0xede2f386790892 0x127a208c4110be9 0x104419c4779869e 0x83c0d082768823) (w 0x9fc14285e10f13 0x178612e85e309d2 0x17843dcc449100d 0x178626b84dd0982)))) (q (q (q (w 0x1cca208c4110bd9 0xccc2f384830fe6 0x178a208c3390822 0xd542b0847b0ee6) (w 0x128a3ebc431069e 0xf0c24244a383fa 0xa143d7448587fe 0x178c3b9857c8fb7)) (q (w 0x202e26c825d04be 0x17b42fa84850859 0x1f3427944858666 0x178a3e6c3f90802) (w 0x166413f82a30ed6 0x92c1fc840109e6 0xf7c2be84d90fae 0x1f5e19c84c90786))) (q (q (w 0xce426483c31015 0x1f5c2f584d50bbe 0x13ca3ebc5ed090a 0x1f343eb480b8372) (w 0x17b419c84850992 0x1f360868754890b 0x10c43ebc34f0e95 0x27240fc5f507fe)) (q (w 0xce425283d1079e 0x1f5c21a409d87fe 0x178c2d98141104b 0x207c04e857d04c2) (w 0x130426e83a907fe 0x2762f885f509ae 0x137412f825d0ef9 0x17ac26a85df07fe)))))) (q (q (q (q (q (w 0x178a04ec5f5013a 0xa942cc82a10296 0xce4367809c8efb 0x27620885ed090a) (w 0x1192208c3c3086d 0x83c13c44658196 0xce419983b6890b 0x13ea1dbc09d0f46)) (q (w 0x17c4249809d813a 0x124c2f085f08f47 0x17b419c83ff013a 0x23a04ec5f5076e) (w 0x123427843b780ae 0x1f722f8c77d0bc3 0x17c421a87a308fe 0xce404e84c90bda))) (q (q (w 0x1df640587328be3 0x27426485f107f2 0xa54158409d8672 0x179c29a874a8673) (w 0x27604e85f19056 0xb621d7c377075d 0x8840cb47a38612 0x1412110c4a90962)) (q (w 0x9842f182af03d6 0x14cc26d835b0496 0x14b428584c10986 0x17242f285ef0a8a) (w 0x151624184a28987 0x10d426183570ac2 0x30a22ec45d013a 0x97c40340c38796)))) (q (q (q (w 0xc2440644c389ba 0x179616a84208b93 0x1a5a2f7c7e90b31 0xe0416c47dd869e) (w 0x14a42a783848fd3 0x1d0e13087428a9f 0x8a611483910a9d 0xe461bf84cb0971)) (q (w 0x8a6275822909c9 0x1c42405c4330bd9 0xd843a5471186ba 0xd74374480d85b2) (w 0x1e94406c80d103f 0x1cc416c482b8bce 0xad2398c47f0fee 0x7ec3fbc49f0372))) (q (q (w 0xf2c22e857c905f 0x10cc1e183c9078a 0x17d42f9842b0bd6 0x17b43b6809d0bd2) (w 0xf2c261857c88bb 0x15f622584330786 0x17ac2f685e708ba 0x117604e85e90856)) (q (w 0x50409a87e30ef5 0x17b422e87918f22 0x1124261445d8b66 0x202c1e1882a8fc7) (w 0x117622e809d0bd2 0x4fc2b081f90ef5 0x11722b0c1410bc6 0x11762d985ed0f22))))) (q (q (q (q (w 0x179c2be87dd0869 0x2742f4842b0bd6 0x202c1e186ce813b 0x2762f6845d013a) (w 0x10cc2bec3c309ad 0x17bc2b045e78992 0x117404e8141026a 0x116204ec5ed0b66)) (q (w 0x15860c2845d85ca 0x2742f683ff0be9 0x1dee26084ac8bdf 0xa943c8c48d09e9) (w 0x10042cc83f91017 0x2762f6809d0bde 0xec22ccc2df08a9 0x134406085ed86ee))) (q (q (w 0x2762f8809c8bdf 0x135a2f8c48d0935 0x126a415c4ef0ce6 0xe7c26748318916) (w 0x8c05680129067 0x20d63b0859a815b 0x10d241bc191039d 0x112423b48398802)) (q (w 0xaac11384e89077 0x42c2624227851e 0xa8c2cd483d820e 0xa8e0a081350bf2) (w 0x104e20b841305b1 0xaaa20bc4010fa5 0x5da3e9c28104aa 0x1d24376483f83ca)))) (q (q (q (w 0x75c0c3474985ea 0x210622c84a1003e 0x210424d83250699 0x210e30284930bfa) (w 0x11c422c1f103b9 0xd32188c3490622 0x12542ef83111082 0x210c30284930bfa)) (q (w 0x17e40ff87f68623 0x4b409f81410ac6 0x1fde3b185b50693 0x1e661f0879907d1) (w 0x1fdc30048418bf6 0x1fde18883c31082 0xc443fb86970c11 0x1fde03981de8623))) (q (q (w 0x158c30085490b69 0xc441e1836906ce 0x18241a7876e9083 0xf0c21e871b0c02) (w 0xb641cf83110ce6 0x21062fd87491082 0x17e2421c1f703b9 0x7a42ab46818d02)) (q (w 0x17f41b18310908f 0xa8c21b48499082 0x19cc1a783c309e6 0xffc304839f0bf6) (w 0x2124300834f0862 0xa8e1e183110b6a 0xc443a485fb0d19 0xa8e15188410bfa)))))))) (q (q (q (q (q (q (q (w 0x18041a783c30ee1 0xc441b2856306c6 0xa8c30284930bfa 0xe5405d42a38b6a) (w 0x10c61ae881a8623 0x1dbc219834f0691 0x1cc430483c307fe 0x18042da84310bf6)) (q (w 0x6ac0f043498852 0xd0c151443183be 0x1dbe0f884a08d1b 0x181424a85df0d1a) (w 0x1a042b143498692 0x12741a7836903ea 0x177c1e184810936 0x18143cc8601092e))) (q (q (w 0x17ec1a485fd0926 0xdc40fb81de8d03 0x126c23681e08d1b 0x1dfc01080270d1a) (w 0x1e64340880f05d2 0x181415187490bf6 0x17f424b85df0926 0xc9418740218692)) (q (w 0x1e9a151c47708e6 0x28c095434983f2 0x6dc27a40a3824e 0x2bc13b46818366) (w 0x13442f6468d84f6 0x1d2617f83f48bdb 0x119a0a4c1490b29 0x5e40e84771832a)))) (q (q (q (w 0x2126222846a9083 0x7723e1c7c309ad 0xdc224cc4990362 0x944155484b8642) (w 0x213e0558012909b 0x91a428c215097d 0x5e411c48538302 0x215e0d8849c90ab)) (q (w 0x15c242cc18708b5 0x11c242dc1e906ca 0x108242ec4770362 0x13cc278885f865a) (w 0xce60fd833890c3 0xab2431c19504cd 0x12c382486583d2 0x1c1626487588097))) (q (q (w 0x854243829b09e1 0x132425d84b90166 0x11cc19284768eb3 0x18c036855c864b) (w 0x16f402f856c90cf 0x13541d8486790ce 0x4ac0894869818a 0x21b614885a890d7)) (q (w 0x189c2dc813f0acd 0x30e26a80c290df 0x21c62de80ff0b49 0x852439c48308e5) (w 0x12e425d80b30faa 0x188c03685b890eb 0xf4346852a90ef 0x9ec0ee81db003e))))) (q (q (q (q (w 0xf43df48798332 0x1a343dfc1dd03b6 0x21f60cc887b84f6 0x12a243fc3770959) (w 0xd5421a488186ee 0x221607e87549107 0x116a014c2e50051 0xa6c41148878892)) (q (w 0x66438f827a9113 0xffc20085b09117 0x223e29a84a0911b 0x224630a84010b39) (w 0x167a449c47f0939 0x67c13d48958ec2 0x226626484f0912f 0x152a44dc1a70545))) (q (q (w 0x2234379454b8982 0x119e22284668de7 0x213c00e802303bd 0xca420a8420909f) (w 0x21e220ac3a30fb2 0x21ca43cc1b9036e 0xb5c1b8489d833a 0x6c40db81da913f)) (q (w 0x135412f85b49143 0x125c0e848a38b7e 0x17c438885bd10ce 0x16cc0bc85bb05aa) (w 0x116424e81e303e2 0x12342f882f106da 0x13c420a84f4914b 0x12342dd87ed082b)))) (q (q (q (w 0x2296452848d0936 0xfa4453c3671061 0x22ae1b682d89153 0x14da456c80f0621) (w 0x22be16c83090912 0x14dc29583090fd1 0xb942dd81b10346 0xe0429547e985be)) (q (w 0x11dc192830d05b2 0xb9422485bb0fd2 0x132c45747e985be 0x11242dd87e90972) (w 0x6c423b47e985be 0x22c622488af8a6e 0x22ce17480090175 0x22d617383830a55))) (q (q (w 0x112416987fd115d 0x22d445984cb0fd2 0x14aa457c4cb0fd2 0x115c40380270422) (w 0x22bc25f8449113a 0xb8c3bf40278892 0x12ec45a80b30a56 0x11242dd80270972)) (q (w 0x22b426b40278fd2 0xc9400685bb0972 0xb8e22480270346 0xbcc22b823b09b9) (w 0xc9417184cb05b2 0x112401385bb0346 0x11cc43c880685c7 0x11242dd82150d16)))))) (q (q (q (q (q (w 0xb8c013800d000e 0xb6417087fc85c7 0x1fa42dd8477064a 0x11241718751097e) (w 0x9e33c80270346 0x13720d1c0450229 0xa9427b42e18786 0x97426e42e38fb2)) (q (w 0x13de20087ba85e7 0x163a345c2ff0cdd 0x198a3ddc6610796 0x76a3f4c5910796) (w 0x2ac10c47fd807e 0x1ab2055c2470486 0x1ff40ef4219835a 0x21e601385c48ffb))) (q (q (w 0x17020b2c26102c9 0x1a26344855d02a6 0x9a2456c1350ec1 0x13ea457c28b01fe) (w 0x125434348b3892a 0x112e164844a8d0f 0x21ba056c2c70159 0xd8424d486f8d12)) (q (w 0x148e15f852286c3 0x1d922a7c4510a9d 0x134c3e147658296 0x1f4003807e8f87) (w 0x11cc023830e80fb 0x12543b8407f88e2 0x1d36249874c8ee3 0x19e4224876905d1)))) (q (q (q (w 0x22d619583708ed3 0x22de32983550aed 0x12fa45cc321061d 0x10c3df48bb8162) (w 0x10962128552917b 0x44a45fc1ab0d95 0x6740ed40a98152 0xd941b181669183)) (q (w 0x230e11d827682cf 0x912462c1fb0561 0x6c413b48c7819e 0x76646181d89193) (w 0x1472461c399099d 0x114089451d8a12 0x9ea465c68d04f6 0x56c15a48cd8532))) (q (q (w 0x9d60878274919f 0x83c40080230489 0x234613f82769003 0x1c7a469c20f099d) (w 0x76a46ac27d007a 0x235413b48d783e2 0x23660d987fc91ab 0x90a46dc0d10489)) (q (w 0x152c27448dd8302 0xacc26e454b87e6 0x136441984dc91bf 0xad4045807a91c3) (w 0x3424e81b90932 0x61c06a81fb0942 0x116411f802304c6 0x10ac1dd83bf09ba))))) (q (q (q (q (w 0xbbc1e286aa81ab 0x19ec21a831d031e 0x2160428087055e 0x2312043c1990d19) (w 0x132426c418f8542 0xbbe17f864a847f 0x127218ec2ff0e8d 0xefe24683bb83f6)) (q (w 0x16242ff84d30e39 0x2fc2c444998cb6 0x134c11a471d818a 0x4342ca48e3840e) (w 0x3042ff41038206 0x17f238ec71d0afe 0x15c2472c6051006 0x19d2473c1370276))) (q (q (w 0x1714474c495032a 0x1282475c66d0aea 0x1b419f48ed86ca 0x23c6062823691df) (w 0x23ce12881390555 0x23d606480cd0025 0x74247bc06d0c95 0x1c9a47cc49700da)) (q (w 0x135432d472786ee 0x130440448fb89a6 0xca47ec4e90866 0x193a044c2f70112) (w 0xad247fc497092a 0x83c25e490183e6 0x17fc38e88e29207 0x24160c088a08e3b)))) (q (q (q (w 0x1412483c4290c91 0x6e443d4909851e 0x1024202852c9217 0x102625280aa880b) (w 0x1a8246ac1a511a9 0x112447d490d821e 0x42608484fc921f 0x1462488c1e30aad)) (q (w 0x13fc32d491383c6 0x11f6281847c89ff 0x1f32281c36f093d 0xc2423a47cd85f2) (w 0x81c3ba49158902 0x16fc2ff86250cb6 0x1fbe3f78654922f 0x18dc3da8913111d))) (q (q (w 0x1fbe2df82850fde 0xf0c40986830dd1 0x19540a0863709ba 0x1ba612885890496) (w 0x1ba4489c3eb09b9 0x1fbc12582510b12 0x245c2df86250bfe 0x8bc13446e98c26)) (q (w 0x245e2b585be8fdf 0x2ee25f87510175 0x223a48cc2ed0a45 0x196422481f50ea2) (w 0x1f9425f491b8926 0x247641384348fcb 0x192248fc3ff03ea 0x247c32a84291236))))))) (q (q (q (q (q (q (w 0x8a248dc6e90c6e 0x4343f249218a8e 0x248e42b81dc8fcb 0x153a492c15f0d6d) (w 0x80c18a838905da 0xfcc27484350866 0x80e1ff82690eaa 0x14d2493c10d094a)) (q (w 0x57c3d349298f6a 0x7d42a584030b4e 0x17fc4938655021a 0x81413649278c6a) (w 0x8a432c852308c2 0xc54176890f0712 0x10d43f283f30866 0x195c31a83ff0eaa))) (q (q (w 0xbb62ff810d094a 0x13ec17689250ca9 0x249c13f828b0b4e 0x55c3d342ed8b7e) (w 0xae015808288c3 0x1ba4309891b05d9 0xbb60f684608107 0xbb438e824b0d91)) (q (w 0x245c13f828b0b4e 0x196c2ff82070b7e 0x20e37480830c26 0x4ec2d382ed0b11) (w 0xa7c2d34523826a 0x205238ec589025e 0x20c37481ed025a 0x16fc0f682b50e3a)))) (q (q (q (w 0x20e041812d0dd2 0xa1404182010ad5 0x1ba62df86130c4a 0xda41b688130f55) (w 0x7cc467471d8942 0x1ba4291891e8f4f 0x9fc2b545238b7e 0x804309815f0d6e)) (q (w 0x19542df86e90106 0x22bc2d345238a46 0x20c10086130a46 0x123424e40838b7e) (w 0x77c1a5845a8a47 0x15ae0f885228697 0x10ca041c0830cba 0x13242f046e99012))) (q (q (w 0xe2e1c581968f57 0x13ca3bec4c90ef9 0x1fbc15547e58992 0x99e11982668fdf) (w 0x244432e4809839a 0x18942df8141119f 0x15f6260857c9223 0x16fc0a082850fe1)) (q (w 0xe7c3a749178c4a 0x18dc48dc4d909ba 0x19544888917123f 0x125c48349118cba) (w 0xdbc3a549178bd6 0x233c09e856f124b 0x184c48885bf0c4a 0x18dc3da888e924f))))) (q (q (q (q (w 0x17fc27d88fb1257 0x184c4888917124e 0x8c40e649118106 0x1ee427f45198a32) (w 0x17ac2ff84950cb2 0x150c26087e689ff 0x94c125850509b2 0xa243a185890932)) (q (w 0x81c45785a704fe 0x17fc32c87b90cb6 0x94e32b85d50cba 0x13fc0c8848308e9) (w 0x125432c87cd04a6 0x20c2f5861309f2 0x197432a85bf1222 0x99e13381d284a7))) (q (q (w 0x192424cc1e311d9 0x1b402f856f1012 0x184c04185eb04ce 0x422133c5ff09f6) (w 0x5ec263826d020a 0x74c0be81058466 0x17ac2ea86570c6a 0x732084c2890bfe)) (q (w 0x18d408241cd8932 0x73403485d50cae 0x1b402f86490ade 0x13ec13382890212) (w 0x197404185eb0bfe 0x243c40341058c26 0x4140ca865909f6 0x20c2f585ff0c26)))) (q (q (q (w 0x42647d84fa820b 0x4162df82530209 0x7360e781e31255 0x16fc0e6806d120d) (w 0x5f40bd8728839b 0x1ee432c41938326 0x41448b81cd032a 0x73604185eb0c26)) (q (w 0x73448b81090bfd 0x127a082c083020a 0x22fc23881098682 0x19240e6c47f0892) (w 0x17ac24a84970cb2 0x16fa119c1050106 0x122c16c42538282 0x135c24e86ed072a))) (q (q (w 0x8bc25e82a903c6 0x99e26486370402 0xa262ff890f0eb1 0x99c14488630cb1) (w 0x41411985ff09f6 0x8ce30980830bd6 0x20ac133c4cd0e21 0x125c324847f0936)) (q (w 0xe2c25842898c6e 0xaa62a881750956 0x93426385050a1a 0xa2427d438b849e) (w 0x12ae47d88b30cb2 0x20c2f585ff0466 0x11243ac4233820a 0x8ce11986248963)))))) (q (q (q (q (q (w 0x111422487710cb1 0x1f9423c841b0aa6 0x196220dc4c91132 0x12aa144c4950512) (w 0xa0c2d3827f0836 0x17fc30986250466 0x20e08280830bd6 0x1a603480650989)) (q (w 0x412059c0b30429 0xaa2041c083077e 0x11fc24f41058a86 0xaa61b184a08467) (w 0x1abc1ff810d0a95 0x14e41e944ab821a 0x6dc23a44c58a16 0xda445544ff8356))) (q (q (w 0x184a2eac4a10a87 0x92c48f4635919e 0x197414286350556 0x1ff442746358c26) (w 0x195e0c088530486 0x94c31ac6350c49 0x15ac357c6550c4a 0xdb425046ed8bd6)) (q (w 0x1d6639c84f48e87 0x6cc3cdc79b09e9 0x11fc34b8893069e 0x1f9e0f185228f9b) (w 0x99c1714809855a 0x123424d837d0efe 0x169c20d844b08aa 0x1f34404827f0506)))) (q (q (q (w 0x1bb432a86130c6e 0x1372171c6af0c4a 0xb8a1bec25f07da 0xb8e312865504a6) (w 0x9aa1f6c3c30d85 0x1ecc23a441b850a 0x13bc21c84d68d5f 0x1bb629a849a8873)) (q (w 0x18d431b8439099a 0x10e631a848d05c6 0x4e431ac3eb0b11 0xb8c21c86250b7e) (w 0x7f438a849c8f67 0xdbc3d9844307f2 0xb8c2df813d0ade 0x19741428439025a))) (q (q (w 0xf8a38ac6250c26 0x10641b784430fa2 0x4e42d3856f0b12 0x1c542df8133027a) (w 0x4b417186250c6e 0x4cc2df42e38872 0xb8a21cc5a70833 0x124c32847158692)) (q (w 0x6c07b47b38cda 0x69408888cc8f9b 0x6960d287f88fa3 0x1e0a3fcc1ab1199) (w 0x4b43b1480986ee 0x213e0d781289057 0x22ae14c8863919a 0x1c02355c31b0d55))))) (q (q (q (q (w 0x9f6121827d02f2 0x6e4380c1b104f5 0x233e1078702917f 0x13ea483c29904f1) (w 0xafc1da490f8de2 0x1cdc38449118576 0xc642a34917813a 0x249e25a8806923f)) (q (w 0x78c0f487bf0139 0x24b60d5849c9257 0x24c613b892f8362 0x78c0e181db0139) (w 0xc64272493382f2 0xf14202852d086a 0x7ac15743198792 0x117c2a341eb849e))) (q (q (w 0xf241e2844f126b 0x10cc21a84e5062a 0x130449bc3ff0eaa 0x13941ba89349273) (w 0xd5c1ac875507e6 0x24ee1ff843509f6 0x170a49ec2e10ec5 0x6640d0809d092a)) (q (w 0x2506096893c927f 0xaba4a1c4950139 0x1ad400589459256 0x80413987930ac6) (w 0xddc2a789368d6b 0xd5c1f98911044e 0xf141e480c5086a 0x1254302493787fe)))) (q (q (q (w 0x251e0cc81a1013a 0xabc0e181990139 0x9dc27d894711e2 0x444087811f0d6a) (w 0x1c3443141c3825a 0x25120e1c12d0386 0x16ec08784fb127e 0x157414c88630d6b)) (q (w 0x250412580e70386 0xfca0e1c155025a 0xffc431c4330756 0x3a4427494181fa) (w 0x213e14c827b09ba 0x250442780e71155 0xa4a0e1c12d0386 0x24ac12682ad0a3a))) (q (q (w 0x99410082730f26 0x2c26a85dd0cd6 0x19ba28ec60903d6 0x6640d0809d092a) (w 0x147413b884f89f6 0x47c351860909aa 0x45c0968111021e 0x14762e381550aee)) (q (w 0x24ae11c89330559 0x135413d827f09f6 0x4b44278201018a 0x182448385c709aa) (w 0x24ea0e1c1c30a3a 0xf241ab86690a9e 0x10d415e837506ee 0xa3c3aa83f30866))))))))) (q (q (q (q (q (q (q (q (w 0x97c28ec3ff11fa 0x14ba499c20f01fa 0x24cc4a0c4d108ca 0x24ce12f86eb041e) (w 0x32c1e187cd048d 0x4b4499853f1056 0x24ea3e6c25f0dd6 0xb04260873b1282)) (q (w 0x136c29f82b90a42 0x90c07280cb015a 0x44408e87cd048a 0x1bac0aa812d01fa) (w 0x1dc04e411d84be 0x22aa03bc1e303d2 0xae612f84db01d2 0xae446980b71155))) (q (q (w 0x70c08e8521920e 0x44423286a2823b 0x14843e6c25f0dd6 0x29208ec1c3023a) (w 0x3de26d80f70996 0x70e26a84d10c0d 0xcc2290c0af0225 0xc404682d90e46)) (q (w 0x136c07b84c10996 0x23609682b3001e 0x85a07bc29111f9 0xec06c86f3011a) (w 0x2bc2908007008a 0x23608e816b0752 0x9dc13f86f311f9 0x440d585d48a43)))) (q (q (q (w 0x16ba391c4bd0996 0x23f4148882b8d9a 0x1bcc08980b10e46 0x1692391c04301fa) (w 0x1c8c29049338522 0x4740b5812d011a 0x142c299835a811b 0x19ac32283f5062a)) (q (w 0x8940c686aa86b7 0x46415682ab0236 0x3f41ad422584fe 0xccc1e483c50102) (w 0x1bcc21684350866 0x6cc2ea450b8752 0x69c2fa452184ee 0x14ce24984970cde))) (q (q (w 0x5ac096808d0a15 0x1bdc2cd408d823a 0x62422f847c8a17 0x24442cb84fb0452) (w 0x1d5418a84d511e2 0x10cc2d5828f0792 0x10d437b82af0556 0x1b34379850b018a)) (q (w 0x9da2fac0fd0de6 0xaac0f1827f10ae 0x13543c98201055e 0x23412585f50c12) (w 0x1eba046c11d025a 0x1aae20185f58522 0x1652366c0270dad 0x4b404685c70d56))))) (q (q (q (q (w 0x141418c408d823a 0x136c26084e5089e 0x23f218cc4330786 0x1c8e13d86ab84fe) (w 0x6840cc89430b59 0x3dc26a872309f6 0x474046812d0de6 0x166c20680f68e47)) (q (w 0x1c8e08e812d0e46 0x80449dc4d50f25 0x92c381850b128b 0x23408e812d0e46) (w 0x25262fa85948e47 0x2234391811d025a 0x13544274723823a 0xd6a427c27f04f6))) (q (q (w 0xfcc219838d0792 0xccc08084350232 0xe360dc87ec86b7 0x194c27d853304f6) (w 0x5ac040884f06b6 0x171c26a85b1025a 0x23439186090de6 0x1bcc21a4081823a)) (q (w 0xd6e3bd84da811b 0x9fc14886851055 0x1bcc089804311fa 0x4b412f86eb01fa) (w 0x1d8c1e1835a8a67 0x83c2d784d106ee 0x9fc14882790402 0x4b437988fd04be)))) (q (q (q (w 0x19c21adc53304be 0x1a8a299c20f1012 0x91413b80cb0086 0x7f42ea47238dd6) (w 0x14ce37985328bab 0x10cc1c383c90449 0x3c29086f3086a 0x1c8c06582710d46)) (q (w 0x97c375812d048a 0x16c42ee866b0c8a 0x14cc1ad816b01fa 0x1e742d8422586b6) (w 0x233c33885c70de6 0x474040835b044a 0x127c27f862a8103 0xddc114847908be))) (q (q (w 0xbe418a834f06b2 0xfd421a83f30866 0x18a407e83ff09f6 0x684315411d8c3e) (w 0x66404e84fb092a 0x47413d83a90d62 0x1aac1d486b10ace 0x92c3c942258c5e)) (q (w 0x8941d486b10bf2 0x18bc1ff85b90402 0x1ac42b3811d120e 0x4b40aa862f0752) (w 0x13ea112c16b023b 0x24d411442718dc2 0xdd41bb83150792 0x10d43e583f50866)))))) (q (q (q (q (q (w 0x187c314810109f6 0x18bc2cf812d081a 0xea4358811d0b72 0x1dec15c411d8102) (w 0x18b436383770f06 0xae61d48201041e 0x32c35281111155 0x97c375824501c2)) (q (w 0x18bc1ff82b881c3 0x20408e816b01c2 0x83c3ce862c81c3 0x5542cf840d0b72) (w 0x234447e42b98c5e 0x1c0c06586a50086 0x1bac09682b9048a 0x5542cf840d04be))) (q (q (w 0x20408e80e10c5e 0xc1423e84e48103 0xddc27e838505fa 0xfcc1fa837906ea) (w 0xb9444340e1898e 0x1e40f0411d8de2 0x47443f866283c3 0x5e407084e103c2)) (q (w 0x5448482390aa2 0x10b4127824d1256 0x9cc3c984fb0d4e 0xea407e8111021e) (w 0x135431c85d70cbe 0x5610085c1018a 0x135427d88550239 0x1fec37840e1818a)))) (q (q (q (w 0x1f4415684fb04fe 0x1e4445407780ee 0x84c03b86a701c2 0x1de10084d5025a) (w 0x12b403cc4c109b1 0x135411a824b01c3 0x4763318377018a 0x15c41d4842d00ee)) (q (w 0x5410086010b82 0x117200ac601025a 0x17c03bc1cb02f2 0x60c22e41cb83d2) (w 0x9dc0c881cb013a 0x444087811f0d4e 0x542e0842d120e 0x199431383a902d6))) (q (q (w 0x136200ac0810ae2 0x1bcc3c9824b0e5e 0x198a08fc4d50cca 0x72e2a587cb06ee) (w 0x1bcc373811f0402 0x210a08fc5a90cca 0xa4408f41e18116 0x1704332811f8b52)) (q (w 0x189c300801502aa 0xddc07040158102 0x804107866309a2 0x44406586a681c3) (w 0x3843758907048a 0x5ac00a825f0102 0x8d612f80e08427 0xae626086f309d1))))) (q (q (q (q (w 0x8d412280e509b6 0x5542d4829104be 0x20410986650c4e 0x1ee43374015802a) (w 0x84e13083388103 0x6844874015802a 0x12d426c42fd8332 0x684403844b100e)) (q (w 0x48c090827b0332 0x108a182c01502d6 0xc1600a830502aa 0x48413d893f09f5) (w 0x48413c435b8246 0xe1e21183758246 0x245a182c015060a 0x25142b189470332))) (q (q (w 0x48c090827b0322 0x92c00a816b044a 0x142c2fc4225860a 0x24ec304440d928a) (w 0x8041128155081a 0xe1c182824b025a 0x228c1ad4225802a 0x1bdc2ca435b8752)) (q (w 0x8942e385b906b6 0x5409683050496 0xc161d188d2844b 0xfe4096825f0dd1) (w 0xe1c00a8225060a 0x55c2114225802a 0x9ea112c015044a 0x1354091812105fa)))) (q (q (q (w 0x52091c015044a 0x1802091c1230846 0xe1c1128123046a 0xe7c4694015802a) (w 0x85a091c4d909ba 0xa7408781210fca 0x13242258806844b 0x24a17ec6930342)) (q (w 0xfe407681b70eda 0x1b0c44c80710076 0x85c0b581130fca 0x4b413780af044a) (w 0x6c427a403b802a 0xec17e827a842f 0xc161e180150536 0xecc1d7823f0b89))) (q (q (w 0xd7c1a682db106a 0x3bc00780711026 0xec089816b1196 0x9cc13780af044a) (w 0x1d6201dc015025a 0x217c44c40718362 0x1c413d40ef8fca 0x5414d8015025a)) (q (w 0x1f9201dc3050076 0x17b4219862d07f2 0x2254062812d053a 0x1c609685b90bf2) (w 0x158c39b81910e11 0xa740aa822504f6 0x13542da8835013a 0xc14038803b09f2))))))) (q (q (q (q (q (q (w 0x47201dc015025a 0x543c9824b047e 0x1c630084d50402 0x170208ec29b01dd) (w 0x9da01dc03b00e2 0x85e1ba8071842e 0xec14d82fd04ed 0x1fe43bc403b802a)) (q (w 0xfe409084ed086a 0x136c14e812d0f22 0x21fc2e2427384be 0x3841e1827285fb) (w 0x9ce01d825f002a 0x4b421983f90f21 0x44444b4305853a 0x97c3758941069b))) (q (q (w 0x97c18280e086b7 0xee01d801504e6 0x38626d84c105f9 0x5414e803b042d) (w 0x85e246849e8077 0x54139c36503fa 0x1b1200ac03b02d6 0x8c40e8403b8536)) (q (w 0x249c41942fd8cee 0x19da182c4d909ba 0x4b418283758496 0x97c0914387813a) (w 0x20dc13d4387870e 0xa2402f81e9044a 0x1f643c84225853a 0xa74112837d075f)))) (q (q (q (w 0x2740aa856f070e 0x100447e42258c6e 0x1fc42d382910caa 0x4721c3c5a70522) (w 0x13ec47d86c307ca 0x47621585ff0512 0x5ac206c1fd11d9 0x5431285bf044a)) (q (w 0x1dc00942258856 0x9dc362810f0322 0x17c3d7827f04f2 0x4b40aa856f03d2) (w 0x10ac1ff85bf0c6e 0x189432a812d070e 0x5404e865d0856 0x23ea03bc2250856))) (q (q (w 0x9dc0d884fb1132 0x27414485ff0536 0xec35043878856 0xe1c12f86eb0f42) (w 0x10ac00a822500ee 0x1de23f8572802b 0x89624a847f0c55 0x23221c3c1fd0465)) (q (w 0x218c27d44238536 0x131e23f86f088bb 0x10b2270c1b11041 0x1c02285c3a9002a) (w 0x11fc47f45218536 0x15461fc82b28a67 0x1484349c92d04f5 0xa6c3c845218536))))) (q (q (q (q (w 0x1aae33b85708d43 0x10b2374c3ff1105 0x15da380c0150d36 0xe9c052470987fe) (w 0x188c33b856c814b 0x10d40f188268e47 0x220c2b3472f855e 0x22fc349472f8e5e)) (q (w 0x1d661ff85c68d27 0x14ec18b86290595 0xe3c1e9833b0cee 0x1e3c2a482bb05d6) (w 0x1c243ac8355092e 0x27443387230e5e 0xaec35586268577 0x142c00a812d01b6))) (q (q (w 0xaee380824b013a 0x194c31186f70b49 0x24c01e81128a17 0x127c0d881bb0d1a) (w 0x10d413f81e3069e 0x2482049c2ab055e 0x10cc1c482fb06a6 0x1cac3e58755086a)) (q (w 0x167c2fc84fb09a6 0x18a430f862f0b72 0x24e24b80fd0126 0x22fc089c1fd0939) (w 0x4b4379850b0126 0x1bdc2d44093813a 0x55404986650c4e 0x1c0412580ed0576)))) (q (q (q (w 0x219200ac015025a 0x25242e3409384fe 0x134c367857481db 0x134c1f782208577) (w 0xb2c28b844d0cd2 0xbac1e9853b0a72 0x10dc15e8317071e 0x125c1aa833b067a)) (q (w 0x125c23f88e48443 0x13d4090852087a7 0x540b5829d091a 0x44e29981128243) (w 0x1082285c4010e55 0x14b228bc49f06d2 0x145a203c40b080e 0x178424686a10746))) (q (q (w 0x4840aa829b03fa 0x97c3804015802a 0x43c0094015802a 0x102e1fc86a08243) (w 0x125441283ff0101 0x24dc3b14081813a 0x15d43038671021a 0x137228bc4f90c36)) (q (w 0x14862b286770496 0x19da299c2b30eee 0x177430482070716 0x1c241ff866b0c3a) (w 0x20428b83770a66 0x20604e849509f2 0x19942b888470c29 0x145e086845c8717)))))) (q (q (q (q (q (w 0x182229cc4470bed 0x14e428b83ff088e 0x4b41c580810a77 0x15d21c5c015013a) (w 0x15cc08684b10e26 0x1cdc02f81c70aca 0x17b430d41c7892a 0x31429084b10786)) (q (w 0x135a290c5f70c32 0x1c6c245863f1026 0x13242f383f90e66 0x2122a4c09d092a) (w 0x19dc1268697069e 0x1904334866d03d2 0x179e2ba86070bb6 0x81c11c81c504d9))) (q (q (w 0x18120e2c4f9018a 0x14cc1fc81c50f9e 0x4342a485e706ee 0x27424a81c70a42) (w 0x7a44748604838f 0x13540e185630962 0x71c0e1c53909f6 0x10520e3c2e3013a)) (q (w 0x131c13f849b06c2 0x15c426a84fb10ca 0x4b40e3863b0c02 0xb8c1c5816b013a) (w 0x1d643ed438b802a 0x14ce45284158b8e 0x4b41c585c10b6e 0x17d42ce438b802a)))) (q (q (q (w 0x70415645498c3a 0x1aae086868d84d6 0x2742a487018db2 0x1c4c28b85388e27) (w 0x199408f86008e27 0x47e17186f30e26 0x1864389c3650d2d 0x16b425886da8e37)) (q (w 0x12543468283038a 0x1c4c302472f821a 0x1c6e24a871b0e5e 0x145c20084470b35) (w 0x14e604e871b0a72 0xdcc12583ed10d1 0x64c26484bd11e2 0x9a413586630402))) (q (q (w 0x185426a82830df2 0x18e430085a90dce 0x47c29c865f0bae 0x1eba1f6c2e3013a) (w 0x16542db82830802 0xe2c0aa83ed0b82 0xe2e2168015025a 0x92c282840711bd)) (q (w 0x17340e882af02f6 0x18b229cc6170c1a 0x12540e2862b0f72 0x17e42dc810d09f6) (w 0x1ac4171860b013a 0x237a1c5c0150716 0x18741ff825f025a 0xd0433e87108e37))))) (q (q (q (q (w 0x11fc33ec697099a 0x1d5624a861909b2 0x1c6e12f871b09f6 0x744147818b0631) (w 0x17c0f488650cee 0x1872147c4f907fe 0x134430d828f047e 0xb8c09685b70e36)) (q (w 0x159430685cd04be 0x5404e838b085a 0x15243aa845c851f 0xb8c09688910202) (w 0x962306c59d04be 0xabc0e8828d0316 0x1834216471b855a 0x27414781550b6e))) (q (q (w 0x1aaa147c38b002a 0xb0c409460d850a 0x1aae33786790b92 0x80425a810d0e7a) (w 0x3941f28245099e 0x125412f84dd09b2 0x19f426c473d813a 0x21fa03bc57300ee)) (q (w 0x11fc31f467d89f2 0xfe441884f51026 0x9fc33d8433069e 0x7a441483c3055a) (w 0x4b424a873d00ee 0x145a39ec25f013a 0x1124355477b8e12 0x19bc26886710fc6)))) (q (q (q (w 0xab414288e909f6 0x1aae04e877b03d2 0xfe43bdc47f09e9 0x1f1411f851711d6) (w 0x1e0e12f82ad04fe 0x804136819500ed 0x20a4072810d048a 0x1cf4355878303d2)) (q (w 0x54171809d025a 0x1aae147838b04be 0x16b2380c7010139 0x43434682830e26) (w 0x1c4e04e84950e02 0x16ba39ec6f30a2d 0x9fc3f287838f8a 0xfe42008499055a))) (q (q (w 0x1c4c39e84998a2e 0xb8c09686ab02aa 0x1272355c28f002a 0x1c74328478f916a) (w 0x1aae355842c8f27 0x14ca1b0c3610fb1 0x13442d74533825a 0xa3c35585328f3b)) (q (w 0x11e437984ea851f 0x7a42b8849f02aa 0xa1415681e310b6 0x126a299c12d0cca) (w 0x18ec26384d904ce 0x1f1411f866284cf 0x14cc133825f098f 0xe2c12f82e3013a)))))))) (q (q (q (q (q (q (q (w 0x14ce00a828f0c2a 0x9a4155821b04b1 0x15c40aa85a901fe 0xa1415681e903ca) (w 0x197c116812d01b6 0x131c33246ab8bae 0x14cc32584970d56 0xe2c12f82e3013a)) (q (w 0x170400a828f0c2a 0x183427d428f851e 0x14ce141868c898f 0x204c0bc86c30155) (w 0x644330891503a2 0x97c02f867511d2 0x1372055c1e90c76 0x39612f824501ca))) (q (q (w 0x9b440981911229 0x1884072820109ba 0x434343862b04be 0x204c3f1467580be) (w 0x18ac27d89150d8e 0x9b40c881950382 0x159c33a80e50402 0x18ba0e0c10d0c42)) (q (w 0xd941008697115e 0x145c24a862b01ca 0x7040aa859f0802 0xb8c04e842d025a) (w 0xa3c30586270716 0x39614785b9002a 0x18740e0c2a50fc9 0x220c1fc83ff0442)))) (q (q (q (w 0x2104123428f81b6 0xa3c2fb80cf04be 0x18440f484970752 0x219c09685650856) (w 0x1942147c16b0856 0x1f8c22284c10dfa 0x23fc2fe880709ae 0xf7c21584f9092e)) (q (w 0xbf617e84fa8717 0x219c2fe856d03d2 0xbf430446758856 0x88217ec1e90aae) (w 0x137c44183f90382 0x6441e986ae8383 0x70447481cf0c0a 0x36c0f4835505fa))) (q (q (w 0x80e14282028383 0x134c10182bb0aed 0x158c2b4810d09f6 0xea41c586750382) (w 0x7061ef842b10ce 0x704110c25f0d35 0xa1425541c1813a 0x4b40e0828e8577)) (q (w 0x3940b58015013a 0x14142698104851f 0x9a425882810cc6 0x197c300817b0326) (w 0x199433086390bae 0x414067878a820b 0x73c0e8884702f2 0x125c08681e911d2))))) (q (q (q (q (w 0xa3c30a864b0ae2 0x5404e812d10ce 0x14e2082c0e50856 0x5ee15782ad0446) (w 0x5ec0c9c1e30941 0x18720bdc435069e 0x97c0f180f70466 0x36c0bd85f70e36)) (q (w 0x10d41a786170b9a 0x1cac21a861906a6 0x167424b806d1122 0x44c32940f78c22) (w 0x44e21584970c1a 0x27c18d84a71231 0x9a421a84330712 0x100427b84fb0236))) (q (q (w 0x193443885a50506 0x16c20bdc42b0752 0x134c2d782030d9e 0x82a101c5a10b36) (w 0x87c253822f0c06 0x9a408c809f03ca 0x100427b82ad0556 0x88404fc2030506)) (q (w 0xf7c089810d09f6 0x14cc0bd4203813a 0x3da0bdc42b0b4a 0x5404e812d0406) (w 0x4140aa80e50856 0x8bc463860081ef 0x80427d82ab0496 0x1b9c24b828304d2)))) (q (q (q (w 0x3dc30a864b0b52 0x274096810502aa 0x3de072842b002a 0x13ec26986cf0b89) (w 0x8842da4105892e 0x155c2e383df020a 0x2740f4842b0b7a 0x3dc096855d0b6e)) (q (w 0x3b2082c0e5002a 0x5542ca8401114a 0x4b407b85c1020a 0xffc3e7862e81ef) (w 0x18ac1aa843507f2 0x5ac1aa833b05fe 0x188c313812d0ace 0xe2426241058856))) (q (q (w 0x18a421a843306a6 0x1d1c17d84010c3e 0x5542cf840109ee 0x188c3708877020a) (w 0x3dc313860b0b72 0x27407283a90856 0x5606d812d002a 0x1dc26c89390aed)) (q (w 0x13e40a088f10496 0x80438340e58ad2 0x1eba07bc239055a 0x1ffc13f829d0e12) (w 0x15cc07280fd020b 0x1cdc02f81c90ade 0x39604e84950282 0x237a0b5c3ff0631)))))) (q (q (q (q (q (w 0x19e433841c98282 0xf0c1d985ed05b6 0x7241ff866f09ba 0x19720e4c4f9018a) (w 0x7260a081c9127a 0x179c1bb840b07e5 0x12540e48289047e 0x50404e86770496)) (q (w 0x72401084dc8393 0x50404e86770496 0x17b41e187c28393 0x11542ba844506ee) (w 0x43c29f82e50f72 0x158c06287fb0ffe 0x9fc0e4856f0ae6 0x396072809d092a))) (q (q (w 0x1dc126816b0aed 0x15bc2b4855f0ac6 0xaac0f481e50496 0x12540a080e5055a) (w 0x147c14940e5813a 0x5f4488883d02d6 0x99406280f702de 0x92c0f581e901fa)) (q (w 0x3de0a086770446 0x92c07b82890609 0x27427c81410cee 0xab407e827f04f2) (w 0x3de04e81e90282 0x15ca0b5c9471199 0x3f40b580f7020a 0x125408b814101ca)))) (q (q (q (w 0x24f42bb40e5813a 0x1b14160407780ee 0x3de10788010176 0x1f34082c12304f1) (w 0x504156827f04be 0x10ca08bc09d03d2 0x45c26e83c30816 0x97c0a084f90a3a)) (q (w 0x45c14488e0822f 0x504156827f01ee 0x2740f4825f0dd6 0x41612f8104822f) (w 0x19b2091c1410e41 0xa220b5c52f0ff6 0x1364260816b0cfa 0x9e4082820108ca))) (q (q (w 0x45c07e812301ee 0x97c375807703d2 0x50404e849501ca 0x416301825881cb) (w 0x88c082823109f5 0x19dc156816f0316 0x17c0f4814103a2 0x111c2b1411781b6)) (q (w 0x45e04e81170ade 0x48e0f481410559 0xdf449e83af0cb9 0x3dc27d835b0c6e) (w 0x1bac0a0812304fe 0xd6c27d416b84be 0x15bc12f86eb01ee 0x39408b816b0532))))) (q (q (q (q (w 0x237a072c42d013a 0xdd40a08117911a 0x1dec2d6416b8282 0xf0c159876107f2) (w 0x62e0a0867682df 0x92c26e809302dd 0x50424a816b0316 0xf142194093813a)) (q (w 0xd5c1ac84070a52 0x93c042850502ee 0x2164328677051a 0x180c2e5871b0b35) (w 0x17c04984470282 0x39404e80db03d2 0xddc3f185748127 0x13ec24a83f30ae6))) (q (q (w 0x40420087610786 0x24c2b1855b09aa 0x24e0728141013a 0x92c148811d0cb9) (w 0x169c0f48677055a 0x50404e80930ade 0x7a4042409381ca 0x219c2b685a50bfa)) (q (w 0x192431885d30c9a 0x39404e80930282 0xd3c34b85ac810b 0xf0c219867b0802) (w 0x27424a811709ba 0x1c6a049c25f0282 0x1f142ed85af0cd2 0x24c091827f01ee)))) (q (q (q (w 0x17c0f4822d01b6 0x97c3758141013a 0x169c20088de822f 0x45e0a0825f022e) (w 0x240a03bc49500ed 0x47626486c30622 0x40412f807708b9 0x45c2ad84010ade)) (q (w 0x19ea03bc141013a 0x1da41e188330fba 0x23fc1be84d909ba 0x8b406d871b04be) (w 0x2740f4864d0ba6 0x219c2b685a50282 0x274072808500ee 0x21648f84e480ef))) (q (q (w 0x1152072c4e10845 0x13d208bc2c90586 0x208a072c7e501ca 0x5be258816b8342) (w 0x3be36183e501dd 0x1de216840d00ed 0x726375829901ed 0x72427d829906b5)) (q (w 0x204c1af80908393 0xbc06580f900ae 0x67c466409184be 0x2c04841eb8222) (w 0x40422e409180ea 0x1d40c280288407 0x2432014c02f0196 0x22fc24f40758222))))))) (q (q (q (q (q (q (w 0xee107803a843f 0xa624a80290a61 0xa6413d81af0249 0x8be48484048447) (w 0x20203bc7f500ed 0x2408a40818282 0x50429d4233800e 0x10b2126c07705c6)) (q (w 0x7f43e3424f881a 0xb8c127808084b3 0x131c351408180ee 0x932127c1410d52) (w 0x10340e340818102 0x20403b842d0282 0x71e40984dc8103 0x93619880a30345))) (q (q (w 0xa0612f881f038d 0x1aa41ff810d10c5 0x3c00886a3049e 0x27414081410016) (w 0x10b4040807705c6 0x13341be82d8849f 0xa0612f881309b6 0xa36152841d0f59)) (q (w 0x1aa431f81e911d1 0x44162885d0a7e 0x2e164800b001e 0x2c140c28d0501) (w 0x217401484fa8017 0x3c00882c51282 0x274140823f0592 0x10b404e800b04be)))) (q (q (q (w 0x20403b82e3049e 0xa60a0811e8017 0x82040c1c30139 0x5043aa84dd0e5e) (w 0x1cbc0c58562823f 0x125408f85210496 0x50404e83ed0102 0x1dc005802905c6)) (q (w 0x5042a44029885a 0x1c0439e4081911a 0x1c6a040c1410102 0x15942ce81e900be) (w 0x47e0a085cd0c2e 0x9fc14180ef0f05 0x100428b40ef84be 0x47c07781230ab6))) (q (q (w 0x50404e80db0126 0x1c4c3aa4093845a 0x80a077c141013a 0x12640a0859d1122) (w 0x97c0a0809301de 0x2c0148081085a 0x145a005c07705c6 0x964391402987fe)) (q (w 0x125c47f869b0496 0x2c0a0842b013a 0xabc125869a80ef 0x24e00580818282) (w 0x13ec31984d30f25 0x24c0f181e90ada 0x10ac03b809d0bfa 0x7ac28d40938016))))) (q (q (q (q (w 0x136c00d80a501df 0x91407c80f50dd6 0x24c067825f048e 0x2c1ef842b002a) (w 0xabc11888f88037 0x1c72052c1410127 0x247208fc4c30592 0x48e1ff81e30282)) (q (w 0x39419d84830d15 0x396250849d069e 0x1b407283f91239 0x1fc434d40e5813a) (w 0x50409180e504fe 0x1dc00d808103c6 0x6e00582210016 0x4340bd81130381))) (q (q (w 0x50404e84970c22 0x1eac32840778856 0xa1432984fb09a6 0x13ea040c5fd04fe) (w 0x17f408680810fde 0x20621581410c22 0x15940e082830ab5 0x47c30d40e58282)) (q (w 0xa1408f86708227 0x78c0f480e50226 0xf7c04e80a509a6 0x3943a285f681cb) (w 0x2743f380a481cb 0x964225411f81ca 0x7042f084c90986 0x47c2fb810d013e)))) (q (q (q (w 0x5041ef84fb01ca 0x2c00d80770102 0x159204fc27f013a 0x4343f740e58226) (w 0x134c0f181e901ca 0x2960a0809d014a 0x9a4155821b0209 0x17dc156810d03ca)) (q (w 0xf7c05240e58b96 0x36c04f84fb01ca 0x6c03b80810282 0x2c110809d0016) (w 0x6e3ab809c8017 0x119410786c50d4d 0x1de37584d10cc6 0x15c433b824b11c1))) (q (q (w 0x1ee40b7809d04b2 0x20627d827f0de2 0x20204fc2730ae1 0x2c32a860109aa) (w 0x29613388e08103 0x1bac048834d0d4d 0x9fc332886d04be 0x97c05284fa81cb)) (q (w 0x1bac03b80f70016 0x10b413f808104be 0x1bc203bc00b0caa 0x9cc072408184b2) (w 0x1a2404084470c02 0x195400a842d00ee 0x20427d40778016 0x2744328571014b)))))) (q (q (w 0x1954300807709aa 0x21942b840e58016 0x195404081c881ef 0x8d40e5410584be) (w 0x1b9c2d486650de6 0x4743e286628227 0x3dc082811304ce 0x1bac03b8655013a)) (q (w 0x10b4072800b04be 0x195426a80a480ef 0x2c03b86010d12 0x2440f586a681cb) (w 0x394216825f0dd6 0x1dc09986890b52 0x3bc00b002a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,67706930231853992563449887),(10,1008911881325519001),(13,11677909071),(16,119309226336310),(19,16309379102),(20,37782990583550374381355039),(21,24179697096512638378147847),(29,1139544308938367115),(37,16616688715103144019930474951534026758),(52,122406174417886809864421391),(56,1139531664621789362),(58,7896048723000072126550),(59,554661822215591738918220341279),(60,1507445),(62,113261375783055),(63,1062978719843991756),(64,1008901983774302304),(65,117660227911766),(66,2535588434585796994196948690468930),(67,103366643802259),(68,114908562792582),(70,9298167905234562187296),(72,62568663394050299797840007),(73,294653608033182348305372545055),(78,1425454),(79,1139533864919367696),(81,8117414157133615882380),(82,1008901983774359648),(84,85772310077578),(85,23112492605541845897386465828771071309788882395153),(86,116009685147786),(89,116010960470195),(93,1094498968627724434),(97,436896998114123801),(106,14429651095),(112,73147981908852116057112606),(118,76168082456772381138747422),(119,7600900817820115320910),(129,10469466139),(132,129756265275568),(139,195),(144,7158178960051690094726),(164,702614870398582801),(166,292764765326090257),(178,123708011675801),(179,941366132379713688),(181,1090000315057922230),(184,1342130966965346314),(186,23757406307),(187,1819509228529057826),(191,1324087979945549830),(199,16980123832),(201,1703985),(203,1675407238955171892),(209,111612913737874),(210,846779546028187787),(226,284759759937130980629597642778),(227,112163206660249),(230,139104530292943),(236,465521978879489530049099808910),(240,941348540797690001),(245,12550643851),(261,34458075451054643992657938),(265,12953542809),(267,16980246704),(268,103916131188911),(271,114361760088218),(272,14429905049),(273,842261101785858196),(274,9335119959969285799983),(275,563000535318700064),(276,2535583483430102762485912124850242),(279,20771215915288153484462613428554760226),(281,12483518599),(287,16980533432),(292,1094477526070509718),(294,39216688520812842345942549993742360716),(297,963823652343128097),(300,1925265),(307,76472823164316606792589408),(312,927847088032497728),(314,6936818042713054355603),(318,463045192032744552135454482446),(320,1139517370634838169),(324,1139528360918695983),(326,16980222109),(337,1058470171071824010),(340,15101190320),(345,119303521927200),(348,9298262518214092103740),(349,8965680623106939904031),(352,124804368777350),(357,14794739153262386675778),(366,1468220762355195910),(368,1507417),(369,117660630597718),(372,963883583378350214),(374,106114617417881),(375,1008919573410086987),(377,14497095863),(387,12175328513094859710474),(391,113263389532298),(398,481935742965604383),(402,129207784546474),(412,12953542840),(420,106113610784913),(421,1017927327051800742),(432,9335115472319020548253),(437,1843401),(450,1675403390463148084),(451,139103993200785),(454,189),(456,133605831139541),(475,6493974576207536177288),(477,1933505),(479,2072769),(494,977399330331181209),(497,1013429226861772953),(500,123709622419650),(516,837770698042949747),(518,1695889),(520,119303521828896),(521,1013431425616593053),(522,9297595898051556540446),(523,53332220059677),(524,963817603619627037),(525,562985691508981786),(529,139104127246514),(530,1099011914909589718),(536,11745411214),(540,963856087936147489),(547,7382687799),(549,16242262243),(558,4058720595963329904666),(560,106114684526745),(562,101167351931015),(563,1022377595801264170),(573,13960224913),(574,32947139744644019104579618),(578,1094478076094898330),(593,15839395985),(597,8965680623106604359711),(600,139104530292918),(609,124259310878873),(610,247614909629780805311978291224),(611,37783285587324971690229791),(625,1704129),(638,14351864145614343323654),(639,15772238001),(640,1769969632627982370),(641,129757473013905),(642,1842027226665910306),(643,3350797),(644,1805998429646946338),(645,481938491744444445),(646,3187043),(647,3187015),(648,3186987),(649,846779546028261515),(651,33249039122131600391012383),(652,2535595863433667105373334754680874),(653,927821796849270862),(657,2072752),(658,14647165200672710262850),(659,3318091),(660,14942313105852063088706),(661,80273610948638),(662,15052993570294320398402),(663,1089951383434608754),(666,123709286916290),(667,133606502392010),(672,1090000867430719627),(673,116562259886225),(674,15772287121),(675,32947139744648418761965634),(677,8965919329282165276698),(679,35365286459720864111280180),(680,121510598287392),(681,1099011914909532372),(682,121509995192496),(683,562985691509030944),(688,13893034119),(693,2072751),(702,958553),(716,15168299209),(740,129207784562893),(746,14228668561),(752,16980541628),(754,1008927826257715356),(758,63227824889878),(759,517962341497954329),(760,2072784),(762,4612122918173140058141),(794,1013429227531976728),(811,873799495061995695),(825,121510599205058),(827,292764765259038737),(828,16309379270),(829,436897547735801887),(831,100615380738099),(832,16980345009),(833,114905475383328),(834,1094478076094898346),(835,481917598943272974),(836,123154966519841),(837,1135035757279961163),(839,1933487),(840,15772016779),(841,12617998490),(842,562985691509096480),(843,16980467920),(844,15168102575),(845,14429913241),(846,139104530088114),(847,851266649557827642),(848,16980345019),(849,1134987379708313724),(850,864771402066083904),(851,1008886590141939808),(852,837749804301860922),(854,100617126535338),(856,963875885588340800),(857,117659958960158),(858,3793199355905427213117494541926417),(859,106115489980576),(860,1135007169977966679),(861,100617260753046),(862,134154848501913),(863,14315123807345938333762),(864,58639839069356077190865030),(865,139104530137272),(866,103366643826827),(867,1089988770453708864),(868,106115490054319),(869,133606502391978),(870,133604488110110),(871,16980533464),(872,12953551008),(873,13289054383),(874,100617059385486),(875,128656685785118),(876,1134992872366907451),(877,8929061886975671803965),(878,1089976668779077696),(879,9298212941231439749181),(880,927847088032440384),(881,1597606),(882,130303940485286),(884,563003285037121553),(885,842274297670213779),(886,129757473308866),(887,58829375660058),(888,1053965469784858720),(889,138553498763357),(890,15772238013),(891,562985691307573277),(892,517946946456313882),(893,563013731270271005),(895,563009333223710749),(897,12550815898),(898,1139544311555645623),(900,1134986277444886544),(901,97311141625888),(902,103908211359776),(903,97311141593120),(904,116562259992770),(906,7896044221049846505558),(907,129207784136843),(908,292766415130460189),(910,1094481373891338385),(911,12685009038),(914,138554707214548),(915,4353954082179986710583),(916,2028404386284037923460473700827142),(917,481935742965375005),(918,1094477526070542490),(920,1139539912905294018),(921,139104530301148),(922,436899747228549145),(924,121502545149984),(925,1094498968359362743),(927,14027399334),(928,134156727967954),(929,13490323601),(931,50582501416991),(932,58830046748698),(933,208),(934,58830449401898),(935,119311240282288),(936,133605831123122),(937,62871522110311706454532236),(939,7919493167),(940,138544975421470),(941,133604756594739),(942,4058720588815631785998),(943,4058720588815631900689),(944,53332219789341),(945,68725987016736),(946,563003285641371677),(947,1139516820946133145),(948,1094503916430278856),(949,436884902009831449),(950,114905475416096),(951,1704111),(952,486447590205251631),(953,436899747295928345),(954,562985691509047327),(955,50583038287903),(956,15839133777),(958,16980533468),(959,1017931177355968706),(960,32989308600351),(962,68725986951200),(963,32438948806687),(964,1094503914685292727),(966,15839396011),(967,8265082710607120433296),(968,16980345020),(970,111606604718111),(971,1062946275592994848),(972,129207717535938),(973,9335115454169695780896),(974,1089956879717294108),(975,292764215570333721),(976,101167352135815),(977,8670924591577570017474),(978,16309223637),(979,869298093920854161),(980,563008782595252253),(981,16980533436),(983,436899745752383520),(984,2312442302471295245170064052396050),(985,1089999766509469807),(986,16309297365),(987,7718420535),(988,133606434848942),(989,8634085116382599127127),(990,129207784521837),(991,7158129430352400441490),(992,12953542816),(994,7718420567),(995,1925296),(996,14497022069),(997,68724979916829),(999,139103993299101),(1001,292766414929133593),(1002,15772434619),(1003,81),(1004,1139532215182966941),(1005,4612122918173140279328),(1006,16980467793),(1007,106115489857681),(1008,15168364745),(1010,139104530170044),(1011,2072625),(1012,8929233021562488823895),(1013,133606435119305),(1015,35967941480513217115717658),(1016,101709188136992),(1017,8966180598542350532802),(1019,792729752825897095),(1021,1058449279075721355),(1022,96768768655499),(1025,495454788252196878),(1026,106115490046128),(1027,15168094382),(1029,16980344989),(1030,14228775106),(1031,119311441690818),(1032,1017932827160330434),(1033,119310703411353),(1034,106114684551321),(1035,138554707255512),(1036,138554707214537),(1037,15772287181),(1038,16980476124),(1041,1089974476467519658),(1042,6510313504),(1043,1441873),(1044,14497013913),(1046,626468995172720292693543903314),(1047,13960224928),(1048,16980246733),(1049,138554908754137),(1052,53331682918429),(1053,133606435012778),(1055,122105197422654854925770786),(1056,752161614132011022),(1058,11745443982),(1060,1022377595733884970),(1061,8265082710607321956496),(1062,292766964819165209),(1064,8966135548799832473746),(1065,101167352111254),(1067,1441963),(1068,1017922379652120710),(1069,67707557569739948162424879),(1070,15772434634),(1072,9335151502765642449052),(1073,4390761989290101833754),(1074,292766964282294289),(1075,113259361722383),(1077,544750442702745451429784289418),(1078,8264843975289668640829),(1079,123158188392481),(1081,15772434602),(1082,1099011915513610422),(1083,927847080649941007),(1084,15771516958),(1085,7158183480145401471146),(1086,873801694353686703),(1088,531488535422451799),(1089,436899746691678225),(1090,85220540555338),(1091,133606434980006),(1092,1139543759182545066),(1094,138548934877277),(1095,123709286793392),(1096,1008908581582118970),(1097,16980467888),(1100,139104530301116),(1101,8670987641421523443850),(1102,15772434607),(1103,8265100726655300206736),(1104,15906234534),(1105,963872035351486494),(1106,2072606),(1107,16980385997),(1108,139103322185922),(1110,53332219781149),(1112,16309379274),(1113,7919722543),(1115,9298086833846011830353),(1116,114912791191690),(1117,1094498966211616915),(1118,7158129430351393734795),(1119,15906332826),(1120,129204428857510),(1121,138554908754131),(1122,12953551032),(1125,914334090999971996),(1126,102815746990234),(1127,133603213631642),(1128,102816283967549),(1130,102816284008587),(1131,11745444006),(1132,103915594236043),(1133,968375087236792467),(1134,101167352135855),(1136,16913416376),(1137,517946396499173398),(1139,1008885483583037465),(1143,4058639521273291857951),(1144,4353823445353052291103),(1145,292766964819157017),(1146,968380582781444234),(1147,8265069139324829949967),(1149,133055269232695),(1151,128656685785135),(1152,869298093920878737),(1153,1099011913835569335),(1154,15906300079),(1157,8744630492082187133098),(1161,15101001881),(1165,13020627120),(1166,96763533557792),(1169,11812593806),(1170,1843345),(1172,133605763981506),(1175,171),(1176,12617998514),(1177,7600761188634916823101),(1181,391843957598208031),(1185,11677851755),(1186,806192165813674015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083030,get4 s2083030 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083030 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39636287a10025 0x3de088810f0d4d 0x1bc40e281cd0cc5 0x199427d8615021a) (w 0x185404e8105898e 0x195430084d500ee 0x2c05241138016 0x180426a81130d12)) (q (w 0x1282052c00b0caa 0xa1415681e310b6 0x199431d82808227 0x1dc30a809d0226) (w 0x2ea052c0a50016 0x1c72063c245018e 0x1344331811d83fa 0x195431d808109f6))) (q (q (w 0x20600580a50d12 0x195404e84d50209 0x16a409980770c2a 0x1852052c00b0102) (w 0x97c133809f0156 0x18040898665013a 0x2042d48133014a 0x2c03b8615013a)) (q (w 0x7a438e857080ef 0x10b2040c63b03c6 0x24c27d407780ee 0x1d5c325409f892e) (w 0xb9c1e040a58856 0x9e436280f711ea 0x135c40384b50966 0x134c33183df0c76)))) (q (q (q (w 0x16a405282990c02 0x10ac325809f0266 0x2c300809d00ee 0x134c0408662813f) (w 0x68424181bc8103 0x20427d40a580ae 0x192c24b809f0103 0x180404e80770856)) (q (w 0x27e00586150016 0x27e04f822100ed 0x121c055c30f08e9 0x416215828d0342) (w 0x1fcc190824d024d 0xb64244805b0a6e 0x10ac31d87eb0722 0xae443a405b8892))) (q (q (w 0x1be4331844900b6 0x198413280150c02 0x1b433282850d0e 0x27c086842b0c96) (w 0x16e005809d00ee 0xe4416c81ad0649 0x1be433187eb0892 0x1984110860100b6)) (q (w 0x192c036863b0d0e 0x1dc086809d0856 0x27c0058665050a 0x44e110860080b7) (w 0x192c24b805b0102 0x2c03b809d0856 0x12c4343866080b7 0x2043db86628103))))) (q (q (q (q (w 0x10ac325806d092e 0x27c04e82210c02 0x1f9c02d800b00ee 0x1ad4111400b80b6) (w 0x1c941258595074e 0xf0c170829109ae 0x21bc2ae87630f5e 0x16d426a87590b8e)) (q (w 0x16cc24a85c3004e 0x13ec206800b002a 0x10b400585b509aa 0x9e00585bf0b6e) (w 0x9e013800b1149 0x171202dc8b30b85 0x16ec26880e5041e 0x1de12f86eb0b7e))) (q (q (w 0x165404887fb0a55 0xf0c3b187650d12 0x16fc03b842d01c2 0x16ec072820f0402) (w 0x16c2e3825f0dd6 0xcb4279405b80ee 0x204c25684c109e2 0x171410080e106ee)) (q (w 0x97c37580e5041e 0x16c2df80770b76 0x1de0c282c080b7 0x54005805b0b65) (w 0x5600580270b6e 0x10ac2de82ff1109 0x9e2db85c70d26 0x16e21587570b79)))) (q (q (q (w 0x16c26987ab0b89 0x9e2da85c3004e 0x16c040c4d310f1 0x5411085b5004e) (w 0x197200ac00b0b66 0xa6c07640278d72 0xa642ca814b0802 0x5600a800b0b6e)) (q (w 0x1a2202dc79d0b4d 0x125c2de8415081a 0x5400585b309f6 0x27e0dc849c8123) (w 0x242070c3ff0cdd 0x11ca048c00b114a 0x2cc25d40e5835a 0xa042ca40b38972))) (q (q (w 0xf0c35985bb082e 0x10da076c8a30d86 0x126c1a7836910de 0x130440984e708f2) (w 0x16ec26c82e109ba 0x3b42e382851146 0x2c17184d10b8a 0x3b6048801504ca)) (q (w 0x2ce26488490165 0x78c0f4871d0ab9 0xbfc05985c70a32 0x134c2e185c5032a) (w 0x13e413285b50102 0x88421585bd0b76 0x16cc00a809101da 0x2e00585c10016)))))) (q (q (q (q (q (w 0xd5424f81fd0acd 0x1b3c2254015869e 0x20621683df0986 0x24621683df0985) (w 0x130425a88d109d1 0x6440ca84d70c16 0x111424a83df08d6 0x189c21683ff05fe)) (q (w 0x18bc048844b0c46 0x2c2f1862b0102 0x2ce310811c8103 0x20421586b109f5) (w 0x2c2f1862b092a 0x18b426982708103 0x17e404080910892 0xc243de40918016))) (q (q (w 0x132c1ff82d909ca 0x21d431785990982 0x3b631684b10892 0x188426185c91025) (w 0x12a42be83b0823b 0x1ac41bb811d088a 0x17e42158625018a 0x2c04080910b72)) (q (w 0x204048862101da 0x167a040c00b0c4e 0x6543c34091826a 0x204110842c81db) (w 0x47e200859e823b 0x125411086c709f5 0x167a091c62b0bc6 0xf0c409828d115a)))) (q (q (q (w 0x188412f81230d86 0x23340cf86a48247 0x3f4086860b0dd6 0xddc3e583f30b3e) (w 0x189412f84650c5a 0x83c076860a82df 0x16e412f80c70402 0x182c07e827c818f)) (q (w 0x12d428b845d00be 0x2cc26c886f0ace 0x12542dc825f0c4e 0x18bc1ff816f018e) (w 0x88431286270246 0x18ac2f185b90102 0x1c4440d405f8016 0x97c26e83e51026))) (q (q (w 0x2c310811d00be 0x123400a400b8102 0x20608486f480bf 0x2ce2e284d30b69) (w 0x1d5a063c1350b39 0x98434d410989a6 0x48e1df800a823b 0x5be09a813f0ab5)) (q (w 0x20520bdc1610569 0x706005818b83f6 0x6e424f834f0119 0x9840fd82b1011b) (w 0x7040ab812d0246 0x1f0400541c18016 0x15c403186868387 0x185440a81e303fe))))) (q (q (q (q (w 0x1ca4181803680c7 0x8140f3817d0096 0x9b40e781d3050e 0x170443380ff04d6) (w 0x55c0b085a90ae2 0x192c31c85d70cbe 0x2c30a8063032a 0x1984325809d11fe)) (q (w 0xde0e181c10c02 0x170409187a90cc9 0x198401b81570b52 0xde00581c10c96) (w 0x96c025c09f0561 0x157201bc00b006e 0xda031c16f0292 0x1f1a01bc00b03f6))) (q (q (w 0xde005803703f6 0x232091c1310b51 0x2c15b812d02ae 0x23600582a104c2) (w 0x18542e081950f01 0x27413f808d0cc2 0xd7424f408d8366 0x7ec13082b08293)) (q (w 0x586145826a82af 0x2340abc1570015 0x7ec2418080811b 0x55c01b800b011a) (w 0x2062238600806f 0x2e0058213006d 0x1d8a01bc2950fbd 0x4ec2c1408d827e)))) (q (q (q (w 0x5442bd41578282 0x1a7c242416f8282 0x218c28b80fd0c16 0x5f41fc877c82fb) (w 0x167c26f84fb0d8e 0x5f631283cb0ec2 0x89431583610f9d 0x1d842cf817d092a)) (q (w 0x189431081570796 0x6fc00585b90b06 0x63a0bec42b085e 0x4d42bc418f84ba) (w 0x5142ca41c18276 0x5f20a2c1c10af6 0x200c315417d831e 0x17c21a83f90f9e))) (q (q (w 0x10bc0df800b02ae 0x16e443b86e10c46 0x7060df817d031e 0x2c0ab805f1071) (w 0x7042cf842f037e 0x5f40c785b90c46 0x164c1e5865c80bf 0x63e12e88c482fb)) (q (w 0x6cc0dc888d0f2d 0x5120e0c18f053e 0x6fc00581c1053e 0x15ea0c7c18f085e) (w 0x15620e0c13f029e 0x7060e0855d0276 0x16e40ab87630c5d 0x70e21781bf0016))))))) (q (q (q (q (q (q (w 0xd3c1aa85450acd 0xffc3a484350c56 0x18942158623021a 0x182c2c181c30796) (w 0x2c2dc81570c5e 0x17c0c7842f037e 0x7161ff862e8387 0x22fc31580fd0e91)) (q (w 0xd542b380150a8a 0x10ac3118435069e 0x55c0e287350c4a 0x6fc00585830b72) (w 0x70c02f818f085e 0x49c1d280b8802b 0x56c38a405f824a 0x70e1538014831f))) (q (q (w 0xd220e2c10d0c39 0x34c160415b82b6 0xd542ba40d181a2 0x13442df41c98ca2) (w 0x7363dd86588397 0x73e2c083cb0c25 0x79e2bc83cb0b4d 0x80e0fd809f0569)) (q (w 0x23c04a82f70069 0x81614f86d0806b 0xb8a00cc0190111 0x13544784089831e) (w 0x4160f58104831f 0x151a052c1fd0149 0x113c23e4213889e 0x88e16a888e8437)))) (q (q (q (w 0x292112c13d0ced 0xbd440c40a58532 0x8d626a87268463 0x20e2111c2cd0445) (w 0xb5444f4245826a 0x93e16384b8849b 0x99e2df84d10b89 0x4a138c1ab0569)) (q (w 0x48c2e04273841a 0x1ada091c0630ae2 0x4bc2d4427d853e 0xa1e14f86c88503) (w 0xada068c7fd01a1 0xc0bf428f84b6 0x5cc280820b0a2a 0x113422787708007))) (q (q (w 0x74c10e81890006 0x65434380ed04d6 0xe036810d092a 0x1bfa0b9c20d11b5) (w 0x5bc2dc417f88f2 0x9cc13c418982ae 0x9ae13f876a843b 0x9b2048c0910b71)) (q (w 0xdfc25e42798402 0x52c0a085948527 0x50429540918122 0x188c0a085bc8563) (w 0xac615886a48573 0xb3631586ef0c45 0x1892057c0af1175 0x19fc134425384a6))))) (q (q (q (q (w 0x155c30842e18556 0xbd612588e285cb 0x136a17bc2911099 0x98c26e42fb84c6) (w 0xb1c008885085fb 0x1d2432943038592 0x1d242d643058cde 0x1864395859c8623)) (q (w 0xc6e2db83198c22 0x156a198c1030e91 0x17021a4c13d0266 0xd3633082ef0e8e) (w 0x7042c588e70b81 0x124c17f875e8383 0xae615c864a86a7 0xd5e33081410c55))) (q (q (w 0x192c31181530ad9 0xd661ab85c282a7 0x167c2c1812f0b71 0xd7e09c857886b7) (w 0x18aa1b0c7490c55 0x18aa1b4c6230926 0x1e9420f4375863a 0x109c1bec74b0652)) (q (w 0xe26194855486ff 0xe2e32587490cc1 0x1692102c12d0409 0xd7a188c28b0622) (w 0x19cc3a5435f8266 0x4cc2e0437f86fe 0xe9604886270b52 0xebe32584930cc1)))) (q (q (q (w 0xec6315850b0b3d 0x1d0a1d9c7f110a5 0x7f42ae43d383ee 0x101616985e487db) (w 0xdfa203c06f0561 0x6543a6440b8d9e 0x9a60818268832b 0xcb619683290935)) (q (w 0x102c1ec839d0842 0x102c1ed837f0fb2 0xb44213841e86ff 0x1d2431f42cf859e) (w 0x43416784ed08e2 0xb1431984b90b76 0xfe41bf82c9058e 0x15ec0a1859486ff))) (q (q (w 0x194a1adc35b06be 0x220c2ae435f9266 0x102e0c187f687b7 0x34e0c280d30491) (w 0x1a1424280430241 0xe74196841e8243 0xb02196c42706fa 0x146a1bec111021e)) (q (w 0x21ea206c111021e 0x105615581e304fe 0x154217dc3a305f5 0x135c30a859d0296) (w 0x135a0a5c4c90c16 0x105e20e83a3901e 0x109c19684c90296 0xcb40a5c3bf06fe)))))) (q (q (q (q (q (w 0x4fe09f888286ff 0x91220ec72b0c55 0x51c2ae441f869e 0xaba0a3c3490b2a) (w 0x5042da4349882a 0xe7417d44158c02 0xbec14d886085f7 0x21ea17dc4270992)) (q (w 0xa6c0cc8899036e 0xdfc21382fb0016 0xbee19683bf065a 0xbea088c1110249) (w 0xbee19684c9082e 0x10e24280430d09 0x1c14069803b0581 0x52c26489030706))) (q (q (w 0x12e201dc32d05f6 0xb2416382cf0992 0x124c337403b8076 0xcd421a414b8ca6) (w 0x236428942c787ea 0xbee3bc8244859f 0x1b92196c3bf0ce1 0xb24127433582f2)) (q (w 0x1ccc264848b05b2 0xdfe0fa809c849f 0x16da20bc10d07ed 0xcc62de85c30662) (w 0x10860d388cb08ed 0x23ea226c42b11f5 0x1a6c47d445d823a 0x1b6c07f87ee88cb)))) (q (q (q (w 0x131207fc61b0b5e 0x10d41758317071e 0x18419e833b0cf6 0x198c2ba81c90166) (w 0x1904334815902aa 0x194426a822d09f2 0x117431680db089a 0x190c1a442eb825a)) (q (w 0x117431680ff0332 0x92c17585c5071f 0x1272175c12d08ca 0x112c24184658e1e) (w 0xbac26e88070496 0x18b447d83df045a 0x133a175c12d08ba 0xf7c07a86bd074e))) (q (q (w 0x4ac02b803281eb 0xe9c13f82e701e6 0x13a440b83c105aa 0x137c26088c3099e) (w 0xe3c26b88fb07be 0x2c1ff80f50496 0x137c17588fb07be 0xce217822d0166)) (q (w 0x16bc30d80530221 0xaac13f8291050a 0x1174316824b01c6 0x334064852f05d6) (w 0xf7c26e88fb0066 0x109c331403391f6 0xce47d803300a7 0x41423a87950c35))))) (q (q (q (q (w 0x13b40058405033a 0x1f8422584d70166 0xcc3388427045a 0x3361fc88fb07be) (w 0x1d2412287dd0cd9 0x1f642d780b30202 0x8b432183f9019a 0x109c331844d0ca2)) (q (w 0x33647d80330ce2 0x133416c84911039 0x3fa071c64309ae 0x3d627a82a50536) (w 0xcc33880cd01c5 0x3d2071c8fb07be 0x38c3f0844b090e 0x19c4066845d0c5a))) (q (q (w 0xce2e288fb0066 0xcc059814100a5 0x23ec116845d0c5a 0x33621388fa8067) (w 0x13341e8822f0ce1 0xb6421a867b09ae 0x23cc195834f101e 0x7943a1849d0942)) (q (w 0x894157857503c6 0x176c32086690c86 0x164409c825111f6 0x38e06686630066) (w 0x1284195880f05f9 0x23ec32181f7093a 0x38c04e8033054e 0x1042071c22d0166)))) (q (q (q (w 0x3d601985910272 0x3fe1e783d10a59 0xbf2082c6950c35 0x198c07181c901ea) (w 0x2cc22682a7019a 0x1942066c033045a 0x14c338844d0dd2 0xcc2c888fb026e)) (q (w 0x201c0f089008067 0x6c41c684830896 0x15d40ff847b093a 0x18b411683bf0066) (w 0xce11680b3019a 0x15d2029c4270efd 0x12740f181fd029a 0x1644029844b0906))) (q (q (w 0x18b4125825f0852 0x190c17984dd1032 0x2042029c0330c0e 0xf643cc844b0852) (w 0x17c2029c64300a6 0xfa426b84cd0a6a 0x14e3218053114e 0x1fa2059c2570a09)) (q (w 0x14c01986071052 0x95405940cd8786 0x2ce2ed8669055e 0x38e1a883fd0869) (w 0x10ac32880b30a5a 0x18b40a0800b0b22 0x190433481bf0386 0x14c33180330c0e)))))))) (q (q (q (q (q (q (q (w 0x2ce066865b0b8a 0x16bc24f84010ed9 0xadc09682870372 0x2740fa825d100a) (w 0xcc303862d0386 0x181a066c0530cc6 0x7c432180330cae 0x4460cd884481eb)) (q (w 0xaac2d7827f00bd 0x198c2c881510dee 0xe40b680cd00a6 0x34088806f007a) (w 0x3d412f824b054e 0x33402980330c0e 0x1201cc56b0ce2 0x83413a4005817a))) (q (q (w 0x14bc00f81da817b 0x186c13f8199017a 0x1a5415581e30b5e 0x54412582af0dee) (w 0x181c07a825f0b22 0x33402986630066 0x7e01c856b0ce2 0x334029826b0cc5)) (q (w 0x3d412f85910496 0x186a01cc0330c0e 0xabc34a81e303b2 0x97c2c881510496) (w 0x198c019860701ea 0x15ac33880cd00a6 0x41200fc039003e 0x15ac338801f0332)))) (q (q (q (w 0x97c2c881510496 0x198c019860701ea 0x171200fc0cd00a6 0x3406b40338282) (w 0xf3c0594039800e 0x17cc029866307a2 0x10dc33140b3803e 0x164207ac053017b)) (q (w 0x1f5c07a41058016 0x446215865a81eb 0x7c02980b30209 0x2ce07a8193003f) (w 0xd3c02987850cc5 0x133426b40b38166 0x2cc2918670820b 0xcc07a801f03c6))) (q (q (w 0x7e0298663019a 0x19cc04c403389f6 0x4ec2e2405381e6 0x3363ab86508167) (w 0x110a07ac00d1179 0x198a0a6c16307c6 0x100c2a541638852 0x70e1b1874a8337)) (q (w 0x10820e4c0150c4d 0x766214889b034a 0x248a0f0c323061d 0xa743f2422583e2) (w 0x9ae030833a845f 0x1bb213ac1170efd 0x19dc2f4429d820a 0x12742b6815303e2))))) (q (q (q (q (w 0x188c24685d5053a 0x13741258117020a 0x4160828117101a 0x189c30a87190b51) (w 0x1804479858a82a7 0xc8403f429d8c4e 0x7c443e42eb88e2 0xc86236882285e7)) (q (w 0x1152191c1a70691 0x110a178c77f05e2 0x26401880f10826 0x10438f40f180ae) (w 0x112441d82a303b2 0x127a020c1a70852 0xa5443d41d986ca 0xc8c04e434983ea))) (q (q (w 0x7c43e343238cee 0x1cc017809686a3 0x7dc31b887c871f 0xf7e0fb849f0372) (w 0xa3e171828f0105 0xdbc32a803704a5 0x7dc096828f07be 0xa3e09c85be84a7)) (q (w 0x4b414780370c49 0x1f7a129c2530b12 0x94c17180830432 0x16fa10cc12d03ee) (w 0xadc12d8589025e 0x20c04481ff0b4e 0xda044c12d05c6 0x18920ffc089025a)))) (q (q (q (w 0x3c2129c1ff051e 0x4b431b800b06de 0x10e412985890432 0x1892078c1ff0c4a) (w 0x5320ffc1ff0832 0x25c19780310826 0x1d445f4097812a 0x3e419783e2829b)) (q (w 0x534017801d0132 0x2c1b7849f012e 0x162407881ff0b4e 0x864096863704a6) (w 0x1182044c1fd0112 0x16fc09e862503f6 0x16fa04bc0890ade 0x15bc04b85a70262))) (q (q (w 0x4dc2df40978112 0x2242b780970b12 0x2741a886588113 0x25e32484970926) (w 0x1812078c8910631 0x162207cc65909aa 0x1924214800b0f3e 0x6fc2ff80890126)) (q (w 0x8bc2d340938b7e 0xfe41ff84010cba 0x10d41a7876e829b 0x1954049809d0112) (w 0x23ec0418655029a 0x18d426e40938bfe 0x24c157824b04a2 0xd22049c5ff0112)))))) (q (q (q (q (q (w 0x6fe31b814d8332 0x2240ffc6830e95 0x10b421e874a8433 0x86432a422f8666) (w 0x8bc32484290433 0x12d4498422f8786 0xa5411784d7100e 0x23ec0498625037e)) (q (w 0xbca049c0830bfe 0x20c31b81bf871a 0xf0c21e8218845f 0x6c413b84b509ae) (w 0x201c24e84a1071a 0x78c04185ff11f6 0x1272049c22f0126 0x222404142199216))) (q (q (w 0x94e22580830342 0xa54041816b0895 0xc8c2b7416b8106 0x189422580890c6e) (w 0x12720b5c08302d6 0x112c0b581fd0642 0x23841258083071a 0x8bc403416b84a6)) (q (w 0x117c1fa416b82d6 0x11243ea422f89d6 0x17aa129c4950cb2 0x196404981f11166) (w 0x7c43dc816a84b7 0x94c27d425b84b6 0x24e0b580830126 0x96c31b81990431)))) (q (q (q (w 0x20e04180930bd6 0xcea049c6dd0599 0x1c620b5c2ff0926 0x100c2d642198266) (w 0x4042d642538cde 0x55e0ab862684b7 0x412147c93b0b81 0x71c2c843198e62)) (q (w 0x71e321824b04a2 0x83400982410dc5 0xc8e0d581de8643 0x162c2e0813902ad) (w 0x90422c41578312 0x7a012c321004a 0x112c22b432189a2 0x1372120c241041e))) (q (q (w 0x11fc23a830b0e62 0x9400782410352 0x8f410788e1047a 0x6a60cf81bc804b) (w 0x189a0dec7590b81 0x23c437423d90da 0x14401a408f825a 0xd0c3a54035800e)) (q (w 0x83c470823b08b2 0xdbc15581c880a3 0x7f445f835b093e 0x27412f824b03d6) (w 0x1f410788e104ba 0xf413d827f00a2 0x150422b403f807e 0x67c0d981b704f6))))) (q (q (q (q (w 0x109c174845880fb 0x9bc0d44241800e 0x212c24780550092 0x9040b4803506e2) (w 0x67c01f823100fa 0x14411d825d03d6 0x1d2c10788e104be 0xfc0c082ce807f)) (q (w 0xee215803a807f 0x12a024c8030cc1 0x1a12025c25d03f6 0xa142ce8051925e) (w 0x78c48d405584fe 0x15415582ad0496 0x1e437d4055822e 0x1e637b824b0806))) (q (q (w 0x160c060802d01bd 0x135c125825f0786 0x153c2a6850909b2 0xe4c11584c1070a) (w 0x46427584e9063e 0x187c2e784030236 0x182a016c1010c52 0xb413f828b00a2)) (q (w 0x135403c85f90b72 0x189a016c4d10642 0x14d42b3862306a6 0x1e631085430e22) (w 0xffc48185170c15 0x132c3d28627072a 0x11e424d80790f6a 0xe5c0d1812880f3)))) (q (q (q (w 0x1d042a9839b0702 0xdcc20b407d8892 0x12fa06fc2f90b72 0x182c08680df04f2) (w 0x112406fc1910342 0x1e431586cb0a6e 0x17e419084f908f2 0x16e203cc5b909aa)) (q (w 0xc8422488b101be 0xb6c477809c81bf 0x166433c86990c46 0x1e2403e84cb05b2) (w 0x11cc19281bb0372 0x112445882f901be 0x17e419083a909f2 0x1f62dc862109aa))) (q (q (w 0x188a06fc4f908d1 0x134400181198852 0xbfc08c411b89aa 0x18ac36a819101be) (w 0xcfa06fc4d50bf2 0xb3417f8119875a 0x37c02e81c30c46 0xa4313811b0bc6)) (q (w 0x37e31584f9021a 0x43c0c884670175 0xea427c84850d0a 0x182c14c8321041e) (w 0x1e403e862b01be 0x13542cf85f90b72 0xa640284079805a 0x235405440518642))))))) (q (q (q (q (q (q (w 0x14402a407d8d76 0x1461908079005a 0x98a02ac3ff1049 0x132c3d284d907ca) (w 0x15430040798baa 0x1d2a054c4d500a2 0x17ec05480df9252 0x14619084d500a2)) (q (w 0x37c1a787850c29 0xc84028860f0e96 0x2a612f891280a3 0x46e0dc82fb0b49) (w 0x961218025048d 0x167c2dc81310acd 0xefc0824147828e 0x67e01d8424820b))) (q (q (w 0x37a07ac00f01e9 0x45c0df40df822e 0x6a608b82f08347 0x1e20dfc3bf0631) (w 0xeb41fb4079822e 0x6040ef41c3867e 0xccc177826a8457 0x198432585c10ae2)) (q (w 0x189c1d886228483 0xc1418884aa848f 0x97608686f3069a 0x9be0a282810b15) (w 0x1bcc13cc25d0635 0x16e2140c6f30662 0x171c200804b0bea 0x16540a2803b0efa)))) (q (q (q (w 0x16d2145c4270b82 0xd3c27142cd85ee 0xa2c16685b9086a 0xec3be85c70802) (w 0x109c2e08595028a 0x124c12d428b8af6 0x60422d425b858e 0xb3e224889c859b)) (q (w 0x7c424f88b908e9 0xbbe241819d0d22 0x125c04e82f18856 0x4d413e85ac85ef) (w 0x21f217cc12d06ae 0x96c08686190532 0x7c4249863f058e 0x38212dc497013a))) (q (q (w 0x7c417c825b0a46 0xebc2498497013a 0x1b3421382f704b7 0x1d6c27242f78856) (w 0xdcc231845f04da 0xffc08687770e8e 0x21f414c811a84db 0x184208dc1f10c66)) (q (w 0x15ac0a5811b04da 0x1b3447f864f013a 0x109c21582f70c96 0x9b6175878c8237) (w 0xbae08d83bd0cf1 0x9b6192848104d9 0x12e413684cb05b1 0x46c22487eb05d6))))) (q (q (q (q (w 0x46e21582f70c66 0x9b6151871704f5 0x7162e381c50609 0x171c33780030c39) (w 0x9e414542eb8ca6 0xf0213cc4270856 0x8e173845b0046 0xee4403814d05f9)) (q (w 0xbde107811708aa 0x109c17b81a30015 0xbe61de845485ef 0xa6c03842fb897e) (w 0xbde17b82fa80e3 0xc162de810d0c21 0x8ec22a83b909b9 0x1a3a17dc2fb08ae))) (q (q (w 0xb6422b8187091e 0xc0c42880090fc2 0xe4417b82f905f6 0xcbc193847085ef) (w 0xbee36c878085f3 0x1aa201ec03d0229 0x1a8c29586a50576 0x1ea185c06f0d4e)) (q (w 0x70203dc009001a 0x49c1d243118016 0x1243254319825a 0x6f413587088093) (w 0xbca18dc2ff086a 0x1d3a179c2f70592 0x13641ea826303f6 0x109c179800b09ae)))) (q (q (q (w 0xbdc25a820f0592 0x22e424f42f3871a 0x6cc0dc86f5008a 0x1c0c21581a104ee) (w 0x1d3c17e404585e6 0x9dc126800b0356 0xe343a580790346 0xbcc16484270856)) (q (w 0xa54498431f85ee 0xe2a18fc2f3063e 0xdf41d286f3104a 0x10ac18f804b01a6) (w 0x1c438180fd084e 0xbdc022803b05e6 0x109c3798279008b 0x6f41ed4071823a))) (q (q (w 0xc742b2411d8b7a 0x9aa09fc13f0ae6 0xffc38482ff116e 0x194a135c13f01c2) (w 0xb7213cc26b00aa 0x141c287804d0056 0x1e9c13c811c8057 0x109c2158071053e)) (q (w 0x902026c0450236 0x1c614f87a70fae 0x185403886f30699 0x109c2158449009a) (w 0x13602282f70236 0x192c30a81950cc1 0x1dc423c83ba80e3 0x3c40ad826a832b)))))) (q (q (q (q (q (w 0x97213cc5b70c22 0x193c070813f02b6 0x1c413c81950b86 0x13404e8449088a) (w 0xbdc08d84270856 0x9f4188404d808a 0x62a09fc12d02b6 0xa2a0c5c04d025a)) (q (w 0x13409f818b04de 0xa843f2404d884e 0x1e42026c03b009a 0xec340803b013e) (w 0x194c17286228317 0x97618d866e832b 0x194a08ec11d0b81 0x9763bc878504ba))) (q (q (w 0x90612e87790481 0x28c09380f50581 0x9020aac15500ae 0x55212ec1f100f2) (w 0x55643783a50816 0x3241e083d70e9d 0x114c164830b0706 0x55412e88a10306)) (q (w 0x10ac01d811b03e2 0x7120c1c4270016 0x91c07886d909d6 0x3a426e41c58de6) (w 0x714094812701ce 0x60c08e807b0f7e 0x11e40d881bb03ba 0xb2401d815504ba)))) (q (q (q (w 0x134005818b03e2 0x109c08d82f7008a 0x2c0f8809f0856 0x10ac00582ef084e) (w 0x1efc02f40e7884e 0x6ec0ee807b038a 0x47423c81b90362 0xb240f884490482)) (q (w 0x47202fc16d0382 0x704222807104d6 0x65402f809d0892 0x11417b811b0856) (w 0x109c02680e70382 0xe9c10a829280bf 0x6ec09580a30172 0xec14082410372))) (q (q (w 0x5b40e080450236 0x10ac0f1842701ce 0xbdc224804d00be 0x2e614288f280bf) (w 0x1df4026807900bd 0xbbc04e405f8076 0x16dc3ed85b880f3 0x55c2e085c7037a)) (q (w 0xaec1ba862281cf 0x17541ea87a481d3 0x10ac1ff80e88237 0xd4c08d856481d3) (w 0x10ac07486110c32 0x1a3a074c4490592 0x3a4175809d120a 0x1124116842b094a))))) (q (q (q (q (w 0x342073c42701ce 0x2741d9818103e2 0x18543138071050a 0x62c22480e70cca) (w 0x1114213842b02ae 0x91c17d80f080e3 0xf0408e80eb0252 0x6b417380730632)) (q (w 0x76c0098191035e 0xf427781f10ffa 0x10c425a84b70422 0x24140c086bb10a6) (w 0xb2401d842b0892 0x1c406784270016 0xbdc02f8045009a 0xf647b85c08077))) (q (q (w 0x189a022c3ff0ca5 0xa4430e404d8172 0xaba02fc6d90b3a 0x75c250407184ae) (w 0x33e0a784368173 0x346171804b0105 0xbe039802f076d 0x1962073c1030df1)) (q (w 0x40c2ce40e98e92 0x10ec3a540eb8202 0x40e19084fa81e3 0x26c34e86690415) (w 0x1e8412180d7015a 0xb8413480390402 0x22a436140398506 0x2b6307861b0137)))) (q (q (q (w 0xe42d1809b0b5d 0x9441ad80eb015a 0x92c213825704aa 0x181c2fd809a8073) (w 0xe612582510072 0xaac13f87e50db5 0xe61ad80f10072 0xed41e183370209)) (q (w 0x13441bb85ed07ee 0xe404dc4d109f6 0x3ac21380d10182 0x344060809a8073) (w 0x1df4316409b884e 0x3ac07880390136 0x274177858e8073 0xc8427d84970926))) (q (q (w 0x10a401c85870efa 0xe621380d101e2 0x34204dc0f10f21 0x244a056c4270206) (w 0x10a42d282190496 0x1be434c860481af 0x9fc177844b0f66 0x35c24b8493013a)) (q (w 0x26c01c80eb0852 0xbbc30c4039815a 0x184424b8493013a 0xe621480ad0072) (w 0xddc049847f1059 0xc8404d80390c5a 0x109c06880f10852 0xe6078877d01d6))))))))) (q (q (q (q (q (q (q (q (w 0xe421482ef0dad 0x13ec3be82668127 0x26e21380f10072 0x26c24b80930b65) (w 0xefc21480390b7a 0xe4078880a8073 0x24e167809c8073 0x26e2fc813d0ac5)) (q (w 0x2b613b84b504d9 0xe607886a10071 0x128206bc37f0941 0x1802075c49d0656) (w 0x26c2da40f1851e 0x33e1aa80ce8137 0x233a081c04b02ad 0x83c39d80bb0162))) (q (q (w 0x6842a080aa8163 0x7a055c4830cf2 0x46e04184d30076 0x19b2088c7e90221) (w 0x194208ec01f1166 0x7c27d84970852 0x1514336412b8be6 0x13ec21b8495069e)) (q (w 0x164432d80b30fd2 0x17cc00f800b0856 0x2ce328812b0cc6 0x196c3f4808d0659) (w 0x15d4328800b0856 0x171409586630166 0x23600f85f30eae 0x2ce04687730c59)))) (q (q (q (w 0x2cc1ff83870ce1 0x4441b285f3023a 0xca059c591085e 0x2cc3288111892e) (w 0x79403840b38be6 0x137434b883280e3 0x1254336824b09b2 0x5441a786770be6)) (q (w 0x15d4046862d0b22 0x19c2059c5f30166 0x1d2c1ae81bf0f0a 0x190c24a866d0166) (w 0x18b42c881510be6 0x2360198651011a 0x58c04681110be5 0x2362f9801f019a))) (q (q (w 0x236046812b0015 0x8da059c41b0c59 0x164405f849d066a 0x171414382ed0496) (w 0x12c303808d003e 0x5842d740cd83f6 0x412059c0b3019a 0x198c21b80cd8786)) (q (w 0x19b43d9849306c6 0x44610b834f1126 0x44408ec1f10119 0x181a059c0b30ce2) (w 0x92c04681c711ba 0x2ce05980328223 0x164431682ed0b5d 0x23409d8141026a))))) (q (q (q (q (w 0x4ee086861a8257 0x4342d782990c35 0x9ec09d413d8202 0x4ee07e81ab0366) (w 0x186a0a0c7c70f65 0x4ec086813d10fa 0x186a09dc08d0c86 0x2340c881a70166)) (q (w 0x10a4331812b0276 0x76c1a380b88167 0x2ce04680b303ba 0x18b433887670b5d) (w 0x4441ff84010fd2 0xd3c1ae8435017a 0x92c11c82010942 0x60430380c5046e))) (q (q (w 0x2cc225834b02f2 0x10ac331865b0256 0x504046801f0852 0x7e2e2811d0066) (w 0x6a2002c00501fd 0x235a019c4a10552 0x7c4460408d8302 0x2ce02585e30302)) (q (w 0x2e61668345093d 0xda431187790679 0x17416682db0172 0x12c2f180b30896) (w 0x178c0c081d50dca 0x178c0c084310096 0x12c2f1808d0096 0x1d2c1a286d2811b)))) (q (q (q (w 0x1e3a059c04b0bc6 0x1d2c0f880df0e7e 0x2cc04685e30302 0xc8c36a408d8096) (w 0x178c0c0808d0167 0x7dc2f1408d8096 0x76a046c08d0096 0x178c046818110ae)) (q (w 0x604012408d8096 0x2f61e182fc8173 0x1afa062c887003d 0x162a088c3fb07fa) (w 0x12fc00f411d82de 0x4ee3e482348257 0x7a09ec03b003d 0x24941d241418ea2))) (q (q (w 0x1043704147828e 0x1fa020c42906d2 0x104224860b02fe 0x18bc201842909f6) (w 0x100c01683610072 0xe4311862f0202 0xec31285b90852 0x2360e4808c8083)) (q (w 0x47c412414f8d62 0x10408fc627028e 0x1da2020c1470b3e 0x100c20e84290076) (w 0x10a401c86230c5e 0x167c02082d3023e 0x63410d40418b72 0x89c27586f7055a)))))) (q (q (q (q (q (w 0x17642d686df04a6 0x404117411f8926 0xd7c2d2864f0806 0xc4c27d814b023e) (w 0xe42148041028e 0xdac3da82d8823f 0x192208fc11f022e 0x52e32985a5005a)) (q (w 0x404016840301d1 0x2740c080b281d3 0x70c059c05d00da 0x3a4013868b0cba) (w 0x13e401c803b0202 0x10a401c811f0296 0x105a074c1470076 0xbfc2cd80b30232))) (q (q (w 0x16c42d684d500a2 0x13e40a580e90b4e 0x10a401d8147023e 0xb427d40b38072) (w 0x16542df86cd0b8e 0xec0a380b301d3 0x3a2059c0390852 0xe4214803b028e)) (q (w 0xab40f1803281d3 0xe4020805f028e 0xec05984490162 0x194c26386108067) (w 0xe4049805f8eae 0x24e22487d50852 0x1354013802d0b35 0x3a401980830126)))) (q (q (q (w 0xec0a380390166 0x2c131402d8082 0x13c40db887d047e 0xe41df82c90536) (w 0xee08e85828067 0x106217813f0289 0x3ec00e825f01b1 0x6603d801901e6)) (q (w 0xb54213844b04e9 0x763e387b50852 0x1c174818708b1 0x9d422584ff061e) (w 0x6442284270852 0x2a426b84cb074e 0xb5416b801d0356 0x10f422084270852))) (q (q (w 0x7608b85348033 0x6421e80390e49 0x220400f401981be 0xdbc00c407b8642) (w 0xa6414a802c8127 0x2a621481a1015a 0x135a056c7b50039 0x111403d40b3887a)) (q (w 0x2b405984c10352 0x1ee214842701a2 0x1c0c0d480ab0895 0x10a4004820d05d2) (w 0xd9c01c8231084e 0x1274241844a8157 0xe9c43540b384ea 0x9ec13b84d7007e))))) (q (q (q (q (w 0x740d581b50366 0x109c21480ab0166 0x8c421e84410876 0x24c03d82630072) (w 0x1104101401d815a 0x7621e84dd003a 0x1ee24b80790dad 0x7a03cc49700f1)) (q (w 0x112400f4093897a 0x2b6252844a8157 0x7a06cc4c9003d 0x132c00f40e9841e) (w 0x3ee108801e81e7 0x1c92080c4a50a81 0x92400f4119894a 0x4fe3d2801e823f))) (q (q (w 0x205a0a5c7b5003d 0x14dc00f4155894a 0x58e252823082c3 0x7a0b6c553003d) (w 0x1a1400f416f8ed2 0x60e44c801e82ff 0x7a0c5c6c3003d 0x152c00f40bb8176)) (q (w 0x6463dc801e831b 0x16a0cac4a51045 0x22c400f405b894a 0x2be057801e834f) (w 0x7a069c0d3003d 0x48400f40438086 0x6a6181801e8243 0x7a0d7c72d003d)))) (q (q (q (w 0x129446141b5849e 0x716242801e8387 0x7a0cfc19f003d 0x66c00f40df81be) (w 0x71e3be801e8337 0x7a058c0b1003d 0xb400f41d5859e 0xce019801e805b)) (q (w 0x2ca00fc0a9003d 0x7422140a9894a 0x28c08a81268167 0x4560a8811c8147) (w 0x4762d681350b85 0xf6404180210f89 0x4d61f58442824f 0x4c42b181f91029))) (q (q (w 0x166c096812f0afe 0x4cc2da412f8b6a 0x4be2cd812f0bf2 0x5ea098c4150bf1) (w 0x4b413e413383f2 0x2c0988151825e 0x26c14f81648263 0x7f404dc131025e)) (q (w 0xc4209813482cb 0x26c0b280570132 0x4b42fd8131003a 0x56c2fc4099825e) (w 0x15fc09785b50272 0x4dc2da409b8132 0x2642bf809b0ac6 0x2741e984128133))))))) (q (q (q (q (q (q (w 0x17ec01084970886 0x10a42fe801d02ba 0x4be0fb84a08137 0x1643a94131803a) (w 0x5741f583e707d2 0x88c2094059803a 0x5742fd80590886 0xc0284059803a)) (q (w 0x201c05581f90c0a 0x13ec2fe85b50132 0x4c42ef842900b2 0x20c01c86090136) (w 0x20c04d87c5084e 0x49c0aa4003884e 0x56417e40598072 0x49c02c80b302be))) (q (q (w 0xa1438580ea80b3 0xf8420981b50c12 0x2642fd83e707d2 0x643a5409b80b2) (w 0x17dc2fc809b05fa 0x7ec44740038006 0x1642fd80030296 0x13ec27180508007)) (q (w 0x8401c801d0c12 0x20c13280990166 0x641b584128033 0xe00185fb084e) (w 0x57c0ac843f05f9 0xdb425140038006 0x643ec880a8033 0x7c404e4019891a)))) (q (q (q (w 0x26e245814880b3 0x4aa059c1450b81 0x203c04140a7814e 0x8427d85fb09a2) (w 0x1d8c41886088043 0x2641e18437069e 0x8601081270c02 0x35a093c0ad08a9)) (q (w 0xa5c15a40d791fe 0x4c620b86148257 0x10ca09ac3ff09c9 0x63c08d413781c2) (w 0x215c0ed8179046e 0x92c130858b017e 0x7d42e0804b0c02 0x46c04f86c88237))) (q (q (w 0x3642f0409f83ea 0x191440585a08237 0xfc41fc83ff0802 0x7431c82bf057a) (w 0x7c10a41458e96 0xb5c187885c803f 0x4f405d801f02da 0x3140c280ab0852)) (q (w 0x2162003c0070012 0x2600380ab03aa 0x3ec05780a70251 0x11bc00982f901ca) (w 0xa8c162830f03c2 0x11c439401f90ba 0x10a4016801f10ba 0x2402580070156))))) (q (q (q (q (w 0x50407d8012800f 0x2ac439400985a2 0xb0c16f87a28027 0xb4c213816e803f) (w 0x1c055801f00fe 0x10a403f400782c2 0x1e055800705ae 0x4c003846f10b9)) (q (w 0x4f40a740078156 0x2342fc401389a6 0x4f421640138026 0x11e14c817e803f) (w 0x135401387630c01 0x50c38c407f8106 0x47c0878076814f 0x32c02181c50162))) (q (q (w 0x1de14c81208087 0x12c04681151049 0x1492057c3ff085e 0x51416540bb828a) (w 0x32e0a28528818b 0x14b2072c1450d7d 0x51427e40fb828a 0x4560a28228821f)) (q (w 0x1a208fc1450425 0x5140424069828a 0x3fe0a280fe810b 0x12088c1450221) (w 0x1d40684005828a 0x4f614c80d080eb 0x2320a0c04b0391 0x9bc059408d8096)))) (q (q (q (w 0x50e199825a8167 0x3fa024c3af0091 0x3fe33d843507fa 0x51631788650aed) (w 0x2620a4c7c50105 0x34c021414b8f6e 0x164c02381ad0242 0x18bc3238139028e)) (q (w 0x140c00f40438096 0x6e40d9814503b2 0x34e13f809d0096 0x34e069892f02fd) (w 0x48606980e911b9 0x92c0cc870d04ed 0x12c31780e90242 0x10c2e340d381a6))) (q (q (w 0x743a5404381a6 0x7040ad80b281a7 0x10bc09cc1570243 0x814031414581b6) (w 0x101a031c42f10de 0x13c158407380e6 0x6240968095071e 0x10bc43780730122)) (q (w 0xfe427a81bc80e7 0x16f41aa83ec8123 0x109c2e0842b086a 0x6cc0db8090812b) (w 0x25621380950123 0x10d20a3c0eb0745 0x109c2e088a50eb2 0x6fa04ac095104e)))))) (q (q (q (q (q (w 0x23fc319804501d6 0x148c02240eb892e 0x3ac04e82ef0286 0x254213842b123a) (w 0x22e20a1c1f101d7 0x1f543a5827b0202 0x6ac0d981b709fe 0x7c0a1809d11fe)) (q (w 0x40607584270856 0x53e0d581b304f5 0x10ac182849700b1 0x17c0fd862282b3) (w 0x50c04e82b3020a 0x2542158159058e 0x17e08080eb09f2 0x23fc02287cf0b49))) (q (q (w 0x1641fc842b092e 0x116075805f0802 0x1661d780790c95 0x116213842b008a) (w 0x166213842b00b1 0x17f202fc04509f5 0x2b402f84d30d32 0x109c215801f05e2)) (q (w 0x1f4c038817680f3 0x17f400a85d30c9a 0x161c30884fb09a6 0x27400f80450016) (w 0x109c215864b00f2 0x3b41fe830680e3 0xdec104877707ee 0x194038852700d2)))) (q (q (q (w 0x25430883050ba6 0x192c03c809d003e 0x3fa032c4270856 0x7940c98505069e) (w 0x1022034c5d30c9a 0x74415781790496 0x1943e9806900e3 0x13ec26985fd002a)) (q (w 0x11404a801f0c22 0x2c2c3809d0c96 0x196215842700f2 0xabc12588410049) (w 0x54032804500d3 0x10ac3258079013a 0xb9c20640eb884e 0x6c42d283c1119a))) (q (q (w 0x51c1228399073e 0xd3c2a180d5093a 0x78c0f481930ada 0x10ac32580150c66) (w 0x27404a80eb084e 0x19421380790016 0x22fc011840c81ab 0x51c05681c3073e)) (q (w 0x29400c8543093a 0x92c15781e30326 0x540328633003e 0x35443384270c96) (w 0x8e03c809d0856 0x940b9818501dd 0x8e032842b0046 0x2c0b481fd0069))))) (q (q (q (q (w 0x61428d842700f2 0x12c032802502e6 0x10ac06a886700ba 0xd60118079013a) (w 0xaac0f1852306bd 0x8c01a824b055e 0x192c03c809d002a 0x17f200ac4270856)) (q (w 0x10ac00f80150f6e 0x43a00ac045084e 0xac0724023820e 0xcf407180ff0602) (w 0xd5403082450eba 0x5402280950752 0x109c02f804b0026 0xae0ff83d1079e))) (q (q (w 0x37446e82010141 0x77c0f182af0496 0x14087837b0302 0x1740368067013a) (w 0xcf41e8811107fa 0x140858022800b 0xf44088850f05ba 0x65c10084ae800b)) (q (w 0x274125825511ba 0x2b2011c1d1055e 0x7c16686ad033a 0x5c201ac4270856) (w 0x2740e9883f0fa6 0x5d401181e3006a 0x5ac16d801707de 0x4035833d0676)))) (q (q (q (w 0x17c0258013000a 0x7c04a8045002a 0xffc1d484270856 0x444288850d0196) (w 0xf441fe80c50a9a 0x165a000c1ff079e 0x17442ee855f0032 0xac1ff84010002)) (q (w 0xbf2000c7d7086a 0x401080db054e 0x10ac00f805f09a6 0x7744034005884e) (w 0x9340d880ad0116 0x80c08c849d0f8e 0x134c01081fb0e96 0x109c215801f00be))) (q (q (w 0x40028013077e 0x1e6a000c42700be 0x1d2c1a7838d091a 0x6040128408800b) (w 0x5e213842b003e 0xa342d5841f0e95 0x431e8095101e 0x1234232401989ba)) (q (w 0x17c2698603011a 0x109c215801f0002 0x19aa00cc0190496 0x11442278019026a) (w 0x1542c940018002 0x160008221000a 0x166a00cc7b70afd 0xffc20086091016)))))))) (q (q (q (q (q (q (w 0x10ac00f84d307f2 0x1402f8435084e 0x2c09785628043 0x11400080050032) (w 0xd3c213842b003e 0x1edc00a802106aa 0x114213842b003e 0x67405686988003)) (q (w 0x1143db86010d5a 0x109c000842b003e 0xabc1258016800b 0x189c002c00503c6) (w 0x1143db86010096 0x109c000842b003e 0x12c0388626802f 0xf402287b70c02))) (q (q (w 0x10ac00f8017013a 0x12200cc4270002 0x15c43a5834f04b2 0x27401e801903d2) (w 0x18040258627002e 0x114215801f0f6e 0x12200bc4270002 0x10ac3a587c7069e)) (q (w 0x27200cc001084e 0x6402e806d0456 0x180200cc015012a 0x7c00c80218f6e) (w 0x402284270856 0x180403481408033 0x7c04e803d0212 0x400a80450856)))) (q (q (q (w 0x640f18017084e 0x40258627000a 0x1140008021084e 0x6213842b003e) (w 0x1632581f30035 0x4ac15b82f50c29 0x26426980bf000a 0x2cc2c581c10096)) (q (w 0x162e0812d02ae 0x44a00ac05909f5 0x7c000800509a6 0x21ba002c42b084e) (w 0x5200bc1ef03da 0x21c0054005800a 0x7bc0174015884e 0x4b41d2886f0562))) (q (q (w 0x9c40ca40198016 0x7c09680190096 0x109c00280010856 0xdc0914015802a) (w 0x4b400a81a5074a 0x56213800b0002 0x5e09680170569 0x2c00b81f710dd)) (q (w 0xe9200dc001084e 0x2c00b886f00ae 0x552010c4270002 0x1f64215801f07ba) (w 0x6c06480530062 0x84051886f016a 0x64008812d002a 0x140058017074a))))) (q (q (q (q (w 0x28c1c484270002 0x5c1d2812d0042 0x400a84270016 0x2dc16c40118036) (w 0x49418c83290062 0x1bc07a8073011e 0x44007800d009e 0x5c1d2886f0036)) (q (w 0x2c0028001025a 0x31c2db400d884e 0x9fc3e0829f01ce 0x2c0258151025a) (w 0x124c1778358801f 0x97c0a540118572 0x34007869b0022 0x109c215801f0016))) (q (q (w 0x55a006c0050002 0x1400084270082 0x10bc1ac4001801a 0x14099829f000b) (w 0x140a2858e800b 0x4da002c11d00c6 0x3e002800d877e 0x136c26080850869)) (q (w 0xf0c1e283c904c2 0xefc007866f01c2 0x432c80050cce 0x10ac0e6800c801f) (w 0x360078005085e 0x10dc2b9834f08f5 0x1421781cd019e 0x34327800f0b1e)))) (q (q (q (w 0x10d42c540058002 0x10b41998104801b 0x40be80010786 0x5fa008c58b001f) (w 0xa6c27880330362 0xfc1394015833e 0xd3c0a7821e802f 0x1ddc0e780fd001a)) (q (w 0xffc2c4837707e6 0x15ec00080110b16 0x66020803a801b 0x13ea006c58b001a) (w 0x15ec014804b00a2 0x15fa00dc0010b12 0x162c2c4801b088e 0x47a00dc0010022))) (q (q (w 0x1e1418a811508be 0xf142c6857b0e8e 0x162c1ff85890792 0x6c000800d0022) (w 0x162c05780bc8043 0x6440e640238022 0x1614011814d1286 0x401081cf015e)) (q (w 0x162c008800d0036 0x162a006c58b0032 0x1b0405c40118032 0x431b80d10106) (w 0x1d42fa81e68033 0x10b42b080170e06 0x12c312863701a2 0x41ff84df0106)))))) (q (q (q (q (q (w 0x3e007800d0796 0x400787c50ca9 0x3c3e28088801f 0x36400a400f8002) (w 0x40688015838e 0x79c148819a8037 0x18dc216856100ee 0x1c0c07e804b0c4a)) (q (w 0x5f4068808301d2 0x341e580010036 0x1a52010c00f0037 0x3ec332850504ae) (w 0xfe418b87d3038e 0x4341d583f30262 0xf3432f85d709f6 0x189c2e08615078e))) (q (q (w 0x3400786550096 0x195404080210002 0x60a011c0010042 0x1952012c29b0846) (w 0x1994025826500a2 0x3c01180e9004a 0x20427d80210002 0x3e00080210caa)) (q (w 0xa9408d40238206 0x8c2238098804b 0x4010800f0caa 0xa6c00c809c801f) (w 0x25c2b080d10512 0x20a00cc0010106 0x4068870300fa 0x196412c856e8043)))) (q (q (q (w 0x8404e894310ca 0x1c0c03a81e70522 0x158400c817d002e 0x18dc0258625012e) (w 0xf2c0a2808301a2 0x86007800d0002 0x95c34a80a7081d 0x2ec3e985050a7a)) (q (w 0x105c3bb831701f6 0x197c2eb862702ae 0x92c09d40238b82 0x81c000865501e2) (w 0xf0c011804b0c02 0x341bb83c7079a 0xae00080210caa 0x3f407b86f307e5))) (q (q (w 0x158406680170e06 0x10b419983770c76 0xac30a80010caa 0x684378402f8042) (w 0xa5414e40318332 0x1704018819504fe 0x840158615001e 0x92c0a94021805e)) (q (w 0x1dd2012c18b004a 0x9433286950f62 0x189c01187d306f2 0x195432f822d0096) (w 0x8e2e086150002 0x1854012804d0cc9 0x27c0c886f0804b 0x17040118601004a))))) (q (q (q (q (w 0x6c32a83cd078e 0x41e1800d001e 0x632006c1390042 0x11c07e86f3047a) (w 0x199402580e9035e 0x3c01880bd0047 0x8400d800d002a 0x9dc1258944804b)) (q (w 0x180401282950672 0x195400780310046 0x3400a801b0b82 0x3606980010042) (w 0x34c216400f8bda 0x87200dc0010666 0x16c03a813d03d6 0x10a42b08655115a))) (q (q (w 0x20c006801b0c92 0x4268863701a2 0x1d43b285a68037 0x158432a80170e06) (w 0x344041800d0852 0x5e000865d0c6e 0x169a00dc01b09f5 0x10b4456856100ee)) (q (w 0x20c00680d30caa 0x6c000863701a2 0x92c386811a8043 0xb62011c0d909b2) (w 0xb14184830d0012 0x158405581a70b32 0x9600681fe8013 0x1d2c26c80f30e21)))) (q (q (q (w 0x199434a824b0057 0x8c012863b0c2a 0x6c0008013085a 0x10a009c01b01be) (w 0x994010801500a2 0x142009c01b0026 0x98c26c40158052 0x180400a802701b2)) (q (w 0xb200ac4d50002 0x135400980150006 0x4e27d80210036 0x406880c1001d) (w 0x10c41a3874a801f 0x2bc33740158302 0x8c00a89430de2 0x4216808d0012))) (w 0x26009800f01be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,215),(1,123707273224246),(2,128655813328993),(3,15772426354),(4,58035302354539917179346969),(5,15033811097),(6,1245273),(8,123155503128600),(9,864774698721083423),(10,13893034159),(11,1135020915752091713),(12,16979451990),(14,1843409),(15,15034073202),(19,1135024766056366199),(21,113812474101874),(28,2072801),(37,1581239),(59,7158178974345475440754),(61,113257147392030),(63,76170591740937043687702560),(65,14362787926),(72,123157181341726),(73,134154512908402),(77,139102114128048),(84,963883583378161779),(85,15772442738),(86,15705333875),(88,1017931176080760946),(97,436896998114123801),(104,14362820694),(105,225),(107,1053956675839991919),(111,1843314),(121,16443416690),(124,1053959972763656298),(139,195),(141,16980082802),(144,123158255566881),(147,15705096307),(159,14497259634),(164,117659958927470),(171,123158188458017),(177,138552492499059),(179,941366132379713688),(200,129204831502450),(209,1532079),(212,107214867447922),(222,138553498247198),(223,1139539912032796750),(227,16980344946),(229,117655731068958),(257,1581216),(274,1433742),(281,12483518599),(454,189),(479,2072769),(639,15772238001),(688,13893034119),(759,517962341497954329),(857,117659958960158),(888,1053965469784858720),(904,116562259992770),(924,121502545149984),(933,208),(945,68725987016736),(980,563008782595252253),(994,7718420567),(995,1925296),(1047,13960224928),(1110,53332219781149),(1185,11677851755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083030 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x10b413181a90055 0x34400485ef0002 0x17bc06f800d0002 0x26006800101a2) (w 0x1f1a007c019002d 0xd0422a80ad09fe 0x4216874b0686 0x40078624802f)) (q (w 0x34000842d0bde 0x22007c0d30026 0x22b42d640198346 0x158405580770de2) (w 0x4216800d0162 0xaa00dc1171286 0x6408b801b04c6 0x10b400780090026))) (q (q (w 0x13ea004c0d30002 0x16f403d80010396 0x4e06185b4801f 0x6f4048809b037d) (w 0x16ec4a185c30866 0xccc21485c109f6 0x5400680010396 0x10a42e083770026)) (q (w 0x2400085bf001e 0x406f842c801f 0x1ce40e34013801e 0x343b185c7001a) (w 0x4c00784290b82 0x34c0ab40098012 0xa8408d40098012 0x4025807e801f)))) (q (q (q (w 0x20c3e2800f09f6 0x400680090096 0x12c00081488027 0x1ea42cd40158012) (w 0x9c07c80030bfa 0x13ec04186b309aa 0x42148039000e 0x4c00a80090096)) (q (w 0xd0c3e381268007 0x10b4004874b03f6 0x8cc0c340138002 0x4fc1ce83a10252) (w 0x59c0dd8459044a 0x12741a183470e22 0x1d2c1c681fb0406 0x198200ac04b0352))) (q (q (w 0x68c4a18191000a 0xc00480150096 0x160098001085a 0x1d2c0fd81630151) (w 0x142148001077e 0x1c06b40018012 0x1400e84290002 0x22000c0090006)) (q (w 0x20ba001c0010242 0x40968003003a 0x8ec04940018012 0x1164079813f072a) (w 0x1d2c13183430e22 0x7c00085850056 0x3c2c94003802e 0xc2c5800d0ec6))))) (q (w 0x400880170002 0x34c00b400181a6 0x1d2c1a382248007 0xc000800b003e) (w 0x1a6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h45 h61 h64 h79 h84 h86 h90 h95 h109 h115 h119 h120 h123 h124 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u116 := (R u124 (R u120 (R u115 Z2678 115) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2083030 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1235,(R u45 Z2333 45),Z4041⟩,⟨Z353,Z1501,(R u120 Z2782 120),Z353⟩,⟨(R u45 Z622 45),(R u45 Z1867 45),Z3325,(R u45 Z622 45)⟩,⟨(R u115 Z961 115),Z2100,Z3924,(R u115 Z961 115)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1297 18),(R Z2377 u109 109),Z4066⟩,⟨(R Z429 u137 137),(R u86 Z1541 86),(R (R u120 (R (R Z2910 u116 116) u119 119) 120) u128 128),(R Z429 u137 137)⟩,⟨Z701,(R u98 Z1932 98),Z3613,Z701⟩,⟨(R u86 Z1058 86),(R u98 Z2158 98),Z3947,(R u86 Z1058 86)⟩⟩,⟨⟨(R u65 Z233 65),Z1381,(R u111 Z2470 111),Z4097⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),Z2965,Z519⟩,⟨Z787,(R u111 Z1986 111),Z3765,Z787⟩,⟨Z1133,(R Z2220 u123 123),(R Z3972 u79 79),Z1133⟩⟩,⟨⟨Z309,(R u124 Z1439 124),Z2710,Z4136⟩,⟨Z592,(R u115 Z1780 115),Z3196,Z592⟩,⟨Z820,(R u120 Z2043 120),Z3900,Z820⟩,⟨(R (R Z1181 u95 95) u119 119),(R u124 Z2261 124),Z4018,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1254,Z2343,Z4049⟩,⟨Z386,Z1507,(R u86 Z2789 86),Z386⟩,⟨Z632,Z1881,Z3488,Z632⟩,⟨(R u18 Z971 18),(R u34 Z2119 34),Z3929,(R u18 Z971 18)⟩⟩,⟨⟨Z139,(R u18 Z1306 18),(R u127 (R u111 Z2416 111) 127),Z4071⟩,⟨(R u65 Z443 65),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2933 u61 61) u185 185),(R u65 Z443 65)⟩,⟨Z722,(R u98 Z1942 98),Z3637,Z722⟩,⟨Z1069,Z2170,Z3952,Z1069⟩⟩,⟨⟨Z244,(R (R Z1393 u95 95) u123 123),(R u115 Z2525 115),Z4103⟩,⟨Z542,(R u98 (R u65 Z1695 65) 98),(R u124 Z2992 124),Z542⟩,⟨Z792,(R u111 Z1999 111),Z3823,Z792⟩,⟨Z1148,Z2228,Z3981,Z1148⟩⟩,⟨⟨Z317,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2724 u61 61) u181 181),Z4147⟩,⟨Z604,Z1794,(R (R (R Z3200 u61 61) u64 64) u190 190),Z604⟩,⟨(R Z826 u79 79),(R u120 Z2053 120),Z3904,(R Z826 u79 79)⟩,⟨Z1190,Z2267,Z4022,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1277,Z2367,Z4053⟩,⟨Z401,Z1516,(R u86 Z2799 86),Z401⟩,⟨Z652,(R Z1903 u109 109),Z3495,Z652⟩,⟨Z1023,(R u34 Z2131 34),Z3937,Z1023⟩⟩,⟨⟨Z185,Z1350,(R (R (R Z2456 u47 47) u64 64) u176 176),Z4079⟩,⟨(R u65 Z450 65),(R (R Z1654 u95 95) u128 128),(R (R Z2938 u61 61) u185 185),(R u65 Z450 65)⟩,⟨Z779,Z1955,Z3668,Z779⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2193 u47 47) u171 171),Z3960,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u86 Z276 86),Z1400,(R u34 (R u18 Z2561 18) 34),Z4111⟩,⟨Z554,(R u98 Z1732 98),(R u63 Z3030 63),Z554⟩,⟨Z796,Z2013,Z3849,Z796⟩,⟨(R (R Z1154 u31 31) u151 151),Z2241,Z3990,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z330,Z1481,(R (R Z2747 u119 119) u125 125),Z4166⟩,⟨Z611,(R u98 Z1826 98),(R (R Z3225 u125 125) u128 128),Z611⟩,⟨(R u18 (R u1 Z836 1) 18),Z2059,Z3909,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u120 (R u86 Z1212 86) 120),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z4029,(R u120 (R u86 Z1212 86) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1286 u81 81) u90 90),Z2371,Z4060⟩,⟨Z405,(R u86 Z1534 86),(R u120 Z2901 120),Z405⟩,⟨(R Z694 u142 142),(R u34 Z1917 34),Z3553,(R Z694 u142 142)⟩,⟨(R u86 Z1051 86),(R u98 Z2151 98),Z3943,(R u86 Z1051 86)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1367 u31 31) u155 155),(R u111 Z2462 111),Z4085⟩,⟨(R (R Z509 u66 66) u90 90),Z1659,(R (R Z2959 u123 123) u125 125),(R (R Z509 u66 66) u90 90)⟩,⟨Z783,(R (R Z1979 u47 47) u167 167),Z3726,Z783⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u111 Z2201 111),(R Z3966 u79 79),(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z288,(R Z1418 u60 60),(R (R (R (R u115 Z2645 115) u116 116) u119 119) u123 123),Z4119⟩,⟨(R Z564 u79 79),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u124 (R (R Z3119 u116 116) u123 123) 124) u128 128),(R Z564 u79 79)⟩,⟨Z816,Z2029,Z3895,Z816⟩,⟨(R Z1176 u95 95),(R u124 Z2255 124),Z4007,(R Z1176 u95 95)⟩⟩,⟨⟨Z345,(R (R Z1496 u95 95) u125 125),Z2753,Z345⟩,⟨Z616,Z1852,(R u63 Z3241 63),Z616⟩,⟨Z917,(R u45 Z2077 45),Z3918,Z917⟩,⟨(R u86 Z1222 86),Z2329,Z4035,(R u86 Z1222 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1236,(R u45 Z2339 45),Z4042⟩,⟨(R Z375 u136 136),Z1503,(R u120 (R u86 Z2783 86) 120),(R Z375 u136 136)⟩,⟨(R u45 Z628 45),Z1868,Z3327,(R u45 Z628 45)⟩,⟨(R u115 Z962 115),Z2106,Z3925,(R u115 Z962 115)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),(R Z2378 u109 109),Z4067⟩,⟨(R u65 Z437 65),Z1542,(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u65 Z437 65)⟩,⟨Z713,(R u98 Z1936 98),Z3632,Z713⟩,⟨(R u86 Z1059 86),(R u98 Z2160 98),Z3948,(R u86 Z1059 86)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1389 u95 95) u123 123),(R Z2487 u128 128),Z4098⟩,⟨Z522,(R u98 (R u65 Z1689 65) 98),Z2972,Z522⟩,⟨Z789,(R u111 Z1989 111),Z3774,Z789⟩,⟨Z1136,Z2223,(R Z3976 u79 79),Z1136⟩⟩,⟨⟨Z310,(R (R Z1441 u84 84) u90 90),Z2716,Z4138⟩,⟨Z594,(R u115 Z1782 115),Z3197,Z594⟩,⟨Z821,(R u120 Z2045 120),Z3901,Z821⟩,⟨Z1182,Z2262,Z4019,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1259,Z2344,Z4050⟩,⟨Z388,Z1510,(R u120 Z2793 120),Z388⟩,⟨(R u45 Z633 45),Z1888,Z3489,(R u45 Z633 45)⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),Z3931,(R u18 Z972 18)⟩⟩,⟨⟨Z146,(R u18 Z1308 18),(R u127 (R u111 Z2425 111) 127),Z4074⟩,⟨(R u65 Z446 65),(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z2934 u61 61) u185 185),(R u65 Z446 65)⟩,⟨Z723,(R u98 Z1943 98),Z3639,Z723⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2173,Z3953,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z249,Z1394,(R (R Z2539 u81 81) u114 114),Z4105⟩,⟨Z546,(R u34 (R Z1729 u2 2) 34),(R u124 Z2994 124),Z546⟩,⟨Z793,(R u111 Z2002 111),Z3843,Z793⟩,⟨(R (R Z1150 u31 31) u151 151),Z2230,Z3983,(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨Z318,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2726 u61 61) u181 181),Z4151⟩,⟨Z607,(R u34 Z1801 34),(R (R (R Z3201 u61 61) u64 64) u190 190),Z607⟩,⟨(R Z827 u79 79),(R u120 Z2054 120),Z3905,(R Z827 u79 79)⟩,⟨Z1199,(R u124 Z2268 124),Z4023,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1280,Z2368,Z4054⟩,⟨Z402,(R Z1525 u22 22),(R u63 Z2820 63),Z402⟩,⟨(R (R Z666 u79 79) u109 109),Z1905,Z3496,(R (R Z666 u79 79) u109 109)⟩,⟨Z1037,(R u34 Z2137 34),Z3939,Z1037⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1356,(R (R (R Z2458 u47 47) u64 64) u176 176),Z4080⟩,⟨(R u65 Z452 65),(R (R Z1655 u95 95) u128 128),Z2946,(R u65 Z452 65)⟩,⟨Z780,Z1958,Z3690,Z780⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2195 u47 47) u171 171),(R Z3963 u79 79),(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u86 Z281 86),Z1402,(R u115 Z2636 115),Z4113⟩,⟨Z558,(R u98 Z1735 98),(R u63 Z3031 63),Z558⟩,⟨Z797,Z2016,Z3854,Z797⟩,⟨(R (R Z1155 u31 31) u151 151),(R Z2247 u60 60),Z3993,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z332,Z1490,(R (R Z2748 u119 119) u125 125),Z332⟩,⟨Z613,(R u98 Z1827 98),(R (R Z3226 u125 125) u128 128),Z613⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,Z3913,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1216,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z4031,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1290 18),Z2374,Z4062⟩,⟨Z406,(R u86 Z1535 86),(R (R u120 (R (R Z2906 u116 116) u119 119) 120) u128 128),Z406⟩,⟨(R Z695 u142 142),(R u34 Z1918 34),Z3582,(R Z695 u142 142)⟩,⟨(R u86 Z1052 86),(R u98 Z2152 98),Z3944,(R u86 Z1052 86)⟩⟩,⟨⟨(R u65 Z225 65),Z1369,(R u111 Z2463 111),Z4086⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),(R (R Z510 u66 66) u90 90)⟩,⟨Z784,(R (R Z1982 u47 47) u167 167),Z3729,Z784⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u111 Z2203 111),(R Z3968 u79 79),(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u86 Z293 86),Z1426,(R (R (R u115 Z2646 115) u119 119) u123 123),Z4121⟩,⟨Z565,Z1746,(R (R u124 (R Z3120 u123 123) 124) u128 128),Z565⟩,⟨Z817,(R Z2034 u56 56),Z3896,Z817⟩,⟨(R (R Z1177 u95 95) u119 119),(R u124 Z2257 124),Z4011,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1497 u95 95) u125 125),Z2761,(R Z348 u79 79)⟩,⟨Z617,(R u45 Z1854 45),(R (R (R u63 (R (R (R Z3247 u31 31) u47 47) u61 61) 63) u64 64) u191 191),Z617⟩,⟨Z922,(R u45 Z2083 45),(R Z3919 u79 79),Z922⟩,⟨(R u120 (R u86 Z1223 86) 120),(R u45 Z2330 45),Z4037,(R u120 (R u86 Z1223 86) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1247,Z2341,Z4045⟩,⟨(R Z377 u136 136),Z1504,Z2787,(R Z377 u136 136)⟩,⟨Z630,(R u45 Z1872 45),Z3328,Z630⟩,⟨(R u115 Z963 115),(R Z2112 u109 109),Z3927,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1302 18),(R Z2379 u109 109),Z4068⟩,⟨(R u65 Z440 65),(R u86 Z1546 86),Z2912,(R u65 Z440 65)⟩,⟨Z718,(R u98 Z1937 98),Z3633,Z718⟩,⟨Z1063,(R u98 Z2161 98),Z3949,Z1063⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1390 u95 95) u123 123),Z2488,Z4101⟩,⟨Z531,(R u98 (R u65 Z1692 65) 98),(R Z2989 u60 60),Z531⟩,⟨Z790,Z1991,Z3813,Z790⟩,⟨Z1142,Z2224,(R Z3978 u79 79),Z1142⟩⟩,⟨⟨Z314,Z1447,(R (R Z2721 u61 61) u181 181),Z4140⟩,⟨Z598,(R u115 Z1791 115),(R (R (R Z3198 u61 61) u64 64) u190 190),Z598⟩,⟨Z822,(R u120 Z2047 120),Z3902,Z822⟩,⟨Z1187,(R u124 Z2265 124),Z4020,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1273,Z2345,Z4051⟩,⟨Z397,Z1512,(R u120 (R u86 Z2794 86) 120),Z397⟩,⟨(R u45 Z634 45),Z1894,Z3491,(R u45 Z634 45)⟩,⟨(R u18 Z981 18),(R u34 Z2126 34),Z3932,(R u18 Z981 18)⟩⟩,⟨⟨Z161,Z1341,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4076⟩,⟨(R u65 Z447 65),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z2935 u61 61) u185 185),(R u65 Z447 65)⟩,⟨Z777,(R u98 Z1948 98),Z3641,Z777⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2184,Z3956,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),Z1395,(R u34 (R u18 Z2551 18) 34),Z4106⟩,⟨Z547,(R u98 Z1730 98),(R u124 Z3003 124),Z547⟩,⟨Z794,(R Z2007 u119 119),Z3847,Z794⟩,⟨(R (R Z1151 u31 31) u151 151),Z2232,Z3985,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z320,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2733,Z4159⟩,⟨Z608,(R u34 Z1810 34),Z3220,Z608⟩,⟨(R Z828 u79 79),(R u120 Z2056 120),Z3906,(R Z828 u79 79)⟩,⟨(R u86 Z1210 86),(R u124 Z2269 124),Z4025,(R u86 Z1210 86)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1282 u81 81) u90 90),Z2369,Z4056⟩,⟨Z403,(R u86 Z1528 86),(R u63 Z2821 63),Z403⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1906 34),Z3500,(R (R Z670 u79 79) u109 109)⟩,⟨Z1038,(R u98 Z2145 98),(R Z3940 u79 79),Z1038⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1364 u31 31) u155 155),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4081⟩,⟨Z486,(R (R Z1656 u95 95) u128 128),Z2947,Z486⟩,⟨Z781,Z1961,Z3697,Z781⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2196 u47 47) u171 171),(R Z3964 u79 79),(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u86 Z283 86),Z1406,(R (R (R (R u115 Z2641 115) u116 116) u119 119) u123 123),Z4115⟩,⟨(R Z559 u79 79),(R u98 Z1736 98),(R u63 Z3037 63),(R Z559 u79 79)⟩,⟨Z814,Z2020,Z3866,Z814⟩,⟨Z1158,(R u124 Z2252 124),Z3995,Z1158⟩⟩,⟨⟨Z333,(R Z1494 u95 95),(R (R Z2750 u119 119) u125 125),Z333⟩,⟨Z614,(R u98 Z1836 98),(R (R Z3227 u125 125) u128 128),Z614⟩,⟨(R u18 (R u1 Z840 1) 18),(R u45 Z2065 45),Z3915,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u120 Z1217 120),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z4033,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1293 18),Z2375,Z4064⟩,⟨(R u1 Z424 1),Z1536,(R (R u120 (R (R Z2907 u116 116) u119 119) 120) u128 128),(R u1 Z424 1)⟩,⟨Z698,(R u34 Z1923 34),Z3602,Z698⟩,⟨(R u86 Z1053 86),(R u98 Z2154 98),Z3945,(R u86 Z1053 86)⟩⟩,⟨⟨(R u65 Z231 65),Z1370,(R u111 Z2466 111),Z4089⟩,⟨Z513,(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z513⟩,⟨Z785,(R (R Z1983 u47 47) u167 167),Z3745,Z785⟩,⟨(R u86 Z1126 86),(R u111 Z2207 111),(R Z3969 u79 79),(R u86 Z1126 86)⟩⟩,⟨⟨Z300,(R u124 Z1427 124),Z2700,Z4123⟩,⟨Z581,(R Z1770 u51 51),(R (R u124 (R (R Z3122 u116 116) u123 123) 124) u128 128),Z581⟩,⟨Z818,(R u120 Z2040 120),(R Z3897 u79 79),Z818⟩,⟨(R (R Z1179 u95 95) u119 119),Z2258,Z4015,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1499 u95 95) u125 125),(R (R Z2776 u22 22) u56 56),(R Z350 u79 79)⟩,⟨Z618,(R u45 Z1861 45),Z3317,Z618⟩,⟨Z934,Z2088,Z3922,Z934⟩,⟨(R u120 (R u86 Z1224 86) 120),(R u45 Z2331 45),Z4038,(R u120 (R u86 Z1224 86) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1248,Z2342,Z4047⟩,⟨(R Z378 u136 136),Z1506,(R u86 Z2788 86),(R Z378 u136 136)⟩,⟨(R u45 Z631 45),Z1875,Z3380,(R u45 Z631 45)⟩,⟨(R (R Z964 u81 81) u84 84),Z2117,Z3928,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1303 18),(R u127 (R u111 Z2414 111) 127),Z4070⟩,⟨(R u65 Z441 65),Z1606,Z2928,(R u65 Z441 65)⟩,⟨Z721,(R u98 Z1938 98),Z3635,Z721⟩,⟨Z1064,(R u98 Z2163 98),Z3950,Z1064⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1392 u95 95) u123 123),(R Z2511 u51 51),Z4102⟩,⟨Z541,(R u98 (R u65 Z1694 65) 98),(R Z2991 u60 60),Z541⟩,⟨Z791,(R u111 Z1993 111),Z3816,Z791⟩,⟨Z1145,Z2227,(R Z3980 u79 79),Z1145⟩⟩,⟨⟨Z315,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2722 u61 61) u181 181),Z4143⟩,⟨Z603,(R u115 Z1792 115),(R (R (R Z3199 u61 61) u64 64) u190 190),Z603⟩,⟨(R Z825 u79 79),(R u120 Z2051 120),Z3903,(R Z825 u79 79)⟩,⟨Z1188,(R u124 Z2266 124),Z4021,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1274,Z2355,Z4052⟩,⟨Z400,Z1513,(R u120 (R u86 Z2795 86) 120),Z400⟩,⟨Z650,(R Z1900 u109 109),Z3493,Z650⟩,⟨(R u18 Z984 18),(R u34 Z2128 34),Z3935,(R u18 Z984 18)⟩⟩,⟨⟨Z172,Z1345,Z2435,Z4078⟩,⟨(R u65 Z449 65),(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z2937 u61 61) u185 185),(R u65 Z449 65)⟩,⟨Z778,(R u98 Z1950 98),Z3642,Z778⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2191 u47 47) u171 171),Z3958,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z275,Z1399,(R u34 (R u18 Z2560 18) 34),Z4109⟩,⟨Z548,(R u98 Z1731 98),(R (R Z3016 u90 90) u114 114),Z548⟩,⟨Z795,Z2011,Z3848,Z795⟩,⟨(R (R Z1153 u31 31) u151 151),Z2236,Z3987,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z329,Z1479,Z2736,Z4161⟩,⟨Z610,(R u34 Z1814 34),(R (R Z3224 u125 125) u128 128),Z610⟩,⟨(R u18 (R u1 Z833 1) 18),(R u120 Z2057 120),Z3907,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u86 Z1211 86),(R u45 Z2281 45),Z4026,(R u86 Z1211 86)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1285 u81 81) u90 90),Z2370,Z4057⟩,⟨Z404,Z1529,(R u63 Z2826 63),Z404⟩,⟨Z671,(R u34 Z1910 34),Z3517,Z671⟩,⟨(R Z1048 u22 22),(R u98 Z2148 98),Z3941,(R Z1048 u22 22)⟩⟩,⟨⟨(R Z218 u133 133),(R (R Z1366 u31 31) u155 155),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4082⟩,⟨Z498,(R (R Z1657 u95 95) u128 128),Z2958,Z498⟩,⟨Z782,Z1970,Z3703,Z782⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2198,(R Z3965 u79 79),(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u86 Z287 86),Z1411,(R (R (R (R u115 Z2642 115) u116 116) u119 119) u123 123),Z4116⟩,⟨(R Z560 u79 79),(R u98 Z1739 98),(R (R u124 (R (R Z3118 u116 116) u123 123) 124) u128 128),(R Z560 u79 79)⟩,⟨Z815,Z2026,Z3868,Z815⟩,⟨Z1161,Z2253,Z3999,Z1161⟩⟩,⟨⟨Z342,(R (R Z1495 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z342⟩,⟨Z615,(R u98 Z1838 98),(R Z3229 u128 128),Z615⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u45 Z2076 45),Z3917,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R u120 Z1218 120),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z4034,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1296 18),(R Z2376 u109 109),Z4065⟩,⟨(R u1 Z426 1),(R u86 Z1540 86),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R u1 Z426 1)⟩,⟨Z700,(R u34 Z1924 34),Z3603,Z700⟩,⟨(R u86 Z1057 86),(R u98 Z2157 98),Z3946,(R u86 Z1057 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1375,(R u111 Z2468 111),Z4094⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z518⟩,⟨Z786,(R (R Z1984 u47 47) u167 167),Z3756,Z786⟩,⟨Z1129,(R u111 Z2214 111),(R Z3970 u79 79),Z1129⟩⟩,⟨⟨Z308,(R u124 Z1430 124),Z2703,Z4133⟩,⟨(R Z590 u140 140),(R u115 Z1778 115),Z3177,(R Z590 u140 140)⟩,⟨Z819,Z2041,Z3898,Z819⟩,⟨(R (R Z1180 u95 95) u119 119),(R u124 Z2259 124),Z4017,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z351 u79 79),Z1500,(R u120 Z2781 120),(R Z351 u79 79)⟩,⟨Z621,(R u45 Z1866 45),Z3318,Z621⟩,⟨(R Z941 u51 51),Z2093,Z3923,(R Z941 u51 51)⟩,⟨(R u120 Z1228 120),(R u45 Z2332 45),Z4039,(R u120 Z1228 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
