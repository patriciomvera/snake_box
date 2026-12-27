import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126455514972206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102815948431499) (lf 5436465223) (lf 1693419988130136120)) (node (node (lf 1204243) (lf 1876074) (lf 1204243) (lf 1204243)) (lf 63225610018867) (lf 118761685926038) (lf 3309867)) (node (lf 7969714099905612644488) (lf 3825541145) (lf 1802400) (lf 3211625)) (node (lf 368681) (lf 1745101) (lf 1630362445917470762) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 136351656640566) (lf 13355786375) (lf 13355786375)) (lf 12684992683) (lf 63228026200147) (lf 7852499005)) (node (node (lf 15944596496403) (lf 136355683172466) (lf 15944596496403) (lf 15944596496403)) (lf 6863008549520194945170) (lf 136903762043081) (lf 3440955)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 1876195) (lf 3359091)) (node (lf 30239724199943) (lf 113812943986823) (lf 62129722499121) (lf 10469269532))) (node (node (node (lf 13624254603) (lf 15435874371) (lf 13624254603) (lf 13624254603)) (lf 96768768688294) (lf 1089990970954121427) (lf 3449251)) (node (lf 47832447000599) (lf 12685090997) (lf 12765570287955625000986) (lf 3342661)) (node (lf 8117288054694580748428) (lf 4094124077) (lf 127558852821190) (lf 3375485)) (node (lf 8486285992611741450374) (lf 7047159881) (lf 63228563054643) (lf 11678277678))) (node (node (node (lf 385041) (lf 15369683030) (lf 385041) (lf 385041)) (lf 7583703057) (lf 14832836821) (lf 3522845)) (node (lf 819738705199775878) (lf 101717107859607) (lf 14832853149) (lf 3539287)) (node (lf 270353) (lf 4094042145) (lf 136905372803303) (lf 10939924496)) (node (lf 15637815465) (lf 119860593524939) (lf 7852679221) (lf 868387)))) (node (node (node (node (lf 1204363) (lf 136351119769646) (lf 1204363) (lf 1204363)) (lf 837764100167843978) (lf 13893189830) (lf 136905574121688)) (node (node (lf 3422773267) (lf 16242221170) (lf 3422773267) (lf 3422773267)) (lf 63225610002451) (lf 66526426882133) (lf 3178801)) (node (lf 1269787) (lf 101717107974297) (lf 63229100089443) (lf 3391851)) (node (lf 1482915) (lf 1630279) (lf 7584194667) (lf 102264782405656))) (node (node (node (lf 84122371432583) (lf 119859250413626) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 63228026183699) (lf 208914994659388)) (node (lf 117108257235091) (lf 1482805) (lf 14564368537) (lf 3350935)) (node (lf 120407060603019) (lf 1414163272303001642) (lf 1892455) (lf 3539315)) (node (lf 88858040197222780681601030) (lf 118211393151111) (lf 1657386792527724592) (lf 10469531676))) (node (node (node (lf 909820593553113227) (lf 16643981379) (lf 909820593553113227) (lf 909820593553113227)) (lf 11812593830) (lf 1089990970954113170) (lf 3383707)) (node (lf 3691175943) (lf 16443154581) (lf 121510733439179) (lf 3342663)) (node (lf 2214813719) (lf 4094124085) (lf 127008761233574) (lf 3473789)) (node (lf 3825541159) (lf 15638143177) (lf 1666395090623021106) (lf 12483584058))) (node (node (node (lf 647179) (lf 133055269191766) (lf 647179) (lf 647179)) (lf 97318524493969) (lf 16443416725) (lf 3490079)) (node (lf 1253401) (lf 101167352135830) (lf 14832738461) (lf 3539291)) (node (lf 10805813401) (lf 175925887369248) (lf 136904835915945) (lf 9664225296)) (node (lf 1400875) (lf 6241755211) (lf 136905641320661) (lf 16241279011)))) (node (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 13893189830) (lf 136904768684216)) (node (node (lf 12013707411) (lf 131956831289446) (lf 12013707411) (lf 12013707411)) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3309875)) (node (lf 6107144219) (lf 136901614297241) (lf 126459139874978) (lf 3244397)) (node (lf 1482925) (lf 47834057990151) (lf 7584194637) (lf 119856968712216))) (node (node (node (lf 1138699) (lf 12483117114) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 120410953392339) (lf 3187075)) (node (lf 954862087250813074) (lf 4094107701) (lf 16711884953) (lf 3473729)) (node (lf 981870491076804746) (lf 12685107379) (lf 1612345848116297798) (lf 3375481)) (node (lf 127005338443943) (lf 1035941177416278150) (lf 132506990739632) (lf 10469810204))) (node (node (node (lf 112709673787531) (lf 15369617486) (lf 112709673787531) (lf 112709673787531)) (lf 3288719401) (lf 6241853525) (lf 3211543)) (node (lf 84023517546404981246148614) (lf 31339772796951) (lf 14698569931) (lf 3244369)) (node (lf 6375563287) (lf 499757) (lf 62129454243881) (lf 3408255)) (node (lf 7046832169) (lf 58829979623499) (lf 16309313747) (lf 14362001443))) (node (node (node (lf 9961593105863934033926) (lf 126458467762266) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 132503030800529) (lf 12617996333166656897046) (lf 3227941)) (node (lf 84628054252200188107210760) (lf 3825655861) (lf 778331) (lf 3309923)) (node (lf 319523) (lf 680003) (lf 9150666052579048063176) (lf 9664503824)) (node (lf 58827831894059) (lf 7315496973) (lf 1103514964915290292) (lf 100067235512366)))) (node (node (node (node (lf 581639) (lf 126456051843126) (lf 581639) (lf 581639)) (lf 7315267629) (lf 12396576851988690042896) (lf 1794235)) (node (node (lf 14161207443) (lf 16241279082) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 119311441764505) (lf 3522871)) (node (lf 6107127827) (lf 1116994424628740264) (lf 827491) (lf 3408241)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 131957302001836) (lf 10201415704))) (node (node (node (lf 614411) (lf 13825065027) (lf 614411) (lf 614411)) (lf 3288719399) (lf 133605361377491) (lf 3285391)) (node (lf 47830433718291) (lf 12416622771) (lf 52233044189267) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 12550758555) (lf 128108608643271) (lf 3473785)) (node (lf 127005875364007) (lf 5973286983) (lf 1990771) (lf 131951865233436))) (node (node (node (lf 918828891648401546) (lf 133054732320846) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702993) (lf 14564368595) (lf 3244315)) (node (lf 118207768879239) (lf 1396146674501730326) (lf 6241869901) (lf 3359063)) (node (lf 2214830097) (lf 103916332548268) (lf 66528037642281) (lf 3539327)) (node (lf 11342766217) (lf 99739700883462732043010058) (lf 8121131123) (lf 1876003))) (node (node (node (lf 87970662154376) (lf 136354072559706) (lf 87970662154376) (lf 87970662154376)) (lf 1080961229026295952) (lf 119311441748119) (lf 3162407)) (node (lf 119309428007061) (lf 66524279136297) (lf 14832836769) (lf 3457383)) (node (lf 1368227) (lf 11953940565911115726914) (lf 59930565173323) (lf 131951059927056)) (node (lf 90068884478223274941366282) (lf 15906611405) (lf 66528306077753) (lf 117659421818926))))) (node (node (node (node (node (lf 1138823) (lf 11677810734) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 52232104534087) (lf 1693419987324829752)) (node (node (lf 1812111379) (lf 16107044965) (lf 1812111379) (lf 1812111379)) (lf 63225878454323) (lf 118761685827734) (lf 3359023)) (node (lf 7969822190145161576596) (lf 8120639529) (lf 1769632) (lf 3309929)) (node (lf 434217) (lf 1876173) (lf 1630362445917274154) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 12482797626) (lf 11208417415) (lf 11208417415)) (lf 11611234445) (lf 63228026216531) (lf 7315628093)) (node (lf 10182981059645284720658) (lf 8929061901273753084066) (lf 119311441666201) (lf 3473723)) (node (lf 102814874558611) (lf 33539064487979) (lf 1908965) (lf 3391859)) (node (lf 56628540203047) (lf 127008023060679) (lf 62129454063665) (lf 95667980976156))) (node (node (node (lf 11476885643) (lf 868419) (lf 11476885643) (lf 11476885643)) (lf 96768768688294) (lf 981902380739747986) (lf 3482023)) (node (lf 3691175955) (lf 12416622741) (lf 12765570287955624935450) (lf 3162439)) (node (lf 8117414157133615939732) (lf 4094124061) (lf 127558852821158) (lf 3391869)) (node (lf 8486322021408760414342) (lf 14564270279) (lf 1666395641519816786) (lf 12214255651))) (node (node (node (lf 647185) (lf 126458199326806) (lf 647185) (lf 647185)) (lf 91882494582086001678942224) (lf 16443449557) (lf 3359007)) (node (lf 963853893275631750) (lf 100617327796375) (lf 121510733455517) (lf 3359067)) (node (lf 2214830105) (lf 3825606689) (lf 132506789404873) (lf 95667175669776)) (node (lf 12416524425) (lf 113263389532298) (lf 8121131093) (lf 1335402)))) (node (node (node (node (lf 1335435) (lf 102266795671606) (lf 1335435) (lf 1335435)) (lf 837765199679471754) (lf 13893189830) (lf 136905574121656)) (node (node (lf 5570256915) (lf 16643981413) (lf 5570256915) (lf 5570256915)) (lf 63225878437907) (lf 48934106603545) (lf 3211569)) (node (lf 1946378259) (lf 136901614297269) (lf 106993846205060452603936802) (lf 3441003)) (node (lf 1417385) (lf 47834058006599) (lf 62129722712141) (lf 10201096216))) (node (node (node (lf 110511187435657) (lf 12483076154) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 102157552558725185994768402) (lf 208914457788476)) (node (lf 99516339626131) (lf 3825639475) (lf 136903762026649) (lf 3375425)) (node (lf 120409073885339) (lf 1414163272303001626) (lf 57731273482311) (lf 3309941)) (node (lf 88859811084653856798556166) (lf 127007486173319) (lf 1657386792259289136) (lf 113260167282716))) (node (node (node (lf 9887797121270329483274) (lf 117661569302606) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11745444006) (lf 5973385299) (lf 3244301)) (node (lf 5838659591) (lf 9002857885867424759956) (lf 14832853203) (lf 3244363)) (node (lf 270363) (lf 4094124077) (lf 1908841) (lf 3539325)) (node (lf 7046766631) (lf 14564270217) (lf 16443662547) (lf 548899))) (node (node (node (lf 385031) (lf 136353804124246) (lf 385031) (lf 385031)) (lf 132503030849705) (lf 1761367) (lf 3522847)) (node (lf 48930482233367) (lf 101167352037526) (lf 995415378645057692) (lf 3318163)) (node (lf 10805813393) (lf 175925618933792) (lf 136905372803273) (lf 113259361976336)) (node (lf 32438747504683) (lf 6241787981) (lf 136905641320629) (lf 16241680498)))) (node (node (node (node (lf 73735) (lf 119858981978166) (lf 73735) (lf 73735)) (lf 3020251149) (lf 62127843434573) (lf 1121530463204868280)) (node (node (lf 14161191059) (lf 133056342933606) (lf 14161191059) (lf 14161191059)) (lf 102816619602099) (lf 66526426767385) (lf 3326259)) (node (lf 50029725442067) (lf 136901614280857) (lf 1089997568963535010) (lf 3260781)) (node (lf 1876141) (lf 56630151012359) (lf 7584194605) (lf 10201374744))) (node (node (node (lf 106507) (lf 131953878499386) (lf 106507) (lf 106507)) (lf 1433647) (lf 133605092925651) (lf 3195139)) (node (lf 954862087519248530) (lf 7852204085) (lf 136903761928345) (lf 3506497)) (node (lf 981886983818403986) (lf 12685107371) (lf 1612345848116297766) (lf 3408249)) (node (lf 100616656707719) (lf 1035945575462789254) (lf 16175169712) (lf 15369207836))) (node (node (node (lf 95118293049483) (lf 126457662455886) (lf 95118293049483) (lf 95118293049483)) (lf 62125695688745) (lf 5973385237) (lf 3375385)) (node (lf 100615582834835) (lf 31339772698647) (lf 990912328639266970) (lf 3162451)) (node (lf 1288081172622163990) (lf 499741) (lf 66527500755017) (lf 3441023)) (node (lf 7046897705) (lf 58829979639883) (lf 16309182643) (lf 14362632278))) (node (node (node (lf 1187857) (lf 14630600794) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 12617996333166656798742) (lf 3260709)) (node (lf 101715631349911) (lf 3825655849) (lf 6376054863) (lf 3342691)) (node (lf 352291) (lf 811075) (lf 8855486620552901755048) (lf 15369109520)) (node (lf 58827026554891) (lf 14832738507) (lf 1117027413064843444) (lf 102266258800686)))) (node (node (node (node (lf 2617434119) (lf 12214681654) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 1728595) (lf 16242131130)) (node (node (lf 14161240211) (lf 16643981418) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 14564384969) (lf 3211577)) (node (lf 3959644171) (lf 1116994424628740248) (lf 860261) (lf 3441009)) (node (lf 30239724216359) (lf 98531217821732469624815622) (lf 130307430383788) (lf 131951596797976))) (node (node (node (lf 2885902347) (lf 14362001475) (lf 2885902347) (lf 2885902347)) (lf 3154468903) (lf 120410953375891) (lf 3293443)) (node (lf 1677910023) (lf 12685058227) (lf 51133398212635) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 846779546229620890) (lf 128108608643239) (lf 3539321)) (node (lf 127005338427527) (lf 7047028807) (lf 64329148555347) (lf 133051376877596))) (node (node (node (lf 918828892453707914) (lf 136353267253326) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583703085) (lf 14832804051) (lf 3293467)) (node (lf 118209782161559) (lf 1396146124410372118) (lf 6241869853) (lf 3408215)) (node (lf 270365) (lf 103915929829532) (lf 108807456308923179341512744) (lf 83572547584016)) (node (lf 15637749927) (lf 120410416455883) (lf 66528306159701) (lf 1876131))) (node (node (node (lf 96766755176584) (lf 15435874405) (lf 96766755176584) (lf 96766755176584)) (lf 1080961228892078224) (lf 119311441649815) (lf 3309863)) (node (lf 119307817394313) (lf 66524279136281) (lf 1802456) (lf 3506535)) (node (lf 1400995) (lf 1679561) (lf 59930564976683) (lf 133050571571216)) (node (lf 90068884532266470469812234) (lf 14832738445) (lf 66528305946681) (lf 119858445107246))))) (node (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 5302214727) (lf 136905641238745)) (node (node (lf 3422740499) (lf 16108003440) (lf 3422740499) (lf 3422740499)) (lf 32439284424723) (lf 118211594469526) (lf 3457327)) (node (lf 7969822186296669536392) (lf 8120639513) (lf 14765719712) (lf 3342697)) (node (lf 10773348927599370633250) (lf 1876181) (lf 1630361895557480490) (lf 95667712540696))) (node (node (node (lf 13355901063) (lf 113262180548666) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 50033618214931) (lf 208914994790492)) (node (lf 86321931657363) (lf 8929043885775664726162) (lf 136903762043033) (lf 3506491)) (node (lf 120407060603027) (lf 33539064487963) (lf 1941733) (lf 3424627)) (node (lf 56628003266567) (lf 118210990497927) (lf 1657386792527921232) (lf 100066027552796))) (node (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (lf 96768768688294) (lf 1089988771796639890) (lf 3514795)) (node (lf 5838659603) (lf 16443187381) (lf 12765561280206010400794) (lf 3211591)) (node (lf 8117414157133615939724) (lf 499771) (lf 1044962122311188646) (lf 3416479)) (node (lf 1384489) (lf 15638012103) (lf 1666395641519816754) (lf 12215148598))) (node (node (node (lf 5301985297) (lf 14362165334) (lf 5301985297) (lf 5301985297)) (lf 97318524526737) (lf 16443482325) (lf 3408159)) (node (lf 963870386017198226) (lf 828762948696850582) (lf 121510733389981) (lf 3391835)) (node (lf 2214830097) (lf 175925887434800) (lf 132506789404841) (lf 100065222246416)) (node (lf 15637881001) (lf 119860459298954) (lf 8121131061) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 1695946) (lf 136905573990584)) (node (node (lf 5570453523) (lf 16644874360) (lf 5570453523) (lf 5570453523)) (lf 92484965266054652776169490) (lf 66526426882121) (lf 3162419)) (node (lf 1946378251) (lf 101717107875993) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 1482921) (lf 56630687899719) (lf 7315742797) (lf 113259898847256))) (node (node (node (lf 900812294115631238) (lf 15369453626) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992653) (lf 102158438002440724053245970) (lf 3129438)) (node (lf 99516339658901) (lf 4094074931) (lf 16711885001) (lf 3408193)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 57731273252903) (lf 3342709)) (node (lf 88859811120682653817520134) (lf 127008023044231) (lf 132507057856689) (lf 117658213859356))) (node (node (node (lf 86321394720907) (lf 119860592590926) (lf 86321394720907) (lf 86321394720907)) (lf 1450033) (lf 6241820755) (lf 3244303)) (node (lf 5838921751) (lf 1499191) (lf 121510733439131) (lf 3457359)) (node (lf 270359) (lf 4094124061) (lf 66528037642343) (lf 3359103)) (node (lf 3825606697) (lf 15638012041) (lf 16443662515) (lf 13825064995))) (node (node (node (lf 647175) (lf 14630559834) (lf 647175) (lf 647175)) (lf 132503030849681) (lf 48934106587207) (lf 3178789)) (node (lf 48932092846103) (lf 100617260679318) (lf 6376087639) (lf 3514795)) (node (lf 10805780625) (lf 581699) (lf 136905372803241) (lf 117657408552976)) (node (lf 58827026571307) (lf 7315529805) (lf 136905641074869) (lf 16643981347)))) (node (node (node (node (lf 188423) (lf 12214640694) (lf 188423) (lf 188423)) (lf 7315234859) (lf 62127843434569) (lf 1990875)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 100617462112403) (lf 14564384981) (lf 3359031)) (node (lf 50031738724379) (lf 136901614182553) (lf 133056209641634) (lf 3285391)) (node (lf 1876149) (lf 56630687883271) (lf 110016382146554406048989228) (lf 15369175064))) (node (node (node (lf 221195) (lf 133053390143546) (lf 221195) (lf 221195)) (lf 26941189349415) (lf 118211795902611) (lf 3227907)) (node (lf 1237015) (lf 4094074901) (lf 9150562459341049888920) (lf 3522881)) (node (lf 981886983818403978) (lf 12550824107) (lf 1612345848116068390) (lf 3424633)) (node (lf 127005875314855) (lf 1646665) (lf 16175136944) (lf 126454307012636))) (node (node (node (lf 112710479093899) (lf 13825294414) (lf 112710479093899) (lf 112710479093899)) (lf 3288719377) (lf 7852499029) (lf 3490073)) (node (lf 118207768879251) (lf 1396146674501828646) (lf 1810525) (lf 3277139)) (node (lf 1318945) (lf 103916399665309) (lf 66527500754985) (lf 3473791)) (node (lf 11879653543) (lf 50033081278475) (lf 1099011914909499570) (lf 14630469667))) (node (node (node (lf 3288473613) (lf 131956025983066) (lf 3288473613) (lf 3288473613)) (lf 1080961229026328744) (lf 12617996332616565440534) (lf 3309861)) (node (lf 119307817394327) (lf 3825655833) (lf 778327) (lf 3359079)) (node (lf 417827) (lf 598083) (lf 9150634525732254580904) (lf 126453501706256)) (node (lf 58827831861259) (lf 15906480331) (lf 2039929) (lf 11677491246)))) (node (node (node (node (lf 4765048839) (lf 131953610063926) (lf 4765048839) (lf 4765048839)) (lf 7315234829) (lf 50033618231379) (lf 7852630109)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 16711885015) (lf 3359035)) (node (lf 6107127819) (lf 1116994424628641944) (lf 893029) (lf 3457393)) (node (lf 56628003282983) (lf 118211393167559) (lf 1974385) (lf 133051108442136))) (node (node (node (lf 5033517067) (lf 14630469699) (lf 5033517067) (lf 5033517067)) (lf 1360113478899417126) (lf 133605092909203) (lf 3326211)) (node (lf 3691192343) (lf 12148170901) (lf 50033349713947) (lf 3227973)) (node (lf 121506572181645) (lf 1548349) (lf 128108608413863) (lf 3187075)) (node (lf 127005875298439) (lf 5973352521) (lf 64329148555315) (lf 136349911810076))) (node (node (node (lf 139275) (lf 119861129461846) (lf 139275) (lf 139275)) (lf 3288670225) (lf 16443416787) (lf 3375389)) (node (lf 118209782145171) (lf 101717107957927) (lf 14832853205) (lf 3424599)) (node (lf 2214797329) (lf 4094107697) (lf 108807751456828358694338600) (lf 85771570872336)) (node (lf 12416589993) (lf 113813212455051) (lf 66528306159669) (lf 15435874339))) (node (node (node (lf 96767761850508) (lf 15436914790) (lf 96767761850508) (lf 96767761850508)) (lf 1466419) (lf 118211661586583) (lf 3162411)) (node (lf 119309428072601) (lf 3825639449) (lf 14765719712) (lf 3539303)) (node (lf 1466531) (lf 1745097) (lf 58830516477995) (lf 136349106503696)) (node (lf 102816082665643) (lf 15906480269) (lf 1693419988130267224) (lf 11677769774))))) (node (node (node (node (node (lf 1335431) (lf 133052584837166) (lf 1335431) (lf 1335431)) (lf 783720904639398026) (lf 12322848423588720623686) (lf 136904835801273)) (node (node (lf 5570224147) (lf 16241279077) (lf 5570224147) (lf 5570224147)) (lf 63225878470707) (lf 1777753) (lf 3522863)) (node (lf 7969822190145161576584) (lf 94300641405253634983526424) (lf 1859683) (lf 3359083)) (node (lf 1384611) (lf 125358554317000) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 117660227125306) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 63227757748243) (lf 208914994790460)) (node (lf 99516071190675) (lf 8929061900174174208146) (lf 16711885013) (lf 3522875)) (node (lf 102814874558603) (lf 33539064422427) (lf 2007269) (lf 3506547)) (node (lf 56628540137479) (lf 127008023109831) (lf 1657386792527921200) (lf 102265050841116))) (node (node (node (lf 13624500363) (lf 16241279043) (lf 13624500363) (lf 13624500363)) (lf 11812593834) (lf 1089990970819895442) (lf 3547567)) (node (lf 47832446984211) (lf 16443220149) (lf 12765570287405265141786) (lf 3293511)) (node (lf 8117414155484147122316) (lf 33539064504349) (lf 127558852591782) (lf 3441021)) (node (lf 3288670247) (lf 13490512009) (lf 1666395641519685682) (lf 12482723875))) (node (node (node (lf 385035) (lf 131955757547606) (lf 385035) (lf 385035)) (lf 132503030849709) (lf 14832803989) (lf 3440927)) (node (lf 963870386017198214) (lf 101167352135846) (lf 14832803997) (lf 3490139)) (node (lf 88521223381137) (lf 175925887434784) (lf 136904835915977) (lf 102264245534736)) (node (lf 15637749897) (lf 1679437) (lf 112434528969722038816768052) (lf 16107462768)))) (node (node (node (node (lf 89070240874630) (lf 113261912113206) (lf 89070240874630) (lf 89070240874630)) (lf 3288703019) (lf 1695942) (lf 1121530463204868280)) (node (node (lf 10134659219) (lf 15435907174) (lf 10134659219) (lf 10134659219)) (lf 92487031301390908245950482) (lf 48934106505241) (lf 3277107)) (node (lf 3959660571) (lf 136901614297257) (lf 106994141370980030466244642) (lf 3539307)) (node (lf 1876137) (lf 56630687948871) (lf 7315742765) (lf 117657945423896))) (node (node (node (lf 900812294652502150) (lf 126456320278586) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 102158438020455122562727954) (lf 3162371)) (node (lf 954848893111279762) (lf 7852171315) (lf 14564270233) (lf 3440961)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 56631493189671) (lf 3252619)) (node (lf 100617059377319) (lf 963883583378350214) (lf 16175169768) (lf 119857237147676))) (node (node (node (lf 95117487743115) (lf 13825253454) (lf 95117487743115) (lf 95117487743115)) (lf 3288719405) (lf 7852433491) (lf 3227925)) (node (lf 47832446984199) (lf 31339772796967) (lf 14832853195) (lf 3490127)) (node (lf 221207) (lf 499765) (lf 62129454243913) (lf 3383707)) (node (lf 3288670217) (lf 1663051) (lf 134706483585203) (lf 13825761358))) (node (node (node (lf 647215) (lf 15369715802) (lf 647215) (lf 647215)) (lf 132503030833297) (lf 12617996333166656897094) (lf 3195173)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 6376087631) (lf 3162467)) (node (lf 88521156264080) (lf 614467) (lf 136904835670185) (lf 119856431841296)) (node (lf 58827831877675) (lf 7315628109) (lf 1117027414004498644) (lf 16644333688)))) (node (node (node (node (lf 319495) (lf 15369420854) (lf 319495) (lf 319495)) (lf 4094042157) (lf 62127843434513) (lf 1990843)) (node (node (lf 12013723795) (lf 16107044970) (lf 12013723795) (lf 12013723795)) (lf 133602945179827) (lf 136903762043093) (lf 3424567)) (node (lf 3959644179) (lf 833265998702641304) (lf 1876069) (lf 3375473)) (node (lf 1026919682631073954) (lf 98530627489893313900199942) (lf 132507057627309) (lf 126454038577176))) (node (node (node (lf 352267) (lf 136351925076026) (lf 352267) (lf 352267)) (lf 3288719403) (lf 133605361361107) (lf 3260675)) (node (lf 1677910035) (lf 7852171285) (lf 1794139) (lf 3547567)) (node (lf 1286173) (lf 12550824091) (lf 1612345298024710182) (lf 3449251)) (node (lf 100617059360903) (lf 5436416071) (lf 132506990739632) (lf 10469851164))) (node (node (node (lf 112710479126669) (lf 131955220676686) (lf 112710479126669) (lf 112710479126669)) (lf 7583703087) (lf 7852433429) (lf 3522841)) (node (lf 100615582834823) (lf 1396146674501828630) (lf 6241869909) (lf 3342675)) (node (lf 2214830105) (lf 103916399599773) (lf 66528037642313) (lf 3506559)) (node (lf 12416524455) (lf 58829979607051) (lf 2007157) (lf 14631067738))) (node (node (node (lf 5436088337) (lf 133055537627226) (lf 5436088337) (lf 5436088337)) (lf 1080961229026328720) (lf 119311441748167) (lf 3326245)) (node (lf 119307817394325) (lf 8120639543) (lf 778319) (lf 3424615)) (node (lf 811043) (lf 630857) (lf 9150666052578913616040) (lf 9664544784)) (node (lf 90067113590792198824411146) (lf 13758980237) (lf 66528306077785) (lf 113261375242286)))) (node (node (node (node (lf 11208302727) (lf 133053121708086) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 63227757764691) (lf 7852630077)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945163411) (lf 14564384921) (lf 3391803)) (node (lf 6107389979) (lf 1116994424494424216) (lf 958565) (lf 3482023)) (node (lf 56628540153895) (lf 127007486189767) (lf 62129722695729) (lf 136349643374616))) (node (node (node (lf 11476770955) (lf 1876035) (lf 11476770955) (lf 11476770955)) (lf 97318524510375) (lf 133605361344659) (lf 3350935)) (node (lf 5838675991) (lf 16443154611) (lf 12765570287955625001034) (lf 3293509)) (node (lf 6936696433977169445004) (lf 4094124085) (lf 127008828350631) (lf 3219847)) (node (lf 6715398561535624495238) (lf 7047094345) (lf 64329148424243) (lf 11677319203))) (node (node (node (lf 139271) (lf 14362124374) (lf 139271) (lf 139271)) (lf 7583703081) (lf 14295916693) (lf 3391773)) (node (lf 118209782145159) (lf 101717107957911) (lf 14832853197) (lf 3490135)) (node (lf 270361) (lf 4094107681) (lf 108807751488355205353373736) (lf 9663963152)) (node (lf 11879653513) (lf 120410416439435) (lf 7852679253) (lf 15436374118))) (node (node (node (lf 96767761850504) (lf 868453) (lf 96767761850504) (lf 96767761850504)) (lf 32439284441139) (lf 118761685926086) (lf 3244331)) (node (lf 6789122479188201341064) (lf 8120639541) (lf 14765719712) (lf 3178857)) (node (lf 1859747) (lf 1876169) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 96218878664843) (lf 1695823) (lf 1693419988130267192) (lf 15369355310))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d8a451c43908fd 0x14c2452c26104ae 0x14ca453c36d06e6 0x1bd2454c17102ee) (w 0x1d3c33146f58e9e 0x54c455c6ab0cc7 0x22be3a786aa915b 0x1ad2458c11f02a5)) (q (w 0x1cdc39a46b58c8e 0x1c6a45ac6af1167 0xe1a38dc7350e6e 0x1d3c34144a38946) (w 0x22de2a685fc8d07 0x22e6324874d0c59 0x1d3245dc74f0e61 0x1bd439848bd8e9e))) (q (q (w 0x22fe2a688b70a62 0x19d234ec74f0d39 0xde40c286bf0dd6 0x230e32186f89183) (w 0x22f439848c58a6e 0x22dc463c62d117b 0x232e39885fe9193 0xba245dc8bb0d29)) (q (w 0x76c2bb48cd85de 0x1d343a78716919f 0x234e31685ab11a3 0x8f246ac6470cd5) (w 0x95c1b548d78346 0x236e3ab862c91b3 0x237631686470eb1 0xd0c3dc466b8cd6)))) (q (q (q (w 0x23861c4840e91bf 0x238e1b383430f5d 0x1a32472c0b505d1 0xa3c336868d8e7a) (w 0xbdc16a48e7830a 0xf1429e857491d3 0x23b61ee840891d7 0x17ca477c34506c9)) (q (w 0xd2431348f1858a 0x15642d348f38bca 0x7c017425384a6 0x180c38d85a691eb) (w 0x91a47bc5890a9a 0xae415048f984ce 0x23ee34e86aa8543 0x192e325872f0c9d))) (q (q (w 0x150a327c72f0d79 0x1f4c00748fd8372 0x2406324874091ff 0x1b3a366c71f0d99) (w 0x190434b46cf8dda 0x1d0c3a286ac8d2f 0x3a482c3691207 0x1b8a483c1250252)) (q (w 0x191435249098e9e 0x1a7e3a2869e9217 0x242c373490d8cca 0x1f2448388289217) (w 0x1f5e3eb800e920f 0x241c0958123024e 0x243e4848740920f 0x10223e4c7c9001d))))) (q (q (q (q (w 0x1d4c3164911874e 0x237646e86988ea7 0x217224cc4990945 0x1a12251c4ef09e6) (w 0x2409946858c86 0x13d44254133826a 0x1f6c007413589ee 0x1a563a786948fb7)) (q (w 0x1aaa489c8b50c01 0x245e16c89158d2a 0x199c36ec7370db9 0x1b6248dc4731233) (w 0x247639886d98e9e 0x3a48fc6970ccd 0x1c7c3aa47c58f8a 0x1a1e32386869243))) (q (q (w 0x21aa491c1ff048d 0xbb2492c81105ee 0x1d143a149278372 0x191632286689253) (w 0x19ba334c4a50c19 0x1a6e0c2869b0e7e 0x1a3a495c31105d1 0x18e633982910c72)) (q (w 0x1f4e43087d3032d 0x19da496c6b906f1 0x92a31fc1850c7e 0x10ec24046778406) (w 0x5e40be82ec925f 0x24ce0dc82489263 0x1b6c49ac7450dc9 0x24e61d3840e926f)))) (q (q (q (w 0x218a49dc39d081d 0x1fe249ec8670ac2 0x13d4430493f89ea 0x10241f983869283) (w 0x4cc02449438a02 0x1fda4a2c3f309be 0x13c442e494789ee 0xf74206494989ea)) (q (w 0x25360dc824a9297 0x103c20683b3008e 0xda4457874c929f 0x25461a9874d8c5a) (w 0x254e3dd83431069 0x1eda4aac3530f45 0x894121495786a6 0x21e24acc2670b66))) (q (q (w 0x153429a495b89e2 0x257e27b885a92bb 0xc1e445869b060d 0x3a34dc7c1001d) (w 0x1f3c00747c19262 0x2ce15e80b28f9f 0x1202498c203048d 0x5e40e04961886a)) (q (w 0xafc2e682a68383 0x20bc08787b48b9b 0x1d5e376875692c7 0x259629185270c15) (w 0x259e069829b05d1 0x1c724b4c3c90b69 0x1d3c383496b8c86 0xcb24b6c7310e0f)))))) (q (q (q (q (q (w 0xc6a4b7c34d03e2 0xdaa18dc31d031a 0x934124431d84aa 0x1c9639b872492e3) (w 0x103a3a7c74f0e41 0x77413949738752 0x18a4481836692eb 0x21c24bcc35312ef)) (q (w 0x1d024bdc8130346 0x1c824bec57f0e0e 0x19043a347219202 0x166a320c7350c52) (w 0x24a439947358a4a 0x91a480c5ff0c4a 0x1aac1b3497f83fa 0x260e47d832a9303))) (q (q (w 0x1cf4317498586ce 0x614000866d130f 0x262e0f681f31313 0x1cc2391c7450e45) (w 0xbdc44d498d8e9e 0x264613e82e4931f 0x18be318862f0001 0x103a318c9290e31)) (q (w 0x17642e34719804a 0xb6445d86029327 0x265647d83689177 0x1e7a4cbc21f0411) (w 0xcb24ccc2f505ee 0x7c4404499b91f6 0xbdc3f8499d906e 0x191e32386a6933f)))) (q (q (q (w 0x18a2353c5870c55 0xd3431449a18bb2 0x26960d185369347 0x144e0bf85210a25) (w 0xdaa4d3c69d0e81 0x153430149a985ee 0x190e32186b09357 0x1c724d6c1e90495)) (q (w 0x1c761b586438c86 0x26be1b3891505ad 0x91a386c71f0e19 0x91a110c221044e) (w 0xa1c195471f83aa 0x1c263a287089363 0x1b4a4d9c6470651 0xde421586b90e7a))) (q (q (w 0x201412a87788da7 0x26de1198257136b 0x18aa4dac8a51369 0x12541c349b98b12) (w 0x26ee2428481073a 0x26f624d839d0905 0x26fe22c845b09f5 0x27064de89bb070e)) (q (w 0x1bda4e1c5890b51 0x137c1c346f78e6e 0x271623083868e6f 0x10224e3c0270815) (w 0x9c24149c9873a 0x64413d49cb8046 0x16cc0f08574939b 0x126c1c349cf8b5e))))) (q (q (q (q (w 0x12b41c349d1892a 0x275613e82ec93a7 0x17c24ebc45b070d 0x27663048611058a) (w 0x180239bc4dd0e6d 0x62c13b49db8922 0x1324205427784f2 0x13261ce827988fe)) (q (w 0x277e26e89dd870e 0x10324f0c3db0815 0x152c30849e3808a 0x18340f2857293cb) (w 0x25f431549e78c12 0x27a6386858292fb 0x140c4f5c3c3081d 0xba40eb81c093db))) (q (q (w 0x1e0c00749ef85da 0x19243a0862a8f07 0x44c386b88c93 0xa144c446b986f2) (w 0x61c007498784fe 0x182429389d8830f 0x2134276884a93e3 0x13b43fd44a38946)) (q (w 0x136c31549f38ff2 0x148428849f58b12 0x27de1e183ae8a23 0x12024fcc98306d1) (w 0x6124fdc4850786 0xfec03d46398c72 0xfc410e88c093fb 0x18ac17f830308ae)))) (q (q (q (w 0xd9c09c813b0c52 0x876355865d0e82 0x27fe27a80bf02a5 0x1992500c29505d1) (w 0x22f43004a038e8a 0x28162ec88bd8c5a 0x12fc503c9350ea1 0x44410e4a098c5a)) (q (w 0xcb210ec15b06a6 0x43c4ff8a0b921a 0x283e24e8480941b 0xd9a508c35306cd) (w 0xfe42cd49139226 0x192632486e28b37 0xba509c5890afd 0x78c010c021078e))) (q (q (w 0xf1e2b085b483c7 0x22c4372ca030dc9 0x1b42501c11f0986 0x106620c83790c9e) (w 0x193e212841d0d71 0x1b4625784a9070d 0x93450ac54b0b69 0x285e182836b0c06)) (q (w 0x130a4e9c4a713a5 0x166a50cc3d30222 0x286e2da85af0456 0x1dfa50ec10f02a5) (w 0x121250fc75b02b2 0x1c7c1254a21874e 0x288e1e7840c8e3f 0x1b9c2e186ed0e4d))))))) (q (q (q (q (q (q (w 0x28960aa83668e4f 0x1d8a46ec8dd05ad 0x19ac0a94a2780c6 0x247e48f82d69453) (w 0x246e066891b02a5 0x150a515c04d0091 0x1b7a516c1b50aca 0x11cc3abc62d0eae)) (q (w 0x19ae33588b0945f 0x1d14518c7510c59 0x28d63128a338e86 0x28de0d9830d05d5) (w 0x1d0e3a187450ea1 0x28ba360c6c106f1 0x248437c4751819a 0x1e1237cc5310c5a))) (q (q (w 0x240c315492181b6 0x1b7e37686de945f 0x1d0e31687430c55 0x289a51cc16d0a05) (w 0x191c3ac4a3b82da 0xcbe316832f147b 0x237234cc6b70d31 0x1e8a51fc0c105f6)) (q (w 0x942404a41869a 0xe242044a4388fe 0x291e1a6832a948b 0xb6a524c40d0fed) (w 0x121c3084a4b8d32 0x290c1d8847e949b 0x2946243847e949f 0x294e013802505d5)))) (q (q (q (w 0x13ea52ac49d13cd 0x8c0e04a57893a 0x54a52cc2e705d2 0xfe427d4a5b819a) (w 0x2346468862c94bb 0xc1452fc16d0f09 0x1cc42d38603114a 0x15342984a618e2e)) (q (w 0x299604c82e894c7 0xde2533c1b50a85 0x55408146bd8d7a 0x150c01383ae94d3) (w 0xeac2a44a6b8a82 0x1504467854894db 0x29be2b08608919f 0x1844538c1db0ae5))) (q (q (w 0xc4406b82e894e7 0x29de2eb862894eb 0x140453cc16b0ec5 0x2fc3c24a7b882e) (w 0x29f624384b108e6 0x141253fc11f0985 0xde253cc41714f2 0xc143c246bf8d7e)) (q (w 0xc140b183669503 0x1d563aa862c9507 0x14c429b81cb0abd 0x2a1624e8a4e8397) (w 0x18b2373c6ed0dcd 0x22bc3714a3d947a 0x22be06682d68dc7 0x2a1e40088c91009))))) (q (q (q (q (w 0x248251eca3d0655 0x1302490c99f060a 0x140a4cfc62d140e 0x101a503c50108c2) (w 0x152c2fe4a89871e 0x2a361d3847e9517 0xdaa547c5610b5d 0x76447a4a9185ea)) (q (w 0x2ce04880b291eb 0xa9a288c17f0a21 0x5e40df42a782fa 0x17be29385ee837f) (w 0x14522f8c5270be1 0x5f4152451582fe 0x8160bd8204854b 0x81a104c17b0411))) (q (q (w 0x5e40e1420782f6 0x23ae29188ea8387 0x23c2151c17d0545 0x149c2f948f18a4e) (w 0x82e0bd820a8be7 0x15ca2b8c5230ae1 0x148c2bb45738a46 0x166629285988aef)) (q (w 0xa822bac5230ae9 0x5f42e642a182fa 0x265e0bd89968b9b 0x156a0fcc17303f1) (w 0xdb41cd455b8a36 0xf661b783d88737 0x15720fdc17303f5 0x146c2af455d8a36)))) (q (q (q (w 0x179e28f85e68abf 0xa3a148c1750521 0x5d4146428f82ea 0x6a60b881a8851b) (w 0x10ba2cac51d0b29 0xdc4215442f86e2 0x10b61b8842c8857 0x6b20fbc17303ed)) (q (w 0x5c40d541ad82e2 0xe661b683988357 0x14321cbc36d072d 0x5dc285450d82ee) (w 0x143e0bb850e8a17 0x28da458c4f11161 0x5d44734a3781ae 0xc1e3f6830691cf))) (q (q (w 0x2512549c4e709f5 0x5cc4c5494589d2 0x193e1b8864e9317 0x29f24a1c37b1285) (w 0x18ec0004a7d89ea 0x18f631e80008c77 0x2319c6330001 0x18dc00046358c6a)) (q (w 0x18de33681848003 0x612336c66f0309 0x19cc0c2466f8ce2 0x61633a81848ce3) (w 0x18b21bcc6bb06f1 0x1d1432f462d8eb2 0x195637686548cbf 0x198232bc6b70cad)))))) (q (q (q (q (q (w 0x1cf437746618d6e 0x19d639e86c28ce7 0x19f233cc73d0cf1 0x1cfc319467d8e7a) (w 0x19b639f866c8c67 0x18d21bcc73f06f1 0x1cbc33746358e5e 0x1ade39786bc8cdf)) (q (w 0x235dc7150e25 0x1c5433840018e2a 0x196e375865a8ce3 0x18ea35ec6eb0d8d) (w 0x1bac35f463b8dd6 0x1a4e35486928d7f 0x3a31ec6a90c79 0x624007417982f2))) (q (q (w 0x5fe0bf800e8313 0x3a0bdc17b001d 0x1f7c007417d82fa 0x1b0e3f5800e8d53) (w 0x3a363c7e7001d 0x1f8c00746eb8fde 0x3e3b0800e8ddb 0x65a003c007032d)) (q (w 0x340cb400b8016 0x65e1b9850c801b 0x143a285c3730a15 0x14640cb450d86e6) (w 0x142e28c850a832f 0x1452286c5190a19 0x76c475450f8a42 0x1bbe27a8a5a8a2b)))) (q (q (q (w 0x2512389c4f11405 0xc4a7471587f6 0x1cf60ab8a0c8e5f 0x250a39fc4f50ea1) (w 0x122435f47458706 0xfcc27d4751891a 0x131c0a784748eb3 0x28c43a989350dba)) (q (w 0x1f7e1e98a888ec3 0x28f23f1c5890b49 0x139c3d18115069a 0x121c53047e784fa) (w 0x15342c484fb0a02 0x15d42da47eb9006 0x1fbe39a822b0316 0x1fac40288eb939e))) (q (q (w 0xe1c40487e71172 0x27cc3f987fb0ffe 0x45452347e79002 0x13ec27387a30fd7) (w 0x1f9c2538a310d3e 0x1fec3ff838713e6 0x273a3f3c7f304fa 0x27d431588050b0e)) (q (w 0xd34195869d0e82 0x135427387a3022a 0x9f440184fb0ffe 0x183416f82a09287) (w 0x125424080971286 0x1fec3ff83870fce 0x144430b87f30baa 0x118c23284fa8fcf))))) (q (q (q (q (w 0x1f9e3ff83870fce 0x189c4a1c35d0bfd 0x25ac49487310b4e 0x25163aa8a311172) (w 0x1ffc1c389bf0fcd 0x7c0e047e78c2a 0x2c003817c929f 0x1e1408f89fe93eb)) (q (w 0x1404501c15502d2 0x1a7c3f587a309d2 0x27cc46d8a310c8a 0x291e3fd8a0d8ff2) (w 0x293c04b894b0d35 0x140234dc4811486 0x1a7c3f587a309d2 0x296e13e84f11462))) (q (q (w 0x285c1a289b506d1 0x1cc43f587a302d6 0x18b445c869f0d6a 0x296c27881551462) (w 0x1a6c243849f0f0a 0x185c13e87f3148e 0x1fec3f385110baa 0x291e27887fa8d37)) (q (w 0xf3c1e9840b0fed 0xd9a52dc11f098e 0x4543d14a618686 0x2a2626a84e90982) (w 0x1fe4237838914b5 0xc145084a95890e 0x2a5423b8a5a952f 0x1b7c3738a8909f6)))) (q (q (q (w 0x296e20d880311b6 0x103c20684770eb1 0x296c27789f30fee 0x202434d86170fe6) (w 0x265234dc7fb0fce 0x1e8c12687eb069a 0x13ec1fc84e90b66 0x1ffc28189e702aa)) (q (w 0x1d6424e8a0c8eb3 0x175430b827d0fe6 0x1a6c3fd87e70a22 0x1fae49a8a308eb3) (w 0x18aa4cac3d31411 0x24a419684c50af6 0x1aac356869d1212 0x9341a6811506d2))) (q (q (w 0x1e8c30b85b30fe6 0x13ec26a83f909d2 0x1ffc28189e702aa 0x131620d88030fce) (w 0x11c406089ef0fe1 0x26404e88db0dbe 0x27cc2218785000a 0x121c24e84b10ff2)) (q (w 0x1a6c3ac841b098a 0x13163fd87e70702 0x230234dc3f90b65 0x114c10981cd077a) (w 0x16942d385ff0bfa 0x22cc09c813b065a 0x1d1c330864712d6 0x1624314874b0e92)))))))) (q (q (q (q (q (q (q (w 0x20141a681150a9a 0x13542748a1b0f46 0x1efc3fa87fd0ffe 0x15d427d880307ce) (w 0x17cc3f9818d0552 0x200428181550c2e 0x20242eb87e70702 0xef6182836a8427)) (q (w 0x121c3fd84f1150d 0x154c2aa88c088a7 0x17f41a584d70cc3 0x24a439886270c4a) (w 0x161c2788a311172 0x1fcc1548453139e 0x84c24386170be6 0x1fd43fe87ff1012))) (q (q (w 0xf9c1c088010f7e 0x13142eb87fb0fce 0x22e42778a488427 0x1e8c1a686290e82) (w 0x1fec26a83f309d2 0x13142eb87e709f6 0x18a2229c6170fe6 0x135427487599482)) (q (w 0x1e8c26d89a28fe3 0x19143f885011406 0x27cc45c88db0e82 0x1fcc229849d0ff2) (w 0x1fec3f382130c2e 0x1aaa109c4c50bae 0x1ad41b444539172 0x1f9e46885a8898b)))) (q (q (q (w 0x1a42193c3270b05 0x247423847f18c76 0xf6c206491d8c02 0x28263ab84709347) (w 0x1bba109c6150425 0x2a343fb4a0d8222 0x296e27789f31483 0x16bc2da822b0e69)) (q (w 0x284c38687549513 0x27ca54ac803100a 0x18fa21bc4370866 0x25541b44a9986a2) (w 0x1fac2614a9b914a 0x139c3d18115153b 0x2a7e1e987f309aa 0x454315890f0985))) (q (q (w 0x233a550c34d09b6 0x1b3c28384070712 0x274c3ff88db152a 0x2a843d18a7b1526) (w 0xf4c3f988050b12 0x18543fd87f7153e 0x84c3ff83870c2e 0x17a45374a7b9006)) (q (w 0xe441c586b89547 0x14040aa8a16954b 0x202445c86ab0e62 0x121c25489d30f0a) (w 0x1fdc54f8a7b09f6 0x185c3ff83871006 0x1d0a53dc6150ff6 0xd343a1c8050b12))))) (q (q (q (q (w 0x9f451e4a9f9006 0x102454485390baa 0x119426a83cf153e 0x1e8c08a834d08b6) (w 0x9341b44a9f89ce 0x140c2d98155154f 0x162437488050d6a 0x2a7c55084c30b0e)) (q (w 0x139c3d1834d022a 0x2a7e27d880309aa 0x5541a2830506cd 0x1fcc45c86ab0a02) (w 0x274c3c288090c2e 0x29ec54f84610952 0x1fcc3ff83870426 0x29ee30a87fb0c2e))) (q (q (w 0x27cc27784951481 0x18543fd8a7b086e 0x10de3ff83870426 0x2862468c8d10b49) (w 0xfcc2064a4189b6 0x136c3248a1894f7 0xda2324c7a312aa 0x29e43d14a9f945e)) (q (w 0x2aa604c844294f3 0x1402555c1bd05d5 0x2abe2748aad82d6 0xdaa318c6310c4d) (w 0x1aac1b44ab188a6 0x29261e98a489567 0x10543274ab5879e 0x180a55bc06900da)))) (q (q (q (w 0x152c45ac36b116a 0x2ae62d985af049a 0x2aee216863d0dad 0x2af62a581990a8d) (w 0x27fa55fc1ef1181 0x1d0c4014ac18222 0xfcc52488028e87 0x45426a8a9d086e)) (q (w 0x185c3f984e90f46 0x2ad44014a9d886e 0x1ba412684c4956b 0x130c262c5870b66) (w 0x47c26d8aa10e86 0x12d40b487a312aa 0x17c0004ac382aa 0x10b455786d50ec6))) (q (q (w 0x135c26d808d0f46 0xcac26184c703ea 0x47c3df87f5065a 0xd9c355869d1212) (w 0x127c3c28345060a 0x55455a8ac308d6 0x202454e84fb0a02 0x10dc1c088030b72)) (q (w 0x286a0fac6170fe6 0x29245504a9d8ac2 0x1e8c54e88050b12 0x1ffc28083f309d2) (w 0x9f44664a499006 0x161c1268a9e919b 0x2a7e2b085af0b6a 0x1e8c40285891541)))))) (q (q (q (q (q (w 0x200c3ff84e9153a 0x2a7c2c488049587 0x2a7e1a284db1542 0xbd417e830111cd) (w 0x131c1b381ef084a 0x24d4355832d0656 0x1994331811f0d3e 0xd1454f87a31406)) (q (w 0x295c25887f90f0a 0x55455a8ac309f6 0x185c3f981f51492 0x84c40185b90ffa) (w 0x16243f341f5886e 0x1f9e30a87fa886f 0x24e43fb41f583ea 0x27ce3fd89f309de))) (q (q (w 0x27ca524c3ad0909 0x7d610981f50c2a 0x18a2109c90f0981 0x296c3fd49f39466) (w 0x2476060891c94b7 0x14c425f86e70df5 0x284237dc3d3071e 0x161c2d94a9f88a6)) (q (w 0x4541098628956b 0x16244014213869a 0x17644028a330c4a 0x13540fa88071012) (w 0xe1c26e87fb09e2 0x62c2ba4ac38ffe 0x2b164e78a890b36 0x1892563cac30ffe)))) (q (q (q (w 0x24a425f85c30af2 0x1cc439989090e9e 0x242426045798bb2 0x17f4246821d0222) (w 0x200c544854b0af2 0x1fd43fe87f90846 0x139c3d184d50f7e 0x20242ec84dd0ff6)) (q (w 0x1ffc1c381f5100e 0x24d45204ac99586 0x1fdc4018acb9462 0x11845638ac9151a) (w 0x1fec27387a308b6 0x2b1e3ff838709ba 0x2b0c5638a5b1589 0xe1c26e845b08c2))) (q (q (w 0xd4c3a14a5b8ffe 0x103a561c7a309aa 0xf940018ac58766 0x1bec3fb840d158f) (w 0x29bc40088030a12 0x13543fc84231586 0x201c26e87fb09ce 0x296c304854b03ea)) (q (w 0x1ffc1c3846108ca 0x200c2c486488df7 0x20144f38a8d0fee 0x142437c46498ffe) (w 0x192453788011006 0x116c37d847f0712 0x201c26e87fb09ce 0x296c304854b03ea))))) (q (q (q (q (w 0x1ffc1c3846108ca 0xe1c26e87fb09e2 0x241431446498ffe 0x1be62ec84db06a6) (w 0x5b435a8a970f09 0x1be431488a50e96 0x5542ec84db06a6 0x152c53588008df7)) (q (w 0x239613e88e4920b 0x282252dc3051409 0xbec48e4a09817e 0xd4c3208600923b) (w 0x2822320c5d909b6 0x1c042ad4a09890e 0x25b45094a978cda 0x25b62ec8509116e))) (q (q (w 0x27fa561c431149d 0x125449f4ac982ba 0x289e0b58a26927f 0x124418286410f46) (w 0x98a320ca3b0f0a 0x28ee336868b00c6 0x73410c82ff0b12 0xd141b483670c4e)) (q (w 0x1ff445c86ab0e82 0x2b362ec81550f7e 0x84a567c64909f5 0x1644460421389b6) (w 0x296c4034ad18b26 0x1e14243880903ea 0x1ffc1c38acf0952 0x2b4e49486268953)))) (q (q (q (w 0x2b5618283451225 0xe1c254893f09f5 0x2842254c6490ffe 0x1202324c60d05de) (w 0x175c306493f8836 0x1d3256bc62905de 0xe3c2984ad9868a 0x12a42538ace95b7)) (q (w 0x1302254c7ff070e 0x1e12567c11109b6 0x5540b488a5077a 0x1e8c35a83bd82d6) (w 0x1be237dc6fb0c5a 0x16cc3d18add849a 0x201427d83f909d2 0x12a428181550df6))) (q (q (w 0x7d440388090ff6 0x1c9e39384be8df7 0x1c9c2fe85091209 0x200c28783d30af2) (w 0x17643fb87f90846 0x121c28084d5100e 0x296c3c2457983ea 0x20242bc8727893e)) (q (w 0x1fec24381f5100e 0x641cd45798df6 0x24162c486248737 0x120c23f8099088d) (w 0x1c46388859494b7 0x150256fc5630a81 0xf142d74ae18a1e 0xe6e1cd840695c7))))))) (q (q (q (q (q (q (w 0x18f2572c0db0905 0x101a573c6c100d2 0x1502574c3eb07d2 0x10142bf4aeb8712) (w 0x2bbe1fa83e295db 0x29221fbc3f700f1 0xd143134a4981be 0x2bce1c4848295e3)) (q (w 0x2bd61f783e90afd 0x241257bc63f0e09 0x2cc08249058bb2 0x15241e285428167) (w 0x2bee1d6848295f3 0xdaa57ec3a5070d 0xc943144aff8d56 0x24d449485c70982))) (q (q (w 0x13543a98a310e4a 0x202456685009603 0x13542708758959b 0x2c0e1e48a888eb3) (w 0x1d644018acd100d 0x201c2ec8a311252 0x2c0428047599012 0x108c10987a3144e)) (q (w 0x201c2ec87590ff6 0x1d663f987f91012 0xda41828a5f1369 0x20240aa834506ce) (w 0x97c18188ee959b 0xd1454083669603 0x14040aa84fb095e 0x18543ac4a819012)))) (q (q (q (w 0x280c5818502960b 0x1fcc3fc8a8109d6 0xdf458287fb06f6 0x235435a875903ea) (w 0xc9c26147598c5a 0x200c3a183d30b12 0x24d458287fb0fe6 0x1d644028a310e12)) (q (w 0x1d0e26a8500864f 0x18b435a8acd064e 0x16da193c7f30eb2 0x186419347598b0e) (w 0x135432085009407 0x280c3fd8423132a 0x201c3fc88091006 0x280e1c7846e8c83))) (q (q (w 0x13ec513ca2709d5 0x190430b83269503 0x87626d821c864f 0x5b43d188a512a1) (w 0x2a0a320c15502d2 0x2a6a452c7a312aa 0x1d8e3b187a302ca 0x1d8e3b188a514bd)) (q (w 0x2b44181825f06c9 0x18ac31485e50bc6 0xef61de8762914b 0x1d8e20985910b49) (w 0x13ec393c4870e4d 0x297e4048807064e 0x1354270895513e5 0x202440385d914be))))) (q (q (q (q (w 0x27ce24d850292ab 0xe8c52d45798af2 0x152c3ac4a8386fa 0xdac2ff8625049a) (w 0x28c435a88b31252 0x1e14182862d0ea6 0xdec1be84eb02d2 0x15e40aa84f90df6)) (q (w 0x201c2ec832707fe 0x140a2bcc4d51012 0x18b439386b5077a 0x255452f8579100a) (w 0xef61938809100e 0xef40fa849b09f5 0x27cc0fa4579864e 0x2a7a37dc327077a))) (q (q (w 0x138424087a31242 0x7d424d88090872 0x1bec0aa8327077a 0x158c54443278af2) (w 0x2d449f456386f6 0xdec1938a268e4f 0x1bec1de81f506fa 0xa7417343278af2)) (q (w 0x13942718386877b 0x19bc33f81f889c7 0x150401381be89cb 0xae415345798a86) (w 0xdaa37dc2ed05d6 0xbbc305475985de 0x109c06284749243 0x25562b58386927f)))) (q (q (q (w 0x125e2508497070d 0x27ce2a083c314d5 0x12ae25984ab070d 0x29bc259c46513b1) (w 0x15ac4ec4a278ac2 0xd141b34a5f86fa 0x2a7e1a283689537 0x2012566c7030395)) (q (w 0x2c162a5856b0b4a 0xd4c4a885a10c55 0x16860aa88b90e82 0x2c1e31b867d03ed) (w 0x20142d085891609 0x200c4ec8a5f0a06 0x1c5c27087a309aa 0x137426f84a91172))) (q (q (w 0x1ffc19387fb09f6 0x1d4c39285c28b43 0x107c2138ae6960b 0x29f423883910716) (w 0x1efc3fa87fd017e 0x12c43c283e7090e 0x1ffc4e988db0dbe 0xc9c2d0849d0ff2)) (q (w 0xa6c17645a1900e 0x14d23fec0dd0f7f 0xc2c3064ae78a96 0xdf41c084a89613) (w 0x2c361f98a569617 0x2c3e2b9818d0be1 0x29e626a84db14f1 0x29e44ca85bb0c49)))))) (q (q (q (q (q (w 0x2a5438b87410b4a 0x16841e988071172 0x158440188050b12 0xc9c3ff89d90a96) (w 0x296c3fc4a799616 0x27c2588c389071e 0x1bdc58885310a96 0x29e440085090ea6)) (q (w 0x16844018807096e 0x280a53ccb0b064e 0x28243c24a038846 0x12743fc84230962) (w 0x16844038a79064e 0x280e3ab8a028b43 0x54a504c5eb1611 0x35c5554a79817a))) (q (q (w 0xdec54085029557 0x12b458584b703ea 0x1f9c19385a103ea 0x15ac54443278b42) (w 0x1f9e26a84fa8b43 0x143628686730c6d 0xe1a540c3cf1489 0x5242604b099296)) (q (w 0x2c4e1d385409623 0x1a2a58ac5ed0c19 0x702345c2630cda 0x18fa58bc56d0ac2) (w 0x23842984b1984be 0x175c3094b1b8a96 0xdf41ce8a5a8c27 0x2c7e2ec85fc963b)))) (q (q (q (w 0x1212054c0a9013d 0xde43624b218836 0x2c6612d8b1886f3 0x15562aa819f0a65) (w 0x14c2591c2ab11cd 0x1cac2f34b258712 0xfcc4e2472b8d7e 0x2af655e8602938b)) (q (w 0x1202593c3c50811 0x16ba594c43d01ba 0xfd42064b2b87ea 0x16862d08386965b) (w 0x175430b80970541 0x16d2150c4810c1a 0x2af416c4b2f83ba 0x2cc606688b0957b))) (q (q (w 0x10343f7c3f50fdd 0x2cac5444b33939e 0x1fbe3f789ce9657 0xdec20783c51511) (w 0x275e1f989d6966b 0x2c4a59bc68f0519 0x152c5444b398ac2 0x2cf61df85309677)) (q (w 0x2a5259fc1bd14d9 0x103a54ac40d079e 0x11642234b418756 0x120c04c8a8c9687) (w 0x2545104b45874e 0xf244674b478136 0x13442064b498a82 0x2d2e211847089a3))))) (q (q (q (q (w 0x180a5a6c42308dd 0x176454348c7918e 0x244e2ec8912969f 0x2d461ce843d08fd) (w 0x17641d38ab9150d 0x121c40484b5060a 0xfd40fa88070f0a 0x103420783c30952)) (q (w 0x2ae619387f71616 0x12743fc875714f9 0x1fdc20783891572 0x14040aa8169064e) (w 0x27b43fb4a7d89f6 0x29f427484a9064e 0x12fc49b847493db 0x108c30b8806926f))) (q (q (w 0x2fc38987f3126e 0xf3c1c4839d0ff2 0xc9c3fb840d081e 0x5540b487850952) (w 0x13a427087fb13da 0x2d323f9ca7d09aa 0x1d5e20783890eae 0xe9c40489cf169d)) (q (w 0x1ffc19387f7093a 0x29ec27549ed890e 0x27b42c38a3494fb 0x126c40485d9081e) (w 0x136c19387f7093a 0x27b63f987a30ff6 0x121c4f687570ff1 0x1d5e3fd83270fee)))) (q (q (q (w 0x13ea3fdc90b0659 0x1fdc585875714fa 0x27423abc7f3064e 0xc9c3fb890b9346) (w 0x133c20449ed8ffe 0x137c25483c314fb 0x2ae63ab83270fee 0x1fdc5a7c9a313a5)) (q (w 0x12d25a9c7ff064e 0x2014585837b0c82 0xf241e18ae08c83 0x176454386410952) (w 0x2ae42808b531012 0x1d5c4f684870b72 0x268c58184a88c83 0x1d5c19387f70c82))) (q (q (w 0xc9c49d87f68c83 0x2a52402c4df0952 0x1fdc40088030a12 0xe7c53e49ed864e) (w 0x13ec26f84a913da 0x1d5c19387f70c82 0x29f63ff85a093db 0x14c42e1846d0bf9)) (q (w 0x1d4c37b87251166 0x286c400854b0a12 0x20242ec88030ac6 0x27b440287f914fa) (w 0x190427d84df0952 0x11b63ff8b0b0eae 0x2c2c27589eb09f5 0xdec3f983270fee))))))))) (q (q (q (q (q (q (q (q (w 0x1854236880703ea 0xcb2193c46d100e 0x1a6416c446d8c8e 0xe1c1fc85ae8c83) (w 0x1fce53d83868eaf 0x17c23fbc5610a81 0xb1c30547ff88c6 0x8c04c81789003)) (q (w 0x20161d484829007 0x2082404c49f0905 0x114c47749ed860a 0x2a1e1a6862a94fb) (w 0xcb454ac1e9048d 0x155c2ac8ad09573 0x2c2e32189c295c3 0x18f25a9c06f101d))) (q (q (w 0xd9a5aac1170236 0x18a25abc2ff069e 0x2d661a783670566 0x2d6e12782510c6d) (w 0xd145aec99b153d 0x46408e863a96bf 0x13a4273838696c3 0xd9a5b2c4fb16c7)) (q (w 0x6125b3c33f05fa 0x2aca5b4c24f04a2 0x1f12559c8b90686 0x2dae40b800d0016) (w 0x170a5b6c3530f49 0x1c5b54b6f8bb2 0x2dc6031880e96d7 0x92a5b9c26d048d)))) (q (q (q (w 0x239a5bac71f0386 0x265c1254b77811a 0xf9420649978492 0x2dee0d8854296f3) (w 0x2daa554c4591551 0x2abc3684b6b902e 0x2dfe091814296fb 0x1e403e81df0041)) (q (w 0x2dfe0558b7e9703 0x22d612b854d1169 0x90a5c1c1db0385 0x6641254b858362) (w 0x2e2619e8368970f 0x2e2e0cc824d0489 0xd344b789a71371 0x2c0e58187ee934f))) (q (q (w 0x279a259c4b30c11 0x103a587c9d9161e 0x19bc3654b8d88ee 0x11fc40184828d97) (w 0x152c0cc88ba971f 0x91a45dc5410a92 0x93454f4b91844a 0x22dc4c685c29727)) (q (w 0x14cc11a8580972b 0x25ac461870d0b4e 0xdaa3a4c749172f 0x2d0c2414917922e) (w 0x2e6e04b817c9733 0xec25cec58f0c4d 0x2e7e24284810786 0x8444c44ba18876))))) (q (q (q (q (w 0x9845858a9e9747 0x2e960db89969617 0x92a5d3c1b905d5 0x2dd25d4c17b02f2) (w 0x103c20683a7008e 0x245e17a89169757 0x15042a481db037d 0xd0c0b28368975b)) (q (w 0x2ebe1d3854882cb 0x12125d8c3a71759 0x6744c44b999732 0x14242e1419d834a) (w 0x2ece1ce8b0e834b 0x152c2eb86310b4d 0x2232318c6110c1a 0xde41cb4bb592ca))) (q (q (w 0x152c299437986da 0x171a5dbc6f50c22 0x1a1c11e45c78e46 0x2eee14382d49773) (w 0x14842918b1310f9 0xdcc28c8988977b 0x2f061e78584977f 0xca22a3c3a70a8d)) (q (w 0x120a5e1c1f1050e 0x2bca5e2c3c9078a 0x17642ff4af3890e 0x2f2612a8a9e978f) (w 0x150a1d0c3a1081d 0xd241944bcb8ac2 0x6644ea434984fe 0x2f361f983e493ab)))) (q (q (q (w 0x18325e7c3c50765 0xf0c1d94bd188ca 0x44c050813897a7 0x44e28485c48143) (w 0x215c5eac0630ef1 0x2f66031876697af 0x2f6e03780610ed5 0x4d25eec947064d)) (q (w 0x3342384bdf893a 0x209408787aa97c3 0x20cc08787b897c7 0x2f9e5ed8bdc97cb) (w 0xd144d9c9b30c59 0x7dc31d868097d3 0x2c00386c297d7 0x1c3e44bed9112))) (q (q (w 0x90a5f7c82d0016 0x2c003817b02f2 0x2fbe0068bee97e3 0x2fce19d86170549) (w 0x111a5f8c00d17e1 0x92a266c4cd08b6 0xb7418c4bf5836e 0xeba5fbc1d70572)) (q (w 0x75c1214bf995f2 0xe242a44bfb83ba 0x2ffe241844297fb 0x75e0ee81d70491) (w 0x15d2600c3d31541 0x1bcc0cb4c03978a 0xf4c2034c058c7e 0x30260db82ec980f)))))) (q (q (q (q (q (w 0x2d165a286071625 0x1dea605c5d910b1 0x176443b4c0d8bb2 0x2e6630b8b98981f) (w 0x304619d809717e5 0x92a609c5091031 0x6ec1254c158672 0x30661998bfa982f)) (q (w 0x13aa60dc3fb00b1 0x13fa60ec37b06fa 0x307e30084d5090e 0x30862408a4301c1) (w 0x150a611c1bb0491 0x29c2612c6170a1e 0x309e305860d0792 0x17c4231837d14e5))) (q (q (w 0x8fc1734a73984e 0x30ae2a685a69853 0x15842d84c2d84ae 0x28c43848580985f) (w 0x130a619c1f11863 0x141d84c3587a6 0x234261bc44714b6 0xf242bb48d18b12)) (q (w 0xa3a61cc60703ca 0x19ec34881ad0306 0xcb400b80890c76 0x1a0c34e823d0652) (w 0x60e0f883650d56 0x1aac34e80350659 0x60e0f883650306 0x150a0d6c1f10b01)))) (q (q (q (w 0x1422146918ad2 0x124448e43af875e 0x14244628754923b 0x30ee2118936918b) (w 0x30f641b84910f11 0x11fa61fc22f0b65 0x2741534c418996 0xb9a2e7c2bf0b9e)) (q (w 0xf145274c43857e 0x25c1534c4588fe 0x902623c2eb05ce 0x1b442814c4983d2) (w 0xb9a626c37b1897 0x922627cc470662 0x314e0f08c5183b6 0x2de262acbcf081d))) (q (q (w 0x15b42da4c5786f6 0x29e60ab8a7898b3 0x316e23f83c50c21 0x1d9262ec9d10a05) (w 0x11e45544b7196e2 0x133604d84cc88f3 0x29c22cdc5250b35 0x13c453f4a718a46)) (q (w 0x2aa61aa8b7e94ff 0x2f824fac00d13e9 0x13b45a54b7f89ea 0x2f8606f8c089697) (w 0x1f7a50cc4ef1431 0x13c456747df89de 0x29062778a40959f 0x297a604c4a11505))))) (q (q (q (q (w 0x13d449f4a5f86fe 0x2b060ab8ac0927f 0x316a5dfc177177d 0xe043a24c5b8942) (w 0x1cae28f872a8e8b 0x2eaa501c4ef1405 0x5cc5f54bab8006 0x309e4b28c2697d7)) (q (w 0x24da568c51d15a1 0x146c570493789da 0x6760b8819c95c3 0x1d82330c51b0cc1) (w 0x14073476189ee 0x13b45a640e581ca 0x2d362508b1c81cf 0x26525ccc6191731))) (q (q (w 0x13b461d499589de 0x18d432680709877 0x19364168bee80e3 0x16d25f7c1b70df5) (w 0x14242994c5f84da 0x162e2c588c098c3 0x318e013853d1705 0x10220d4c01d0351)) (q (w 0xdec39a4bcf979e 0x9240d78bf098cb 0x31a61c7853498cf 0x702635c1990491) (w 0x16c2153c2a7000a 0x120a2d8c5230a4a 0x31942ba4c6d8762 0x31be0dc8c2698cb)))) (q (q (q (w 0xbaa638cc570765 0x2be42bb4c7398de 0x2bdc2ae45778a86 0x31d62b0860a95ef) (w 0x31de30582bf05d1 0x31e6449854d1141 0x31ee447854d1135 0x31f6005800d1751)) (q (w 0x1c005800d0dd5 0x2fe42a44c7f911a 0x32062ec886897f3 0x23e2641c3d30b09) (w 0x2540984c8583fa 0x2b3c4878628990f 0xf361e6802e9913 0x2404a82070675))) (q (q (w 0x323606d82e89917 0x2742647c4230b85 0x17644444c9189d2 0x17645f64c93911a) (w 0x1c005800d0dd6 0x12045624c959926 0x2c006817e992f 0x15da64cc521000e)) (q (w 0xa4c4fa4c9b8372 0x327e0068178993b 0x32863bd841710b1 0x21da651c5d91139) (w 0x2c1a652c7bb09b6 0x5cc01e8ca78422 0x2be05782ca9953 0x2d2a655c5d91041))))))) (q (q (q (q (q (q (w 0x11945874cad817e 0x2b6e2848ada995f 0x17fa593cb270ae5 0x10e45214cb18a9a) (w 0x434085863c9967 0x32d61a989b8821b 0xa741de802305d1 0x32de64e82e8877b)) (q (w 0x1b0265cc0230366 0x7f41214cbb9632 0xa7414985f0997b 0x33062cb85b2997f) (w 0xa6c19d809505d1 0x33160d782489987 0xba2632cc650b69 0x6e41734cc781ba))) (q (q (w 0x332e023840c9993 0x1842519ca331341 0x333e3058ccd8ffe 0x2b44570848d0bf9) (w 0x15343a4862695c3 0xb5a3a4c5890bb2 0x13d43c74cd1850e 0x334c4e884c899a7)) (q (w 0x1e5426e84df070e 0x334e27887908993 0x13dc3c644c98992 0x1bb2264c4c919ab) (w 0x2204006800b000e 0x34003817a99af 0x2c00387ce99b3 0x1eba66dc851001a)))) (q (q (q (w 0x15842bc4cdd821e 0x337e28488708af3 0x1c4a66ec11f19b9 0x2f43c74ce187a6) (w 0x7c440d4ce3819a 0x4443d34ce59016 0x1e2405f882699cf 0x1e1c05f881099d3)) (q (w 0x2c0074ceb99c6 0x3400386a8801f 0x2fb2354c87d0016 0x2ee43164bed801a) (w 0x20840d188949773 0x33be030877a99db 0x228a678c0610ef9 0xb62679c3c50792))) (q (q (w 0xdc5d14cf5819a 0x43c53c4ba3847a 0x95c38e8c2c99ef 0x33e612b83688e3b) (w 0x33ee17a815f06cd 0x612142c28505b5 0x33f628f81c90566 0x36606a80d902f5)) (q (w 0x1cb2231c4630bdd 0xabc14785e70d26 0x149c29186088d27 0x28be51788ee99ff) (w 0x1f403c81df04e9 0x340e0af87969a03 0x3222558c2f71561 0x10da644c35309b6))))) (q (q (q (q (w 0x1fec2614d05882e 0x8c4115807c8ff7 0x342626a81449a0f 0x1432685c0610ed9) (w 0x2a62286c5d90bca 0x2c643964a99869e 0x311a686c2b30bce 0x17946024d0f8b72)) (q (w 0x29b2602c6270bb2 0x6c0d54a6d8376 0x150c62985768037 0x169c2fc86269a23) (w 0x17fc30f85a69a27 0x12e422686d29a2b 0x1b4e39789968973 0x14ca5e0c1e91781))) (q (q (w 0x19e42a68a630352 0x16020d4c6370dea 0x47c42e4d178e1a 0x2b4e56986ac9a33) (w 0x1032401c3df1005 0x46c31743df87be 0x12b42d985729a37 0x268268ec60b0c1a)) (q (w 0x21ac4928c81183e 0x12c43064c1f90d2 0x1a460d886909a3f 0x307a337c66f0e21) (w 0x30c2388c925144a 0x11b43164a258b12 0x9ac13387d288db 0x29f41268246983f)))) (q (q (q (w 0x33440a8832a94fb 0x1a5434e88b902a3 0x30c64348287068a 0x14125becb7d0a05) (w 0x2df43d64d2189aa 0x5540b0815b0eda 0x33ec1b3878f1a47 0xd144308c310d56)) (q (w 0x177c36a842a9863 0x47c2e285c90ce2 0x28f439181ef022e 0x10ae1a28a3117d2) (w 0x13ec4d184dd0b41 0x240c0b24d2590c2 0x1db43d689b904c2 0x13ec0b6816909aa))) (q (q (w 0x12c469288670a06 0x1e3c21581351292 0x249417982f105ea 0x217c43185091862) (w 0x21a414383450fa2 0x5241b341659022 0x22e451e88dd0d56 0x30c624387e68857)) (q (w 0x21a4640891312ee 0x1a5434e81509a4f 0x12c42814151850e 0x1e3c695c1551a53) (w 0x1d0467d83670e22 0x10ac0a886ab0e62 0x20444348287068a 0x10ae00b82da82a3)))))) (q (q (q (q (q (w 0x984388ca390ed9 0x184449e85890c62 0x7a453e4d2d8962 0xd14518869f065a) (w 0x21846914a7d823e 0x28f41688a289a47 0x29f417a878f1a46 0x185442e8949023e)) (q (w 0x1e3a53ec3451022 0x34b2691c15f1a46 0x1e3c43281650a52 0x544177892505ea) (w 0x209c1a2881114fa 0x18ac2bd84c282cb 0x34b60d8824894fb 0x2ae2697c1990485))) (q (q (w 0x12c40814d318c8e 0x3243174d3382da 0x46c036862e9a6b 0x18544a44d37822e) (w 0x34ee34e8ab89a73 0x34f6514832511b9 0x33ac69e845319f5 0x34f6408878f05ea)) (q (w 0x16d233cc6790c6d 0xa1c51e4d3f8ad6 0x219c49e85b49a83 0x351612b8ad89a87) (w 0x18b435a8d2306cd 0x24940a88d39068a 0x954258871082a3 0x5446918ad91a7a)))) (q (q (q (w 0x1c460b288270ff2 0x18544328bc310d1 0xd1454f86ab0d3a 0x274c6924bc39a46) (w 0x34e612b88671346 0x1c4409a89491786 0x2044413886102a2 0x157a0a8c1650ff2)) (q (w 0x59629985370776 0x16cc4b483f9070d 0x1c460a782da8abf 0x18dc4b4c1171a35) (w 0x1c441a581a10336 0x1a6419783290692 0x2a2a0cdc62d0c8e 0x161c27d85af090e))) (q (q (w 0x1d044d0862709aa 0xca4350869d1166 0x16242d988668e23 0x30c69a4a8b8b0e) (w 0x140c55789d29787 0x26ce0f889b29a37 0x13a469ac9d30a05 0x18ea6a3c5011a7b)) (q (w 0x8f26a4c06b00ce 0xefc2ae4d4b83d6 0x85c10d85a90b4e 0x1576230855e8437) (w 0x13ea6a6cd490309 0x1943b64d4f890e 0x354e0f4894c9aa3 0x24244948a7d0659))))) (q (q (q (q (w 0x355635586ad0d3a 0x219437483d314fd 0x355e413811f1a62 0x16cc2da859712a9) (w 0xca40448b2292ab 0xafc5394b23865a 0x23941954d59984e 0x1aac331869d1162)) (q (w 0x1722472c11f06d2 0x7945334d5b8a12 0x35760cc853494cf 0x1aac181869d1645) (w 0x60e0f883690306 0x234a6afc2570e99 0x1c242c248d38a9a 0x5926b0c5091462))) (q (q (w 0x2ae231fc63f0e0a 0xb9a55cc85d023e 0x2ae26b1c2bb0582 0x189a55cc8270c2a) (w 0x1a7c55c8c811516 0x22e4518824d0e82 0x209c1a2886515b2 0x9344994ab990d6)) (q (w 0x2cd45994d65953e 0x128e43086150946 0x2cce29883b90bf9 0x2bd42c786610972) (w 0x189c226808d0506 0x22cc0d281131342 0x1bd4383874f1252 0x142435586ad0d5e)))) (q (q (q (w 0xf3c26a897c8973 0x2a2c368840d09f6 0x252409a88611346 0xd9c12683050f1e) (w 0x320428484b9153e 0x217c41d84a310d2 0x21ac41383450fa2 0x25f643288631572)) (q (w 0x2c043a0825b0351 0x12e43138b57153e 0x18544348c810a12 0x25f443385891292) (w 0x217c41d886310ca 0x209c1a282cd0fa2 0x1fe455c815110d6 0x152c6a785fc8353))) (q (q (w 0x268447e84d512fb 0x18544348c810a1e 0x1abc49488b31292 0x2ae40d48d650d5a) (w 0x209c1a281510ff2 0x143429941a990d6 0x176459181f1046a 0x16d42c3854b0c4e)) (q (w 0x1bdc1b388670b66 0x93412b8251049e 0x1d4c35587410c8e 0x218c45c862d15b2) (w 0x54416687d110be 0x14364358827068a 0x2ae641386151a31 0x163c0c1824d0b65)))))))) (q (q (q (q (q (q (q (w 0x1f4442f883b0b0e 0x209c1a28151059a 0x1d0460281ac8307 0x1a74128824f0e1a) (w 0xd141968b5f0d46 0x60e0c18ab903e2 0x16e44328d5f10ce 0x209c1a287d110be)) (q (w 0x6a4286852910d6 0x93455a8626835b 0x219c45c8ad90e82 0xd140d68c811a8a) (w 0x6b60d4886b104e 0x162454f86431859 0x218c251886704ae 0x6b40d4886b104e))) (q (q (w 0x138455644a390ca 0x1f4442f81828a1b 0x2d7a0c1c8270b72 0x60c43382571572) (w 0x21940f884a30a52 0x60e0d4886b104e 0x1404503855f0a05 0x1db4182878f02da)) (q (w 0x2f241b38867049a 0x142425c8749153e 0x1f44430885f1076 0xf7c47f44a3868a) (w 0xba43c781bd01a6 0xbbc182827d05ce 0x209c1a28d270e22 0x186c09a815110d2)))) (q (q (q (w 0x2194251886303e2 0x6b40c188691902 0x6b6413886b0352 0x95c2c48ad3153d) (w 0x320443281ad10ce 0xd1443581a90306 0x5ac6a34183904e 0x2184030876d0353)) (q (w 0x128e2c48866835b 0x1a4c1858627183e 0xcac126808511ca 0x34ec49484d71162) (w 0x1ab46aa86630d3a 0x17d41a282cd0d56 0x12e6413811f02a2 0x34743068b2d13a5))) (q (q (w 0x92431381af0bae 0x2dda2afc8611516 0xcb419581ef0556 0x1b40438aba8c87) (w 0x1a9432288b100d2 0x355c26384d70c86 0x1ba42af884b07a6 0x73469d8d310e82)) (q (w 0xd9c6b2824d05de 0x20ec08f84b9153e 0xd1416687d110be 0x5444328183104e) (w 0x12e642e861b0b72 0x1eb42d984db0d4d 0x95c3a08867035a 0xcb45af869d049a))))) (q (q (q (q (w 0x1fe40f88345023e 0x60c413885d0972 0x128c31341ad90ca 0x152c30585d70b6a) (w 0x1d4c3a086f70a66 0x92428488b90332 0x359412682ef10c6 0x21a42298a9f06ce)) (q (w 0x209c1a287f90c2a 0x6b443281510306 0x14242c38c328947 0x95c4338d430b66) (w 0x21a42298a9f049a 0x18544328183104e 0x26e20d6c1ad0946 0x274c69288670fce))) (q (q (w 0x21941a288611346 0x128e356892908a7 0x6645db44b9904e 0x92428489d30e82) (w 0xbbc43189a308a6 0x2a7c1b38d65049a 0x252430a88690972 0x209c1a28861026a)) (q (w 0x5440c181ad10ca 0x4d4251894888a7 0x128c69c8a9e8947 0x1fe44a48861026a) (w 0x209c0c181ad08a6 0x6b66a48b688307 0x114e2a689431855 0x13fa251ca230b05)))) (q (q (q (w 0x2d417544b993a6 0x190e0b685008abf 0x1eea0c1cd230305 0xbdc3d246938bb2) (w 0x1a9e21189928d47 0x25fa388c7f10521 0x1964090474984ca 0x1bc3d546598c6a)) (q (w 0xdb41b88474904f 0x8e4124832691ff 0x1c424a1c24d0332 0xdaa388c1750112) (w 0x1bba511c2f304ba 0x51a48fc0cd123e 0xd4c3d54a8b807e 0x2aee03788549573))) (q (q (w 0x18da580c38f1349 0x1b432c4b7785e2 0x1843bc4bb780d2 0x30162118ace9793) (w 0x32fa619c0f70595 0x1aac18e4d1988ca 0x9c42da431d9172 0x27b43c34d1d8ada)) (q (w 0x9a466249ed9332 0x33660058cd89a4b 0x349e006800b0261 0x34c6137827113e9) (w 0x34e60d1838f1189 0x1d925f6c88917d9 0x2bba69dc77d05ee 0x5e41734aef808e)))))) (q (q (q (q (q (w 0x35561a987b89a87 0x355e3dc811110e9 0x20926b2c2ef0c21 0x1bc1934d6780de) (w 0x213408a87aa9ad3 0x35b60da8c469ad7 0xd1456c823708d9 0x15843084d6f823e)) (q (w 0x217406688129ae3 0x35d608c86b89ae7 0x4c26bbc3b90731 0x3a098c003000a) (w 0x202a007c007001a 0x4943e74d79823e 0x5f46a14d7b8252 0x35f60ec82ea9a87))) (q (q (w 0x3424cec99d1135 0xefc39540d18ca2 0x1cae12b8ab08ca3 0x14da6bfccbf0c19) (w 0xdc31d4d81871e 0x21542c488569b07 0x1a8e35187bc9b0b 0x361e40782f710b5)) (q (w 0x2dae5b582f718fd 0x2c003800d0d8d 0x220c42288c098ff 0x7644a748c18fca) (w 0xd641168140929f 0x36262f58c74845b 0x2ff26becd7d020d 0x107c35c4bfd8332)))) (q (q (q (w 0x182c63b87fe8d73 0x2c445a54d8b8c22 0xf5c2634b118846 0x87c66c43d7823a) (w 0x363e0d18c609b1b 0x20da6c8c06f10ad 0x364e41788331962 0x20dc3de810f12dd)) (q (w 0x20cc0f8889692df 0x36c0598c8c9b2b 0x1d9c087875c8167 0x2c00387d69b2f) (w 0x221463f4d99801a 0x366e1c7889098ff 0x3a6ccc86f1b31 0x2f8c4ff400f8ee6))) (q (q (w 0x119c0584d9d8f1a 0x120a233c13f028a 0x13c03d4d9f9692 0x1dbc08f87669b43) (w 0x1226d1c15300c2 0x103c5ed4da587ba 0x25be4b7889a9b4f 0x367a6d4ca051139)) (q (w 0x24426cfc3a7177a 0x233c5468a831006 0x14a41d38bbd1692 0x14a46cf48038aee) (w 0x35b60c68d6c977b 0x227a6cfc5230a81 0xe9c2414da99b52 0x27d400389ee9b57))))) (q (q (q (q (w 0x2c0038c9e9b5b 0x36be2a688c6993f 0x27da6d8c5650b69 0x1e424fbc02508f6) (w 0x34c5004db38c2a 0x29641538c469403 0x225c6518112854f 0x18c3be4c47913a)) (q (w 0x22c43d74db590b6 0x26e43cc4db7943a 0x36ee2c48a349b73 0x150a684c04d1a11) (w 0x21d26dec1b503c2 0x35f40164dbf9372 0x79c1e64107820e 0x33f60b88cfc879b))) (q (q (w 0xf5a603c4ef180d 0xc2c63b43d789e2 0x322e04b8c8a98ef 0x2c1a57bc51b15ed) (w 0x5cc6534b0782e6 0x19be28e866e994f 0x246a5bec16716f9 0x60410d491b89ea)) (q (w 0x86e0ba89868303 0x34e24aac19312a9 0x259453944f389e6 0x29ce4b28d58930f) (w 0x3132276c4ed1621 0x13bc61a4b1186fe 0x28be1a28a2e89df 0x25522aec5b10ab9)))) (q (q (q (w 0x311c44845b184de 0x16243bb4c35913e 0x328c4ed4c478b4e 0x276e3cd889f10ce) (w 0x81a626c22519b1 0x18c3c6421f843e 0x356605f8a1c9a73 0x35f62818a070969)) (q (w 0x370641484db0f4d 0x190a0aec15d0eb9 0x55c3dc4dc389aa 0x371e0ab8a1c9b8b) (w 0x312e32184df1895 0x57650f815702b9 0x21c24f5c9eb1af9 0x287e2398b4b071e))) (q (q (w 0x30aa4f5c9eb0a05 0x23fc41d4d7d8b12 0x30ac38d88b69b93 0x372e14d817c8e37) (w 0x2cda5cac5091729 0x281463c4b378002 0x12443cb4dcd918e 0x31942d94dcf90c6)) (q (w 0x189c26d869298cb 0x1a4e3138c0f0c56 0x1ed2607cdcd1b51 0x218c41787971ab2) (w 0x37462f186c09b9b 0x31926e2cdc50f35 0x31446324c3f987e 0x741bc4c518b6a))))))) (q (q (q (q (q (q (w 0x6bc120401d8a66 0xde603187748483 0x26826e9c0630eed 0x76c4014dd59b82) (w 0x76e5898baf177a 0x200e1a6810f0655 0x137426f8563070d 0x165435d868e977b)) (q (w 0x7ac1f882b7051e 0x4e4050862b0c52 0x200c26d832d0276 0x2863db8799069a) (w 0xa3e2d98b9118a1 0xe242e489d50a6d 0xade24084830836 0x331a1f8c199132d))) (q (q (w 0x7f466c45958536 0x103402382468d77 0x2e4614f8cc693ab 0x22d2497c0dd125d) (w 0x95c11e48b5860a 0xa6c06e89ee9baf 0x376e30c88749bb3 0x30aa6eec0a70209)) (q (w 0xc143ce4cbb9976 0x2094335884c9bbf 0x378e0b3813e9bc3 0x360e0c280151b05) (w 0x6bc16180f9063d 0x2e4459482ed013e 0x3e606e829f087a 0x2162234c469028d)))) (q (q (q (w 0x11646364de5871e 0x17226f3c44706fa 0x356a6f4c17502ee 0x37944494d5b8846) (w 0x2e7a6f2cb4b08e6 0x9ac6624b9f9bce 0x9061358240998b 0x134a532c09d14c9)) (q (w 0x14246414de787b6 0x1ae621386b89bd7 0x1a941b388cd0655 0x18644cb46b38d66) (w 0x274a466c1b70006 0x13d40c14ded87b6 0x137c27d4def8c32 0x33fc21883a5070e))) (q (q (w 0x37c24e84810906 0x37c64a483a59bde 0x37ce27884f71099 0x37c24e84830752) (w 0x9ea1d2c3a51be2 0x2e5c39c4df183ba 0x153445b85090b12 0x220444488851926)) (q (w 0x2744254888d10fa 0x18541d289e1090e 0x37c1d48483137a 0x12a60018ba51bde) (w 0x2bf239cc4f710a1 0x274452184830862 0x162412b871a8863 0x13dc42a88571816))))) (q (q (q (q (w 0x278627b88528e37 0x257c27d84870e35 0x1c6e4a389e1074a 0x1c6a521c15f0f19) (w 0x1ce421884df17de 0x37bc06f80050952 0x13dc42b44a98c2a 0x92c0ee86ba8e37)) (q (w 0x186425446bb8492 0x2bf64b98dee8953 0x17640f588470cc1 0x180c0b98d670bc6) (w 0x1a0c459823d0c02 0xc141b586ab0d5e 0x9342cb8dad0552 0x6cc60185b5139e))) (q (q (w 0x257c00286fb0332 0x121c1f3837b13c2 0xe9430a850102aa 0x137c27d849f19aa) (w 0x37bc39c80df0862 0x18642548afd128e 0x143c2a441eb919a 0x29241d68439074b)) (q (w 0x7ae6f781eb037a 0x2522218c34513f1 0x13c443844a983d6 0x37cc4b984a88d07) (w 0x13c443741eb83d6 0x233627887d68953 0x10c24a3c4f110e9 0x95c278882919ba)))) (q (q (q (w 0x27e623e840e8863 0x292623d88ed13a1 0xb8c1258431148d 0x13ac23285d504fa) (w 0xe740aa8b650e2a 0x292423f84fb0a06 0x12a44fc86171996 0x37cc0f580dd119a)) (q (w 0x17a62f48a548863 0x25244a385110861 0x2c40a344318c2a 0x127424a88f08163) (w 0x2ca424acb910baa 0x2c22478c29f087a 0x252c4dd49f98866 0x144447888cd13f2))) (q (q (w 0x10c44de81eb0952 0x18546f986151292 0x1c762c4871c8863 0x17f41c4841b14a1) (w 0x1d3c4598a63034a 0x14243a087470dea 0x13c443b48f18a9a 0x251c341896d1377)) (q (w 0x2926278887293f3 0x2234528c8f11209 0x221444488811926 0x1892584c87d15fb) (w 0x2224649888d11e2 0x127467f4b918b12 0x2fbe27b8858972f 0x2c3a601c4f710a9)))))) (q (q (q (q (q (w 0x17645ca4ac39586 0x2e56243849d12be 0x692528c5d914a1 0x2c72390c6250e42) (w 0x2a0445f4dad8936 0x324c284896d1beb 0x242c6fbc8891102 0x22344854df9890e)) (q (w 0x242a6fccdf91bf7 0x242a6fccdf9110a 0x37bc2188df910fa 0xe7457e83869bf3) (w 0x137c26e84cb08fe 0x37e421884fb09aa 0x137c4ef4afd9bde 0x37e457e887d09f6))) (q (q (w 0xd343d549df9bde 0x134c4128d7b15fb 0x25b420d8403079e 0x14242438b95117e) (w 0x135431384fb0bb2 0x1764528858911e2 0x1c6c6018bef12be 0x7ac6f789df13c2)) (q (w 0x37ba201c6190862 0x2762478c40314ae 0x25b64a089d3179e 0x127423f8cff1765) (w 0x137426584cf12da 0x10c40f588f109be 0x132c62248f18806 0xdf44ec84fb12db)))) (q (q (q (w 0x4d439c8bdf1586 0x100e218840311e2 0x23b424280dd1199 0x23b66f9894903d6) (w 0x23c620d81a51491 0xe2445f85091491 0x1cc43a788f111da 0x121c4e885d90bfa)) (q (w 0x15344dd84a91292 0x91c4da48bf8d06 0x22fc27d48ed849a 0x22fe20189470862) (w 0x2922478c9d70819 0x1a0c45f84d514a2 0x10c44a489bb128e 0x119452b48bf8806))) (q (q (w 0x256c24e8a55161e 0x37cc2548dad117e 0x100e21884031292 0x25044e98b030819) (w 0xe1a218c9491346 0x10c427d84dd166a 0x100c4a089491346 0x1fbc2918b2a8863)) (q (w 0x2a2429188ea8fdf 0xe744e783f9117f 0x2c3420648eb881e 0x10324dac3871283) (w 0x127424d87ef8fde 0xe1a4efc4310806 0x133c54489c90a46 0x13ec4e4c4df09ba))))) (q (q (q (q (w 0x2b0e218840313be 0x2334005826f1b41 0x36c0f1830b02de 0x1194240860d01ba) (w 0x140c20784eb08b6 0x286c2b58b650ada 0x250425481eb09f6 0x2b0c254843111d6)) (q (w 0x78e20189df09f6 0x7ae29185250b5d 0x4d2218c8f10901 0x3745d048f183c6) (w 0x277e27b88249283 0xc14561c913068a 0x554243895f17de 0x37cc30a849f19aa))) (q (q (w 0x140430c88f103c6 0x23c46f98a5709f6 0x311450d4b0383c6 0x2c0c26f89d10996) (w 0x78c20187391be6 0x37bc4a441e391e2 0x132e6cf8b488807 0x23c6201893903c5)) (q (w 0x2fba581c30511b1 0xc1430a86191586 0x14040aa848712be 0x100c27d849f19aa) (w 0x95c2d34ac391e2 0xe1c1d18c40961b 0x2b0c26f84dd13a2 0x23c420181e30e72)))) (q (q (q (w 0x159c45184b29587 0x137c26e83870746 0x2b0c24e8cff14ae 0x23c46f9840303c6) (w 0x100e5338d6c83c7 0x13de0f184f7101d 0x5542ec8ad519a9 0x14044af8487093e)) (q (w 0x277c09a8a5709f6 0x151209acbef0c32 0x13da478c54b0332 0xf6c4e849df85ee) (w 0x2b0c20681349587 0x2212561c13503d6 0x121c485887d1bee 0x143c09a8ac303b6))) (q (q (w 0x127409a8dfb093a 0x242e1268c48826b 0x78c09a84f502a1 0x204a09ac4fb0c32) (w 0x329a27ac1e309e2 0x15fc01e851b0346 0xa0429885370c4e 0x161c2aa8581050e)) (q (w 0x273c28481130712 0x24a449c8683081e 0x1ccc37a87070e9e 0x334c17d86010e62) (w 0x13ec243849f0936 0x13d42548df31292 0x29244dd895b0bb2 0x37d44fc4555826a)))))))))) (q (q (q (q (q (w 0x14244a385d91be6 0x76c6a789bb0d06 0x256c6f989490aaa 0x155628781351492) (w 0x13d2278c4f11051 0x3cc07049f985ee 0x252452b855481e7 0x155630a8135826a)) (q (w 0x15544a489391be5 0x295c24d8df30fde 0x2af2561c5551292 0x1c2c05a86991166) (w 0x17445098a210e1e 0xe9c26583cf0a0e 0x7d2265c4871222 0x25740cc81a30492))) (q (q (w 0x7d2385c4090712 0x160c0f481f1048e 0x1bd4383870b079e 0x26ac47b8731049a) (w 0x251c2c484cb0d06 0x37cc30b84f11586 0x126c2438a49026a 0x256c24f8cd305f6)) (q (w 0x155427a894914ae 0x1c844f0413589f6 0x106c2eb85670b12 0x316c30686110e36) (w 0x13544ef895f14be 0x7d61778bef026a 0x22cc16c88f10bfd 0x2d43a587470d32)))) (q (q (q (w 0xe8c38d8483120a 0x13dc09a84d50ac6 0x2a22265c5d91806 0x137c39c89d1188a) (w 0x2cec2ff44f7826a 0x106c0d2874f0e62 0x1354528871b09ee 0x278409a85d909be)) (q (w 0x13741c384cb1806 0x4d426f873913a2 0x27642b3896c834b 0x143c5f781a512be) (w 0x13741c38c0303ea 0x4d426f873913a2 0x7ac26f89d0834b 0x22045c8887c83eb))) (q (q (w 0x13de28781da8997 0x137c26a8b0913a1 0x7d427b849d026a 0x7d609a81a5093a) (w 0x132a13cc3a704f1 0x9e44ee888519fe 0x137426f84d51392 0x185409a81a503ea)) (q (w 0x24e447541a59bde 0x12a46f98949026a 0x294434141f5834a 0x143c0fa894703b6) (w 0x26ec4ad84d51492 0x69409a89491be6 0x132e1a289b884f3 0x1ccc30b892909e2))))) (q (q (q (q (w 0x244417d86831356 0x121c24f89c50992 0x256c27a8df309aa 0x251c524894904f2) (w 0x69409a84a903ea 0x292438e8a468993 0x13c60d289f902aa 0x10f464b8b9b0ba9)) (q (w 0x78c2788bab119a 0x27e448085d70a22 0x9e449c86830a9a 0x29242c489491be6) (w 0x6944ad81f5128e 0x13244b9813509aa 0x140c0d289491be6 0x37cc4a4893b0992))) (q (q (w 0x11943f941f5834a 0x12746f982ef0c1a 0x694254894903ea 0x2d42184279826a) (w 0x14cc37e869905b2 0x12a46f981350346 0x25240fa849d09ea 0xc4c6ee4431834a)) (q (w 0x9b4016816f01aa 0x166c46685b3001a 0x140c0f189591756 0x25cc2548b65026a) (w 0x25240fa849d1be6 0x9e42188a47034a 0x1a0c4dd85090ada 0x12cc5c1854b1492)))) (w 0x25cc49c81350952 0x25246f981f5093a 0x13cc1e3034a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(13,10847144907794660253719),(14,487301631484064890391735115939970007236679),(16,109412682498185),(56,193138595101796551330933850118),(80,284378443695651270381430212006221789148420606079008794),(84,64383048328715367900954771),(87,4949432886693967323635782427803794),(88,4462655056206179551408873255616652),(89,534855084556336815274632355976),(104,118477903405421912725274630),(108,968367938397724810),(114,117659959230615),(115,12618090910408166268998),(121,6826115050925536198790),(124,74962366902101368617779347),(131,4381495706021814894946548746158214),(134,15089733908563463725062),(137,13651113095330943262770),(152,119857237680263),(153,119859250954395),(154,1802335),(168,117660227911766),(174,85772108693537),(178,891425031574052344718489354278),(188,91819019944070),(189,94018043199622),(190,98416089710726),(191,124804368777350),(192,111234457600773039487164461),(193,14362820694),(194,14905419600110310195234),(195,92918531571846),(196,99515601338502),(203,194621209362531),(205,2028473713042005681053955724230690),(206,2089335797133173826439968242941962),(210,1794143),(212,136904499765393),(213,10847144907794660253702),(214,30225580694797580841009170),(223,819750800968704134),(224,1035923583082487942),(225,1035927981128999046),(229,7302553858654636807934968194465862),(235,12416573609),(237,74962330121229603585056975),(241,1499231),(245,1974501),(250,2031711),(251,10994520702001000833034),(252,10994736874783114616842),(253,10994736881380184383498),(258,102266259734699),(259,95669055742090),(260,102266125508746),(261,102266259726474),(265,4280068013498871275549),(269,2028404386284037923462673126735878),(270,1020099166066955370944262324253),(271,97318457401482),(272,12685009069),(278,544750745893543643508466991252),(288,1085468127255675049),(297,13577348635934796931113),(315,131953275027600),(316,133057081835615),(322,11437247068317056942099),(326,11289668611578937106450),(327,1117025214175510703),(328,11289920815357093109778),(336,616567893005251421379734683830),(337,1089973376620331187),(338,1089971177462849682),(339,599232499111769452597506064552),(347,7505377983709173572520184189345890),(387,614054529363309102598229131288),(397,136351858475160),(398,423369154452783121),(403,11677712430),(407,423370803921633306),(420,1414162722278776874),(444,126453501706319),(459,12027664488512367419398),(460,12027736546106405347334),(461,6775131975356348764950071230414920),(464,13893181575),(466,133056410730662),(471,65894353330339971014918343),(478,1094477526137757831),(483,136905372786864),(486,128103306305670),(491,1558304301049856011),(492,12175256455500821782538),(495,14698537099),(504,102266326564903),(507,923349534779777160),(513,8929264587446643253417),(524,247613398288011824690650169360),(533,1396146124410241031),(534,12470512451469814947858),(535,12470512453668838203410),(539,508965588073840688),(553,931042135182645058132356423741),(561,136355885498585),(563,465519862336850895076083253388),(564,74054823978158554413744268),(566,423371354281426970),(572,119861331779735),(586,601707171408358357520178626707),(587,1121521666105204940),(588,1026940026482163865),(593,1630416871810228266),(596,15369715807),(597,1121521666105114777),(601,9187568547375831818456),(604,1121521666306441376),(610,1562881569164066848),(613,1711429987989159995),(614,133055739748507),(616,14698569935),(625,1026942225773822109),(626,2150183021712667094620374800023562),(630,856757874586225719177231654945),(631,12765628834750780792858),(633,34760565381070958293868591),(645,194620672491619),(646,14698127505),(647,1982691),(648,1884387),(649,16242229475),(650,136355079839911),(675,1044962121573064870),(685,13282160193960348811304),(686,132505983983792),(687,101167352037399),(689,16175128777),(696,1117024664621465800),(697,1080992019110232232),(698,1117020816129196200),(699,9150666051479267508390),(700,75264524642109965081100456),(709,153825742750172195952898288667683769876514),(714,968376736571383955),(716,16108069036),(717,15906611372),(720,1121528813668958412),(728,1121528812594897041),(739,1878064824006098994),(742,134702658117778),(743,134704335896755),(755,13724918087124272185396),(756,616567590663134074275762970824),(759,136355885498580),(760,134706416484532),(761,136355885252788),(777,1121523865061097589),(790,3539038),(791,14351864145614343323654),(792,75263602093174969743147056),(793,14499438098204019736582),(794,14647012050793696149510),(795,14315123789751604543522),(796,2312442300355490579888528234397714),(797,14942159955973048975366),(798,15089733908562725388294),(799,487304290122605574901487157182466651111458),(800,1950089428668301334),(801,14765203601),(802,3514655),(803,3547451),(804,11807037737636242653213),(805,2269453),(806,837768498281513018),(807,2028466291749516060052333485178886),(808,2434178864865653283477311055216692),(810,3514649),(811,3547417),(812,1825580289944514897476308764278790),(813,3318043),(815,3416349),(816,2454431560583041301546289728946210),(817,3383583),(820,1121530462063755417),(821,423388396711575574),(822,14499591230488700059682),(823,277331515939561726010775109666),(824,14794739135668052885538),(825,3187043),(826,3187015),(827,102816082608267),(828,10884029392041627942946),(830,3186987),(834,3481903),(835,3547439),(837,2271877479334687806636249575604240),(838,3186995),(840,1121523315976298665),(841,114856882069391935814860860),(842,3383607),(843,3449143),(844,3547447),(845,132505983885488),(846,3383611),(847,3416379),(849,1116992773615460380),(851,13651135613328006242354),(852,1035926881885814886),(857,129361814882669232803545114),(858,3547457),(859,14647165200672710262850),(860,19109680895795185690677187267669344262),(861,8412557572458780418214),(862,3318087),(863,14942313105852063088706),(864,15052993570294320398402),(865,1089951383434608754),(867,1080944184179867760),(869,12212194965348715659298),(870,3481935),(871,3514703),(872,125358889861273),(873,64685169202251368938987686),(876,3383639),(878,3449175),(879,3514711),(881,2842945),(882,2842911),(883,3514715),(885,1116972981198831736),(886,80273610948714),(887,1288077325875019802),(891,3449191),(892,4464630029825859649565),(893,8929061901822569136274),(899,3383659),(900,3416427),(902,3481963),(904,282270278373146871828672757766),(905,3394610777814538125334),(906,995408230074368139),(908,13892771975),(911,11745444009),(913,3416435),(914,3449203),(915,118761684885527),(917,4464621024276342235168),(919,7896138818633998917771),(922,15906472108),(923,125359158419656),(926,3210003717241516040217),(927,48384350666807),(929,1310813),(930,113813212414112),(932,102816082665617),(934,51681073430560),(936,122408203798455938494070850),(937,3440734),(938,3473502),(939,8892375604000712196296),(940,175934275977248),(944,3357699279667998572614),(945,1657386792259280973),(961,684627416971264024),(991,842273746773524627),(992,824241204979908742),(994,819735405792378934),(996,837749804301860922),(999,927821796849270862),(1001,963869287847886934),(1003,981864992377716826),(1005,125903880405126),(1007,100949254004974105169363023),(1009,1657386792460812368),(1011,1769565),(1013,2842718),(1015,1117025214175764680),(1016,11326598117525976858630),(1017,1026942225304117448),(1019,1121528813870399686),(1021,232760536037143348928926007322),(1022,968376736504135827),(1023,134706416525492),(1024,1121523863249158325),(1025,172627285393437),(1026,972895730904776839),(1028,118210788794518),(1043,113260167028764),(1105,1094495120471548102),(1106,63144820470472317848695823777978089506),(1107,196819561537603),(1108,196819561537571),(1109,2629919),(1110,1445707159580131350),(1111,1396163716999209010),(1112,1288079525166710806),(1113,3449209),(1114,36574175471422334178689049),(1115,13872496542763753201752),(1116,3383390),(1117,571996609764109550677930729494),(1118,544999332895195192),(1119,1117025214175740104),(1120,594245071879327059109264850984),(1121,3481959),(1122,4243233078744483151910),(1123,544992735825428536),(1124,4464634545523806421080),(1125,1855549574715605048),(1127,74962256293719262832951494),(1128,508965588745044048),(1129,4464621029226762076208),(1130,3547423),(1131,11142297321521979711530),(1132,1441214006924009504),(1133,3506270),(1134,423369154989801494),(1135,1080949679992578107),(1136,1695815),(1137,96722109052197495193927712),(1138,55617339620464475131740192),(1139,282280554095039643588122443794),(1140,1396182408629731366),(1142,131952805019697),(1143,175925820325936),(1145,1711434386102509621),(1146,109962371203209),(1148,132502896615594),(1149,2629947),(1150,1044962122311065775),(1151,1540282755446235158),(1153,3121473),(1154,14020070494803673833564),(1155,707150362641645626),(1156,3383643),(1157,96218407903275),(1158,2580767),(1159,3121499),(1160,127008023109834),(1161,4464630028177397710880),(1162,2629943),(1163,2029358041783033077782),(1164,2810143),(1165,3247018808627060539418),(1166,36574286111353832382849049),(1167,3209985700644520198170),(1168,136905574121529),(1169,96768768712843),(1170,1117010367546572857),(1171,1040432131183337622),(1172,3416445),(1173,1121496924475826326),(1174,14315123807345938333762),(1175,986407080079843475),(1176,102816149790859),(1177,127005875372207),(1178,3416411),(1179,27808651550416138681237526),(1180,15503909071),(1181,14430101705),(1182,9187528005075795230806),(1183,1540294300318351379),(1184,69521315270132644193656966),(1185,6308634663),(1186,4464634545524142047326),(1188,14631485535),(1189,13893214347),(1190,127005875364010),(1191,126455515504777),(1192,51680267993117),(1193,1089973374874959933),(1194,1121528812594921645),(1195,10469851197),(1198,13208413754460270542886),(1200,972895731307430035),(1201,1035930179346415643),(1202,16711983288),(1203,842274297670213779),(1204,14351864159359312551942),(1205,3481969),(1207,11585672273262237646895),(1208,11745411121),(1209,14430101639),(1210,833263249520951440),(1211,522468138336845856),(1212,522468138068213789),(1213,8486484158686758821927),(1214,1693481567760883828),(1215,102816149790893),(1216,226503422312480),(1217,1445688469694595098),(1218,2213875032012842336282),(1219,75264561576132708304060583),(1220,2028404384168011861222355525255174),(1221,2170465435547780508135207559380998),(1222,3088755),(1223,136346555850807),(1224,828762947891413043),(1225,1666398390298755122),(1226,481935743771099215),(1227,102266326794378),(1228,136349642858551),(1229,1445688469694529562),(1230,1116994973847191595),(1231,423388948615282714),(1232,1711434386572542012),(1233,14698537165),(1234,13208332681418425950255),(1235,34156102421708652494954522),(1236,1441218404903419936),(1238,11745411115),(1239,2213861520664204410902),(1240,11585073225236054728730),(1241,3948026603128125538351),(1242,9187505487634125938888),(1243,131951059410991),(1244,1711429987989159996),(1246,118211393167510),(1247,1745107),(1248,1026938926433665174),(1249,1657386792460615728),(1250,1026942225639629000),(1251,113813010833543),(1253,118761685573767),(1254,1080963428250878096),(1255,9150670557827942875336),(1256,125358889951436),(1257,136904500256972),(1258,113811266068619),(1259,1026942225236975816),(1261,931005871872727186976910737464),(1265,13892804747),(1266,136903694680169),(1267,75264635363109006095352008),(1268,1914089222441615402),(1269,1117010369224900760),(1270,136351656902713),(1271,8486326530506415587462),(1272,1121529363693240532),(1273,8560329705974532849870),(1274,1026919683100868776),(1275,119310837670039),(1277,118211594494102),(1278,995408229403074696),(1279,1288077324331466777),(1280,828762948898070675),(1281,4243215057748501389391),(1282,544998783139381304),(1283,1745056),(1284,1121529912375042229),(1285,1292566082363932698),(1286,10551947485560401297437),(1287,136903627784342),(1288,175925618802717),(1289,1630365194696540234),(1290,16174678121),(1291,113650834045416353091026969),(1292,12765628834750780792861),(1293,132506722271453),(1294,10551960980964577091606),(1295,6937153602757642903437406078885910),(1296,1040449725517127830),(1297,1441182120080048145),(1298,508965588342390826),(1299,75264561580636860640370904),(1300,51679194202134),(1301,7453250304037310570635),(1302,1085494518957400233),(1303,486439341250773040),(1304,3407966),(1305,544998783139414076),(1306,63778922938460),(1307,100616656593031),(1308,14496768145),(1309,2271877487495047783011337424404514),(1310,423371354281492506),(1311,4464535452035131523097),(1312,1558304301049831453),(1313,113259898847265),(1314,13893189703),(1317,1950088878576943126),(1318,136904768421977),(1319,8486475169637500305608),(1321,109413756493959),(1322,75264635363109006095343816),(1323,16711909591),(1324,8486331036855090659496),(1325,8929206035155875692742),(1326,15906570445),(1327,1121529364297220297),(1328,1441184320109936669),(1329,13208413754460270772294),(1330,116010826260627),(1331,1040455771153162409),(1332,7969822186296669536289),(1333,8560329705974331457736),(1334,1040455772629491847),(1335,1121530463808970968),(1336,1080992019110232231),(1337,75264561576132708304052391),(1338,1121496924475826311),(1339,208923651702844),(1340,10551960978765352484889),(1341,14832754893),(1342,7708172336237054321208571025776666),(1343,1558296054712582203),(1344,13892149319),(1345,8929264583050610270409),(1346,9187514494833246453960),(1347,1711427238203187229),(1348,16175136972),(1349,66497856824778177679360139),(1350,1040450275608510671),(1351,136905372827879),(1352,1441182120549810201),(1353,14497259677),(1354,11812593707),(1355,2271889873848535090615370251567138),(1356,1842027227269890082),(1357,175925820325920),(1358,1121528813870416093),(1359,175925820260384),(1360,3984920108318981578781),(1361,9187573055923462799573),(1362,16617114724944771795730637837180223498),(1363,175933739204640),(1364,8117409665079062012051),(1365,1040432681274515591),(1366,14765236369),(1367,13758603409),(1368,544987235649716256),(1369,423370803787333661),(1370,16174678125),(1371,2292159900726768337505963001610274),(1372,113260167282749),(1373,13825294383),(1375,145657470096019569166547312004427082432546),(1376,1288079527045734425),(1378,1035945575932559494),(1379,69521278372141448312742088),(1380,1288077323928805393),(1381,481936843282702365),(1382,8194979881215310306588647251050566),(1383,190221619183645),(1384,279807395206457740615961870370),(1385,176479401771068),(1387,14020647011079904788537),(1388,51681006321696),(1389,108203104088588605979287631),(1390,6530692400876118867997),(1391,1085494518957547718),(1392,511804786775567017320404041085301027045410),(1393,132506990485703),(1394,972895730301067417),(1395,1612416766616059942),(1396,12322848430735546228806),(1397,127558852821063),(1398,13355929156955920785479),(1399,130305953980587),(1400,208914994790459),(1401,118207567044679),(1402,1630361895557636173),(1403,297137347494716228791800496162),(1404,127008761258150),(1405,1040450275608019079),(1406,927827290380279867),(1407,226503153811488),(1408,108202661326189092844003375),(1409,11806461204854586212377),(1410,522480785271013458),(1411,247605539200129040543652315146),(1413,4169446089802912104465),(1414,1657386792527921199),(1415,616567288431679170618536394952),(1416,13490192537),(1417,1044962122311327951),(1418,1121515068766748853),(1419,9187564044322335940742),(1420,15089945614031377539106),(1421,1612416773595652194),(1422,8929206035155875651785),(1423,1693419988063158360),(1424,118210788769875),(1425,52174511276858908223245567086349860904),(1426,1612398074985767010),(1427,8855486620551492485288),(1428,1094493471136735379),(1429,16175136971),(1430,15906496717),(1431,132506721919145),(1432,10551947485560669921312),(1433,931039112868096016611281748041),(1434,16174932169),(1435,1338782651207984607975840436797446),(1436,9187564043226314367183),(1438,13208332681419164295238),(1439,1040455772629557383),(1440,15503843463),(1441,1089990971155439762),(1442,75264155684704447117074579),(1443,1040449725315375251),(1445,12618090910408166268950),(1446,9187568539678377894089),(1447,1121521666239439055),(1448,8966090515553747280019),(1449,113261911916591),(1450,15089733922307694616582),(1451,175929981050912),(1452,1711543786435682336),(1453,14315123789751940145186),(1454,2213875027614258954266),(1455,265738769112760346),(1456,14942272563556993163270),(1457,125359158263965),(1458,125358822719645),(1459,1441184319908610073),(1460,14905419600110645796898),(1461,9150404814659709632569),(1462,100066027610166),(1463,1666398390298886226),(1464,113261912653878),(1465,132502896590993),(1466,1035927981598785670),(1467,117269494108169190139822114),(1468,119860660633738),(1469,1044962122311000233),(1470,125354862911633),(1471,1540279456911474743),(1472,896304296978686092),(1474,1040428282691272873),(1475,11745443879),(1476,175934544412704),(1477,96218676338727),(1478,119311441748175),(1479,972895730300936330),(1481,175933739196448),(1483,16711983319),(1484,968382784086392978),(1485,98416425255046),(1486,1711431637256339501),(1487,599232500292500697545736077446),(1489,3367548648892260790728930442054176270729756678),(1490,837770147750035591),(1491,1040432681274695830),(1492,96217066455174),(1494,8523413684433464967302),(1495,1040455773166624934),(1496,69823804979453883109982342),(1498,15369437304),(1499,222853085791537283609668050962),(1500,423364756406353958),(1501,11437499272096421175334),(1502,1085494519091929307),(1503,29922832695026112912244742),(1504,1630414677014831202),(1505,14351864157160289263626),(1506,128107534688406),(1507,1693419988063158328),(1508,131951059927087),(1509,1121528813870399654),(1510,121510666264714),(1512,1121517817747382456),(1513,1035947225669755014),(1514,131951059927119),(1515,131955220938864),(1516,102264245706810),(1517,13825605679),(1518,13825851438),(1520,968374537145409671),(1521,927843788289327131),(1522,1080966175620202523),(1523,13825851536),(1524,51681006338090),(1525,163425616307353245215308726278),(1526,1089970077414260850),(1528,8412526042313250930856),(1529,56826413423925238221193362),(1530,100617059385479),(1531,136351858450599),(1532,8523413693231168536710),(1533,101716571013289),(1534,127008760193063),(1535,65894427117316265315844242),(1536,32644945156215159615086621),(1538,1558308699096408093),(1539,12322906976431257542726),(1540,9187568546825404866761),(1541,1089984367642452046),(1542,1089950282781990928),(1543,614091408353108351236677763128),(1544,56826413423925238221193367),(1545,8486321992267675230262),(1546,102816082608283),(1547,127005338452103),(1548,851283146326794409),(1549,995390085313699978),(1550,121510666248348),(1551,8892294512816187367510),(1552,7969961829223346929810),(1553,127005405601927),(1554,127558852501670),(1555,9187577558973266985127),(1556,6789226075725338370219),(1557,13577348635934797389872),(1558,13577348635934797389871),(1559,1121528814205984944),(1560,761945),(1561,604180330333784201347477020825),(1562,111834788989416825252872242),(1563,4908912642396202648349303235002568),(1564,131957033476281),(1565,34760011924705551143452694),(1566,9150422813659485626426),(1567,9150670554526656102568),(1569,1103483076057931942),(1570,8597218685024632193230),(1571,13577452218725958025232),(1573,1026941122302386321),(1574,1067478468093370536),(1575,8929075413172348158118),(1576,9150670554525783679148),(1577,15637799081),(1578,1049465171377512582),(1579,119860660609162),(1580,136905372336297),(1581,1121514518809747640),(1582,125358755643552),(1583,132506721837201),(1584,13208386729564038815782),(1585,128106460790951),(1586,9150670554525783654568),(1587,8412539555311223431340),(1588,13208337187767973437478),(1589,11812593703),(1590,69521204589668203077222534),(1591,75264635363083714307678375),(1592,69521278372141447976665222),(1593,75264635363083714307678358),(1594,1121530463808970936),(1595,1121523862846480534),(1596,9150675058121249792105),(1597,1117019159009247337),(1598,8412526041763293757574),(1599,1080962878159519856),(1600,1089988765688963158),(1601,13355924648408021327914),(1602,132503701938349),(1603,981870491076845706),(1604,63777781989405),(1605,6936818040514165268627),(1606,968375087236792473),(1607,13651113095330339184727),(1608,1026942225639727261),(1609,136355684065397),(1610,9150675030637351862389),(1612,124806650757288),(1613,74962256293718160435437736),(1614,8412557571359201657000),(1615,1026919682631073959),(1616,8929151952371149840465),(1617,1090003059340124272),(1618,1089990967061004381),(1619,247606446115881703097323814922),(1620,247610677466957843638193053736),(1621,1116992770998689846),(1622,12618090910408166268953),(1623,5050926655077383331691285249196232),(1624,13872496542763753201720),(1625,1094495120471548039),(1626,1711429987989159965),(1627,68915671629080378624770198),(1628,68915671629080378624761991),(1629,4103501831972760588003893858323376422833782818),(1630,842269899086995622),(1631,1103498469489172659),(1632,132504909906093),(1633,6936818046012461760659),(1634,132503433502889),(1635,968375087236792467),(1636,1040432681274720431),(1637,13892935819),(1638,9187582063672540201140),(1639,1121529363692978356),(1640,11437499272096421175318),(1643,98967590600810),(1644,1026919682631098536),(1645,927840490828922958),(1646,119857236893723),(1647,8486484121854260568154),(1648,32342160285471893740584982),(1649,117657945169943),(1650,837769589873303595),(1651,837755298705260571),(1652,963872585039691799),(1653,117659959230487),(1654,9150620988537844391975),(1655,133050571571247),(1656,136349106503727),(1657,1094502817254269129),(1658,1396163716999208998),(1659,10551960980966120595481),(1660,1441214007192444960),(1661,175925887426585),(1662,1819518574713471015),(1663,16711983320),(1664,8855220876284485836940),(1665,126454038577185),(1666,4169446097500835807249),(1667,130303739035793),(1668,56825417187140971892138077),(1669,117657408553007),(1670,2434178864865948503441732438204450),(1671,6863017558368784269427),(1672,9150666051479267565734),(1673,940945655496914586780666634288),(1674,931042135182631542382517485616),(1675,1914089222441812010),(1676,1103503417291497651),(1677,1121521662279524497),(1678,136905372278929),(1679,136905573728409),(1680,14496825437),(1681,14362001441),(1682,100617059377297),(1683,68916815309192502525001883),(1684,16711418009),(1685,16711360545),(1686,127005405601961),(1687,96768768688167),(1688,8892357563211104788625),(1689,9187307295161499943057),(1690,136904500150432),(1691,14351922710004436844571),(1692,113259898404881),(1693,1116992772810154000),(1694,1121521666373189789),(1695,136905372541104),(1696,4243174508307478405146),(1697,828762946549137542),(1698,508958438899179552),(1699,136904499789981),(1700,1823994136123162642),(1701,11142099159290017587238),(1702,247607957051772773401427722258),(1703,1802329),(1704,963849490866495535),(1705,127005875363883),(1706,131951865233469),(1707,1080983767806246939),(1708,86441664482177448709169177),(1709,111829881547431942942285874),(1710,1612380482799722566),(1711,508958438966288416),(1712,4243233078744483184682),(1713,103916131229862),(1714,136904768684089),(1715,113262180384815),(1716,11677712463),(1717,8043708243427744768027),(1719,423388396711698464),(1720,1121528813870317752),(1721,981902378725490711),(1722,16617195854582279560451134473835200518),(1723,12027736552154121953286),(1724,837769592356388891),(1726,13577348635934730281008),(1727,75263602219316446341030067),(1728,13208332681419566997542),(1729,2028404384168011874736454016098322),(1730,131955220652110),(1731,1117005969499996217),(1732,9187573055923462537397),(1733,9187568547372878717078),(1734,1026919682966642856),(1735,108203104088588605979025455),(1736,131955220676655),(1737,931005871798895159290219675704),(1738,1080966172666880043),(1739,837755302261776400),(1740,981883686357368922),(1741,8855473044873370263623),(1742,708163969013839111175342243872),(1745,708167595791243879978815979542),(1746,7637875377908189593739),(1747,13288734767),(1748,74962330121164173783793720),(1749,1040450275608486038),(1750,1089990971021189321),(1751,4464621029226762141752),(1752,132506654736553),(1753,133600864059416),(1754,136353267449976),(1755,86446239585475346231984150),(1756,14020210105291201019928),(1757,522479686363365468),(1758,1040455771018895529),(1759,114856808282388700995469372),(1760,981886983817895994),(1761,10268844125),(1762,1080949682677350433),(1763,10551960980964375732246),(1764,1540348726613663766),(1765,842273747645841542),(1766,5801338663746843256998559864307744),(1767,8486466127797655748697),(1768,123314898239734150616121410),(1769,9664544847),(1770,940900323176949429703350386746),(1771,1360149213027319846),(1772,69521167570066619963170950),(1773,131953945608282),(1775,1089954680828477497),(1776,65894058065276871328923670),(1777,56825306493165181198278796),(1778,6937183316948720518830955654995990),(1779,8117553796213210980506),(1780,203417369329699),(1781,109412029908202684592807978),(1782,9187505489833484738763),(1784,1080965627274166416),(1785,14631419999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e4218ccaf13cd 0x127449c81350952 0x6944a48df303ea 0x10cc23282a084f3) (w 0x7d424e813503c6 0x9e43f981a51292 0x25246f989390a22 0x9e60d281350952)) (q (w 0x382150c1691839 0x2d444de82a112e6 0x78c2818279163a 0x7d424e8df3026a) (w 0x2c2a09ac1a51292 0x1d9440581a5882e 0x78e40e880f1036 0x15da0fac4910f19))) (q (q (w 0x16a0c3c179030e 0x16e03c807f0452 0x182417785d712ed 0xc5c4b242798c22) (w 0x27ca150c195031e 0x16242c144a98ac2 0x13c60f585a08993 0x1e9c4188cb51065)) (q (w 0x219465a886689eb 0x75462c44f78f5a 0x15562bc85610a86 0x127455184331509) (w 0x116c23285d48867 0x16861018b748af3 0x1fea341c885070d 0x1d9c1e981f1068a)))) (q (q (q (w 0x9543b587770ede 0x4d41268247064e 0x35546ca846c8deb 0x91c19382571066) (w 0x1e9a37ec135049a 0x22e2385c78902c6 0x269c3de470f826a 0x207238dc89b113e)) (q (w 0x1c7640d87a5134e 0x9341b581e91335 0xfec1f985b30092 0x1c861a2815514ba) (w 0x9f4126898306d5 0x14e428a85790492 0x1c84275845b08fe 0x55460e8c530aea))) (q (q (w 0x1c861a281eb1436 0x1cce196869d1301 0x1ce62608dbf10e5 0x1d1e09a8929126a) (w 0x273a3a7cc63171d 0x1744275854914ba 0x7ac60e847f08b6 0x27b41a289768ba3)) (q (w 0x175c0aa84d50fe7 0x17542f9818901aa 0xec429c857908fa 0x2e6c0f58a1b183a) (w 0x2ac441b45f3804a 0x16cc12685f31016 0x14e42bc84eb14ba 0x30740128b9b0762))))) (q (q (q (q (w 0x286c3a785d102aa 0x14e609a861703d6 0x1f3c3eb89950dd9 0x13ac52e89cf15f6) (w 0x120420d843d08b6 0x14e40f58c1d09aa 0x15e609a8ad88a73 0x265c19345d19ace)) (q (w 0x29742d9824d0ba2 0x1d3c29c843309d6 0x307430b81eb1436 0x1fca29cc13502aa) (w 0x2e6c06a85d50bae 0xec421e853f0902 0x265c5c789cb02f2 0x185c0aa8c1d09aa))) (q (q (w 0x1c6c37e8ab08a7f 0x82c09a8cdd0e3a 0x55426a853f17ba 0x1e9a105c5390c2e) (w 0x20a441288311596 0x19c22e8c1350a7f 0x83c28f86d5039a 0x113c2168a9f16b2)) (q (w 0x1742227c3670c52 0x2aea105c6170416 0x1cca2e8cb5f03e2 0x5b43cd8d9505ea) (w 0x1c742e889b704ae 0x1d3c4cb8bdd19ba 0x17ce1a2815504f2 0x1eda38dc5891801)))) (q (q (q (w 0xd343d587af09de 0x199434f8935065a 0x1c7609a8cdd1b6e 0x113a2f9c6170be5) (w 0x1d1c1958173011a 0x24a434f8345065a 0x113e33286630d56 0x5b446a8a790f11)) (q (w 0x28643a7c7670dd2 0x20c43d3811100c6 0x17cc4058829104a 0x185c26a85390416) (w 0x7a437a420b826a 0x1a7c355832d153e 0x34ea29cc6650cc6 0x1c842f9cd8700c6))) (q (q (w 0x185c0998bdb064e 0x13aa37ac13519ba 0x116c390c1e90e2a 0x5b44f68c210e66) (w 0x5541a28cdd0dea 0x183237ac0090c2e 0xec42e5848301e6 0x3ce0f58a9d149e)) (q (w 0x307407986f50a7d 0x82c00480030c2e 0x17cc1b340f3826a 0x120420d87470d5a) (w 0x337429c8db7016a 0x1ab229fc135068a 0x30841b3841b0e8e 0xd1429f816d13da)))))) (q (q (q (q (q (w 0x14fe66e861702aa 0x1a7437387410e71 0x17ce09a832d0d4a 0x14fe00484d50a7d) (w 0x106c63189ad0be5 0xc9c05a84810906 0x337429c8bdb1b6e 0x17ca29cc135068a)) (q (w 0x17ce20d845b0e42 0x9e429c816d1842 0x185c0aa84d5068a 0x14e666e853f0012) (w 0x18c52081110e9d 0x20a441288310f4e 0x82c07985391016 0xbb2079c1350c2e))) (q (q (w 0x120424185d30a2a 0x1f3c67087d68417 0x145605a80df0dda 0x174c29cc9cb05d9) (w 0x2ca428a84810f82 0x7c405088728a2b 0x5ba050ccdd17ba 0x1a7c49480a116e6)) (q (w 0x1c7433281e90cbe 0x82c05a80db1b6e 0x16740aa82cd0b72 0x36c0b740a1826a) (w 0xec400584830b62 0x10cc54e8a090ada 0xec60f58a1b0006 0x30740f58a1b0142)))) (q (q (q (w 0x13540aa80f30a2a 0x2d42f984808143 0x11ac1a2844f1b6e 0x337430b85b909aa) (w 0x13540aa8515026a 0x54a050c0f30142 0x82e09a820b016a 0x1f242e980df0a71)) (q (w 0x82c54e83b1149e 0x20b459481551436 0x23543a084f50c2e 0x44450c86e91212) (w 0x20a441288310f4e 0x185c26a80f30142 0x56c3ae40a1983a 0x1c6c3c840f382c2))) (q (q (w 0x55c6e287990f1a 0x284281420b826a 0x265c6d18bdc8143 0x38446a80031396) (w 0x11fc05a843d0c5a 0x286c5b183c5178a 0x5540b4816b03d6 0x140c09a86170142)) (q (w 0x214467088808763 0x984517443390de 0x361442b876b1b0e 0x19ac031876e8a2b) (w 0x145628a8539826a 0x17ac18b81d717cd 0x14fe1e286110c12 0xc4e5899717cd))))) (q (q (q (q (w 0x14fc23f843d01c2 0x2d42198b630a2a 0x5ac0b4861709aa 0x14561d881550142) (w 0x14fe40b80bd0f29 0xd140f1899906cd 0x78e09a862d0d6a 0x33fc30483c516c5)) (q (w 0x120424185cb03c6 0x5540b4816b0a2a 0x78e1d886170142 0xec609a85391bc1) (w 0x145609a811f0981 0x2f620f1c1e30a05 0x14e6412850302d6 0x78e050861703c6))) (q (q (w 0x174e45886e50a29 0x2d8c5e280b50761 0x5540b581eb1436 0x6943b945f38a06) (w 0x2d9434188511102 0x9841828a2e8cbf 0x215c3b5885b0f1a 0xd1445246839b0a)) (q (w 0x1f8443f889b112e 0xdc41e989290d56 0x174c38986650cc6 0x132c3bc46e59162) (w 0x24243a080630eee 0x2d4240841b0a2a 0x69443a44cb8dca 0x132c0d2c8730ede)))) (q (q (q (w 0xbbc47244cb8d06 0x1dac1a28261145e 0x14566c28857109a 0x225c3bb826111dd) (w 0x1c4c33183d30d56 0x316c05a82ef1162 0x2d45e246838902 0x106c2e585d30c12)) (q (w 0x132c28a81a50d06 0x5a40b5865f076a 0x13a427384d502aa 0x185c05085f303c6) (w 0x185c05085390a06 0x69637386b28143 0x1ab4484892914f9 0x35ac3998a9b0d56))) (q (q (w 0x216c3c68b63060a 0x127424f849b068a 0x135442a8851109a 0x1ad45c941e3826a) (w 0x132e08f84ef0dd2 0x18c193826d0edd 0x4d41268cdd0ba2 0xc9c13687768a2b)) (q (w 0x47c26585d100c6 0x15745b1824d0a2a 0x4d426a849b03d6 0x2a6a265c0a103c6) (w 0xc143d78a871206 0x21e43c88b630b12 0x15e228ac86f10ea 0xd143fd81e90dfa))))))) (q (q (q (q (q (q (w 0x14e609a83d3023e 0x2d429f83450349 0x2d8c219811f14fe 0x14541e984d50a72) (w 0x7c3e041a589aa 0x92c03c871501f2 0x1ddc0f480b51036 0x1ccc6db8cf7064e)) (q (w 0x1edc227806f00c6 0xd1418283fb0266 0x1e644e88b6319ba 0x13e40d288811136) (w 0x11ac24e849f0936 0x28430b85b909aa 0x2840f184cb026a 0x1e340b187aa803f))) (q (q (w 0x214424f849b16c6 0x4ce09a87ea81f3 0x4d41e9811f0ff5 0x6960ad87ae82c7) (w 0x58e0f8834502c6 0x58c0f1c15b0f6d 0x2d8c0ae826d17ba 0x127c24d81eb0aba)) (q (w 0x1dfa07cc0f909aa 0x58e105815d82be 0x2d8c105c15f0f29 0x3e424f849b02c6) (w 0x1fea00fc0a1003e 0xf4c09a8115069a 0x2904371836a81f3 0x1e2438587a7060a)))) (q (q (q (w 0x127424f8b63106e 0x15741e4824d105a 0x20a4050882d1436 0x185c00f88251062) (w 0x13d44878a4082c7 0x58c64888310f4e 0x20a441680a109aa 0x7e30b801f104a)) (q (w 0x4d467d80bd1159 0x58e2f58a6e8143 0xb621fdc24d0af1 0x323217cc2f9033e) (w 0x33fc4f344338622 0x5760ad815c889f 0x284a265c1351a89 0x5843b544f587a6))) (q (q (w 0x145608f832a89f3 0x1d3229cc9ed06d5 0x141c27a45cb826a 0x174e18287908ba3) (w 0x1d922f9cacf0f55 0x193232fc7750346 0x31f2138c26f04e2 0x127c2814683800e)) (q (w 0xeb40dd85488d5b 0x49c09187ce875b 0x1b8e101817a8d67 0x1b9622d8461149d) (w 0x1ba644881a31039 0x2ac237ac1350ea5 0x4d46b446fd826a 0x1c4e0ad87b28e17))))) (q (q (q (q (w 0xba238dc135133d 0x554281447988f2 0x293c3728c368e3b 0x302c42d46e5803e) (w 0x2d8c6488a828e43 0xdac5c582d88e67 0x5ea39cc6b50d32 0x1d1e1768be101ba)) (q (w 0xbb4177827d1309 0x54a3a6c1b9174e 0x4d42374153826a 0x130e09a84c288df) (w 0x12fa260c1350981 0x4d423944bf826a 0x11d609a847488e7 0x131a238c13508e1))) (q (q (w 0x4d420344c7826a 0x1d3e09a8950880f 0x28723a9c1351409 0x4d446e47c1826a) (w 0x1f5e09a8a3e8f93 0x22f2109c1350425 0x4d44a247eb826a 0x18b609a862c8fe7)) (q (w 0x236a3fdc1351461 0x4d43aa48ad826a 0xe6e09a839a8eab 0xcba45cc1351239) (w 0x4d4514432f826a 0x233609a8aa0917b 0xc9a46dc13515d1 0x4d45f44327826a)))) (q (q (q (w 0x234609a88d091bb 0x2c12462c1351189 0x4d455948e5826a 0x232609a88c891d7) (w 0x28d2478c13514f1 0x4d451948f7826a 0x240e09a8a3c9203 0x2892484c1351a09)) (q (w 0x4d453e490f826a 0x251609a89b2923b 0x66a21bc135086d 0x4d46b0419b826a) (w 0x252609a8bb8928f 0x11b24a1c1351285 0x4d447f446d826a 0x254609a8d6e91ff))) (q (q (w 0x357a395c1350e55 0x4d46a04959826a 0x257e09a8c0e92b7 0x36a24b6c1351b5d) (w 0x4d46dd4977826a 0x260e09a8a1e9303 0x37324c2c1351b6d 0x4d46e3499f826a)) (q (w 0x26ae09a8d58934f 0x3722463c135118d 0x4d418e49ad826a 0x26ce09a8de4863b) (w 0x19aa469c13511a5 0x15846664135826a 0xb8c125466b98ea 0x4ce0998a409377)))))) (q (q (q (q (q (w 0x16cc20683f5158d 0x1b9639b86e49393 0x1dea4e5c247064d 0x1b7c23949d980c6) (w 0x10340f58dec93bb 0x11e623c85d493bf 0x10324f0ca53081d 0x27e62b089e79656)) (q (w 0x2b1420680031799 0x246648c8474940b 0x130250cc73709f5 0x17ca50dc665126a) (w 0x17ce425884d0846 0x28760a988b119cd 0x244250fc19902c9 0x914193491187b6))) (q (q (w 0x1cce2708732944b 0xc9a18bc2c5062d 0x28be1268a299266 0x1832518c36919f2) (w 0xe92519c30b1886 0x140a1d5c1bd0756 0xa546634a358aba 0x258606e8960947b)) (q (w 0x169a402c0df1009 0x11ec30849e593ca 0x291e1a987ba947f 0x31d2524c2610ef5) (w 0x38a527c30b1886 0x2882528c0030012 0x8ac1e34a798876 0x74c57b4a7d951e)))) (q (q (q (w 0x54a542c5a714ff 0x20e05b80ef0106 0x1d02231c4630595 0x2a863158a878e1e) (w 0x1eea551c1610ef5 0x2a8c444815b16fa 0x2ac638786aa9547 0x11b2559c69919e9)) (q (w 0x57c3ce4abd83d2 0xf2c0174aa39546 0x2b0e12685ca8797 0x1412562c1f1065d) (w 0xd4c67c4ac78da2 0x26ee10189ba9597 0xba40db829b02f1 0x6e42a44ad585d6))) (q (q (w 0x2ba6013840e95b3 0x131a57bc4230e35 0x142444d4b058846 0x2c2e0f489ca9613) (w 0x336259dcccb16f1 0x20ca18ac3150626 0x332c0244b49850e 0x2d7e37384ee96a3)) (q (w 0x23f25bcc26f17b5 0x224440e8ba70c0e 0x2e2e4a182d89707 0x2bfa5c8c56114d5) (w 0x108c2604aff8e1e 0x2e4e21184748983 0x2bfa5cac1091179 0x28744144ba185de))))) (q (q (q (q (w 0x2ac41b34985930a 0x2eae39286f4943b 0x245e05e815f122d 0x33d2050c15f0141) (w 0xbdc67a4bb3922a 0x2f364a185329773 0x2f3e24880bf08e1 0x27fa5eec0cd1179)) (q (w 0x9840384bdf82be 0xdac08e8119072a 0x57c5ef847511b2 0x1b7c23a4395817e) (w 0x2f9e543862697c3 0x2bfa5f4c15b0f55 0x171c3fd4bef84ae 0x131c1eb8d748b8f))) (q (q (w 0xe2c49a84d909ae 0x1d843fd89950722 0x1464472438b87a6 0x5dc2c243d78a3e) (w 0xdb41c54c0182e6 0x3004211876107ae 0xe2e1e987fb0e12 0xf5e263840508e9)) (q (w 0x1d52600ca871371 0x2d8c28049e993d2 0xbbc50e4b119622 0x302e05a88bc9807) (w 0x2df2607c8d910cd 0x93437e4c1d90c2 0x200616088009843 0x9d261bcc1d0f1d)))) (q (q (q (w 0x1842620c18d0322 0x1d5218bc609062e 0x16245f34c438e1a 0x351a62dc5d71893) (w 0xbd461b4c7d82d2 0x348c3a78aff0f5a 0x2741524c379022 0x28e62578a38992f)) (q (w 0xb641a780850c71 0x1ad434c836705aa 0x2bfc316825f04b6 0x18e61568638995f) (w 0x175c313835d13c9 0xbbc43285890c1a 0x1c3c3a08717124a 0xbd43c789250962))) (q (q (w 0x30746754ccd9022 0x1a643d6876d05b2 0x2bfc3168a1104c2 0x348c666870f0d56) (w 0x175c0894ccd9022 0x2d8401a812099a7 0xb5c45e80170112 0xd3c0c2865b19d6)) (q (w 0x1e3c17a83671422 0x348c41d87d110be 0x33340a883211022 0x96c12f862d0d32) (w 0x30746e184f68243 0x48454844f78b3a 0x204469184f70f1e 0x1eb2090c7410d56)))))))) (q (q (q (q (q (q (q (w 0xbd41a9878f18fa 0x9841b58369124a 0x204469181210eda 0x48638786ab10c2) (w 0x13de3e98c1f1a59 0x196e12485ad0a85 0x245a0e8c1d1152d 0x1eb60cc85b5049a)) (q (w 0x13de60f897f09ed 0x13dc18987ad0f1d 0x21ac2b085430c16 0x13de16284f68f5b) (w 0x13dc6b889e713e5 0x158440881510f5a 0x13de090886710d6 0x20443d6cd231841))) (q (q (w 0x2a460b48b1092ff 0x2494465c70f1195 0x16d42a589258bea 0x13dc640897f152f) (w 0x219a27bc12110ce 0x20443d68121152e 0x1c1416781648f5b 0x1c941798a990b8a)) (q (w 0x1bd457f85cb1186 0x217c43285090eaa 0x1f464318d230fa2 0x1b3c456497f849a) (w 0x152c4618bcc952f 0x16d43e885090eaa 0x21a4408897f10ca 0x13dc431812110ce)))) (q (q (q (w 0x2ad42c047ad8f5a 0x219428487550e1a 0x484433824703d2 0x32a42c047d190c6) (w 0x1c34179861f0afe 0x14243aa8aff0b96 0x17843e8824d10ca 0x217c27b88630f5a)) (q (w 0x54419088111a46 0x13de287823310d2 0x35423d6cc811249 0x1f4627b87f9186e) (w 0x1eb46c7893d10d5 0x21a409088110a96 0x13dc3aa88c30ff2 0x16d412687d0924b))) (q (q (w 0x219c4258865124a 0x219c595840d0242 0x152c3d647d18242 0x219c3e8856110d6) (w 0x1bdc37a41218242 0x21a44328d8f0f5b 0x1f442a5812110c6 0x185c27b87f91022)) (q (w 0xf4c4f4412182a2 0xd5c1aa8bf082a3 0x1f461e984c689ef 0x203c40d87f98846) (w 0x7bc4c448119026 0x22f41968037002a 0x1f7a492c7fb0d3e 0x1cc450b47df952e))))) (q (q (q (q (w 0x1764109493d8d56 0x25fe4ee88ac8427 0xad44c449dd871e 0x3bc0e78013042e) (w 0x73e078836b0106 0x23da10bc3451541 0xf0c4e249898bb2 0x1b921e1c40d081e)) (q (w 0x29824f4ca57093a 0xb041744a6182b6 0x6bc4428c9d18fe 0x9f45398c349543) (w 0x1ad41b382ef05d2 0xcf437a862d0e4a 0x2f360ad87b89623 0x2a841ab86171622))) (q (q (w 0xadc4334aa18372 0x121c24886f70e4a 0x227c4bb879b0dea 0xba418582ef0612) (w 0x22744428c9d18fe 0x29cc5d58c34856f 0x7f419d827d05ba 0x227444b8509056e)) (q (w 0x6e444881af0c2e 0x2c8443342b79542 0x231457b871b0712 0x48c09386c69543) (w 0x994079874e9623 0x7f43dc8247049a 0x2c860db82b71622 0x136c44e8aa1112d)))) (q (q (q (w 0x224409788750c2e 0x328c4bc4aa18212 0xc2c6e28617113e 0x2b543dc82ef0612) (w 0x1b1c096887509b6 0x6645908c7f1542 0x2c443dc81af0372 0xbac15bc1b7056e)) (q (w 0xa4c15b86ba92f3 0x31fa4bcc88512f2 0xbb2186c309061a 0xd9a15bc2b712f2) (w 0x191435581cf839e 0x1c3c45e80350caa 0x1f94422815f115a 0x219c24889799106))) (q (q (w 0x227c33b824b0e8e 0xb7c17082ef016a 0x2a86186879b056e 0x2a84185830f18fd) (w 0xb8444286ba9543 0x1aee5508191056e 0x1ee4550c15b1179 0xb8c19d81091622)) (q (w 0xadc5fa80b50496 0x1ee46ab8aa09623 0xadc05a888509ee 0x1ee426d89009543) (w 0x2a841138c7f06aa 0xcf419882e7035e 0x186444e88751622 0xcc644f86bb0c2e)))))) (q (q (q (q (q (w 0x219c248830512f1 0x35c06f89798f36 0x227c05a82e71736 0xcc415b86bb0406) (w 0x34c2ca89789543 0x2d455081b70d8e 0xadc35d8203113e 0x314c66743318662)) (q (w 0x7f41738c9d0526 0xadc4428bf50046 0x376a4bcc3310d76 0x175c28488e50846) (w 0xb9c0dc8c6f1122 0x1aec15b89791736 0x225c30b889d0662 0x37406f86c692f3))) (q (q (w 0x2a844bc88669543 0xb1c63742b7856e 0x19de33b82b692f3 0x31fa590c931056d) (w 0x1aec590822712f2 0x2c4433b81af0662 0x1d3a15bc2b70406 0x136c3db433182b6)) (q (w 0x1aee62185848cef 0x25e60738d7308e5 0x1402588c2f7106d 0x27142804b218786) (w 0x6944714bf5895e 0x2fd428148e39052 0x30760ad87bc97eb 0x20ca5facbf50819)))) (q (q (q (w 0x18b260fc875023e 0x24344014a4b9496 0x334448a8a9a921b 0xdcc2bf8842922b) (w 0x112c2174c2186de 0x179a217c47308ea 0x85c31385e788aa 0x30de3878741068a)) (q (w 0x310e066893910d1 0x2f0c195833f0c6d 0x25a45bb4c6f829e 0x86c63788bd0f92) (w 0x1b410dc62d0c8e 0xdac1a082f300d2 0x2dde38786ab06d2 0x38a590cb210a05))) (q (q (w 0x35fa637c49d1a3e 0x333c2b9837d0792 0x27d21e4c293053a 0x9041218c7d84ce) (w 0xcd41254c818526 0x214c6ad884a9953 0x3336426885910aa 0x33324e1c2571385)) (q (w 0x1bc37a8725081e 0x12e266ac50f0a92 0x12e65b18aaf02d6 0x81a5c9c38f1725) (w 0xc9a111c07b0446 0x9f430c8ca919aa 0x372c01280df05c6 0x80c6404cd5853a))))) (q (q (q (q (w 0x125c25580e29903 0x33860aa85048957 0x339e43b811310e5 0x4443dd81130f6d) (w 0x444438411399ce 0x22f439181130f6a 0x175c68c8ce10ff6 0x19ac05a827d0c1a)) (q (w 0x186416f829d0526 0x19ae3ff8c6e8227 0x3354001829b0226 0x44e14982df053a) (w 0xe042d88da517b5 0x2594001860d0956 0x34642348cbe98df 0x313c089805318de))) (q (q (w 0x27d41008327066e 0xa6c14e8ccf0ada 0xb7c4b28c810526 0x2132029c2e319aa) (w 0x26ec66a41139306 0x117622e84468403 0xda2234c201064d 0x2ae431849bb9aaa)) (q (w 0x3612318c06f10ae 0x215a318c63100de 0x18c40378c4f84ae 0x14c23480030cd6) (w 0xa7414d829319aa 0x183465f8a9305be 0xa4c14d829d0cd6 0x11a666a800305be)))) (q (q (q (w 0x10c2318c50f175d 0x19aa4fec9fd0956 0xc4fe84fb0006 0x311c3bc466b92ca) (w 0x1c5c33589b700c2 0x7842b781e70e1e 0x152c66a829b0792 0xc9c14982df199e)) (q (w 0x14e0298201053a 0x1843bd84230edd 0x22b436f8d0b08ea 0x1834232864283cf) (w 0x1241ee84ab070e 0xcdc1c481e7009e 0x15244fa80e3066a 0x15a42b386310c32))) (q (q (w 0x2d414d850f00a6 0x11a466a800305c6 0xb7c14e8ccf12ca 0x13e10083270526) (w 0x240a029c24d15fd 0x79e05a82e904fa 0x29fa100c8d502a5 0xc2c6c442df877e)) (q (w 0x17ac23c8a088793 0x1842234c30b052e 0x353223cc3110962 0xc9c12b83c71106) (w 0xaac0e68175049a 0x15a669b88bc8957 0x9143d281e90e79 0x91640b824d0352))))))) (q (q (q (q (q (q (w 0xe2429e8a4d08e5 0x15a44078245081e 0x207414682610eca 0x19c431b83c70d1e) (w 0x9342558933102a 0xaac0e682ef02ea 0x2fc17a835d11fe 0x6146a48326848b)) (q (w 0x914410888b1266 0xaac0e68175049a 0xbd418280bf11fe 0x20841e3881c848b) (w 0x96c12783271266 0x93418282f5048a 0xedc1dd85a4848b 0x15a606084728957))) (q (q (w 0x2f4a2b7c9c705d5 0x24343e045a588f6 0x19ae59284108c63 0x2c9c39ec37b07c9) (w 0x7ac590490d94e2 0x79e0f388bc938f 0x1212027c04f05d5 0x27d61d3843d01ba)) (q (w 0xb9a4fec26b1a59 0x6cc187804f809e 0x28262928c4c8367 0x10e621f843901c5) (w 0x28020abc1571355 0x146ec443f8612 0x250600289409357 0x2fd207cc4db01f1)))) (q (q (q (w 0x7ac4e74a0182da 0x12ce67f84b2939f 0x13922f4c37d0bd1 0x146c0e844e582e6) (w 0x25e6235897883a3 0x2c3a35cc3710d71 0x33fc2184a7199fe 0x169601285a48863)) (q (w 0x257a2f4c3850bd1 0xd432c495f8bea 0x2c3e1fa83e494ff 0x2e72590c24f03a1) (w 0x33044e8434b8696 0x18c0074b258326 0x2e760cc804e964f 0x204a5e9c2f51439))) (q (q (w 0x50a5fac791017a 0xc1441b422d845a 0x7546d84c478f12 0x7845c241bf837e) (w 0x47c4124b7b96f6 0x47c3e84c4d909a 0x359c4a8884c8fa3 0xaac3884c6f80de)) (q (w 0x202a640c2db05b2 0xbdc44f4b119622 0x47c2364cbf903a 0x333e17b8a9a9983) (w 0x35404f4cd590f2 0xc4e189866899c3 0x339e1a283530f4d 0x1bfa63ec26b18f9))))) (q (q (q (q (w 0x59c0104cf78cea 0x249a682c07d00f6 0x141c28985c904fa 0x7ac54845138b72) (w 0x34b66cd88569a33 0x1d5a69bc0cd1031 0xd40e7446188c2 0x31661358c588eaf)) (q (w 0x18da6a0c54b1ab9 0x7343158b590432 0x13926a2c36906ce 0xcac194803b041e) (w 0x2abe5578c5c9a9b 0x22b262ec43302dd 0x35665a58d518dbe 0x125250cc9df1431))) (q (q (w 0xa7c21e89f50a22 0x118451344959652 0x318c20744618ac2 0x1d0449a891c93eb) (w 0x47c38787fb1982 0x1c3c3a08cb4923b 0x35761888d1e9983 0x192631686b50c91)) (q (w 0x108c07380ed08e9 0x21242c5889a9abf 0x15342a8854f0fda 0x162e2d585a90a36) (w 0x35861c7850914c5 0x20a4088811f0f4d 0x286c0a94d6999ba 0x35ae0f888549437)))) (q (q (q (w 0x24f26b6c4b11ae1 0x7c42364d6f8922 0x35ee17a87909aeb 0x1dba6bfc1610ec9) (w 0x35e44094d8982c2 0xd9c67c8cbe9af3 0x366e386857e99f3 0x21d444b8d5b1121)) (q (w 0x21c26cfc867113a 0x21e4439885d1ac2 0x8a403c827690bb 0x7600e853084ef) (w 0x1dfa6d0c0c113b9 0x16e452f4da3860a 0x2d6c6a586369b4b 0xa126a5c2f105e6))) (q (q (w 0x72429940c7818e 0x554280428583a6 0x299e53385769b53 0x266e1a1899b14c1) (w 0x252435582cf11dd 0xd140f8870f128a 0x20c4284882e859f 0x304e609881a9b5f)) (q (w 0x1cda6d8c1f111ad 0x32741764db79472 0x36fe0b087789b77 0x5843ad87731521) (w 0x5ac503477382be 0x370e08f84c6940f 0x1e626e3c30512d9 0x88a6e4c86517be)))))) (q (q (q (q (q (w 0xd4c3da421f843e 0x102c012856e8447 0x37362ec85c48adf 0x15ca1d5c6170755) (w 0x281427d4dd98742 0x18643038dd90ad6 0x15d26ecc3ab03ca 0x18640018dd918ae)) (q (w 0xf926ecc1e50756 0xc20685b30b2e 0x6cc486804e8b2f 0xe842b8490d8006) (w 0x2ba40274571921a 0x221c647885e921b 0x217e28f851910da 0x315c2ba81e11391))) (q (q (w 0xc1d58571121a 0x1df20f0c6191bb2 0x1dec2b8c76f0d4e 0x342c3fd872300c2) (w 0x1dd42a68d148aeb 0x1e52353c1610efa 0x351c3ec883f072a 0xbbc1ff83111a06)) (q (w 0x362421186a702aa 0x2a8c1b28dbf01e6 0x1ad438b87311a46 0x1c3c57f86450dbe) (w 0x185c4db88ad0c5a 0xe5617783ab0c32 0x92c12481fd1be1 0xe561ca8327036e)))) (q (q (q (w 0x224c4508d7d1131 0xe561ca89e08d4f 0xb9413e86170ae9 0x25d413981b303aa) (w 0x1c642da85af0456 0xe540f08619064e 0x9465482ec83ab 0x7560ea81b7081e)) (q (w 0xbac17681e51939 0x2c0c3cb41e18a46 0x276a0f2c8951122 0x1c3c3988305116a) (w 0x8ae31686b503ca 0x228443c8cad0f3d 0x176c20c427390d6 0x30b445b838d07da))) (q (q (w 0xb96073825711a6 0x1e3c3c5879d0f36 0x1cc139822b0f22 0x1cc438b88ad0dbe) (w 0x1fec391885f0e1e 0x18b435a81e503aa 0x1062115c3ff0c32 0x95c4698c2d07da)) (q (w 0x1e2c3cd848d0912 0xc1460742738f1e 0x17221cac2730922 0x4645d18b370a5e) (w 0xac41808d5f006a 0x95c4ac88d917be 0x1fb43cf889f0846 0x21ac42488a110f2))))) (q (q (q (q (w 0xb340f2822b072a 0x191403983210022 0x1a1c35a88ad0dbe 0x217c38787170c5a) (w 0x18641ff87fb0e46 0x57c3cf41e583aa 0x1e6c13982e48457 0x8ac0af87910f16)) (q (w 0x7946918aa31a06 0x1c5c398872310be 0x22b438787fb0dbe 0xffc19381d500e6) (w 0x273a039c6190c2e 0xc20683a1161e 0x16a039c0730c32 0x5b42068d1907ee))) (q (q (w 0x75403980290006 0x9dc0c7827480b7 0x16c0b6807f1402 0x2d040ea80730052) (w 0x1c641c18dba8053 0x6dc692824b1676 0x75430c805b8e92 0xc444f040298052)) (q (w 0x34c42cb40738052 0x296465c829314e6 0x75430c83bd009e 0x57203fc0290366) (w 0x165a0f2c1551a36 0x2e4100427384de 0x2d6c346828d0112 0x28741668d9f055a)))) (q (q (q (w 0x1fec391885f0c5a 0x2bfc12b87e510ce 0x185c57f82570f36 0xbbc185800704e6) (w 0x6cc30c832100fe 0xa403981e5064e 0x185c287400783aa 0x1e1d5800680ff)) (q (w 0x1b7c67f84871959 0x1e5430b8bed115a 0x6540c9886110de 0xa40d98619000e) (w 0x18640ea805b00e6 0x2d6c4b48bde800f 0x220c3f2883316ce 0x1ad412b879b108a))) (q (q (w 0x22b43168aff0c8a 0x29d2014c3270022 0x141888d1f0b9a 0xc62b8a0480b7) (w 0xbbc595802880e7 0x294c3038155132e 0x103427d8501004e 0x16c5a08073081e)) (q (w 0x22c2013c1830006 0x2e92014ca9b1156 0x1274402405b8006 0x15ba013c02700e7) (w 0x55450e82ef099e 0x9c2708ce70a06 0x1eca05cc073000e 0x274c3ca882d02ae))))))))) (q (q (q (q (q (q (q (q (w 0x137c27080b90962 0x9c45686450306 0x73a05cc073000e 0xbbc05f8bdf0236) (w 0x20fc41689650f2a 0x12c45a785170fb2 0x140427d8155090e 0x191432a81830172)) (q (w 0x9c31686b5115a 0x13c2013c073000e 0x277c27d89a309ba 0x2e64a8887080e7) (w 0x24c20eac0030b41 0x2b54646829318fa 0x5a405941e581b6 0xdfc1c2802d020e))) (q (q (w 0x2b541018b7303ca 0x36c17581af036e 0x117c30c8446805b 0xb44a781050902) (w 0xa7406d82eb0b2a 0x2804079402d991a 0x416389815d0167 0x278c1ee805116a1)) (q (w 0x5743d980b280a3 0x6344e640b38f56 0x79606d8ba6820f 0xbaa100c1bb1a21) (w 0x18920dec1bd14ce 0x1b042f187eb08a2 0x1d0435583651532 0x1c5c2d385570e1e)))) (q (q (q (w 0x339c50e42738e1e 0x17644c087b684ef 0x1fc47e429d8f7a 0x1fcc229854b0f6a) (w 0x1bf43d386230f4a 0x9843d185790b96 0x5540b6875d00c2 0x1d0c38787310e2e)) (q (w 0xb963de85d9053a 0x1d4c24387e70539 0xa763de82e51b46 0xb4440a880d1249) (w 0x9741558173010a 0x28742368903117a 0x1dda12ec3450af2 0x32645e542e584c2))) (q (q (w 0x25cc5d84395993e 0xeae49c801e8743 0x18421dec49d0a05 0xbb21f6c56d165e) (w 0x1401286fb066a 0xe9628783a517f2 0x1f821fbc9f7062d 0x10660b981771906)) (q (w 0x16f4229c72d186d 0xd242c088dd1632 0x191c3aa870d0b12 0x117e1a28c490c5a) (w 0xb5a229cb1908a5 0x9fc54d89030292 0x18b434c86b505e2 0x19442d3448d868a))))) (q (q (q (q (w 0x160446e845f0b7a 0x1d54386896b0692 0x312422a862d0c8e 0x162410b83eb068a) (w 0xd241df8abe8693 0x10dc2d382f307d6 0x1ad43aa896b11de 0xd1462484550c5a)) (q (w 0x117a1a4c589042e 0xd2412682571616 0x226c44588490fda 0xefe41b848d106e) (w 0x117e0a9805f12d1 0x2762246c16b155d 0x2a6c65744dd82d6 0x150c40f819905ee))) (q (q (w 0x152c63c880711fa 0x1fa421b88d104ae 0x1ad4450850f110e 0x22246a344f18c5a) (w 0x14be32787608a2f 0x1004297848d10d1 0x221c3f4806900da 0x222420a841307a6)) (q (w 0x29043dd83ff1942 0x2922200c8ad0dce 0x2fc4ee452f82d6 0xf1c24388691126) (w 0x22843ce84fb14ae 0x13743dd8a11060a 0x9340aa889d09aa 0x13763ce862d0d6a)))) (q (q (q (w 0x201a1e1c3c30a05 0x137c69a456f80de 0x1c3425144df8a02 0x2e7411e45758eaa) (w 0x201c1a08211106a 0x1a14403824f0b96 0xc0457f423d8eaa 0x28d4280459784a2)) (q (w 0x42c0d487ba8b43 0x18dc31780b7117a 0x228411e806700d6 0xbd418282fd103e) (w 0x1dec2cb888905de 0x1fa4423888700c2 0x42e403879d02be 0x16cc2c382370ae9))) (q (q (w 0x2fbc57f889d049a 0x22642b788590216 0x42e403879d02be 0x33bc0378a0110b1) (w 0x42e08588071112 0x46445e8087098d 0x1c4211ec8ad0dce 0xd415a8013064a)) (q (w 0x1bbc07780f105ae 0x211c46a86570d32 0x124440f80cd1546 0x22f419282d681df) (w 0xad63168699017a 0xcea2b7caa31729 0x9340118b9b1712 0x1aac08482470496)))))) (q (q (q (q (q (w 0x2d4085870f117a 0x165e11f85b48047 0x42a2b7c0b50add 0xb6c40f45cd9262) (w 0x66405a827d05c6 0xcec19e85ca8c47 0x1734126824b0c46 0x42c101862d0d32)) (q (w 0x8a2b7caa30ade 0x12d2011c56f1546 0x3d42d2847b0ac2 0xe041f9850109f6) (w 0x315c20683e51656 0x22742c484a281eb 0x15bc44c840f01ea 0x1c3430c802303d2))) (q (q (w 0x9b44ec40f58eaa 0x161c2c4889d0b66 0x42c07a885902a2 0x21dc01181e91132) (w 0x5a428b40238c32 0x15be499881e81eb 0x15e450e824d05ee 0x169641a83450216)) (q (w 0xab414880690fe1 0x250c62182d510b2 0x1fa445e80c90186 0xa463168699108e) (w 0x324388811d10ed 0x66416c82d50c32 0xc8408588470492 0x934316869905de)))) (q (q (q (w 0x287457f8291069e 0xa461778321103e 0xd340858abd048d 0x188e41a87bb021e) (w 0x20d4311815507f5 0x15a6248856887f7 0xf5e21280c507ad 0x17c12481991901)) (q (w 0x1a5c0858847006a 0xae449344258dea 0x31241598a1c8c47 0x1efa327cb191532) (w 0x27d412446518372 0x1e72346c5b50cab 0xbdc182881f03ca 0x35c20f2c2ef0216))) (q (q (w 0xbbc0f288a1093a 0x9344348aa315fe 0x79420a8a848e33 0x162438b834f06a2) (w 0x1c3c2e58aff086e 0x14a455187e91132 0x1c6444e824d10b2 0x796434893910d2)) (q (w 0x152c46382fb0add 0x12743ce85b51142 0x21a40f28487093e 0x186a17dc4fb0216) (w 0xe1c22d84810046 0x2ef434d855d1506 0x794434888905f6 0x26e43998a4683cb))))) (q (q (q (q (w 0x135444c87fb1252 0x79444e88691112 0x106c4ca885885f7 0x8c2408dab1132) (w 0xbec43484ff07f6 0xfea21bcca510ee 0xbec27f84370c32 0x32840b584fc886f)) (q (w 0x143c52b81db09e2 0x79444e88691546 0xbee44c843705f6 0x76c278840110b1) (w 0x2274551850f1132 0x21a417d849d03ca 0x22842d2861910ee 0x2a8c43482fb093a))) (q (q (w 0xbee1a28a3083cb 0x100640f8aa317a5 0x35b468f8c5b1139 0x2a6c17782f71142) (w 0x10043ce870f0d56 0xd1444c8aa3103e 0x1f22200c10b1266 0x10de45e8a1d064a)) (q (w 0x24c436186510ca9 0x20d401185b51846 0x1bf2278c10b0802 0x207c06682f71716) (w 0x18b434c81e51546 0x6e41d2824289fb 0xf1c45084f109fa 0x90e0f2846b0216)))) (q (q (q (w 0x6e447e8cbd03c1 0x1e740538d32874b 0x2fb465786c305ea 0x1dec0fe81990376) (w 0x109412382490d22 0x33437788a10b9a 0xe9440f829109fa 0x90c44e862d11aa)) (q (w 0x1fa420088350046 0x7940858aa3110e 0x5a407142438a1e 0x294c011809712a6) (w 0x6e41738549174e 0x143c0f2846b0216 0x2a8c57f82ef0b96 0x291a071c243049a))) (q (q (w 0x207c17a879d02d2 0x2a8c2e58aff01c6 0x2e9a071c243049a 0x15e417788350046) (w 0x934551810b15fe 0x34a43ce41e58486 0x2bfc27e82f51142 0x93407181e5103e)) (q (w 0x291a071caa30486 0x21620f2c88916c6 0x2a9c55a42439b42 0x13540f282918c56) (w 0x12c43ce43a59546 0x2bfc37e82f51142 0x103442c44019546 0x160c1e7864313b2))))))) (q (q (q (q (q (q (w 0x1c3444c824703d2 0x9342d985870eaa 0x1d041d284fb0802 0x1096085870f0d56) (w 0x1274434840d0485 0x10943ce893d1142 0x161c0f48583079e 0x100412685b3048e)) (q (w 0x1c341d284fb090e 0x1c3c3aa86ab0e82 0x226407188931546 0x33043dd42438216) (w 0x13ec5b284d5084b 0x90c44e88991112 0x13545b1842489e3 0x90c44e88991112))) (q (q (w 0x23c417a8756884b 0x1eec0b6879d017a 0x2354130852f0ef6 0x18b420086ab0ca6) (w 0x121c21285010e1e 0x221c42387e909e2 0x90e121889d1546 0x145c43480ef1141)) (q (w 0x28443dd848d02d6 0x28e43ce82f5143a 0x90c1668aa31112 0x3be38786ab0c5a) (w 0x1e741a980f50f75 0x2bfc37e82f51142 0x3bc3bd82610b96 0x93414740ef9546)))) (q (q (q (w 0x2a242b588a10dfa 0x2a8c08580ef113a 0x3be121837b01c6 0x121c368893d0f39) (w 0x1e7207acaa31112 0x274c36888a11b8e 0x121c07188931112 0x1dec321879c8487)) (q (w 0x1a9c4af8261060a 0x1c3c38b84871142 0x3122147c0e3113a 0xd7439689b90bce) (w 0x2a8c44387e90c9e 0x362a200c70f0e82 0x169c41a854b0046 0xbf418084010af2))) (q (q (w 0x1c3c38b8aa305de 0x17d42c480ef103e 0x284429787ba8603 0x12c43ce830106d6) (w 0x1c3c3558899051e 0x32da147caa3113a 0x16d44aa80230c0e 0x2bfc1a2824d106a)) (q (w 0x207c5518889143a 0x129c0858c5901de 0x103426e88588603 0x16cc2c383f50c56) (w 0x12c42ce824d06ba 0x274c38787410602 0x1006280828f1112 0x49c02a82930161))))) (q (q (q (q (w 0x2b543dd82e90012 0x20d419e83530046 0xbbc20085790b96 0x274c25384b10602) (w 0x207c551810b1112 0x2c6280828f01de 0xfec1a986190d25 0x273c0b485870f76)) (q (w 0x3d449e837b0f3a 0x121c0718aa30e82 0x2c44508501051e 0xdec0f240b18e1e) (w 0x228438785cb01ea 0x2c42ae824d1546 0x12b40f285ca81df 0x2a8c2ae824d01de))) (q (q (w 0x26e444c40ef8162 0x1c3c1bd874103ca 0x1354077889d0486 0x2a446ef40b18162) (w 0x222441a83fb1536 0x140c38786ab1546 0x2f1454440ef8162 0x297c45080ef0046)) (q (w 0x1d0435583a506f6 0x8e05884fb0e1e 0x1d043558aa30521 0x2c427d84d50e1e) (w 0x22842b584b281df 0x1eec548879d1ade 0x8c43480ef06a6 0x1aac3a084fb074a)))) (q (q (q (w 0x2c455188890e1e 0x1a9c2c489e48047 0x2a8c57f82ef1132 0x227438787170162) (w 0x1eea071c0e30046 0x140c26a816b196a 0x1d04058889909f6 0x38c130877b0e1e)) (q (w 0x2872011c023113a 0xa5c63e40b18bf2 0x54a071ccc91266 0x16c3c140ef94fe) (w 0x8d430b8495064e 0x1afc1db895d13da 0x178c0e6820f030a 0x23442d385830566))) (q (q (w 0x15342c488c912da 0x121c3c9878b0f02 0x230c387871707ce 0x1e7c3cc87550e1a) (w 0x1e341ee83cf093a 0x1e6a07ac79513a2 0x12741fa80f5139e 0x1e5c3ca89d10936)) (q (w 0x3d4206878c81eb 0x230c5228a6281eb 0x12743cf878d0eaa 0xac410886608217) (w 0x1c342fe86270b02 0x1d5422687310e82 0x1d4c4c488e50e1e 0x1e044e785870bb2)))))) (q (q (q (q (q (w 0x14243cf83e70f16 0x8d451241e58f2e 0x6641db858b049a 0x298c2bf81e9042a) (w 0x1c3400e86bb0a66 0x176c1e787171186 0x42c38787550bba 0x7943cd854d1192)) (q (w 0x1e5c07a80230a12 0x126c243846b0f26 0x27441f3849d0f3e 0x1e3449c87990f2a) (w 0x3d63878730803b 0x1bc19388fd13d9 0x1c3c39885fd0a96 0x8c28785d90ea6))) (q (q (w 0x12743cf84870c2e 0x161c2d7410b803a 0x3124313854b0f36 0x185401141e58bfa) (w 0x121c0f285d90487 0x1d04398849d0f3e 0x1e241a287990e1e 0x1b3460341e58216)) (q (w 0x105c46787550712 0x1bc3c2428f8b3a 0xc06246875a8523 0x7c407c80650efe) (w 0x1963cc801d0f2a 0x233408a84c50985 0xc0207cc34509b6 0x55407c877f00c6)))) (q (q (q (w 0xf4c08587890a02 0x1e6400e81e50f22 0xd3448040f98f2a 0x2d8c1d5877f0046) (w 0x126c3ca80f909aa 0x42c3c4849d0f3e 0x1c342e840f983ca 0x12343ad8755051e)) (q (w 0x1e6c2c488cd0efe 0x7943c883d301f2 0x126c3ca810b0f12 0x3e600e8799093a) (w 0x32ea085c5d91891 0x105438b82b30bc6 0x234438788c71192 0x1e4c3c587810b12))) (q (q (w 0x1e544e883e7090e 0x1e7c2a6801d0f32 0x1e6c07c8797093a 0xd142268628822b) (w 0xd2c2e282830cc2 0x1cc43a087250bfa 0x176438786f511ca 0x1e2c3c080230a12)) (q (w 0x7963cf879707ce 0x9341938b2518a1 0x14040aa8a9f00ca 0x1ad430a8791003e) (w 0x1e240f283ff0c5a 0x1e6400e80f9022a 0x121c24e879513a2 0x14241e98d9a80cb))))) (q (q (q (q (w 0x8c3c887550b0e 0x1e5c30b8619139e 0x3e400e849b0f32 0x7624e8065022a) (w 0x1764032c6170045 0x185c52d40f98f3e 0x2d8c27084e715c6 0x18a42c383530efe)) (q (w 0x743ca84d50c4a 0x74387874109f6 0x297445f40f981f2 0x45600e893b139e) (w 0x7c1268cf30b6d 0x5542c380230b96 0x1b9428182171202 0x743ca84d5022a))) (q (q (w 0x3e43c483450f3e 0x295c07cc01d09f6 0x1d6c62f8290822b 0x1b942b5878d1a72) (w 0x3e400e8795022a 0x13ec2328648822b 0x26d400e850302aa 0x13ec49d8b630efe)) (q (w 0x743ca80f9022a 0x45645183aa81f3 0x116c08a8bbd14b5 0x262208ac4fb08fe) (w 0x55456e41e58b0e 0x85c0f285b2842f 0xeac0118a270f3e 0x2d8c39b877f0f22)))) (q (q (q (w 0x140c26a81150746 0x7407c879509f6 0x45613e8cc881f3 0x1dfa0f2ca97180d) (w 0x1d6c0f3848d021e 0x1e6c3ca836904c2 0x5842bc421781f2 0x85c3c3428f84c2)) (q (w 0x298408782ef12b6 0x1d6c246877f02ba 0xd1438786ab051e 0x8c07c879b0f2a) (w 0x58418042178f12 0x4d2148c79502ba 0x32cc57d8791016a 0x159c39b83aa8603))) (q (q (w 0x13ec1a284d504f2 0x85c14887890f2a 0x27b450e4279803a 0x169c2c487988747) (w 0x1ac4124896b049a 0xd141d18a310372 0xa4407c854b0f36 0x36ca1d2c2790f12)) (q (w 0x1c1c3cc878d09ea 0x23f435585470a0e 0xd141d18a310372 0x85c1488789074a) (w 0x9e613c80f90f36 0x2d421c88b10f21 0x1bc3c68dab151a 0x95c54f86ab0cc6)))))))) (q (q (q (q (q (q (w 0x1e2418082790f0a 0x3e43cd82170522 0x132c3c44279803a 0xc0607c879b0522) (w 0x2ca440289d50f05 0xd142bc83a3049a 0x7410b82910f12 0x2a6a180c301064e)) (q (w 0xe8e26a834515ae 0x1d0418083a589f6 0xa443c4801d0d56 0x312458c8dd08603) (w 0x1d8c1a28b57082a 0x1e7c2a685790fc6 0x1e4c3c5878114ae 0x3e43cd82910f12))) (q (q (w 0x1c5c35582790f2e 0x1e6438783010f1a 0x229422b8d0c8757 0x2a6c314810f0272) (w 0x13843bf8ce7153e 0x1354372801f076a 0x19743a083010756 0xa4413c870f0d56)) (q (w 0x1e043c482170b72 0x743ca87930f16 0x85e30b80f90f36 0x1e6c3fd89291b71) (w 0x13d213cc4d501f2 0x1c243cc82918a12 0x2c743cb878d0ff6 0x1e4410b80230e66)))) (q (q (q (w 0xd4c3bf84e116c6 0x1e6c00e879504f2 0x7427d40f981f2 0x2c42d3401d81f2) (w 0x2a1c358862712d6 0xd844a440b186d2 0x15c5c040f988da 0x8d41944217881e)) (q (w 0x237213cc2871776 0x7c40cd4301850e 0x1e6c060881c8337 0x1e4424888788183) (w 0xeae23984750846 0x5921dbc5b90c35 0x2f400e43f58dfe 0x10062e7848087f7))) (q (q (w 0xcaa212c0bd0f11 0x338a1a3c3470506 0x2d2c09043fb87f6 0x231221cc487093a) (w 0x12fa22bc89511c2 0x1b7c373846f1862 0x108c20683cf115a 0x103c1c483a710d6)) (q (w 0x226c125819908ae 0x186430b88790046 0x119606d831e88af 0x15fc4ca861d11c9) (w 0x11ce1e987550e1a 0xe4c35b8b3d03c9 0x1aec0fb8beb0cfe 0xdc37a86f707a6))))) (q (q (q (q (w 0x163c23984290842 0x1aec386857f0b1a 0x142443c83d30eaa 0x185c011889b0c32) (w 0xc844458849112a 0x79622b885b0466 0x2ac09f8c1b1551 0x7de0c8812306aa)) (q (w 0x118a1c9c15501e6 0x2f342e5442181fa 0x312a214c83311be 0x574079871302aa) (w 0x29f40b1839488c7 0x11ce695815c82c7 0x10542d58363118d 0x105638787170aae))) (q (q (w 0x1fac2ac861f04e5 0x22cc1b0835f1a2a 0x126e38787170dea 0xbfc1818ad11a25) (w 0x17943f544c586ca 0x1b0426283631632 0x105424d88a509ae 0x1c3c35587170e82)) (q (w 0x1e843d487b10166 0x312c0d2815b179a 0x121c60e86d107ce 0x3cc38981550e3a) (w 0xc9a20ac47302ba 0x16cc500826d104e 0x190c38e86d107f2 0x10540ae871302b6)))) (q (q (q (w 0x192c025441581e6 0x86401980750146 0x4e43158b59083a 0x136c56785cb0276) (w 0x1d0432e86ab06a6 0x2b043fd89350e1e 0x22f406288ad0c8a 0x5843ba40338222)) (q (w 0x1d64a188ee8097 0x28e0b0815f0eb5 0x322209cc28f1051 0x31ec44b413b8846) (w 0x11ce2ec88e4883b 0xd14195449b8846 0x164447b44c5823e 0xf5426344dd89b2))) (q (q (w 0x4641eb43d5823a 0xa1c1788d4c87af 0xa5c01144e7839a 0x13c62f58022852f) (w 0x17ba27ec5d50045 0x16e42f845178b72 0x143e2dc850e8a5f 0x111a152c5b90549)) (q (w 0x16e422044478b72 0x11162dc84448883 0x8a224c5b90891 0x16e4151443d887a) (w 0xa7e14f80228547 0x296a2a3c5b913e1 0x16e451345598b72 0x15be2dc8c088abb)))))) (q (q (q (q (q (w 0x1bea2c5c5b91699 0x16e453845a58b72 0x12ce2dc84b28b57 0x261a266c5b90999) (w 0x16e460645cd8b72 0x17462dc8c928b9f 0x32522eac5b91945 0x16e43ff45db8b72)) (q (w 0x178e2dc8a728bbb 0x25da2f2c5b912bd 0x16e40ed45e78b72 0xa9e2dc82a683b7) (w 0x36b22f5c5b91869 0x16e44d945ef8b72 0x17a62f480228be3 0x100a2fcc5b9173d))) (q (q (w 0x7c01144038b72 0x10c62dc8430803f 0x8a303c5b90e41 0x16e466643c98792) (w 0x185e2dc8b428c2b 0x8a22ec5b908b9 0x16e46cf446988d2 0x125624a80228c37)) (q (w 0x217a230c5b908c1 0x16e464b461d8b72 0x18a62dc87328c4b 0x1082071c0e30045) (w 0x58c01144218b72 0x58e6db86428047 0x10022dcc8df1065 0x19a421980db094a)))) (q (q (q (w 0x26fc22344018622 0x120420d871a8867 0x136c5af88ac888f 0x192e50a85fe8c93) (w 0x194613482650015 0x1f2232ac9ed15fd 0x10c545465d850e 0x1a6e0a8880e8d27)) (q (w 0x1a9e3aa85091a2d 0x1602358c85310aa 0x1d54386815119be 0x1afe0f485870d6f) (w 0x23741a285bd0c4d 0x1d0438685811b5e 0x1afc30c870f0eaa 0x7a435881e90b0e))) (q (q (w 0xc142ff45bd8b0e 0xd3c68c8661003a 0x189c33b84d706a2 0x27a444d85d91312) (w 0x1f8442185870a4a 0x1bd44598873111e 0x166430c870f0e82 0x1cd41f3837b0b7a)) (q (w 0x121c52e46bf844a 0x21cc35f88651406 0x1ac411286190e6a 0x16f4447858703d2) (w 0x134c1c084448d7f 0x24112859b0e6a 0x8241db84458086 0x176457846c3844a))))) (q (q (q (q (w 0x20c438787410b0e 0x27a2372c5bd0d7e 0x894292873506f6 0x226c57786bf0d86) (w 0x326a2dec5bd0dca 0x11ec50485ad1466 0x2b6420182490b4a 0x2428781b911fa)) (q (w 0x51a23dc225040a 0x8fc1e345a58156 0xc0441046bf9796 0xd145f34301906e) (w 0x165c2a146c39622 0x176436188ca8b2f 0x1afc2cb854b0602 0xedc2cc844508f6))) (q (q (w 0x143c57781e90b0e 0xc0611282050b7a 0x111641281511051 0x13ea23dcd0517b5) (w 0xc6c05746c3893e 0xc9c23d85170d86 0x2fe42b285ad1412 0x15540df8bad0a86)) (q (w 0x2400185bd0a1e 0x80c19a8333007e 0x166439a83810b36 0x2522057c2250602) (w 0x9342d68c250332 0x7a40b7832700f6 0xf2c2808203007e 0x2bc516859b09f6)))) (q (q (q (w 0xc2cc85bd0a1e 0x10820dfc2250602 0x6fc1848d6d01ee 0xcd419984fb0a02) (w 0x2bc5168a090b36 0xc042cc85bd0a1e 0x14f46d340f7844a 0x252412685b500f6)) (q (w 0xbc17383270332 0x3dc0a380ad0586 0xdec0578a2d1412 0x80c2cd87350b32) (w 0xfc1808333066a 0x8940f480030086 0x140201fc5bd0a1e 0x308c017807b02de))) (q (q (w 0x2be19c83330b4a 0x29c27d84210a01 0xcd435f837b015e 0x28242d68c2302f6) (w 0x143c10385970aca 0x1cd41fe85990b7a 0xfc10483330b36 0x54443c403f844a)) (w 0x3de2228830815f 0x136c33b81510f55 0x2f7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,963884132261617799),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(13,10847144907794660253719),(14,14429650968),(15,995415378846400626),(16,109412682498185),(17,75264524642111066874380402),(19,136903090692231),(20,409860005442093078),(22,596756620140142950258021163161),(25,409875399947059229),(31,130305953718387),(37,126453501706273),(39,1121499123901980838),(40,113813211979915),(41,11878727712),(45,102266863739015),(50,1532018),(56,193138595101796551330933850118),(57,136905372688591),(58,175925820325927),(63,1859771),(65,86448526675474819022266387),(80,32989040033817),(81,10201727009),(84,64383048328715367900954771),(87,74961444137014482289942570),(88,4464621031973259182112),(89,85767141728284),(92,8486484114704213336096),(96,8855256894083166822423),(99,11437373171306787553299),(104,118477903405421912725274630),(108,968367938397724810),(113,72846304054465343981478002),(114,117659959230615),(115,12618090910408166268998),(119,47521726429600686971226593662320394246),(121,10470162465),(122,377),(123,8043708259922432442410),(124,2176927492972508094490),(130,13892812833),(131,131953543487632),(133,544998784414605372),(134,15089733908563463725062),(137,6937153602761000305435512970862614),(138,1040432681274695731),(144,14362787926),(152,119857237680263),(153,58829979639837),(154,50031738748950),(156,981886980932190225),(157,522480784801194013),(168,486447589735653418),(169,157232310468630),(171,1288077326143430681),(174,10470228001),(177,125359023661201),(178,891425031574052344718489354278),(188,91819019944070),(189,7600761179290074832938),(190,98416089710726),(191,124804368777350),(192,111234457600773039487164461),(193,14362820694),(194,14905419600110310195234),(195,74962256293718157952106630),(196,99515601338502),(203,194621209362531),(205,264949393987797704905381503010),(206,2089335797133173826439968242941962),(210,119857237147681),(212,136904499765393),(213,10847144907794660253702),(214,30225580694797580841009170),(217,1121499123834757255),(222,74962256293718160435232903),(224,1035923583082487942),(225,1035927981128999046),(229,7302553858654636807934968194465862),(231,3568508561317665567577733999289327619024273418),(232,277330306866150144393750085666),(234,1035930730847658123),(235,12416573609),(237,74962256293718162583183475),(240,8597025012095827361942),(241,10469851169),(242,9150620991290315456632),(243,6789226010846232313882),(245,1974501),(250,7600743172038122463310),(251,56523960509000858683441290),(252,10994736874783114616842),(253,10994736881380184383498),(256,9150666051479267565703),(258,102266259734699),(260,102266125508746),(261,15369175073),(265,4464630029828141572125),(267,7637875372410832879761),(269,16616688732438838410733783526718652422),(270,1020099166066955370944262324253),(271,783720353138557064),(272,12685009069),(273,126454307012669),(277,136349643374625),(278,66497783078335928956305556),(286,50032745381907),(288,1085468127255675049),(289,1794162),(290,6937156039043260865830071952416786),(297,13577348635934796931113),(302,6715096760428146147345),(312,8892168412026620747834),(313,20106865615957339651762860502519447586),(315,102265050824736),(316,6369444173129812637842476311650351),(322,1612345298024603689),(326,11289668611578937106450),(327,7583784977),(328,109412029935226482185691215),(331,100617462112370),(334,1116978477213294620),(335,100617327632498),(336,136904567079064),(337,837769598330101875),(338,819754100241612915),(339,569508639911113083534869594227),(346,2250768520160596983833),(347,1080966727188471920),(359,481917599413043247),(367,297137347494756763937762803746),(370,79172421369905),(380,11437526317883373985814),(381,11806956639300933345312),(387,614054529363309102598229131288),(390,8855270421928506237040),(393,1121530462063730841),(394,9187505471138766872729),(395,9187523502580377649304),(397,136351858475160),(398,30789479956497),(403,1425454),(407,32438948806682),(408,393245),(419,11585073224685896048666),(420,19940712114008344720112716849116217378),(421,1711431637256331309),(444,126453501706319),(453,517972787127312463),(457,6899897515923695812641),(458,75264524642111064458494120),(459,12027664488512367419398),(460,12027736546106405347334),(461,827042477460455760500823244872),(464,8523413693780991590574),(465,114859759901114763456241696),(466,14020966784803711442976),(469,846825948315481241548315213846),(470,1040455773166362759),(471,65894353330339971014918343),(472,65894058065304357844549654),(475,14631256179),(478,16711868576),(479,1116994970223255607),(481,125359158321312),(483,136905372786864),(484,9187564043223428407410),(486,128103306305670),(490,1558295504352829451),(491,12766687180113188610067),(492,12175256455500821782538),(495,14698537099),(502,136905372663977),(504,102266326564903),(506,960749673774033640112840310822),(507,616564264862611900152912478359),(509,10200997911),(512,1121514517198987417),(513,8523413677836462268531),(515,1504246261309063238),(522,1277985),(524,199017712181283),(526,1117024664419123305),(530,837753097467387927),(532,1080966175620202544),(533,1396146124410241031),(534,12470512451469814947858),(535,846853145309220564801958363154),(536,75264487744115471537471603),(537,119860928594035),(539,265743168031686678),(540,103372345032980684209872918),(542,118211661160562),(543,100617461899411),(544,981902380739747955),(547,7969961796231957798938),(548,981902380672106611),(551,9187577558973267247304),(553,2434171436923296868801944423374882),(555,9150517408498885935224),(558,1103501769634365555),(559,963203791195364248659031146513),(560,75264524642111067210186867),(561,14698119201),(562,74961333749325252397432983),(563,465519862336850895076083253388),(564,9187496482082192269426),(566,32989308600346),(567,1540279456911474758),(568,1540279456911474710),(569,66528171802706),(570,1540278906820018198),(572,136904768413849),(582,125358755258513),(586,968387731620257906),(587,1121521666105204940),(588,1026940026482163865),(589,544998783407841367),(593,1630416871810228266),(596,75264524642109967430238414),(597,1657386792527667271),(601,1121523865396904051),(604,1121521664963879057),(607,1558296054712647754),(608,12765664863547799822362),(609,1558296054712582170),(610,172629432950834),(611,1558295504352788506),(612,1630365194696343594),(613,62126366777376),(614,121510196109427),(616,14698569935),(622,63779258458189),(623,136904500273312),(625,1026942225773822109),(626,262473513392659557448776220682),(627,52174531574135881641439197620817240110),(630,856757874586225719177231654945),(631,12765628834750780792858),(632,136905640812658),(633,34760565381070958293868591),(634,13355951674954057736271),(635,68915745429563624255717533),(636,113259361976353),(638,1099002567986659442),(645,194620672491619),(646,14698127505),(647,1859699),(648,1884387),(649,111834013960417611940257874),(650,1414180314800414770),(651,136355885252723),(663,134704402956403),(668,11807033199947459985440),(671,125906296438807),(675,1121523865061326963),(682,9187564043226314096814),(684,8043753311868605218931),(685,13282160193960348811304),(686,75264524642111067210317939),(687,101167352037399),(689,16175128777),(692,12618117929805699014681),(695,9187519000082476769395),(696,916150590515426508145647042576),(697,1080992019110232232),(698,113806702108714),(699,9150666051479267508390),(700,3959816224),(709,9187460451637516640371),(714,968376736571383955),(715,8892375605650314879147),(716,16108069036),(717,15906611372),(720,16174678176),(722,66497856869814173953056908),(725,75264487744112722489966707),(728,1121528812594897041),(732,1080966175620202557),(739,63779392602162),(741,4026925088),(742,75264487744095128156168307),(743,648584874647511056),(744,136354810732659),(745,981868289771388985),(746,1080930438875078768),(749,9150395803062139527283),(750,134704738500723),(753,75264487744095128089059443),(754,8855473049823051710520),(755,9150665987699942031416),(756,9187559539076192968818),(757,111834788980404120722473010),(759,981902930159935603),(760,846820507706404471567714803734),(761,104580127140965141401460814),(764,569518312461471699435135221875),(771,1117005965138223182),(777,1121523865061097589),(778,916145150349553544317935140914),(779,981904029939548275),(781,916148173106842457456457416754),(782,1666451723256750181),(785,8523229028602338467990),(786,950359589014364275),(788,8523422704279317880947),(790,432),(791,14351864145614343323654),(792,265739867953274902),(793,14499438098204019736582),(794,14647012050793696149510),(795,14315123789751604543522),(796,2312442301262406305528384630046738),(797,14942159955973048975366),(798,15089733908562725388294),(799,487304290122605574901487157182466651111458),(800,1950089428668301334),(801,14765203601),(802,3514655),(803,3547451),(804,481935193209544730),(805,13873037007704923471928),(806,837768498281513018),(807,1012669108237898796818969673760),(808,8412526042863006523531),(810,1116992773346951200),(811,3547417),(812,1825580289944514897476308764278790),(813,8892398123648451731622),(814,517946396499173398),(815,8486322008206566809616),(816,2454431560583041301546289728946210),(817,3383583),(820,1121530462063755417),(821,13208801112956559220834),(822,14499591230488700059682),(823,277331515939561726010775109666),(824,14794739135668052885538),(825,3187043),(826,3187015),(827,85769021268059),(828,10884029392041627942946),(830,3186987),(833,1026919682832433320),(834,3481903),(835,3547439),(837,2271877479334687806636249575604240),(838,1085481321865019567),(840,1121523315976298665),(841,8117414163180929843339),(842,3383607),(843,3449143),(844,3547447),(845,62266394811443822509604906),(846,3383611),(847,3416379),(849,1116992773615460380),(851,517973337956999210),(852,1035926881885814886),(854,14429716633),(856,8486430078658799058986),(857,7600900817820719300686),(858,3547457),(859,69521277926230652866912298),(860,2332724718724998253256490438705158),(861,58830449360938),(862,3318087),(864,15052993570294320398402),(865,14765711513),(867,1080944184179867760),(869,12212194965348715659298),(870,3481935),(871,3514703),(872,125358889861273),(873,64685169202251368938987686),(876,3383639),(878,3449175),(879,3514711),(881,842269349062525062),(883,3514715),(884,8855473083357954695207),(885,1116972981198831736),(886,80273610948714),(887,1288077325875019802),(890,420),(891,3449191),(892,4464630029825859649565),(894,66524144861216),(900,3416427),(901,1425487),(902,3481963),(903,413),(904,282270278373146871828672757766),(905,15369207841),(906,995408230074368139),(909,50583642456090),(910,1769505),(911,11745444009),(913,3416435),(914,3449203),(915,118761684885527),(917,544997681010171936),(919,7896138818633998917771),(922,15906472108),(923,125359158419656),(924,130872677099352133174820886),(926,119860392173706),(927,48384350666807),(929,1310813),(930,113813212414112),(931,64986515114354248252702858),(932,102816082665617),(934,571983612963129055019895357466),(935,3221487645),(936,122408203798455938494070850),(937,66528171720760),(938,424),(940,175934275977248),(953,10537271329),(982,359),(992,1288061931168702486),(994,819735405792378934),(996,30790016974870),(999,927821796849270862),(1000,12765628834200420999227),(1001,963869287847886934),(1003,544983387359035417),(1005,125903880405126),(1007,3948067152569081397327),(1015,1117025214175764680),(1017,544999334170427496),(1019,1121528813870399686),(1020,104576326629737570555781146),(1021,416),(1022,968376736504135827),(1024,136904768463029),(1025,172627285393437),(1028,118210788794518),(1032,856720401243530424248489656346),(1070,7261716725888061932480330596040783),(1107,196819561537603),(1108,196819561537571),(1109,2629919),(1110,428),(1111,1396163716999209010),(1112,1288079525166710806),(1113,3449209),(1115,13872496542763753201752),(1116,4464634531228745654297),(1117,571996609764109550677930729494),(1118,2147696662),(1120,594245071879327059109264850984),(1121,3481959),(1122,517972787932479526),(1123,66527433523256),(1124,544999334170386520),(1127,74962256293719262832951494),(1128,62129588469840),(1130,3547423),(1131,11142297321521979711530),(1132,1441214006924009504),(1133,1504253408134668358),(1134,3959832618),(1136,1695815),(1137,11806898094157930905656),(1138,63779392733266),(1139,282280554095039643588122443794),(1140,1396182408629731366),(1141,32438814507037),(1142,131952805019697),(1143,175925820325936),(1145,1711434386102509621),(1146,109962371203209),(1148,132502896615594),(1149,2629947),(1150,1044962122311065775),(1151,188022327369750),(1152,66528171753532),(1153,32989308665882),(1154,14020070494803673833564),(1155,707150362641645626),(1156,508965587066945553),(1157,96218407903275),(1159,62129588420650),(1160,1040451924875927757),(1161,4464630028177397710880),(1162,4243016880121228558358),(1163,30239791300633),(1164,1292580927314640918),(1165,3247018808627060539418),(1166,481935743770918971),(1167,3209985700644520198170),(1168,136905574121529),(1169,96768768712843),(1170,145657469730896578290034604044681839067154),(1172,3416445),(1173,1121496924475826326),(1174,14315123807345938333762),(1175,986407080079843475),(1176,102816149790859),(1177,127005875372207),(1178,3416411),(1179,27808651550416138681237526),(1180,15503909071),(1181,14430101705),(1182,15201202550773226143769),(1183,1540294300318351379),(1184,8486488680436113793171),(1185,401447),(1186,481918149437308975),(1187,517972787932512298),(1188,26391433527334),(1189,13893214347),(1190,127005875364010),(1192,50031738871840),(1195,10469851197),(1196,62126433886240),(1197,517946946456313882),(1198,13208413754460270542886),(1200,972895731307700371),(1201,1035930179346415643),(1202,16711983288),(1203,842274297670213779),(1204,14351864159359312551942),(1205,3481969),(1206,544997684231733304),(1207,11585672273262237646895),(1208,11745411121),(1209,14430101639),(1212,103371201177185291808202822),(1213,8486484158686758821927),(1214,1693481567760883828),(1215,48384350666774),(1216,63779258589276),(1217,846820508149126327687409426454),(1218,10552519497145680920598),(1220,66528171884636),(1221,2170465435547780508135207559380998),(1222,3088755),(1223,136346555850807),(1224,828762947891413043),(1225,1666398390298755122),(1227,102266326794378),(1228,136349642858551),(1229,265743167159246874),(1230,1116994973847191595),(1231,708171223601909577270332014624),(1232,1711434386572542012),(1233,14698537165),(1234,13208332681418425950255),(1235,1288061930967343126),(1236,1441218404903419936),(1237,8486470650642897944723),(1238,188030850195478),(1239,2213861520664204410902),(1240,11585073225236054728730),(1244,1711429987989159996),(1245,11806997156854105505824),(1246,118211393167510),(1248,1026938926433665174),(1249,1657386792460615727),(1250,1026942225639629000),(1251,16174932128),(1252,72846267115957694573904048),(1253,11812552750),(1257,136904500256972),(1259,1026942225236975816),(1262,463919145969901590),(1263,1121528813065019599),(1265,13892804747),(1267,16175136975),(1268,9187514501980407578824),(1269,1117010369224900760),(1270,136351656902713),(1271,8486326530506415587462),(1273,8560329705974532849870),(1275,119310837670039),(1276,136905372786895),(1277,118211594494102),(1278,132506654728361),(1279,1288077324331466777),(1280,125358218354833),(1283,14295474321),(1284,130304208887976),(1285,1292566082363932698),(1286,10551947485560401297437),(1287,136903627784342),(1288,175925618802717),(1289,1630365194696540234),(1290,16174678121),(1291,113650834045416353091026969),(1292,9187564041576577097928),(1293,3394610782210772647958),(1294,4026990624),(1295,891425033308082321392344514600),(1296,1040449725517127830),(1297,1441182120080048145),(1298,96768433111086),(1300,127005875372078),(1301,7453250304037310570635),(1302,1085494518957400233),(1303,127005874331694),(1304,11806956639300933353504),(1307,100616656593031),(1308,13490135185),(1309,2271877487495047783011337424404514),(1310,968375087236817043),(1311,9187523502031762817175),(1312,1558304301049831453),(1313,113259898847265),(1314,13893189703),(1317,30239925518358),(1318,136904768421977),(1319,9187564043223428407462),(1320,117657945956491),(1322,75264635363109006095343816),(1323,16711909591),(1324,8486331036855090659496),(1328,175925820325917),(1329,13208413754460270772294),(1330,116010826260627),(1332,7969822186296669536289),(1333,8560329705974331457736),(1334,1040455772629491847),(1335,1121530463808970968),(1339,208923651702844),(1340,8523382168583599734931),(1341,14832754893),(1342,136905372786861),(1344,13892149319),(1348,16175136972),(1350,1040450275608510671),(1351,136905372827879),(1352,15302107289),(1353,14497259677),(1354,11812593707),(1356,1842027227269890082),(1357,175925820325920),(1358,1121528813870416093),(1359,175925820260384),(1360,8855405529915917942896),(1362,16617114724944771795730637837180223498),(1364,8117409665079062012051),(1365,1040432681274515591),(1366,14765236369),(1368,321),(1369,1950106471165780006),(1371,2292159900726768337505963001610274),(1372,113260167282749),(1373,13825294383),(1377,11878760480),(1378,481917599077490714),(1379,1026941675011047577),(1380,1288077323928805393),(1381,1441214006319906845),(1382,8194979881215310306588647251050566),(1383,190221619183645),(1385,176479401771068),(1386,6899911046515867697290),(1388,1040455772025577647),(1389,108203104088588605979287631),(1391,1085494518957547718),(1392,511804786775567017320404041085301027045410),(1393,132506990485703),(1394,972895730301067417),(1395,1612416766616059942),(1396,13892903047),(1397,127558852821063),(1398,13355929156955920785479),(1401,118207567044679),(1402,1630361895557636173),(1403,517964540790104090),(1404,127008761258150),(1406,927827290380279867),(1407,3758489632),(1408,108202661326189092844003375),(1410,12765664862997775466522),(1411,247605539200129040543652315146),(1412,1116958686003912803),(1413,11811536939),(1414,1657386792527921199),(1416,1116994974383554617),(1417,1044962122311327951),(1418,1121515068766748853),(1419,9187564044322335940742),(1420,15089945614031377539106),(1421,1612416773595652194),(1423,1693419988063158360),(1424,277330306866150144393750110242),(1425,52174511276858908223245567086349860904),(1427,810742502202146895),(1429,16175136971),(1430,15906496717),(1432,10551947485560669921312),(1433,931039112868096016611281748041),(1434,16174932169),(1435,1338782651207984607975840436797446),(1436,9187564043226314367183),(1439,1040455772629557383),(1440,15503843463),(1442,75264155684704447117074579),(1443,1040449725315375251),(1444,8855274888140710928435),(1445,12618090910408166268950),(1449,113261911916591),(1450,15089733922307694616582),(1451,175929981050912),(1453,14315123789751940145186),(1454,2213875027614258954266),(1456,14942272563556993163270),(1457,125359158263965),(1458,125358822719645),(1459,1441184319908610073),(1460,14905419600110645796898),(1461,9150404814659709632569),(1462,100066027610166),(1463,1666398390298886226),(1464,113261912653878),(1465,132502896590993),(1466,1035927981598785670),(1467,247611886577249404253492232224),(1468,1085480771773636655),(1469,1040455770481967273),(1470,125354862911633),(1471,1540279456911474743),(1473,5050914270840438401461761145094198),(1474,1040428282691272873),(1475,11745443879),(1478,119311441748175),(1479,972895730300936330),(1480,75264524642109967228846280),(1481,103367400792108542871592982),(1483,16711983319),(1484,968382784086392978),(1485,98416425255046),(1488,12415533088),(1489,3367548648892260790728930442054176270729756678),(1491,1040432681274695830),(1492,96217066455174),(1493,371),(1494,8523413684433464967302),(1495,1040455773166624934),(1497,1445703312900284454),(1498,15369437304),(1499,222853085791537283609668050962),(1500,1396182410777255974),(1501,11437499272096421175334),(1503,29922832695026112912244742),(1504,1630414677014831202),(1505,14351864157160289263626),(1507,1693419988063158328),(1508,131951059927087),(1509,1121528813870399654),(1510,131951865233441),(1511,1540297598853333017),(1512,1121517817747382456),(1513,32989040082969),(1514,131951059927119),(1515,131955220938864),(1516,102264245706810),(1517,13825605679),(1518,47832447057946),(1519,157236001456153),(1520,1932092074401251350),(1521,927843788289327131),(1522,1080966175620202523),(1524,113260167282721),(1525,163425616307353245215308726278),(1527,62126165450784),(1528,8412526042313250930856),(1529,56826413423925238221193362),(1530,981884784526180375),(1531,136351858450599),(1532,8523413693231168536710),(1533,101716571013289),(1534,127008760193063),(1535,65894427117316265315844242),(1536,62129588371516),(1537,12415631392),(1538,1558308699096408093),(1541,10133700634),(1544,56826413423925238221193367),(1545,1035927977571672118),(1546,102816082608283),(1547,127005338452103),(1548,851283146326794409),(1550,136349911810081),(1551,1080983769819512859),(1552,24294293571),(1553,127005405601927),(1555,9187577558973266985127),(1556,6789226075725338370219),(1557,13577348635934797389872),(1558,13577348635934797389871),(1559,1121528814205984944),(1561,604180330333784201347477020825),(1564,131957033476281),(1565,34760011924705551143452694),(1566,9150422813659485626426),(1567,9150670554526656102568),(1568,131953543487662),(1570,8597218685024632193230),(1571,1116994972370288697),(1572,63779258589244),(1574,981897980947316763),(1575,1080977165501472815),(1576,9150670554525783679148),(1577,15637799081),(1578,1049465171377512582),(1579,119860660609162),(1580,136905372328105),(1582,75263565195218960382132368),(1583,132506721837201),(1584,13208386729564038815782),(1585,128106460790951),(1586,9150670554525783654568),(1587,8412539555311223431340),(1588,13208337187767973437478),(1589,11812593703),(1590,69521204589668203077222534),(1591,981897980947062816),(1592,69521278372141447976665222),(1593,75264635363083714307678358),(1594,1121530463808970936),(1595,1121523862846480534),(1598,8892357563211104788655),(1599,1080962878159519856),(1601,13355924648408021327914),(1602,132503701938349),(1603,981870491076845706),(1604,63777781989405),(1605,6936818040514165268627),(1606,968375087236792473),(1608,1026942225639727261),(1613,74962256293718160435437736),(1614,8412557571359201657000),(1615,1026919682631073959),(1619,247606446115881703097323814922),(1621,1116992770998689846),(1624,13872496542763753201720),(1626,1711429987989159965),(1628,68915671629080378624761991),(1631,1117024661197946937),(1633,6936818046012461760659),(1634,132503433502889),(1635,968375087236792467),(1636,1040432681274720431),(1637,13892935819),(1639,1441218405171912736),(1640,11437499272096421175318),(1641,13651694059682874056754),(1642,96723216136065094663987232),(1643,98967590600810),(1644,1026919682631098536),(1645,927840490828922958),(1646,119857236893723),(1648,64987511238522682488291475),(1650,837769589873303595),(1651,12483526717),(1652,963872585039691799),(1653,117659959230487),(1654,9150620988537844391975),(1656,136349106503727),(1658,1396163716999208998),(1659,2957639),(1660,96723216235194864068059168),(1661,175925887426585),(1662,1819518574713471015),(1663,16711983320),(1664,8855220876284485836940),(1665,126454038577185),(1667,130303739035793),(1668,56825417187140971892138077),(1670,2434178864865948503441732438204450),(1671,6863017558368784269427),(1678,136905372278929),(1679,136905573728409),(1680,14496825437),(1681,14362001441),(1683,68916815309192502525001883),(1684,16711418009),(1686,8855473096552094556231),(1687,96768768688167),(1691,1035927976699158551),(1693,1116992772810154000),(1694,1121521666373189789),(1695,136905372541104),(1696,1612416770911297606),(1697,828762946549137542),(1698,960756330244685100811729256480),(1699,136904499789981),(1700,1823994136123162642),(1701,7870322672225898957079418149060642),(1702,52174349017582079009859655311515041832),(1703,1802329),(1704,343),(1705,127005875363883),(1706,131951865233469),(1707,1080983767806246939),(1708,517963990832963606),(1709,111829881547431942942285874),(1710,136905573720217),(1712,886401642377635721902182555727),(1713,103916131229862),(1714,136904768684089),(1715,113262180384815),(1716,119859250954267),(1717,927784408151613483),(1718,1121528813870055577),(1719,15201202550773159034905),(1720,1121528813870317752),(1721,981902378725490711),(1722,481918149437284378),(1723,12027736552154121953286),(1724,981886985562406939),(1725,981868287690743863),(1727,100065222246433),(1728,13208332681419566997542),(1729,2028404384168011874736454016098322),(1730,131955220652110),(1731,1117005969499996217),(1732,119856431841313),(1734,1026919682966642856),(1735,108203104088588605979025455),(1736,131955220676655),(1737,931005871798895159290219675704),(1738,1080966172666880043),(1739,837755302261776400),(1740,981883686357368922),(1742,708163969013839111175342243872),(1746,1121528812863561843),(1748,1802273),(1749,1040450275608486038),(1751,1035930176594927674),(1752,91277847448039477437923375),(1754,136353267449976),(1758,1040455771018895529),(1759,131951059927073),(1760,981886983817895994),(1761,1558295504352788539),(1762,1080949682677350433),(1764,1288147151373549594),(1765,842273747645841542),(1766,1666398390298886194),(1767,8486466127797655748697),(1769,9664544847),(1770,940900323176949429703350386746),(1771,1360149213027319846),(1777,56825306493165181198278796),(1779,8117553796213210980506),(1780,203417369329699),(1781,109412029908202684592807978),(1782,9187505489833484738763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c35a841506cd 0x1a4c673817b0c56 0x2824160859b0586 0x894104820503ae) (w 0x161c0f4803f00ca 0xd3466e846c82f7 0x1a4c0bd88290f5e 0x75c50482c10586)) (q (w 0x8242cd820503d2 0xfc0328243044a 0x319414b8c2882f7 0x149466280e31412) (w 0x8942cc8065040a 0x75e1268c50837f 0x60a103c82911de 0x1d4424380b50906))) (q (q (w 0x318c378860305b2 0x196c0cb854b0332 0x141c10385290b2e 0x1cc434c870d0b02) (w 0x1c3c31687550d56 0x20f443688731026 0x166410281e90b0e 0x90c112873507ce)) (q (w 0xfc0bd81bf00ca 0xa5e34d881a840f 0x9f405a8bff09f9 0x121c14b82d505b2) (w 0x17fc30186990bae 0x14ec00482430c5a 0x16b4124819918c6 0x8140f485870a96)))) (q (q (q (w 0xe0403282090b32 0x5ec0df82250e6a 0x5ee3988207007e 0x93407bc8ef01ed) (w 0x161c355817b0b6a 0x1664032824303d2 0x5ee387803f044a 0x18b435a81d701ed)) (q (w 0x8140f4858702f6 0x19412182250b32 0xbdc14b417b807e 0xbbc0df81e90b0e) (w 0x204a0ebc03f02f6 0xbbc0df81d705ee 0x5ee01f824302f6 0x5ec42d80af1135))) (q (q (w 0xfc12181e90b0e 0xf242888468815f 0xbbc55880f682f7 0x13c41e38c75049a) (w 0x2bc1028c591412 0x19412182250b32 0x6fe2c381e9007e 0x9342d6892101ed)) (q (w 0x70c31682490d6a 0xc0f48587037e 0x28240bd84f10412 0x2bc032820518b2) (w 0xfc12182250b32 0x89459687348007 0x1534630403f8006 0x16a416f85a6815f))))) (q (q (q (q (w 0x20bc6c7880a81ef 0xbd432e41bf9062 0x27b20ebc79b103a 0x121c3a98205893e) (w 0x1aea103c49d1042 0x12c4675422583d2 0x18644d3880a852f 0x19143d284b10f0e)) (q (w 0x22b436f8b4b1026 0xa5c1038121090e 0x16dc40e4207840e 0x189c126859f0b0e) (w 0x17f42a583530662 0x1d0410388211956 0x121c3d2870f0e62 0x81c40b8a90840f))) (q (q (w 0x121c2fa875313da 0x4246f3880e85bf 0x12e43b28ac900c6 0x2d2c23888130836) (w 0x1e1c45686450dbe 0x12c40908ceb09d2 0x208424e89d3095a 0x81c243881705be)) (q (w 0xb7e5588364840f 0x2df2180c15b0f49 0x1412180c301102e 0x15c563413d827a) (w 0x35fa184c02b16c6 0x4f408043018602 0x1e1a080c0570da2 0x73a09ec30102be)))) (q (q (q (w 0x12444ff811d13da 0x1f0c40a80e9017e 0xc06410813d101a 0x204a1a6c16b0a05) (w 0xc043c343cb8486 0x191438786530d56 0x13844098121115a 0x2df42468d470a02)) (q (w 0x2872180c81702d6 0x202c09e83fd868a 0x18c206880e8843 0x48449d83e0888b) (w 0x204c1e784bf0846 0x1d9445686e7088a 0x13545b184e909c2 0xc04103881709f6))) (q (q (w 0xf2e08f83ca87c3 0x1d941e5825d1035 0x202c1f0813d0602 0xf2e24f84fe8603) (w 0xc0618083e100c9 0x18fa222cae315bd 0x6c16a447b84a2 0xd8413c401b85ae)) (q (w 0x107c22a88e486c3 0x116622c8440883f 0x29aa15dc2bb0545 0x22e21bfc37f0a46) (w 0x116c22044ad8bb2 0xdfe290837e88b7 0x35c453782c50729 0xd9a162c26b04ce)))))) (q (q (q (q (q (w 0x2f8445644bf85ee 0x13c61c0851689d3 0x369229dc3d310f1 0x1302254cb910952) (w 0x356443744c189b6 0x165e2c486a68acb 0x16da2ccc2ef05bd 0x14962928523049a)) (q (w 0x20b22cdc257110a 0x1b644588b4b00ca 0x159403245a98cc6 0x1aac1b38345105a) (w 0x1f4c0af80bf0b52 0x2e5c3ca848705de 0x149c6ae8cff12ca 0x6540c9818f10de))) (q (q (w 0x2204284849a8acb 0x223443780650b53 0x64c3e986a90aca 0x1aa22d6c18f032a) (w 0x6540c987d30b52 0x5a411645a9831e 0x1c6c04d87b309aa 0x106c2218093159e)) (q (w 0x9f45ef84fd0f2a 0x240c2d489350c8a 0xd1408f87fb115a 0x14843e985ad105a) (w 0x223443783850a4e 0x6540c781930aca 0x23cc330866a8b53 0x136426b83cf10a2)))) (q (q (q (w 0x1f440f7857d0af6 0x106c440871b098e 0x24d4494827d09fa 0x1fec481846d0dee) (w 0x1f6429385210dea 0xbb22bdc11f107e 0x2bc0cc8d0f08ca 0x1bdc0f588851102)) (q (w 0x15ec481827d0dea 0x63c1a286a9111a 0x20b408f8193032a 0x11962d4856510de) (w 0x127c30183050f29 0x298c1c48559090e 0xe142a688810a12 0x22cc2d48565111a))) (q (q (w 0x119403286f50dee 0x6540c781930d52 0x57c35687948af7 0x127c016457d82aa) (w 0xdac17783050f2a 0x15ec44285250afa 0x16a4232862d0d6a 0x82016c565111a)) (q (w 0x9d4680807b02da 0xf92010c193031e 0x3c01080418082 0x21442a08061081a) (w 0x23f419381eb00de 0x148c1c18521005a 0x860c98195031e 0x33d4177860f16d5))))) (q (q (q (q (w 0x1bd439f8697090e 0x6540c785230a4e 0x2c4c3e988170326 0x840c98195031e) (w 0x148429185430332 0x127c69084ee805b 0xb6429f814f02da 0x1bd43fd8697126a)) (q (w 0x64c593886f1102 0x2dac40b818f032a 0xb4428837f172e 0x6640c98195031e) (w 0x148429180210a86 0xb6291852115d6 0xb6405a88090a7d 0x6540c78b9716d6))) (q (q (w 0x2daa13ac8170326 0x63c0ca82ef12ca 0x12c467f437f8326 0x1a6431642a18542) (w 0xb6016887c8707 0x205c292857d0df9 0xb2232c2a1111a 0x1bdc232888512ba)) (q (w 0x218413a83890dea 0x22341bf838319ea 0x9d601088170542 0x1aa429685d10bfd) (w 0x108c23a83890a8a 0x64c0c78521032a 0x22cc0cc888d0a46 0x121c53443838dba)))) (q (q (q (w 0x2dfc0498b310f2a 0x110c04c882d179e 0xe0c27e80650836 0xe1429385210dba) (w 0x1f4c066888d10de 0x9f40c781950326 0x235434c82d70dea 0xdfc3e9862d019a)) (q (w 0x6540c783190326 0x9d401088170542 0x19403a882c8633 0x1c3c355827506fe) (w 0x32c401640758042 0x63c1bf80750bb6 0x1bd44598193032a 0x119444282a1111a))) (q (q (w 0x20b2010c0210632 0xbbc0f3402d87fa 0xb341bf802c80eb 0x82016c0210c32) (w 0x2bc44042758c32 0x343c4428199176a 0x172c17786f70a4a 0x23f43548a1d0dea)) (q (w 0xb440b85230a42 0x6540c9882d068a 0x172a016c275031e 0xd1401683270b36) (w 0x841218275105a 0x198424385fc805b 0x2bd420f828309fe 0x26841a585c509aa))))))) (q (q (q (q (q (q (w 0x82c23c888d0bb6 0x22044168509068a 0x1f6429186190486 0xb40aa8021107e) (w 0x1c2437a87251166 0x64c3e987fb1252 0x140a13ac18f032a 0xb40aa8753090e)) (q (w 0xdfc150888d0486 0x33d213ac02104ea 0xdfc2a182a18332 0x9d443e88fd102e) (w 0x63c29185210fa6 0x1bd434b8193032a 0x13841e5879484eb 0x55413a871302be))) (q (q (w 0x20b213ac021005a 0xdfc16f83450c32 0x9d4193859b0042 0xa9c17788ee85bf) (w 0x65430c8243105a 0x1c4c01642a7831e 0x1c3c35582a68633 0xb7c13a83270b36)) (q (w 0x35c0de42a78042 0x6f629184790a42 0x8b419e859912cd 0x1f6c09280a50286) (w 0x5540af8795037a 0x654193859b005a 0x8416f831909c2 0x6f613a82a703d6)))) (q (q (q (w 0xcf41ac810b00c9 0x584007804d028a 0x82c4408479111a 0xb40aa85230252) (w 0x13840ca8193031e 0x22140de80210632 0x343a007c2df03d6 0x1864224402185de)) (q (w 0x106c274402d80ca 0x2d401681830712 0xb6207847d0132 0x11fa04ccbe51179) (w 0x3c2464129805a 0x63e0078386828b 0x27020c9c00f0931 0x3c4674195801e))) (q (q (w 0x7ae0078a54837b 0x1b42105c00f13a5 0x3c54e4275801e 0x36007800c854f) (w 0x1572005c00f0015 0x3c24b42df801e 0xd2e00784e28633 0x27121acc00f16c9)) (q (w 0x3c4eb437f801e 0xe160078bf08707 0x32e21c3c00f1939 0x3c5be43cb801e) (w 0x11260078d3c8887 0x349a232c00f1a8d 0x3c66c447d801e 0x125e0078dec891b))))) (q (q (q (q (w 0x324224cc00f0e6d 0x3c5b144e3801e 0xc56007831489fb 0x13da290c00f0d05) (w 0x3c54844f7801e 0x14960078a008a47 0x27a2293c00f1b19 0x3c0d4453f801e)) (q (w 0x12e600784b88353 0x327a2a2c00f18cd 0x3c50c455d801e 0x15ee0078c7c8acb) (w 0x11821e1c00f0785 0x3c1ca4461801e 0x137e00784de872b 0x18a20b1c00f02c5))) (q (q (w 0x3c071457d801e 0x8e007802281c7 0xc222ccc00f0ca1 0x3c0804309801e) (w 0x3e00782c48203 0x343209fc0ad027d 0x300450e85cb08aa 0x22ac3e042c59892)) (q (w 0x11560ad80cd14c2 0x64418583cb009d 0xdc41b98b6e8797 0xdc41b984728b37) (w 0xdbc54a86ba88e7 0xb46d545a986e6 0x2a3c42445ad951a 0x308403b85870dfa)))) (q (q (q (w 0x1fec3678709080e 0x1da41b7836d115a 0x1c2c2d4824d04da 0x33ec3c540779072) (w 0x1ea42e185230c42 0x1b6c26d86b50e46 0x33447f89370dc2 0xdc41b9836f06da)) (q (w 0x16a630c883d00ca 0xbdc2cd898d0c05 0x2ce4243854b1092 0x16a441d85ad1626) (w 0x166e032850f00ee 0x33ec5ef8325115d 0x148c3d4432585ea 0x1156192878b08aa))) (q (q (w 0xbbc17b8d6d1091 0x1a64192878b08aa 0x23fc37086b511aa 0xc962cd8823019a) (w 0x1dc19289391075 0xd2c092814280ef 0x2a6c2738a9e864b 0x1dc421434b868a)) (q (w 0xdc41b78dc280ef 0xdc41b684e888ab 0x68c3d6853689cf 0x7a45c385368b37) (w 0xdb437a86bb0dee 0x2104421837306de 0x166c3fa45a980ee 0xdb403b88410b52)))))) (q (q (q (q (q (w 0x1c34509407786e6 0x3ac3c5459b8eaa 0x16a624e85ac81d7 0x115645686e708a9) (w 0x17222dec59b1085 0xdbc2de45d19756 0x1de03b884506e6 0x208c12184551079)) (q (w 0xdcc2e8445580ca 0x28722dec45506e2 0x25c41b545d186a6 0xd343b445db8d6a) (w 0x121c2e8831d0f52 0xdc445686df08de 0x35743c5431d86da 0xc742fd80ed1092))) (q (q (w 0x239436f85d708de 0xdcc1b684e7115a 0x1dc406845506e2 0x231c1578b2081db) (w 0x16f44728aff17de 0x127c424878b060a 0x20ec2d68487093a 0xdcc037883901da)) (q (w 0x11541ba83710f96 0xef442440ed8a52 0x3b40aa845508e6 0xd362398454863b) (w 0x175c2378d5d01d5 0x22b447284e70dbe 0xdcc1b6834d1092 0x3b403b880d06e2)))) (q (q (q (w 0x11543fa831d1076 0x16bc2c38c2081d7 0x212424e860881db 0x152c076884514c6) (w 0x1c242eb86f7114e 0xdb43fd88e50dea 0x210422a837106e6 0x182442440ed81d6)) (q (w 0x229c24385f70a96 0x1b7c2eb86f708de 0xdb445688e50dea 0x210422a837106e6) (w 0x3ae076883b01d6 0x2112076c34d1091 0x210c2878bcb0b36 0x6e422a837306de))) (q (q (w 0x3b403b880d01d6 0x2d424e89ac81d7 0x6642a582ed0c12 0x175c37b8537114e) (w 0x239437a86df04fa 0x3ac42088ad0b7a 0x11541b8837306da 0x1de03b880d01da)) (q (w 0x3ae1e581b30919 0xd9a076c477075d 0x212a0d9c1531156 0x2bfa18ec78d17be) (w 0x20ca1a6c26102c2 0x89c13d436d856e 0x1f3c5d4870a844f 0x5740a280a286df))))) (q (q (q (q (w 0x2a621a80a886e3 0x29e20a9ca0b02a5 0x333c419437381ba 0x33e21bac81d113e) (w 0x18da1d7c70f0d56 0xb6416a8bc3055a 0x93c128823900ce 0x1bd41d786fd0d2e)) (q (w 0x227c40e87e51106 0xcea1e5c077197e 0x170c13e84bd044a 0x1fec39181090b8a) (w 0x484252879a844b 0xbbc16c8cf5017a 0x14cc2a5860b0c12 0x1bd437b8697103a))) (q (q (w 0x1cfc24e812088ab 0x152c2968609090e 0x3346ac446f903a 0x121c24e847390ce) (w 0x103c6968866897b 0x12f4227837d0ab2 0x115423785310712 0x207425b85d9113e)) (q (w 0x1bdc44888970a12 0xd9222ac5d70dea 0x163430f88c1038e 0x14242ef8aed0b1e) (w 0x23942e48857055e 0x11fc241841b005a 0xf141778c610a62 0x182430683b50a96)))) (q (q (q (w 0x224444b8509089e 0x1bdc3fd87230e12 0xb631686b50dea 0x1f72157c5531665) (w 0xd960b881771b02 0x22b203ac0751439 0x1dc55243b58c8a 0x11be2218dbe889f)) (q (w 0x11fe2d684a503b5 0x29840e68b671249 0x18b435a85b90852 0x1ee441988830fca) (w 0x16e450e44bd80ee 0x10a411b846c89cf 0x27ba296c5b91066 0x7346c145538466))) (q (q (w 0x139c2148283041e 0x1f9445e890308da 0x2f342dc88331106 0x204121842980ee) (w 0x496092812d0212 0x37140ac81630ef1 0x73459144e78f72 0x1ad4323836906ce)) (q (w 0x26627380988b37 0x378a2adc7050ab5 0x2f94481405780ae 0x8b22d7c8330b72) (w 0xa54048816709c2 0x9f42d78bd5024a 0x18c43dc429590ae 0x18c20b3c15502ce)))))))) (q (q (q (q (q (q (q (w 0xc942dcc7b909ce 0x9f40b380ff0056 0x140048b9b0122 0x20cc5eb80cd0057) (w 0xa8c15c82bb103a 0x59e43382950486 0x90c41980c103ad 0x265a060c16710ce)) (q (w 0x268444f8c7305ba 0xd1400280091736 0x300c63942959066 0x13ec28084b502aa) (w 0x134c1f1837b0702 0x1d041a2829509aa 0x245cd81250e1e 0x90c419809d000a))) (q (q (w 0x215c38580c102ce 0xc9c5c18c9a8183 0x143c20188dd1b2a 0xb344a0892f0a52) (w 0x2e6c419827d0486 0x179a0b3c0050012 0x121c5078295997e 0x3040b382430902)) (q (w 0x27400280091736 0x27ec0f585ea8183 0x1fec391827d14f2 0x245cd809d0182) (w 0x18ea060c243000a 0x22bc16d8cfd034e 0x265a0b3c077019a 0x1e6a192c0090372)))) (q (q (q (w 0xc4450e837b82be 0x1c8c2f58c7305de 0xc9c12183250ff6 0x20cc44b8345128a) (w 0x140048b9b04fa 0x245c015879a87c7 0x91c0cc824d04f6 0x64415c8209132e)) (q (w 0xaec15180cd031a 0x251419383e3103a 0x2413e8243068a 0x30443388971066) (w 0x3065f284288057 0x6b603b81ad1291 0xa0c44187e50102 0x2a6a104c24311ba))) (q (q (w 0x34c177879b02be 0x8240cc82ed05ce 0x365441988dd04fa 0x82638786ab064e) (w 0x20cc44187e50335 0x82440e828700ee 0x20cc44b8243064e 0x1a5c1f882da8413)) (q (w 0xa1c10480090d42 0xaee05a82431066 0x25a437a86970855 0x1f9417982f10c6e) (w 0x197403b88331106 0x20cc44b81ef050e 0x2d415d832b0652 0x20cc1a28243050e))))) (q (q (q (q (w 0x2f40af89148577 0xac15f82a285db 0xbd417642a38486 0xaec04f80a50f36) (w 0xb3415188330486 0x225a151c12509a2 0xbb65f282bb897a 0xf8e19781e916e9)) (q (w 0x11fc43380cd0c61 0xa1c166850f07c6 0xbb43cd87b91066 0x1415184e717ca) (w 0xa8e10482430102 0x90c176c0810181 0x91c5e0841087c7 0x9240cc88c50712))) (q (q (w 0x14241a285cb049a 0x1c3444b88911066 0xa8c40e83250eaa 0xdea104c2430412) (w 0xf8c10482a388de 0x177454942098c32 0xac15f85af0a5e 0xae121861904fa)) (q (w 0x1714192c509112d 0xdee44887fb0e46 0x141c2ed87290b89 0x6e46648bf905de) (w 0x57c037832706f6 0x2b321bdc8570f36 0x1b42e083e38c76 0x123c24888c30236)))) (q (q (q (w 0x27743aa88bd09d2 0x220c3f288911a5a 0xfc603b80bf10ae 0x10a60dc850f17f1) (w 0x46c03685bb07c5 0xdec24784911186 0x27743aa88bd09d2 0x144488d2d07e2)) (q (w 0x215c44187e50102 0x90c30c88330412 0x57c43380bf0056 0xc9c21480770f36) (w 0x82442b800500de 0xb04532437b8486 0x138404f8143045a 0x20406080a502d2))) (q (q (w 0xac30c8243024a 0xc24080422d81a6 0x8b6116837a8203 0x5a4160c4e10a01) (w 0xc2630c88330b72 0x1f5c1bdc465113d 0x2f521f1c81d050e 0x26442b83e302d6)) (q (w 0xa1c06683090f36 0x20cc104822d103a 0x26643382430c32 0x29417783711535) (w 0x2a84060809f198e 0xac09280810012 0x1c3c35580990876 0x82630c88330486)))))) (q (q (q (q (q (w 0x20743cd80bd03ad 0x338405280c083af 0x494040820903ae 0xac12186191066) (w 0xd82015c0990876 0x12bc27e409986c6 0x57c19e8bd28183 0x75e24f8480824b)) (q (w 0x82643380d5087a 0x6ca060c0c10a01 0x219c1a28305017e 0x140422484e3113e) (w 0x19460f883302be 0x8b63cd85030056 0x30611680c10a05 0x215c05f849510cd))) (q (q (w 0x307c1a280630366 0x55401580651066 0x5ac3bc81690f36 0x282116c2ef0182) (w 0xc264198c1f068a 0xac116881d00ca 0x8b606081690f36 0xac60f8c0b05d1)) (q (w 0xa7c11680c102aa 0xad4050422d80ca 0xbd40328833183e 0x5a43cd822d103a) (w 0x28601580c102aa 0x307c060c34500e9 0xdea116c02b1066 0x35643bc849102d6)))) (q (q (q (w 0x34c3cd887500c2 0x8b415b8327016a 0x50214fc0a10056 0x294080809f08b6) (w 0x119444f8bcf0f36 0x18436f877902d6 0x11ac211829f115a 0xa6c15b832710ea)) (q (w 0x284015822d0246 0xc341ab81428203 0x29609180a502d2 0x5065548465063d) (w 0x2940a0816b1791 0x27bc2ca81b50afa 0x4044338aa10ffa 0x8b414d82b7064e))) (q (q (w 0xa8c0508009000a 0x121c24f8472814b 0x29440e802b10ea 0x4060b485030142) (w 0x50628184e30a01 0x20742568449113d 0x108c080879b014a 0x21d4050814110ce)) (q (w 0x8920a0c5010056 0x115428488bd024a 0x18c42b85ad1122 0xac43a8309112e) (w 0x127414a4125903a 0x5ac3bc8125090e 0xfec0a081550f36 0x284052881d0202))))) (q (q (q (q (w 0x235432b81ce824b 0x2d2c370805d0d6a 0xf4461d414380ee 0x18bc1c4892d09b2) (w 0x215c44b805f081e 0x2045648063023a 0xac43a88830fca 0x123c24583b500ee)) (q (w 0x5ac3bc82f50286 0x20741fd814102aa 0xac43a80a1014a 0x4043cd87e51106) (w 0x22f2050c12510ce 0x2f3401580a11aae 0x136c22340a58142 0x219c24f80b510ea))) (q (q (w 0x355c3dc83fb019a 0x296052802b0142 0x143c6c88b4503b5 0xadc2ca83271356) (w 0x284052881d05da 0x1e6c6ae889e8203 0x322405f85d70baa 0x40443384231436)) (q (w 0x355c3dc887509b6 0x29440e8bcd0056 0x2f7440e41018142 0x225a092c4ff02aa) (w 0xc9c092836d123a 0x1de46aa84db00c2 0x1ee443a82090c86 0x40401580a11aae)))) (q (q (q (w 0x1de40ac8032824b 0x9d443383e70c86 0x1ee443a8125093e 0xca092c02b0142) (w 0x1ee443a827507ce 0x1c3c1bb821c8283 0x220c3f2889f0066 0x8243dc802b10ea)) (q (w 0x1dc0508101082a 0xbbc5e884ea8287 0x35540198a1d07ce 0x50c0a087b910ea) (w 0x4040928209082a 0x1d12019c02b0142 0x19415d41258712 0xcc6e2879b0102))) (q (q (w 0x284080802b1aae 0x28606a84808067 0x1d4206ac0771315 0x1dc31a410180ee) (w 0x603b80008283 0x18f20a1c0770c75 0x1dc496415980ee 0x82603b86c0839f)) (q (w 0x18ca10ec0770c5d 0x1dc5b0422580ee 0xa5603b8b54845b 0x67214fc07717d5) (w 0x1dc330419d80ee 0x43603b810c856b 0x2e8a15dc07715c1 0x1dc6a442ed80ee))))))) (q (q (q (q (q (q (w 0xc3603b8bc28613 0x19621b0c07712d1 0x1dc388436d80ee 0xdde03b8bb686e3) (w 0x86a1bdc0771249 0x1dc5bb421b80ee 0x1c603b8070876b 0x9ca1a4c0770691)) (q (w 0x1dc59b427380ee 0xf8e03b845e87a3 0x66a077c07701dd 0x1904316407780ee) (w 0x66e40e83270dd2 0xe4a0fbc00903ed 0xc841d843938012 0x16b430b8a208763))) (q (q (w 0x3ce3b980f287cf 0xfc663b830b147d 0x34ea214c10f08d9 0x10ae2e5836704c2) (w 0x10f606689190ddd 0x1260ff82290091 0x206c4188ccf1135 0x8a62c1888e83ff)) (q (w 0x176a223c28905b5 0x2bcc4ae44558372 0x85414f445b92da 0x8561e98c830afe) (w 0x293a14fc997064d 0x1eb4630445f8372 0x18042df82d688df 0xf0c280447385ee)))) (q (q (q (w 0xd4418186368787 0x1aac5ab85cb15fe 0x2fc3ad448b8e1e 0x20bc6748b92817f) (w 0xdda248c829104a 0x12b65c9838f127e 0xcaa257cbe50a59 0x2f3201dc3290076)) (q (w 0xb4445e42a38546 0x24e40c1432b9206 0x20cc143891f097b 0xdc27244d1983e) (w 0x20c009836c89a7 0x18da009c03501e2 0x116404f4083843a 0xdb62c4815081e3))) (q (q (w 0x207222cc4d515ed 0x188c5d344e59692 0x26c447d84be89cf 0x4d403683d089d7) (w 0x894068452d80d2 0x1a4458806d01a3 0x240426d829c8a5f 0xc240c2457d8bea)) (q (w 0x16be2eb86268b07 0x1ee2112c2250d89 0x66416d45b9853a 0x16f60a2815c8b77) (w 0x92412581dd0a4d 0x149e24385ac83bb 0x1e403e81df005d 0x1e65b98326805f))))) (q (q (q (q (w 0x1e9a2dfccdd12b5 0x29436345c182b6 0x256c1af865c814b 0x170e0b0877686bf) (w 0x4a64de839d0251 0xe760aa86ad0145 0x1c722e8c3451ae9 0x4a427e45d5893e)) (q (w 0x17542de45dd8a0a 0x9b4193439d873a 0x17560b08d3a8b7b 0x121203ecc4100f9) (w 0x1c6a2f3c483171a 0x4d22fbc8bd0e4e 0x19d41cc45fb819a 0x92419341cf839e))) (q (q (w 0x180e08c88bc8733 0x183e00b80191189 0xb6a30bc0cd05b5 0x99c1934621850e) (w 0x7f60fe832684cf 0x1bba311c34517a5 0x9341b540138026 0x80610083268c53)) (q (w 0x21e444d838b10b5 0x1b7423984708c5f 0x44a238c8b30d2e 0x23e419341139ab2) (w 0x18c662c832688e7 0x6e45d384e703b9 0x6ac0a1867a89cf 0x18ce2018c9a8357)))) (q (q (q (w 0x188231ac56118bd 0xac3634621819a 0x1c8c272861a8c77 0x4e43b744e58ff6) (w 0x1c3c355834a8273 0x204a1a5c7fb0d3e 0x1e9230dc81b0716 0x18f61808813180a)) (q (w 0x121c0a484590a09 0x1b7c0aa80e709d2 0x1e920a4c423115a 0x84c27584598602) (w 0x1bbc4084213868a 0xb161a282c48a0b 0x2072320c3431439 0x1f0c405881b058a))) (q (q (w 0x114c1a44643902a 0x6e33c801a8693 0x7c4316824f0b35 0x9344e544538af2) (w 0x194e2b584fc8ca3 0x9da32cc0b509cd 0x196445e465b85de 0xd4424981d08cb3)) (q (w 0x287457f87530bfe 0x1cc43e38789188e 0x74641b85d90e1e 0x7442918ce71ba9) (w 0x1fec35a892916ae 0x167429488370c5a 0x20841a289b083a3 0x198666783008927)))))) (q (q (q (q (q (w 0xa2c30d830501a1 0x14542df8a1d02ea 0x1aac09a866119ce 0x1a7c03680690e1e) (w 0xc9c27384930ff6 0x1fec03780b50d3e 0x3460e8811f026a 0x1b7c26a848709d9)) (q (w 0x22b42808503126a 0x5541ce8d230ff6 0x2d43a640d181a2 0x1f24036837083a3) (w 0x24cc40583fb117a 0x148c6238aff049a 0x24d45208b570f4e 0x1a431686b50ff6))) (q (q (w 0x3443858831106e 0x334520845889db 0x113400086d5085a 0xf4c3e884ef047a) (w 0x1b419384e703fe 0x47c09a806f016a 0x1ad420c806909da 0x1fec31689350e12)) (q (w 0x158c27e400181a2 0x40aa84150a02 0x238c2918bf48003 0xa1c17b87c901a3) (w 0x18b435a88291026 0x148c2e98a9a88b3 0x1ad441486591ad2 0x1e42276c70b0c5a)))) (q (q (q (w 0x6940af85158a46 0x16fc27684588b7f 0x13b61778a9a88b3 0x34421b45d381c6) (w 0xc9c2e9881305ee 0x116431686b500de 0x441488790b7e 0x131417781148003)) (q (w 0x22c4332869f0052 0x3461a284ea8053 0x47c1a281d10051 0x1d9c29287888053) (w 0x216c667880e822b 0x2c443a941d1904a 0x148c61e4459906e 0xa6014832689d7))) (q (q (w 0x2cc425e45d392a2 0x208424986a50c8a 0xab41b84493823e 0x22f43e4805d00be) (w 0x361c50e405f943a 0x441283450ba6 0x1b4a330c939055b 0x19ae0dc86658ac6)) (q (w 0x149433acd6f0f11 0xc9c38780610ece 0x20dc33081830cd6 0x6ca335c5d3055a) (w 0x15a20d9cd6919ce 0x148c3c48d6f0db2 0x33420783890366 0xab441b880b1622))))) (q (q (q (q (w 0x24720d9c66b0306 0x206c18087a509b6 0x19ac0c185fb068a 0x19920d9c6610366) (w 0xab642681b91272 0x21cc1568453064d 0x21b41668345076e 0xab60d988290002)) (q (w 0x245448985271ae5 0x20a4000884d068a 0x21e4156881305ee 0xe2421744538366) (w 0x5c14a840f0dae 0x35cc3778cf5022e 0x1a5436c89390306 0x114c66786ab0cc6))) (q (q (w 0x21e4156881305ee 0x6cc3ea884d1052 0x148c5f441b38002 0x14944f542959486) (w 0xe740798001052a 0xc9a000c1b302aa 0xab603781b38cb2 0x18da014c06f0051)) (q (w 0xcfc01b825f061a 0xcbc1da81350682 0x208444f82871206 0xcbe08f888b0fda) (w 0x10be42d80d1101d 0xc9c2e285070c65 0x464166806f0a5a 0x17645ab814f055a)))) (q (q (q (w 0x1fec35a8723055a 0x1f1c41288370c5a 0x22f2229c5d30002 0xc341cd89890976) (w 0x155c2d1859f0202 0x17fc0c286370d92 0x17641a78a9909ba 0x97c398806908b2)) (q (w 0x1c3c50e86cf04b6 0x2c4441988ad0dfa 0x1f1c41288371016 0x34440e439b9056) (w 0x4229839b023e 0xf842be40d18a52 0xcbc068834512b6 0x4229839b023e))) (q (q (w 0xe6c08f842f0a52 0x346000852908a6 0x1ad443a82fb1051 0x333c409432f8c5a) (w 0x21e431686b5065e 0x34600080d11052 0x6e449981071a1d 0x1841a6832705de)) (q (w 0x18ca1cdc8330ece 0x1494623442f8a1e 0xe6c217832717de 0x10be06880011066) (w 0xbee31686b505f5 0x21d2229c5d3085d 0x4217845305f6 0x207465f84d085f7))))))))) (q (q (q (q (q (q (q (q (w 0x10be17d80d10002 0x2ab2229c493106d 0x10f449b8d6909aa 0xe240c18423019a) (w 0x10342078939079e 0x202c588834d0ece 0x10be06882fb085e 0x24e40c184230425)) (q (w 0x344229842f023e 0x35cc48a421385f6 0x21e440982f71272 0x34417d82131052) (w 0x34400082a281a3 0x2d422784e88427 0x18cc2838513083e 0x39a17dc39d1a46))) (q (q (w 0x1bc408081430722 0x13741eb83d50a16 0x1b9c2ec838b0936 0x209441b88ad0dbe) (w 0x39e211882b0f8e 0xf5c1ea82fb0e15 0x1c8c6f486df09f2 0x1b9c26383e90ff6)) (q (w 0x348c57b8423115a 0x8aa17dc11f073a 0x126a1c8cc1d0886 0x73a1eac6330a0e) (w 0x35641dc80190912 0x131c1f4806f09d2 0x2bdc21188ad0dce 0xf54193814d0033)))) (q (q (q (w 0x1c8c30e82fb0722 0x39c08f80010ff6 0x3441ce8d230426 0x110c3c841cf8a52) (w 0x73c0d282fb9b12 0xd7a0e7c0d102be 0x348c06680e7023e 0xbdc32e40e7873a)) (q (w 0x334073882910f2 0x14a410981cf027a 0x39e068839d1a46 0x131c1e78a450291) (w 0x348c21188ad0dce 0x39c08a811f073a 0x456068816102be 0x4546c485250f21))) (q (q (w 0x346068815f01ce 0x39e09a80cd0979 0xab431686b506e9 0x4560008857183e) (w 0xa642d8029106d 0x204c17b83fd1051 0x2c64245414990f2 0x2d5c0cb86f30ce6)) (q (w 0x20ac41883d31426 0x14a41568419023e 0x20920e7c62d0d6a 0xa438481cf0ba6) (w 0xa606881150ff6 0x1624124824d0161 0x21e441481b9068a 0xa4426870b10e6))))) (q (q (q (q (w 0x65c27a4029822a 0xf4c11e81590de6 0x1a420c806d03fe 0x1fec384862d0d6a) (w 0x52601481488163 0x1ad40a480b103a1 0x14a408a80290c5a 0x139c4ce402981a2)) (q (w 0x1a74458832d016a 0xd1451886ab0cc6 0x174c41940b1823e 0x329c2c48574822b) (w 0x115408e82ff0606 0x20c441582330cb2 0x52631686b51462 0x18462385250ecd))) (q (q (w 0x20dc0a4832717de 0x5260008029022a 0x239c56287e10b05 0x146c28e85a6832f) (w 0x60c0628197039f 0xc0c1a087171272 0x95c387813505fe 0x19641938bef12b2)) (q (w 0x4540a4811f0162 0xa416680d10002 0x22ba058c001065e 0x24e411e81830c72) (w 0x96c12f840d079e 0x18b437e8a1d0d32 0x20dc4058b111066 0x344000882b0f8e)))) (q (q (q (w 0x2082068c0b10052 0x3141bd411581ce 0x206c3d281350686 0xc0c40a87c30602) (w 0x4d608f82f705fe 0x39c18086410f49 0x45449c8183026a 0x346058802901a2)) (q (w 0xbdc21b89391ae5 0x34441488791026 0x1e22014c0290162 0x58420a87670886) (w 0x34601480b182be 0x47c1a28d5308d9 0x29446b1813e81cf 0x139c2cc8043009a))) (q (q (w 0x6e41248997129a 0x39e07380d08087 0x39c19385d11575 0x1c2a073c0d1023e) (w 0x39c4268d890086 0xa420a839d02aa 0x170c22187988087 0x11b2073c15f082a)) (q (w 0x1ad41a288ef1216 0xb3a08ac11f0c5a 0x66408a832704ae 0x39c1df82f719ea) (w 0x348c09e80d10546 0x10c1ce862d0d32 0x105417d80010052 0xba000c02902be)))))) (q (q (q (q (q (w 0x85c206839f0082 0x3cc5a0840f0a4a 0x4014841502aa 0x7e40a186808003) (w 0x1a4036821a8053 0x1061da825b04be 0x11c2021c0cd1229 0x1a8c02140d1819a)) (q (w 0xa241bb40438f4a 0x175432e876681cf 0x24044b74115827a 0x191c1268933064e) (w 0x4d6673862d0b96 0x265a09fcad9064d 0xc1a023c94d008e 0x25141278283048a))) (q (q (w 0x9340e68933064e 0x1b7c1a285791536 0x60c38788ad0d56 0x2cfc375808106e6) (w 0x41ef850f059a 0x1baa0a4c89b106e 0xb6c53680b514f2 0xf7c5d781990742)) (q (w 0x7bc19441979042 0x5c179821b0682 0x188437788af0236 0x1a5c32381970306) (w 0x1bd431682870c8a 0x226c0a48821115a 0x444587ed106e 0x109445d41498a1e)))) (q (q (q (w 0x24442d683a70326 0xd0c1958a608327 0x65e38786ab021e 0x7e62bc806f145d) (w 0x84e12781f10b35 0x85e0b88dd70fc9 0x7e641b81f910b5 0x426a84e10269)) (q (w 0x13ec2438a16826b 0x1cc435586c3003a 0x353c58f42458e1e 0x29ac2a5870f0e62) (w 0x7e42b18135048a 0x132c6c841358a1e 0x4d431983271ace 0x4d600082430a1e))) (q (q (w 0x7e66d485630931 0x52c0378d6b01f1 0x94c13940f99ace 0x100c2bb42458826) (w 0x18cc19380f90332 0x4d400081f90a1e 0x2c7a07cc0010486 0x1cc42438a890a96)) (q (w 0x13ec4d1870f0292 0x407c85630932 0x1434265839a826b 0x2cfc31d895919ce) (w 0x18cc193800107be 0x4d609a80f90a1e 0x4d40aa82c10209 0x412180f90002))))) (q (q (q (q (w 0x58c0cb8b7081f3 0x287458889ed0d46 0x4d667380f90002 0x22f43e380e71049) (w 0xfec09b865d0f92 0x4d41f0852313da 0x90c07c8001096e 0x2141bd40e78002)) (q (w 0x20543e181358556 0x43c0cb88030f82 0x28742e586a3039a 0x191c456864519ce) (w 0x195c00941498c5a 0x148c39d86670f12 0xd4c30080d1019a 0x244c2ec818319ce))) (q (q (w 0x1f1c41b8b110326 0x81c243850f096e 0x42b1849909f6 0x26ba009c0f901ce) (w 0x246a068c9ed07f6 0x10240218389021e 0x9d424f83db0306 0xa1c2438ce701a2)) (q (w 0x126427d82070026 0x3e407380010ac6 0x27b41fd89148087 0x81c00980430a46) (w 0x42b1849909f6 0x52440d401381f2 0x10e07c880b0602 0x20dc418810b1065)))) (q (q (q (w 0x3462dc8ce7032e 0x76c0c184eb08b1 0x10c068850f01ce 0xefa068c0f90026) (w 0x10dc0c9ccbf05ee 0x60c02180cd01a2 0x3e4287801303b6 0x4e000824301ce)) (q (w 0x45432e81630f11 0x5840af813d0326 0x4f41ce8d23019a 0x400981f901f2) (w 0x1ac2000c0010486 0xd0c21440138d6e 0x34669783268087 0x6644a18ba105d5))) (q (q (w 0x1bdc2f3838912ba 0xd8431b40e78dea 0x456646818281f3 0x57e0f7858f0b01) (w 0x45c141819d0359 0x26746ba89450236 0x226c3f6888b064e 0x7bc10c8580833b)) (q (w 0x1ed42918796835b 0x2dc02e814283df 0x18dc34583e30176 0x8d435340bb830a) (w 0x16cc2a5858708de 0x91a0fcc24d0b6a 0x134c0214247807e 0x5414580288493))))))) (q (q (q (q (q (q (w 0x5cc11b820f006e 0x191402187c11006 0xa63168647115a 0x9d62c38ad306cd) (w 0x2ee0e682fd0175 0xb340878347060d 0x1e7c29181490f7a 0x6b40ce82330176)) (q (w 0x73432286470e12 0x142431687fb143a 0x226c1a28579115a 0x222c3f68895106e) (w 0x19c20cec59d0002 0x339c34786270b1e 0xbdc1818523051a 0x6b63e3882b188e))) (q (q (w 0xad42c68af51311 0x1d4c2ff83510896 0x171404681ad143a 0x1d04392870916ae) (w 0x1fec47286ab0e62 0x20c46d7870f0dea 0x2362ec87c7105e 0x189c2c3897d0b6d)) (q (w 0x1cc43a0824d09aa 0x176438785791202 0x40ce808d068a 0x153c2558530811b) (w 0x193c57a85df0412 0x16242848c011892 0x230c38681cd1136 0x1d542bc8a1d12d6)))) (q (q (q (w 0x225441b889f068a 0x26420cec88b0fda 0x106c4ae89930332 0x36c57284810712) (w 0x164c0c281010306 0x2c4462383030b22 0x17fc3f98b5705de 0x1aac39886f70e4a)) (q (w 0x1c3c37a854d090e 0x1f1c41788331192 0x60a0d6c5d91056 0x7445b81850202) (w 0x8263cd87810f2e 0x17f413e81010229 0x132c2cf81851a9a 0x14741a288910fba))) (q (q (w 0x1f9433741018432 0x9f415d81148517 0x22dc6a688a908a2 0x40414584cb0a9a) (w 0x1cc401485b90602 0x18b432386f50dee 0xbfc17b82ef039a 0x24041f7851d143a)) (q (w 0x1c3c3a086270432 0x15e40ce85d9068a 0xabc22688c08053 0x1624448850911ca) (w 0xfbc10c82090052 0xbfc18286270a3a 0x1cc43a086f7039a 0x1bd42bc8a1d1202))))) (q (q (q (q (w 0x6b41a285d90e1e 0xa6000808d033a 0x240c042828306f5 0x92c193408d917a) (w 0x13f427181288203 0x6760cf88e8822b 0x10341d980310e79 0x8cc02d840f00e2)) (q (w 0x56436b419f87fe 0x16c19341ad885a 0x826014824280b7 0xdc210cc5230ce9) (w 0x33d4457811d034e 0x20a44058b110dde 0x92e0148001105e 0x148c243893d0f11))) (q (q (w 0x2c1a145c70f09f6 0x30ac0a8825b04be 0xa2c60f8d670b12 0x20bc41583ff003e) (w 0x1aac5ab87171062 0x4746b488370e1e 0x5143b341519052 0x307c2c48c2b04c2)) (q (w 0x54462681150516 0x20c441788371ad2 0x6b208ac70f0e2e 0x13bc11e84c709ae) (w 0x54373806907a6 0x20ca0a8c8bd115a 0x20944de87ef01ce 0x45445e80b502a2)))) (q (q (q (w 0x20dc41788291062 0x11ac01480010f8e 0x1e442918d6881cf 0x47c43c8a1d060a) (w 0x4561a28075068a 0x13ac4ee40e781ce 0x2c1c25141ad829e 0x30b4615825b04be)) (q (w 0x313410c8c1f0b12 0x1c5c6b4811d035a 0x20dc5ab88291056 0x1e9a0d6c70f0d56) (w 0x27fc3c486490a46 0x8f659a87ee8433 0x30ac1938261033d 0x8f44198589185a))) (q (q (w 0x3140658219104a 0x20a441881ad117a 0x60c3e38837105e 0x22b4322870f0e2e) (w 0x39c3fd8709022a 0x18e416b40e78002 0x67431b411585f2 0x454064830d06e2)) (q (w 0x177208ac11d0232 0x7443c4849f02d2 0x45445e8151017a 0x2d5c25f8ce706a2) (w 0x20bc414880b1622 0x1a5c41587c7106e 0x1c3c35581ff0dea 0xa423580e70002)))))) (q (q (q (q (q (w 0x35e408f8cd48053 0x1c42978812822b 0x5d40428037002a 0x240c2368d750656) (w 0x3a408a825d117a 0xa41a28a9b13da 0x7fc456864508d6 0x56073870f0d56)) (q (w 0xa641b8b570495 0x52408a86ef0601 0x7fc00a81830052 0x1bd435586450d2e) (w 0x56073870f115a 0xc2410e8b690915 0x1c3c3558b5700ce 0x5610480148053))) (q (q (w 0x1c628f851d0c4d 0x29da073c26d0b65 0x2e4c43c40e989aa 0x5345c94115912a) (w 0x348c44a887910b6 0x4661ce88ad0dbe 0x1ed408ec4431a05 0x540a4c15b0096)) (q (w 0x52c00a41518002 0x47608e804a833b 0xe3c2638ab7080d 0x348c0a689dc833f) (w 0x103414a41ad873a 0x121c26183cf035a 0x3cc556850309aa 0x22b4373841502aa)))) (q (q (q (w 0x16fc00a8151033a 0x4742314151802a 0x118c2708da8823b 0x8a00ac151002a) (w 0x97c1b5402387da 0xc2c51e415185e6 0x6b601f85b2833b 0x74623084a105bd)) (q (w 0x1a22104c4a11b49 0x1d40e6826306c2 0xd142bc8a9b02be 0x1aac3f288970a12) (w 0x57c05d42198e1e 0x2ee2bc8a9b0a12 0x183c4a1836107e9 0x2a6c2848075050a))) (q (q (w 0x1f3442a83450af2 0x1bd437b870f0d56 0x3114304424b8b3a 0x175c13a8c2e84c7) (w 0x29bc007834505de 0xd2a136c2071ae2 0x334c44b427590fe 0x1f82016c891005a)) (q (w 0xa2e0b98177121e 0xbcc178820f01f1 0xd1454d88dd12b6 0x1aac3f28883076a) (w 0xa36143806d0e1e 0xb6c0e481710355 0x45e1438cd1022e 0x216a0d5c2431af1))))) (q (q (q (q (w 0x31ac16d41c983ea 0xe5a0fac6f50d2e 0x33406480c3044a 0xa2414080d48193) (w 0x1bd434b82db00d6 0xab62ec8d92844b 0x20bc4148b931049 0x2f8c0318d96855f)) (q (w 0x2cac20442b5917a 0x20bc4d2854b0712 0x2820dfcdaf037e 0x105c46840a18876) (w 0x101a15dc8250ece 0xf4c27a852b082e 0x209441882bb0ece 0x61a15dc8331052))) (q (q (w 0x6bc193417f82fe 0x6be0db8326830f 0xc9a0dbc1bb064d 0x80c19341bb84d6) (w 0x6e60dc83268407 0xc9a0d8c1b1064d 0x994193426984d2 0x8fe11f832684cb)) (q (w 0x702135c931064d 0x1cbc19341c18466 0x88611083268583 0xc9a16fc71f064d) (w 0x2ea419342f996ea 0xbfe1198bac85f7 0xc9a183cb85064d 0x2fec193432d982a)))) (q (q (q (w 0xd1e1c28326865f 0x2c5a1a5cc19064d 0x8cc64543618466 0xdce4a6832686e3) (w 0xc9a1bbcc53064d 0x8cc52c437b91fa 0xe463a48326870b 0x26aa1cdcc9b064d)) (q (w 0x90419343a78466 0xed666283268483 0xc9a1dcc2330aa9 0x317c19343bf8e72) (w 0xf5e348832687ab 0xc9a1d6c3ad064d 0x1d1c19343db9846 0xf8e56a832687c3))) (q (q (w 0xc9a1f4c521064d 0xadc19343ed89ee 0xfbe4fe8326856f 0xc9a1facc17064d) (w 0x332419343fd8a8a 0x101e2bd83268807 0xe82204cb7b064d 0x75419343a18466)) (q (w 0x87e119821e83ab 0xc9a0f2c1e5064d 0x38c193441788ae 0x107e371832681c7) (w 0xc9a007c00f064d 0x3214193442594da 0x10b649183268853 0x66a217c5db064d)))))))) (q (q (q (q (q (q (w 0x117c193419b8466 0x1260248326886f 0xc9a21dc635064d 0x8cc03e41dd83ba) (w 0x8ce123832680fb 0xc9a123c68d064d 0x11c19341f583ea 0x9b61368326808f)) (q (w 0x348a073c0e7064d 0x9341cc4327873a 0x664080443d8332 0x5cc06782ec8897) (w 0x68c46b82db018e 0x14642e243238646 0x5c407c444d8a3e 0x113e31086ef002e))) (q (q (w 0x14d42e3854b0c25 0x120c24083890836 0x18b434c82db016a 0x114625286f50dee) (w 0x114e0aa84650b81 0x11260aa84491b51 0x31c067803b0439 0x10ba22acd4b05b6)) (q (w 0xbcc191445785ea 0x172c57f88d70562 0xc8e31686990d0e 0xc5a123c5bd048d) (w 0x209222cc16f0ca6 0x14fa22fc82f1602 0x5c400d44618412 0x2eec1a0833f038e)))) (q (q (q (w 0x18b434c8a1d15fe 0xa1c37a8725089a 0x191c13c88ee8037 0x71e1a286b50d32) (w 0x68606781a105b5 0x41213cc38909d1 0x14240af433f8892 0x1bbc08d81170436)) (q (w 0x18b434c88d5019a 0xa1c22687fb0e12 0xd7a10dc6f50e4a 0x18840b881670236) (w 0xc9c3168699019a 0x1fec384815f050e 0x14242e484270b8a 0xc9c14386f50e4a))) (q (q (w 0xd061a78ca682e3 0x172c178825b160d 0x284c01e8341143a 0x20c441981510b2e) (w 0x1aac415882f1b5e 0xf63fd87090e1e 0x7ba192c3251121 0x7be00d82f5032e)) (q (w 0x741a0c44f0241 0xb34311815f0bc2 0x1c24316869911aa 0x1c942e2844d0ff6) (w 0xd021afc2870dea 0xbbc178866904b6 0x339c50e842b0b96 0x2354166852302c6))))) (q (q (q (q (w 0xa1c226862d0d32 0x1aac0a886f50e4a 0x1aac0a8835f0e1e 0x14242e285d70e1e) (w 0xd0614386f50e4a 0x73400880f912b5 0xd1454d815f0bc2 0xd043f28579014a)) (q (w 0x1aac0f785090b8a 0x11343fd87090e1e 0xf7c37a8725050e 0x214a052c03d04ea) (w 0x5dc19285090082 0x1bd43928287089a 0x188400b821a81f3 0xd7c25882630242))) (q (q (w 0x1aac166828b02a2 0x106c31686990e1e 0x3e42e285d70b92 0xa1c37a872504ea) (w 0x86c14688568437 0x296052803d002a 0x175c090858b03d5 0x1eba10dc5c51ab6)) (q (w 0x21d409c81970352 0x7bc28480150436 0xa1c13a86f50e4a 0x7be01e82cd014a) (w 0x10210dc49d04c5 0xb34090861506ca 0x1c94143844d0dee 0x86c00a40418dea)))) (q (q (q (w 0x17242e2841b0bae 0x1bd439280f90082 0x2940f78275050e 0x12740164041807a) (w 0xa1c02084e506ea 0x1aac16680a5007a 0xb637a87250e1e 0x114c41b8b110559)) (q (w 0xb43878731059a 0x10619f8014807b 0x2960aa846503c5 0x5405281710239) (w 0x21c207cc02d007a 0xc9c052838b02e2 0x1041438615002a 0xe7401e86f50e4a))) (q (q (w 0x2eea016c02d01f2 0x25140d18db106ba 0x102c412403d850e 0x284c1c483cf080a) (w 0x36bc4188833134a 0x1c2437a86f7105e 0x225a07cc02d0ff6 0x5c607c802d0996)) (q (w 0x78e14381f111b9 0xd140d18455064d 0x1f844478171038e 0x3e4143844d03c6) (w 0x1a643238725005a 0xb631686f50d0e 0x5e08d8017022d 0x3e631080cd0dde)))))) (q (q (q (q (w 0x148c68f8ce70b5d 0x45e17782f50f12 0xd3413b81a90ecd 0x16243878741022e) (w 0x45e41980151062 0x22f207cc0f90241 0x1a6414382db002e 0x106c50780b50c5a)) (q (w 0x7468f85d70b8e 0x6c17a82ef050e 0xb3408b800101f2 0x1a6446a802d0a52) (w 0x93458540178c5a 0xb200dc57911ba 0x1d0c4dc40018002 0x405282a3068a))) (q (q (w 0x1d0400b81550162 0x1dc44b40018e1e 0xb60b98216802f 0xa1c22684cb002d) (w 0x18b4343802d022e 0x5e00086f50e4a 0x1de2c4835101ed 0x241412983eb04e5)) (q (w 0x162422988371622 0x20c441982571386 0x1d0438b82cd1056 0x1a1c01680170e1e) (w 0x64a07cc0010c5a 0x1aac16688ef014a 0xb3c07c80170e1e 0x3e404c800101f2)))) (q (q (q (w 0x18b434c8647002e 0x1c5c07b40018002 0x256438782f106a2 0x5e395825717de) (w 0x2a6a04cc0b1022d 0xb3438786ab0326 0xe8c27f40f98132 0xb1208bc4b102d2)) (q (w 0x1edc3dc87b10f42 0x2640008197022e 0x1d0435580f90bea 0x1e0416241178e1e) (w 0x188c03887990f36 0x1c3c3a08117068a 0x404c80f90bea 0x13fc14b87c881f3))) (q (q (w 0xd2426a82b304fe 0x1624038862b1892 0xa8c14580a5068a 0x1fec49480150bea) (w 0x55404c8001059a 0x63a000c0f9073a 0x10f437e4071873e 0x3e635586288133)) (q (w 0x45e0f6824f11ad 0xc8c10e835d0075 0x114409080cf018e 0xb6c3f087991a96) (w 0x1a1c16681a3007a 0x113431686470d32 0xbbc37a8725050e 0x3d85ea))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107651127),(1,15906488491),(3,963884132261617799),(5,98967590600843),(6,98967590600851),(7,9187564043225642967086),(9,69521278336062067315662890),(10,2031802),(11,34156139360230597164548128),(12,2454456319082185917624028070363158),(13,32438948839456),(14,14429650968),(15,995415378846400626),(16,6863013053118949515321),(17,1121528813870317682),(19,136903090692231),(20,36573695603845150776901638),(21,131956093378672),(22,166042362306595),(23,7379418288996815569030),(25,16107331696),(29,1414163272303001611),(30,616528899981728320390491922464),(31,1941675),(32,13893058593),(33,3959767069),(35,8523310095045032722478),(36,7453281838030795137070),(37,126453501706273),(39,1121499123901980838),(40,113813211979915),(41,11878727712),(43,61964384938171274156474513),(45,102266863411246),(47,34456525933561299637288977),(50,1532018),(56,1040448076048335047),(57,136905372688591),(58,824191721117319194),(59,61146921975065359761607173854265212962),(60,132502560841774),(62,8855252394883800989743),(63,1859771),(65,247603725516224686323537100806),(70,2332742053813708535521707353702426),(76,544965794568921120),(80,986407080079597715),(81,10201727009),(82,16710975521),(84,64987621918987124745617555),(87,108203325485551235583762470),(88,12482723873),(89,85767141728284),(92,8486484114704213336096),(93,33070043053145581105948851333826698676023574396953),(95,684626314036174864),(96,100609273626650),(99,11437373171306787553299),(100,23576710133417695477161994),(104,96768432128039),(106,264949393471234821048244518918),(108,968367938397724810),(113,8892371076209278074926),(114,117659959230615),(115,132506990026798),(116,208923652759612),(117,9187320822454533054599),(118,65894464010804413272228039),(119,5800991993382128016838113708097542),(120,4422102624257213091369524367876211),(121,1179681),(122,377),(123,61146921975065661993044060364001869858),(124,226511274049568),(128,11409866798),(130,13892812833),(131,131953543487632),(133,544998784414605372),(134,1841990941238583302),(137,846820508149536170096974290966),(138,6937198172229634782358807857717270),(139,11142315362309238022189),(140,74961887300278891743961121),(142,126458534871073),(144,14362787926),(146,113813212102727),(148,118761685901513),(152,119857237680263),(153,58829979639837),(154,145657469609199644183546207444986526646295),(156,981886983012753498),(157,522480784801194013),(158,12214255649),(159,1040455772025577518),(160,1787947744971800582),(161,1823976541990764550),(162,14429692049),(164,15435874337),(168,1441214006856851488),(169,2213875024315052933142),(171,1288077326143430681),(172,1841990940500246534),(174,10470228001),(175,1630361895557357613),(177,14698094737),(178,891425031574052344718489354278),(179,51509958133631061579194132508990128138),(188,91819019944070),(189,9187564036076602826866),(190,98416089710726),(191,9150666051473898553478),(192,111234457600773039487164461),(193,14362820694),(194,14905419600110310195234),(195,100616656707630),(196,99515601338502),(199,14228750536),(202,118211393192086),(203,32439284269085),(205,72544035498868365467181078),(206,1121514516997644435),(207,3858483555365438953539493286025219452189294618),(208,11437373169107428827143),(210,119857237147681),(212,16711393425),(213,837769593899892763),(214,16174678187),(215,100616522227758),(216,127004935774254),(217,1040432122323795994),(219,127004801294382),(220,127005875298350),(221,132503030800430),(222,9150666051479267770566),(223,59487841441604452210466034526439530543),(224,1035920284480225327),(225,1035927981128999046),(227,15975398314228970872879),(228,9150512885652033036366),(229,7302553858654636807934968194465862),(231,202317723639856),(232,9187564043225978822771),(234,1035930730847363118),(235,118211594100886),(237,74962256293718162583183475),(238,101716906524718),(240,8597025012095827361942),(241,517972784979566639),(242,9150620991289979502638),(243,6789226010846232313882),(245,9187577558973267239112),(250,792663774342791190),(251,6899897523071393882256),(252,8891848616315936186415),(253,10994736881380184383498),(254,102815948431406),(255,11807033202148496982048),(256,9150666051479267237934),(257,102815813951534),(258,1117012019029393465),(259,119309226369078),(260,1121528812796452979),(261,16711885004),(265,71946777731502781677783662595364216864),(266,60149737269758787654810196241998233606),(268,492768747853358160102168115045052553756678),(270,1751918947952836614),(271,770195260135505967),(272,12684992558),(273,126454307012669),(274,2332742053813524014039424399884310),(275,1080967826297389200),(276,13356478596660484194346),(277,136349643374625),(278,1824007879146037254),(281,15906242606),(286,136355616964815),(287,97318256042030),(288,1085468126920122414),(289,1794162),(290,500915750973237375557923710987597578100770),(291,1085481321864765486),(292,262473513650940997178052902941),(293,4888570801089022132762108265717792),(297,13577348635934796931113),(302,6715096760428146147345),(306,97318390079534),(307,132503030833198),(308,97318121644078),(309,102816149495854),(310,5050916748230382704389428429045792),(312,8892168412026620747834),(313,2454451369135417437953835462361122),(316,109407246106646),(322,1612345298024603689),(325,925731),(327,7583784977),(328,109412029935226482185691215),(330,13825064993),(334,1116978477213294620),(335,102265722585134),(336,1396207699544703031),(337,16107044897),(338,819754100241612915),(339,136905372786909),(343,6937153602761000625204830342168598),(346,7600896313670597083158),(347,1080966727187955758),(349,7343059293011740212630212911620154),(352,7896138818633998622766),(354,297140067983796383705297338400),(367,11409891374),(370,79172421369905),(374,411077715827796721407849408258558233034758),(380,1035927981262946350),(381,80273610948654),(383,8523413684433464639535),(384,12215099446),(387,1040428282355720238),(388,222654259019794),(390,1751930493898776586),(393,1121530462063730841),(394,1121498023584948377),(395,9187523502580377649304),(396,136903762043084),(397,136351858475160),(398,10552501493742019657754),(402,1080990362124550243),(403,704545),(405,2213875032562933694490),(406,102815478538286),(407,101716235460654),(408,393245),(415,16711802913),(419,810744701494034478),(421,851283146326745134),(422,7583760401),(428,14497153181),(432,9187564044321865908271),(434,1612415116274950179),(438,508965587872505898),(439,113259496685702),(440,6936818039413244321839),(441,127005875322926),(443,15637749806),(444,126453501706319),(445,1044962122311065646),(447,121510599155912),(449,121510196502728),(450,8486331036855090610223),(451,842273747646120104),(453,517972787127312463),(456,102815948218414),(457,842272645986779169),(458,9187564043223227007144),(459,12027664488512367419398),(460,11812519982),(461,74962256293718160435380270),(462,1761313),(464,8523413693780991590447),(465,114859759901114763456241696),(466,14020966784803711442976),(467,8486470650642897723439),(469,846825948315481241548315213846),(470,1040455773166034990),(471,9150666024530091565088),(472,8043708236829399711766),(474,132503433453614),(475,14631256179),(476,9187564043226314096687),(478,16711868576),(479,130872492118500488199274518),(481,1695904),(483,136905372786864),(484,9187564043223428407410),(485,9150666024533581226016),(486,128103306305670),(488,143617366974359995321851920390),(490,132506721591342),(491,1121523315976249390),(492,12175256455500821782538),(493,127005405274158),(495,14698537099),(496,64986515114352048893673518),(497,6899911046514189877294),(499,69823509831548701609443443),(500,98967590600750),(502,6973711529760827613230),(503,132506654679086),(504,9187523502031762809013),(506,127005002620974),(507,616564264862611900152912478359),(509,10200997911),(510,824257699667869742),(512,1121514517198987417),(513,1040432681274720302),(515,1085466478256726062),(516,1040455770146414638),(522,1277985),(523,9150517408498549981230),(524,199017712181283),(526,1117024664419123305),(527,842267148361449518),(528,102266795655222),(530,1040455772629164078),(532,132503701921838),(534,96768634216494),(535,1950149901875003424),(536,75264487744115471537471603),(537,119860928594035),(539,9187564043223428407342),(540,103372345032980684209872918),(541,1121528813869735982),(543,100617461899411),(544,981902380739747955),(545,10537345169),(546,1085497268072366281),(547,11437499269896189689875),(549,11408883751),(550,203417369485362),(555,15975627995610272235545),(556,5050916745209322835750973340844176),(557,886430053425704782943010357286),(558,1103501769634365555),(559,7261672152791911627048988138987567),(560,9187564042675820281971),(561,14698119201),(562,16711418013),(563,465519862336850895076083253388),(564,9187496482082192269426),(569,132502762373166),(570,1540278906820018198),(572,136904768413849),(573,3991996744684384869592982791661288652735299618),(574,8043591158639566749851),(575,72544072590571531473723507),(582,98967590625448),(584,56829162313820535711506753681273577530),(586,968387731620257906),(587,1121516718302814411),(588,14832853192),(589,544998783407841367),(596,75264524642109967228846195),(598,56826829551951518652948251692725657622),(599,1080966175620202543),(601,1121523865396904051),(604,136902620717201),(607,1441218405239021600),(608,12765664862997775097882),(610,172629432950834),(612,1630365194696343594),(613,62126366777376),(614,121510196109427),(623,16711901344),(628,47834259308566),(630,175934276067360),(632,136355885195379),(633,34760565381070958293868591),(638,14832697501),(642,7018421890460007251477009539530778),(647,1859699),(648,1884387),(650,119857304256536),(651,136355885252723),(657,1286297),(658,13892788369),(668,11807033199947459985440),(669,9150566911256583331915),(671,1121522765482541256),(675,1121523865061326963),(681,8486326530504804843567),(684,8043753311868605218931),(685,15053047625036465766440),(686,98967590600871),(687,101167352037399),(689,16175128777),(690,1121528813064937672),(695,9187519000082476769395),(696,916150590515426508145647042576),(697,1080992019110232232),(699,9150666051479267508390),(700,3959816224),(709,9187460451637516640371),(714,968376736571383955),(715,517976086736068650),(720,16174678176),(722,66497856869814173953056908),(724,136904701567183),(725,75264487744112722489966707),(726,127008090284239),(728,1121528812594897041),(732,1117024659453141020),(733,1396207697397170198),(734,132503030603822),(735,14630469665),(739,63779392602162),(741,4026925088),(742,75264487744095128156168307),(743,648584874647511056),(753,75264487744095128089059443),(754,8855473049823051710520),(756,9187559539076192968818),(757,111834788980404120722473010),(759,981902930159935603),(760,846820507706404471567714803734),(761,104580127140965141401460814),(763,7969961764346053001242),(764,569518312461471699435135221875),(769,50029926727699),(771,1117005965138223182),(775,63229100089351),(778,916145150349553544317935140914),(779,1396163716932059174),(781,8043600134497303650358),(782,1666451723256750181),(785,32439284269081),(786,950359589014364275),(788,175933739171872),(790,432),(791,9150566958536456036439),(792,136905372278830),(795,14315123789751604543522),(798,12766128783789052846134),(799,487304290122605574901487157182466651111458),(801,72542412185394280965521440),(802,3514655),(803,3547451),(804,481935193209544730),(805,13873037007704923471928),(806,837768498281513018),(808,11408908334),(810,1116992773346951200),(813,102266997800992),(815,8486322008206566809616),(820,1121530462063755417),(822,14499591230488700059682),(827,85769021268059),(830,3186987),(834,3481903),(835,3547439),(842,3383607),(843,3449143),(844,3547447),(849,1116992773615460380),(851,517973337956999210),(852,1035926881885814886),(856,8486430078658799058986),(857,7600900817820719300686),(858,3547457),(859,69521277926230652866912298),(860,2332724718724998253256490438705158),(861,58830449360938),(862,3318087),(867,1080944184179867760),(869,12212194965348715659298),(870,3481935),(876,3383639),(879,3514711),(883,3514715),(884,8855473083357954695207),(886,80273610948714),(887,1288077325875019802),(890,420),(891,3449191),(892,4464630029825859649565),(894,66524144861216),(900,3416427),(902,3481963),(903,413),(906,995408230074368139),(910,1769505),(913,3416435),(914,3449203),(917,544997681010171936),(927,48384350666807),(935,3221487645),(938,424),(940,175934275977248),(994,819735405792378934),(996,30790016974870),(999,927821796849270862),(1007,3948067152569081397327),(1017,544999334170427496),(1019,1121528813870399686),(1020,104576326629737570555781146),(1021,416),(1022,968376736504135827),(1024,136904768463029),(1070,7261716725888061932480330596040783),(1110,428),(1113,3449209),(1118,2147696662),(1121,3481959),(1122,517972787932479526),(1130,3547423),(1131,11142297321521979711530),(1132,1441214006924009504),(1133,1504253408134668358),(1136,1695815),(1138,63779392733266),(1140,1396182408629731366),(1141,32438814507037),(1142,131952805019697),(1146,109962371203209),(1153,32989308665882),(1154,14020070494803673833564),(1155,707150362641645626),(1156,508965587066945553),(1172,3416445),(1173,1121496924475826326),(1178,3416411),(1180,15503909071),(1183,1540294300318351379),(1185,401447),(1187,517972787932512298),(1188,26391433527334),(1189,13893214347),(1192,50031738871840),(1195,10469851197),(1196,62126433886240),(1198,13208413754460270542886),(1200,972895731307700371),(1201,1035930179346415643),(1203,842274297670213779),(1209,14430101639),(1212,103371201177185291808202822),(1213,8486484158686758821927),(1215,48384350666774),(1216,63779258589276),(1217,846820508149126327687409426454),(1218,10552519497145680920598),(1223,136346555850807),(1225,1666398390298755122),(1228,136349642858551),(1229,265743167159246874),(1231,708171223601909577270332014624),(1234,13208332681418425950255),(1236,1441218404903419936),(1245,11806997156854105505824),(1249,1657386792460615727),(1251,16174932128),(1252,72846267115957694573904048),(1253,11812552750),(1262,463919145969901590),(1263,1121528813065019599),(1265,13892804747),(1267,16175136975),(1269,1117010369224900760),(1270,136351656902713),(1273,8560329705974532849870),(1275,119310837670039),(1276,136905372786895),(1283,14295474321),(1284,130304208887976),(1286,10551947485560401297437),(1287,136903627784342),(1288,175925618802717),(1289,1630365194696540234),(1290,16174678121),(1294,4026990624),(1295,891425033308082321392344514600),(1297,1441182120080048145),(1298,96768433111086),(1300,127005875372078),(1301,7453250304037310570635),(1302,1085494518957400233),(1304,11806956639300933353504),(1307,100616656593031),(1308,13490135185),(1309,2271877487495047783011337424404514),(1312,1558304301049831453),(1314,13893189703),(1317,30239925518358),(1318,136904768421977),(1323,16711909591),(1328,175925820325917),(1333,8560329705974331457736),(1341,14832754893),(1342,136905372786861),(1344,13892149319),(1351,136905372827879),(1353,14497259677),(1356,1842027227269890082),(1357,175925820325920),(1359,175925820260384),(1365,1040432681274515591),(1366,14765236369),(1368,321),(1369,1950106471165780006),(1372,113260167282749),(1377,11878760480),(1381,1441214006319906845),(1383,190221619183645),(1389,108203104088588605979287631),(1395,1612416766616059942),(1396,13892903047),(1403,517964540790104090),(1404,127008761258150),(1406,927827290380279867),(1407,3758489632),(1410,12765664862997775466522),(1411,247605539200129040543652315146),(1412,1116958686003912803),(1413,11811536939),(1414,1657386792527921199),(1418,1121515068766748853),(1421,1612416773595652194),(1429,16175136971),(1430,15906496717),(1434,16174932169),(1439,1040455772629557383),(1440,15503843463),(1443,1040449725315375251),(1449,113261911916591),(1453,14315123789751940145186),(1454,2213875027614258954266),(1460,14905419600110645796898),(1462,100066027610166),(1464,113261912653878),(1468,1085480771773636655),(1471,1540279456911474743),(1478,119311441748175),(1479,972895730300936330),(1481,103367400792108542871592982),(1484,968382784086392978),(1495,1040455773166624934),(1497,1445703312900284454),(1500,1396182410777255974),(1503,29922832695026112912244742),(1507,1693419988063158328),(1514,131951059927119),(1516,102264245706810),(1517,13825605679),(1518,47832447057946),(1521,927843788289327131),(1522,1080966175620202523),(1527,62126165450784),(1529,56826413423925238221193362),(1531,136351858450599),(1532,8523413693231168536710),(1534,127008760193063),(1544,56826413423925238221193367),(1545,1035927977571672118),(1551,1080983769819512859),(1555,9187577558973266985127),(1557,13577348635934797389872),(1558,13577348635934797389871),(1561,604180330333784201347477020825),(1564,131957033476281),(1567,9150670554526656102568),(1574,981897980947316763),(1575,1080977165501472815),(1578,1049465171377512582),(1579,119860660609162),(1582,75263565195218960382132368),(1584,13208386729564038815782),(1586,9150670554525783654568),(1588,13208337187767973437478),(1590,69521204589668203077222534),(1591,981897980947062816),(1592,69521278372141447976665222),(1599,1080962878159519856),(1603,981870491076845706),(1606,968375087236792473),(1619,247606446115881703097323814922),(1621,1116992770998689846),(1626,1711429987989159965),(1631,1117024661197946937),(1633,6936818046012461760659),(1637,13892935819),(1643,98967590600810),(1645,927840490828922958),(1646,119857236893723),(1648,64987511238522682488291475),(1650,837769589873303595),(1651,12483526717),(1652,963872585039691799),(1653,117659959230487),(1654,9150620988537844391975),(1656,136349106503727),(1658,1396163716999208998),(1659,2957639),(1665,126454038577185),(1667,130303739035793),(1668,56825417187140971892138077),(1678,136905372278929),(1679,136905573728409),(1684,16711418009),(1691,1035927976699158551),(1695,136905372541104),(1696,1612416770911297606),(1697,828762946549137542),(1698,960756330244685100811729256480),(1701,7870322672225898957079418149060642),(1704,343),(1707,1080983767806246939),(1709,111829881547431942942285874),(1712,886401642377635721902182555727),(1714,136904768684089),(1715,113262180384815),(1716,119859250954267),(1723,12027736552154121953286),(1724,981886985562406939),(1725,981868287690743863),(1730,131955220652110),(1731,1117005969499996217),(1735,108203104088588605979025455),(1736,131955220676655),(1740,981883686357368922),(1742,708163969013839111175342243872),(1746,1121528812863561843),(1751,1035930176594927674),(1754,136353267449976),(1758,1040455771018895529),(1760,981886983817895994),(1764,1288147151373549594),(1765,842273747645841542),(1766,1666398390298886194),(1767,8486466127797655748697),(1769,9664544847),(1771,1360149213027319846),(1781,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50c18682890f91 0x18dc3828165034e 0xd3c1a88a99030a 0x1bdc38786ab06ce) (w 0x9643a740cf8dea 0x109c30780ef02ce 0x19a40908d5b019a 0xb342e285c90bae)) (q (w 0x1c94316869911aa 0x6a077c05d0dea 0xd3c23d401b850e 0x1c3c355836715fe) (w 0x18fa08dc6f50dee 0xf40e3416785e6 0x174067403d911e 0x11940b587671446))) (q (q (w 0x42ce836719ce 0x20ac3e3870f0d56 0x17da067c0150bea 0x20a44e48d691b82) (w 0x93469f84b100e6 0x1e242918ce70b96 0x36bc41780cf05ea 0x3ba0b8c001002a)) (q (w 0x58c3b382b505a2 0x5c44128a411052 0xbd43c485230f4e 0x1b9c00a80cf05de) (w 0x36bc41887c7115a 0x6e00d80cf905e 0x137c0d240b18162 0x191c00a84c508ca)))) (q (q (q (w 0xa1c00d81550c5a 0xf40ff401b8162 0x1aac16680cf03c6 0xf600d862d0e1e) (w 0xb346d781bf08bd 0x6c37a86f70002 0x872058c03d064e 0x68c6a5803b018e)) (q (w 0x1f8444781c7068a 0xa1c22681a103c6 0x6c01e83270162 0x1a1c34c86470e4a) (w 0x272a00dc62d0dea 0x17c3b3403b835a 0x1194291816b07f6 0x1aac00d836719ce))) (q (q (w 0x13ea01ec0150e1e 0x12c468f8ce701d2 0xbbc17a87890a46 0x1c3c3a08015007a) (w 0xe245738b2a807b 0x90a02fc40f081a 0x14543d7401b8036 0x2a6c195811f0036)) (q (w 0x1aac0cb83450c46 0x5200dc03d0e1e 0xf60aa841508ca 0x16f42d0401b8036) (w 0x31e54c855a8163 0x12c417a85790f11 0x93400780cf95fe 0xb3428783b9078e))))) (q (q (q (q (w 0x3a6000801b002a 0x16d412680cf0045 0x6c00a856101d2 0xa9c28040cf8002) (w 0x6c00a80cf02aa 0x3c1e340018002 0x3e28784a9093a 0x15e200dc2850119)) (q (w 0x17d432140cf85ca 0x10b41fe40e9802a 0x97c155824881df 0x172c4818a1d041e) (w 0x5c608783430086 0x93462a8d6515fd 0x25842d541938416 0x14c20cbc49d0b16))) (q (q (w 0xf3c1c4857f0b3e 0x1bdc384840d081e 0x142437a87fb11d6 0x3a418087a51032) (w 0x4405881d1036 0x125c26784fa81d3 0x68600a83b7081a 0x13ec0c78ccb0e29)) (q (w 0x12542f4812905f6 0x3a40d0805b093a 0x31c42074129802a 0x3bc1ee8192834f) (w 0x16c094840d034e 0x54288824308d2 0x16e02080e90342 0x202c2e5825f0119)))) (q (q (q (w 0x190c00088150f86 0x207400a810f0bea 0x202c18087a50686 0x1032046c0011036) (w 0x16c04681b9008e 0xa0c36540478082 0x1614194858d07b2 0x47c585815f0d4e)) (q (w 0xd1412e81cd049a 0x10843238709153e 0x18b43fd805d0d56 0x1f0c4058c130e1e) (w 0x440c881b102a 0x16c0d5825c80b7 0x11c1ff82470eca 0x16e000881b1016))) (q (q (w 0x11c405826d0029 0x5ba02ec05b0002 0xa9c01185010962 0x11c00a843b0602) (w 0x16e02e805b0002 0x82418c8b15031d 0x5403983b680bb 0x99c077408d808e)) (q (w 0x2e02383b50016 0x2c0d3849505f5 0x54013824302f6 0x2e02d8047011a) (w 0x2ebc57c82c1053d 0x16c00581b90a1e 0x5421b81dc811b 0x2c0dc808d01c6)))))) (q (q (q (q (q (w 0x2e020804700b6 0x19c05b82fd0105 0x266c127825100d6 0x1e1c6728b5d02a6) (w 0x43c03087650a4a 0x4f418087a50686 0x440587c3102a 0x6a467340478016)) (q (w 0x1842e5876700b7 0x2c00a883304ae 0x1de1588076811b 0x1c205bc4cb0015) (w 0x12ba028c40f00a2 0x5403087790352 0x232071c00b00e3 0x10602080e3016e))) (q (q (w 0x2364ef8da50ac9 0x1e9a05bc3a314ad 0x1d9c25c81f90e9e 0x20bc4f380610ad6) (w 0x2c00a80411062 0x15e40fc887281c7 0x10404680b912a2 0x27e4071800b002a)) (q (w 0x17da05cc041002a 0x37046b489c9094e 0x193425c82710b62 0x1842b6856b0ece) (w 0x20a4023817b13ce 0x2c05c801500e6 0x21b410940478082 0x25441a2857910e6)))) (q (q (q (w 0x11c00580010c5a 0x2e4020801500e6 0x2a3c596820a8017 0x5405c800b0046) (w 0x2e00a833f0082 0x1fca020c30b03b9 0x15346b086071b0a 0x17c2023c7551186)) (q (w 0x260a039c84d0392 0x1cc1c781151b9e 0x142400d40738756 0x43c53083431186) (w 0x1e943aa86ab02e2 0x205418088190e1e 0x6e000880b0f86 0x1e9c52b84d51969))) (q (q (w 0x18c3b38831028a 0x543878741104a 0x5c43db40b98016 0x127405b40e390fe) (w 0x1c3c3a0862d0d6a 0x1dd205bc0150172 0x339c6a240b9828a 0x1ae409b821d11b6)) (q (w 0x12b401a806d091e 0x1e2445e89dd09d2 0x1d9c49f816319d2 0x20ac4128063071e) (w 0x1b340c1800b0f8e 0x1d0431686b50eaa 0x3a645686df0e1e 0x3be00581631b39))))) (q (q (q (q (w 0x184208ac65b05d5 0x2d44ee848709da 0x14c40cc854b022a 0x1424077838f118a) (w 0x1d5446181a901c6 0x6c31688d50d6a 0x3be147876a81c7 0x23140cc84ed05d5)) (q (w 0x3bc1c780630eee 0x4a631686b50016 0x27742438a930a8d 0x14c42a58129016a) (w 0x230c03187770a12 0x2c077838f0eaa 0x45405a82b48253 0x1ddc46281990252))) (q (q (w 0x38c077838f00c6 0x6c05b818301d2 0x267a071c0150016 0xde4074c1a902c6) (w 0x18b446a80e310a6 0x38e0058015016e 0xc4449585e305d5 0x60c15780b519d2)) (q (w 0x3be00588ad0dbe 0x6a466e8ce700e9 0x38c00a801b022b 0x4e408f80c08253) (w 0x2dc00d80ef0252 0x86200dc0e3002a 0x215c419806d00c6 0x2c3aa870d1122)))) (q (q (q (w 0x6e00d8001103a 0x7c52b40b78486 0x1e9432481708183 0xc0440788131af2) (w 0x44058815103a 0x302071c0b70016 0x30605b801b0016 0x1f7c6b48413033d)) (q (w 0x20a441881a907a6 0x2c3e3882b104a 0x22b437387550d9a 0x38c05b811481df) (w 0x3040c180ef01c7 0xb12060c0b7002a 0x33c145828f0ee2 0x1b3438680c10576))) (q (q (w 0x17d405b800b0eaa 0x2f5205bc01b002a 0x2dc419885701c6 0x223a05bc00b002a) (w 0x21ec00a85f5058a 0x2dc448882f0fba 0x2c5a9401b8036 0x2c6b340b78002)) (q (w 0x33e0d48bda8183 0x38e00d800b17b5 0x12bc0378afd12b1 0x2c06080e30352) (w 0x4d200dc01b002a 0x22f44818a1d04be 0x5c4087834311d6 0x205440e83010f4a))))))) (q (q (q (q (q (q (w 0x38e000880b0f86 0x934083802115fd 0x6c07181b90732 0x20c413089088043) (w 0xd1400588250ece 0x1c3c3558a3100b6 0x16e00d801501c6 0x2f9412181a90041)) (q (w 0x38c00d81b3183e 0x30200dc05b002a 0x1c400d82570af2 0x6bc175401b8036) (w 0x34a40ae402181ae 0x6a02dc15508ca 0xaac51d401b807a 0x172c481820f039a))) (q (q (w 0x43c1a18043143a 0x7e00f84fa807b 0x2054407803d0f49 0x2c000880b0f86) (w 0x20ba01ec01b0b3a 0x10e005882518d2 0x79c5f18c6912c5 0x172c46189430086)) (q (w 0x339c0c1800b0eaa 0xc4423c84010a96 0xf600a8523007a 0x2c3b5816318dd) (w 0x339c2e5825500de 0x209201ec03d0a46 0x1aac24e800b074a 0x1182021c70f0e82)))) (q (q (q (w 0x1c600a801b0016 0x2c0388243003d 0x1e1a00fc015093a 0x202c18087a502ae) (w 0x92c42940718002 0x30600d800b104a 0x1dd43b880bb0eed 0x235438786ab0eb6)) (q (w 0x16745ec80630c5a 0xd943fd87090036 0x2ee0c187551186 0x16d41c78d410731) (w 0x230c05d85bd01d2 0x235403880c10eaa 0x17d400d81830c5a 0x60c00584908177))) (q (q (w 0x2fe05f83b081af 0x1e42de80030b65 0x2ec06b8063017e 0x1b7c2fa800b0182) (w 0x18b446a8071115a 0xc72001c01b0306 0x261205dc00b189a 0x546748bd90352)) (q (w 0x6a46b440c1807a 0xd140318075017e 0xc12180bb0182 0x2c31688d500e2) (w 0x7c0c1803d002a 0xc03780428007 0x33c6ce401f802a 0x5445686450016))))) (q (q (q (q (w 0xf4001804380de 0xdea001c01f0306 0x9b4405401f8a1e 0x158400f801b0002) (w 0xf605b801f8036 0x295a038c0430305 0x6c00a800303a2 0x7c01e847900e2)) (q (w 0x6c00180150ac2 0xe541e48300803f 0x41ea863102de 0x14042588a7d0ac2) (w 0x8c1058a8f07f2 0x60c02180150036 0x7c011849d0962 0x600d8003002a))) (q (q (w 0xe07981550161 0xa5200ac01b0002 0x54000801b80de 0x1b7c08940018016) (w 0xb840ee400b915a 0x7e1908000802b 0x2252011c6190001 0x263c5e3403d8b2e)) (q (w 0x1cc440d889b083a 0xf444f40438e1e 0x1c61498000807b 0x203ac2990001) (w 0xcdc00040b186aa 0x2ee0978000816f 0x205fc12d0001 0x49c00040c18256)))) (q (q (q (w 0x38e19c800081af 0x2074c1230001 0x7c0fd40ef8676 0x196032800081e7) (w 0x2087c3330001 0x80c000411383fa 0x47e19a8000822b 0x2091c29b0001)) (q (w 0x7c483412786ae 0x4ae4b380008253 0x2096c26b0001 0x2e64000412f865a) (w 0x4de6088000826b 0x209ccbf30001 0xe1c00041538696 0x5761b8800082af))) (q (q (w 0x329a0afc01f160d 0x330c000416f803e 0x5ee1c8800082e3 0x20c1c3a70001) (w 0x1acc00041938b2a 0x6863fe8000833f 0x20d5c3e30001 0xadc00041ad87da)) (q (w 0x13e02780008367 0x20dfc1e10001 0x7c1e841c783aa 0x1e00380008393) (w 0x20e6c1f70001 0xe4c00041d183ca 0x77620b800083ab 0x20f0c41f0001)))))) (q (q (q (q (q (w 0x372c00041e38852 0x3ae075800083cb 0x852000c07f0001 0xb7c1f4401f803e) (w 0x21c60985c880ff 0x226a0f3c0c3010a 0x34416d41ed8992 0x1e4b9800681a3)) (q (w 0x1c3c35586291449 0xc3c0c3804e83df 0x7de2f1804e83e3 0x272a0fccb091129) (w 0x2ba41cc41fb880e 0x42c25f881c83fb 0x2bc474881883ff 0x8262cb88188407))) (q (q (w 0x226a107c5890d6d 0x7b60f6885b0a76 0x215a109cae90201 0x85644888751bd6) (w 0x21d210bc21106d1 0x108c10cc84d10ba 0x7e036801e8437 0xc3406486ff0395)) (q (w 0x8766c286b08397 0x90e2da837718c9 0x4343824249849a 0x92e00381a6821b) (w 0x95606b80e90311 0x278c0778c551001 0xfa40d38157022a 0x96601381f102f6)))) (q (q (q (w 0x39e2de823301cd 0x1574185894b00b9 0x8ce0f8810108e6 0x142412ecb1b13cd) (w 0x44c07581e084c7 0x7e284801e81d7 0x2574410426780d2 0xe0c206426b9032)) (q (w 0x21ca136cb8d09f6 0x2e2138c8710b2e 0x2bc17b8223069a 0x2643aa88c304d6) (w 0xf40ff840f0712 0x10c104870f0d56 0x7840d3803303d2 0xeaa04cc023022a))) (q (q (w 0x18f2057c12119d6 0x484021803d0dfa 0x7f4207824d0752 0x8c45686e70132) (w 0x145a04cc23d03d2 0xcf403a82cb0152 0x123406c80a705de 0x6ec29c836b0b96)) (q (w 0x1aac08a8113049a 0x9c443a40a98e1e 0x4c2c482148173 0x1d5438681e90086) (w 0x148c3a786a28027 0x1aac06cc53906d6 0x26400982490e1e 0xbe2009c0230226))))) (q (q (q (q (w 0x93406c40998426 0x17ac1018199144a 0x7fc19e80ef04fa 0x1c3c35581d10086) (w 0x1d54461862d0d32 0x36600986f50e4a 0x16f411e86fd16e1 0x74406c89cb049a)) (q (w 0xd4c1b440138026 0x203a06cc3010f4a 0xc0440d87a51482 0x4c03241fd9026) (w 0x206c104881c8027 0x1ddc2cb877483ff 0x26c22e42038ef2 0x28e40988c6c8413))) (q (q (w 0x4a109c49f028a 0x42c40e421581c6 0x262124c8211036 0x23b437e426b842a) (w 0x2d41fd82131b6a 0x14140fe88bd0242 0x191410a80130212 0x8c13588ad0dce)) (q (w 0x70c29181308427 0x272c5b881bb07f6 0x42445e80790202 0x854011826b0426) (w 0x76451240138026 0x4c032413183be 0x6ee5ee81208027 0x7f206ccab101b1)))) (q (q (q (w 0x22b437386450dde 0x238423a41c38242 0x77e066842303b3 0x33421186df03b1) (w 0x4f419380b9115a 0x8c0aa89c703d2 0x27aa0ecc0990026 0x84e1ce81550a46)) (q (w 0x2e20ecc1d900c9 0xc021821d0716 0x8c0ec8013064e 0x21c41c58852842b) (w 0xc9c02182a3008e 0x7a40e8802303b2 0x4e0098003042a 0x192060c0c108c5))) (q (q (w 0x3445b840138026 0xfec068c62d0d32 0x76645686e703fa 0x1b7c05c81df03fd) (w 0x295a0efc121115a 0x77c24e858b0862 0x264009802303d2 0x12cc1e2855883bf)) (q (w 0x127429f8a5706fa 0x2e4c1c5888e842b 0xda2135c0b9043a 0x93417882f302de) (w 0x9ac0f489cb077e 0x7f40e180cd006a 0x1ad445686df126a 0x85430e81210c5a)))))))) (q (q (q (q (q (q (q (w 0x1fec391801303be 0x9b4670416f8046 0x12340f0811f014e 0x321c50740998132) (w 0x11641ac8099099a 0x162c52b83bd12e6 0x71c0f18023093a 0x5bc0098631048e)) (q (w 0x103453d83e48133 0x238439f41df89f6 0x77c10384870242 0x26604c81c70046) (w 0x152c1bc8adb1ba5 0xd6425985bd0be6 0x230c6d284fb0076 0x121c3fd89350eaa))) (q (q (w 0x4840e1814f0016 0x4c011816f08c2 0x1c7401dc0650132 0x2c092897e8133) (w 0x121c258820b19d6 0x55400980990046 0x19401d839d064e 0x31fc1488cda8017)) (q (w 0x4e6cc86a919ae 0x2bdc58283d30ced 0x1ebc6bd8a108077 0x2fc05d836e8133) (w 0x61c0f282e6824b 0xbbc1268347025a 0x2c40938a1d0b96 0x27a0b7c007067a)))) (q (q (q (w 0x61c18f826d0156 0xf840c980dd0bde 0x78408a852300ca 0x47c0d3800b000e) (w 0x2c0038023022a 0x1e5c6ad87988387 0xc1400e878f0f22 0x794096824d06d6)) (q (w 0x70c0ee80ef04fa 0x8c003816f0a46 0x1bd4392862d0d6a 0x12320b7c00b00ca) (w 0x9b40c3809f0586 0x315c05a83e10326 0x2e408888bd034e 0x44c08a811f03c2))) (q (q (w 0x16e4011800703d2 0x446005806502de 0xbbc1828c8d0039 0x70e077833d143a) (w 0x1fc02483dd0329 0x794080812d05c6 0x2c00381c300e2 0x19442e5404983ba)) (q (w 0x3bc0e3c33d032b 0xc0c0af894683c7 0xf3c15889570446 0x10342e5836b041a) (w 0xc4096824d00fe 0x18740f1807103ca 0x5bc08881dd0092 0x18b437a86b50e4a))))) (q (q (q (q (w 0x8c0058065000e 0x7840cb81a68063 0x2c0328007022a 0x17b400a8a0e8093) (w 0x15cc2d5845d0c22 0x12740cb858b03d6 0x92c00ac1f100ca 0x1fe00580310046)) (q (w 0x3bc03f82270259 0x5412c804903e2 0x5600580310046 0x5408082dd0bc5) (w 0x2c03280310092 0x84c08240158046 0x54024c33f0063 0x12340ce81a6802b))) (q (q (w 0x1c089811503c2 0x317203fc00b03e2 0x8cc1de835903ca 0x39c003849d0b16) (w 0x2c032808d00fe 0x194046824a80ff 0x2cd4160408d8016 0x5411e807f011a)) (q (w 0x51410140158016 0xbbc508834d0b72 0xe740d980df0356 0x1fe005862d0d6a) (w 0x2363be845b0ee9 0x5144ab801f0445 0xbbc50e834d011a 0x6840c980dd0332)))) (q (q (q (w 0x1a403f81e10102 0x8743aa88c30e1a 0x8c0d980150172 0x2c1ce811503d2) (w 0x534135407f80ca 0x23645686df064e 0x21aa06ec5710ed9 0x2d403988650216)) (q (w 0x19450e82ef0356 0x37e00588ad0dbe 0x614116820f1b91 0x191406f834f06a2) (w 0x1d543868419115a 0x19437a87250c3a 0x10ba073c06d01bf 0x39a082c2e705de))) (q (q (w 0x7c43140e784be 0x6ac05a807310ca 0x10fc073836b05de 0x18b435a86df0102) (w 0x22b403487550e1a 0x5e200fc00b00ca 0x4c00f8069835e 0x4540898105030e)) (q (w 0x1c34316821d0172 0x1fc032808d0eaa 0x540d9802303d2 0x28dc06f401f8016) (w 0x55c0f281c50022 0x2e410e808d003e 0x44c08a807f00ca 0x2c0d9801503d2)))))) (q (q (q (q (q (w 0x36c2fc40118046 0xbbc182801d0042 0x6bc17185f8803f 0x7c57f824d144a) (w 0x7441ce81c30246 0x54c173401f80ca 0x2c40938013030e 0x3bc0e3815b0b72)) (q (w 0x4e03287550e1a 0x86134826502ad 0x4b451281af03c9 0x185403180dd0042) (w 0x1c9400f801304fa 0x8c00880650dea 0x218a008c00b002a 0x9ac05c886504ce))) (q (q (w 0x2d401186df0e1a 0xba410e88ad0eaa 0x204032830b033a 0x44c075848d02ae) (w 0x4e00581f103d2 0xbbc61382c70b99 0xcf43168a1d020a 0x7ba00fc06501de)) (q (w 0x7c0fb82ef05ba 0x44009806500b6 0x3192008c0150016 0x4e0898187047e) (w 0x90a00ac1050c59 0x4c00a8071080e 0x2c00880030226 0x172c1268c3e8027)))) (q (q (q (w 0x1c40fd4015867a 0x90400a80ef003f 0x2c00880030026 0x13c11f85b28027) (w 0x44c246803f0616 0x78a00ac00b03e2 0x4400980150006 0x440098015003e)) (q (w 0x9343ac40118016 0x5607180108027 0x10441c4895d0445 0x6cc0bc804501ae) (w 0x6640ee800b000e 0x121c24081a68043 0x26c0b882ef0bca 0x4bc0108009012a))) (q (q (w 0x230c0088195067a 0x2c00380230eaa 0x69a010c01503ba 0x1c010839d13c6) (w 0x86011800b0022 0x2d417480131395 0x440848013917a 0x2c31686b5002a)) (q (w 0x35c034812e808b 0x1140ad85b901d2 0x22f2034c00b0022 0x6bc0f782ef0abe) (w 0xec324886480e3 0x16e42fc82190be6 0x1c40f280bb01ae 0x5408488bd016a))))) (q (q (q (q (w 0x1d5446188ad0dce 0x1a401080110246 0x264c08c40718016 0xe7419380c10436) (w 0x1a413e802100e2 0x1d5437a88c30e4a 0x4a010c0650022 0x44084862d0d6a)) (q (w 0x2c00a80210006 0x2c00a8021003e 0x2c02d80448017 0x21e2005c011016e) (w 0xd4c1248a0d097e 0x2ff416c40118b72 0x148c67589ed015e 0x1ad434c80110602))) (q (q (w 0x22b431686450dbe 0x143c00581db0242 0x56c05940138046 0x1940188012802b) (w 0x2c10081e0803f 0xdb43b740218a1e 0x16e2022c2e50ed6 0xd3402281451422)) (q (w 0x18b435a82f70dfa 0x4841508bf8808b 0x7f40f682f7008a 0x7a400580330046) (w 0x1a6445686e70a1e 0x7c3aa870d0c5a 0x2ee2022c021000a 0x8c5fc81ed0332)))) (q (q (q (w 0xe74193813d0066 0x1c340108005008a 0x143c31687550d32 0x19400f81e90016) (w 0x49c058855c803f 0x840ad85b88043 0xcf42048577032a 0x7c077800100ca)) (q (w 0x3fc05140458016 0x1d9413086f880b7 0x149405740699026 0x6f41c488ad0dbe) (w 0x4b4083805106fa 0x2c0ed817f054a 0x33452540718a1e 0x1ce28781db0242))) (q (q (w 0x1cc18080690f49 0x1d4006817b0066 0x10242bb819900e2 0x2c1fa81dd0046) (w 0x143c00f804504fa 0x5b424f81028067 0xb5416d89ed016a 0x1a6096824d01b2)) (q (w 0x10cc0ec80b503ad 0xaf4034810701a2 0x1a6413e817f054a 0x2fdc0cc82010c5a) (w 0x1a6287800b0aee 0x1204103820505a9 0x9f4034809d012e 0x15dc0cc862d0d32))))))) (q (q (q (q (q (q (w 0xc02034c50f0016 0x1a409080110c2e 0x9f400585770332 0x7c011850f008a) (w 0x1a6435a88ad0c8a 0x402008c0330c5a 0x7c00580110362 0x15dc0cc86168023)) (q (w 0x2c287862d0d32 0x4f4193804504fa 0x25c02d40338022 0x4c415282690122) (w 0xcc0c68307065e 0x114005801102aa 0xd9a008c065003e 0x14f4207401f9766))) (q (q (w 0x1162da80338732 0x13ec25a80fd1865 0xe041f985170786 0x111449c840d07ca) (w 0x454011803f021e 0x143c08983ef091a 0x78403a800b0022 0x2c1f7848d084a)) (q (w 0x16e28781130022 0x162034c61b101d 0xc6c2d282cb09e2 0x2ac0a2852309fa) (w 0x2a4398864a80b3 0x2c1d681e10e1e 0x4417b85d90a1e 0x123408a805880e3)))) (q (q (q (w 0x1114087811307de 0xeb40f08011007e 0x1e9202cc50f0016 0x206c40788130266) (w 0x21e409987bc80e7 0x1cc038889b10b6 0x166011805b00b2 0x1a417b80f5178d)) (q (w 0x29ac2a5862f0242 0xfc22280590242 0x143c008800b0046 0x44001811f00b6) (w 0xbdc225801e807f 0x1e94655813a803f 0x7e011801f1026 0x2a02cc03f03c5))) (q (q (w 0x14c4e5405b9272 0x36d403c8b7105ee 0x4401f805b00f2 0x1a5435589a880a7) (w 0x93418080cd05b6 0x624080812d0332 0x48413e81fb00ea 0x1c60ee800b07ea)) (q (w 0xb5c34a80f91395 0x2db403cc0cd05ee 0x9f40ee8071003e 0x1e4034401f8242) (w 0x14c090801f0c5e 0x4402c827d0046 0x1940088003007e 0x1ca00fc0e30023))))) (q (q (q (q (w 0x1f1201fc62d08ae 0x143c1fa81db0376 0x14c1fa836e80a7 0x42400580bf0176) (w 0x5fa029c01f0022 0x16600580e901ae 0x93402c83310b71 0x141409083ad1396)) (q (w 0x7c00881090016 0x1b9c32280530a1e 0xbea009c013115a 0x2fc05d805387ea) (w 0x166005801f0022 0x279a038c01f1395 0x4c080840f0a7a 0x1ef2009c00b003e))) (q (q (w 0x226c43c885b0c92 0x14a03cc0730dfa 0x93403c80e901ae 0x2c009805900e2) (w 0x4e00f80110212 0x1fe437640318062 0x3a406b8129033e 0x4940d240538212)) (q (w 0x42402985b90982 0xfd445686e7064e 0x7c008800b0062 0x19400980030026) (w 0xe6c6de8a288023 0x4e00580110002 0x22cc1d58bc710d5 0xdac35586af0db2)))) (q (q (q (w 0x8c0018045049a 0x2d45fc80d305de 0x940c4840307c2 0x55c2a581bf0712) (w 0x28b42a1813f091a 0x6e408981150a1e 0xdcc00580110026 0xe032800b0022)) (q (w 0x18442438d5112f1 0x3c418b40118242 0x4418a82c301ca 0x1d4019840f0712) (w 0x24e408983d7091a 0x143c00580030046 0x27c2f684408023 0xb2a009c0750596))) (q (q (w 0x120c24286050126 0x10e404c401f80ea 0x33ac30686df0d6a 0xb24456862d00e6) (w 0x7c00980ab014e 0x143c1eb848d0a82 0xc08780230226 0x11dc04f40138016)) (q (w 0x182c30882c913e6 0x123403a80130a7a 0x2c001850f07ae 0x5a40e640138226) (w 0x96c2e5401f80ae 0x50c38281850302 0x355c2f9806d02b2 0xb6430e82f3003e)))))) (q (q (q (q (q (w 0x1c5c3928175006a 0x7d445e86e70d32 0x18b438786f500d2 0x156409080e5115a) (w 0x15042b38605031e 0x20415485f50a52 0x2d4008810f0046 0xf5c24685ed011e)) (q (w 0xc089800b0a1e 0x14f44fb8610803f 0x4c04782cb003e 0xf5c246810f00ea) (w 0xc089800b0a1e 0x1a2009c1990022 0x120a00fc62d1566 0x151a012c5411872))) (q (q (w 0x10d4012853d01da 0x2e3a012c56f013e 0xfda018c5411872 0x48401280310a7a) (w 0xbbc18a82c3003e 0x1d408a81990026 0x143c1eb848d0046 0x4400181130016)) (q (w 0x77a008c1e10732 0x22b436f8979090e 0x15241c481150046 0x16a4090850f047e) (w 0x4e00580110006 0x7200fc14504f5 0xef4083803f02da 0x4c5fc8023003e)))) (q (q (q (w 0xf5c2468011047e 0x44c00580030a1e 0x21d42c485a68023 0x334274842310e6) (w 0xe24387871700d2 0x8c090824d0a96 0xeb41ed85430a92 0x143c00581b7084a)) (q (w 0x7e19f80028027 0x2940d2838b0029 0xc9c0ea80230352 0x123400981e10022) (w 0x2c001850f07ae 0x382008c0e30226 0x25e2009c3e708fe 0x2bfc36f82ef149a))) (q (q (w 0x103c1c4853d115a 0x4844e5824d0202 0x44005800300b6 0x2b0c0d640158046) (w 0xa012c139067a 0x185c0344031941e 0x66431686990067 0x1894018812117f2)) (q (w 0x49c077813704fa 0x143c2048025001a 0x5401180110016 0x96110835a801b) (w 0x3bc09b8625141d 0x340088003004a 0x3401280ee8063 0x9f4019400d8022))))) (q (q (q (q (w 0x2fe40cc800d004b 0x18b401886990242 0x54011800b0a1e 0x2894515827a801b) (w 0x4d40a3853d06fe 0x19a418c80e100aa 0x182c2b380ef02fa 0xc600580030c1a)) (q (w 0x4845fc81990065 0xae431686990062 0x9f403a82bd057e 0x8c00580b101de) (w 0x340008191031a 0x16ea018c0150022 0x127468f8bf919d6 0x9f415f82b90c1a))) (q (q (w 0x18b434c81c701de 0x34018800100e6 0x2c0018023002a 0x2d1c00940018022) (w 0x1b9c377863c801b 0x3409088ad0c8a 0x424005850f0046 0x35c1b7400d8002)) (q (w 0x1d7c07b401381d2 0x255c17880630b12 0x26ec2e58aff1572 0x8344e5817b049a) (w 0x1c3c38b862d0d6a 0x1024009847d00e6 0x2c2fa85290a1e 0x440008023001a)))) (q (q (q (w 0x82418940138006 0x2d405e8a0f003a 0x1bbc0908109117a 0x42403988ad0c8a) (w 0x34011801304aa 0x3ba000c0030002 0x1a640cc8021004a 0x292006c3270c5a)) (q (w 0x342f981a50716 0x7c5fc88ad0dce 0xe7428784090046 0x441fa8001064e) (w 0x692006c00b0006 0x1b9c02985f30076 0x424011801f115a 0x4193839d001a))) (q (q (w 0x194005801107ea 0x1944fc800e8003 0x600580030002 0x40dc8041009d) (w 0x33d2000c00b0006 0x62001c6e9197e 0x33b44bd8d370296 0x1a1412b8dd711ae)) (q (w 0x187409e83270eaa 0x43fd8723073a 0x7fc39583ca8017 0x66a006c043007a) (w 0x334011800b197e 0x40ff800d064e 0x74c586400b83d2 0x10c006858901aa))))))))) (q (q (q (q (q (q (q (w 0x73c09c806b0102 0x2fbc12b833d0562 0x43878717075e 0x2e00083cb0016) (w 0x30ac115852519e1 0x1364139400f8002 0xbdc482825310e2 0x24a40078895023a)) (q (w 0x162412b81cf0ff6 0x3e38787170002 0x46279804710b5 0x225442982f70489) (w 0x16244e1800f0022 0x95c01681cf0086 0x2c193813d0006 0x1bd438b86850d2e))) (q (q (w 0xe000870f0eaa 0x223a005c67d01e5 0x20409c400f80ee 0x68c46b82ed03d2) (w 0xcf4178806b001e 0x2fbc0168151039e 0x1c5c355825712b2 0x463aa86850e1e)) (q (w 0x8ec4628a8116a5 0x304c0ff881b1426 0x1c2400888190027 0xb52008c5f50ff6) (w 0x46a00ac28105e2 0xc9444b811702ce 0x230c34b80150033 0x1ba43aa86f50d0a)))) (q (q (q (w 0x1f94441881d1122 0xc2fa80010022 0x197c0d487b48023 0x29200ec0010346) (w 0xbcc144806b01aa 0x33d400a8dd705b6 0x56c0b081cf003a 0xc9c00080cd04ae)) (q (w 0x1a143878717027a 0x7637a86970eaa 0xe00180110546 0x1dd2008c2390df9) (w 0xb6200fc0611a3a 0x5437e8b5b061a 0x1a5c6c3884f0f9a 0x86033806f0dea))) (q (q (w 0x17fc30083c1018d 0xbdc3558731097e 0xa428d85fe804b 0x1c3c39881e705ee) (w 0x1ac2ec86f50e4a 0xbdc16c82d502ea 0xc60d186f50d2e 0xe24037840f10b5)) (q (w 0x230c01881f9134a 0x94401240318eaa 0x21ec44a85d90dfa 0x1c3c2ce80310fba) (w 0xe404140258002 0x1a9c35d860f0b1e 0x9411e8b528067 0x33d201ac0030002))))) (q (q (q (q (w 0x5941dd839703a6 0xe60d189a50a66 0x68c3aa88c300bd 0x354019403b8002) (w 0xb6c04482ab050a 0xeec0e588bd05b2 0x1f342848d8f118a 0x19c01d8855109e)) (q (w 0x16740d1806b00de 0x1a5c3aa88c30bea 0xf92019c0010dea 0xf3407d83b30142) (w 0x4e403d80050012 0x8bc50482311a0e 0x103c4f385b30702 0x2cd413785b1081a))) (q (q (w 0x7c42987750d52 0x4019806f00c2 0x2d4a002c003006a 0x1d54461881b04c6) (w 0x4002801f9032 0xec14a40058006 0x524000813d00de 0x18da001c0050006)) (q (w 0xeec06440058016 0x1bc06482248017 0x146c0f981730aa2 0x1d544618d8f0776) (w 0xf2c01ac1a3118a 0x12006c043001a 0x73c108803500ce 0x236401682f31bae)))) (q (q (q (w 0x1c5c355825712b2 0x68c3aa86850e1e 0x1f944418018800b 0x68c00685f5000a) (w 0x1d5446186850552 0x236417b800e801b 0x1f74448825712b2 0x1c3c38b86ab001a)) (q (w 0x2064009881c801b 0x43aa870d001a 0x68c4a4400d8006 0x4e02e8120801f) (w 0x4a00cc0c3088d 0x2b41848057127e 0xcf41a88797030a 0xbbc17a82f30f6a))) (q (q (w 0xe2457f874f0b96 0x1844298775081e 0x1b7c154800100de 0x4e43d87dd115a) (w 0x2da411c80190611 0xc15480250026 0x437a8697001a 0x3ca009c87b0fba)) (q (w 0x1c1401c8509042e 0x5040ac867f0d92 0x167400c806b00de 0xdc0b985f50346) (w 0x230c38786ab001e 0x4c37a86970eaa 0x9600680250002 0x93c5df8a150a65)))))) (q (q (q (q (q (w 0x64035806704a2 0x1a5c3aa88c30552 0x9412681a30dea 0x4009800d0006) (w 0x36000800d003e 0x16fc5c989c70529 0xc9c0aa80cd0292 0x4f401188ad0dbe)) (q (w 0xd8c67a4013801a 0x74221829c803f 0x12c448815b1a06 0x10a012c00d0026) (w 0x1ac00e82f301aa 0x1a5c1548cf50032 0x68c00183270dea 0x3409e8025001e))) (q (q (w 0x4c3878717039e 0x3400982a30002 0x4f400f83268007 0x68c00186f50d2e) (w 0x4006813d004a 0x1dc4014877c8007 0xbb2006c0610ebe 0x3e0a882f105a6)) (q (w 0xc944d2800b0a65 0x68c3aa88c30fca 0x1dd429287968017 0x4030806f10a6) (w 0x4e08488bd017a 0x400980330061 0x5400240198006 0x4c0d180190016)))) (q (q (q (w 0x42403788bd00ce 0x437a86970006 0xf3c52285368007 0x20740ff8a130476) (w 0x1fec38486f50dee 0x97440d88191826 0x304c40c806f101e 0x437a86f70006)) (q (w 0x236400789588007 0x24e44278857189e 0x22f437780c30242 0x1c3c355806f00d6) (w 0x18b4343802d11aa 0x2e2d481da800b 0x3e38181810309 0x1bc42d80110041))) (q (q (w 0x4e11c82d88023 0x109c49f8d7716fd 0x73c00786bd0612 0x1b7c3438717005a) (w 0x18b438782f305e2 0x95c5f78959115a 0x4a007c72b00d6 0x266431686550d32)) (q (w 0x565a980008027 0x36443e68d85002d 0x4001852900de 0x5c1dc8010802f) (w 0x46000850f0006 0x3e00083ff001d 0xf7c0158b410d8d 0xbfc2118278802f))))) (q (q (q (q (w 0x3c00b8b4110ea 0x2c0028121029e 0x4429480010a1e 0x180c00640058006) (w 0x271c009816d0ede 0xee403580610046 0xe8409080cd000a 0x400180110a1e)) (q (w 0x1e92005c015000b 0x18b435a83011596 0x3e0028001103a 0x158c27d84990c79) (w 0x48400788ad0dce 0x14103800b0b5a 0x1bc00040038006 0xc3c0da804e800b))) (q (q (w 0x3e06780008017 0x2fbc4ac871700ed 0x1f3462788550e1e 0x17d4000852900de) (w 0x1bc00785f28023 0x8c10a88ad0dce 0x3422007c0010022 0x2ae43e78981033e)) (q (w 0x4ac0b68aab0bb2 0xbbc182833d0f1a 0x1845f789590ed6 0xc037885b10aa) (w 0x30b2008c00f0002 0x1bc429885b1b0a 0x3c008870f0e2e 0x3e0008d910002)))) (q (q (q (w 0xfc41ca8b79078d 0x158400587f70952 0x400780030a1e 0xeec67b83968017) (w 0x8e44628c6102ca 0x1bdc128850900d6 0x1c0450f40118dea 0xbbc142866d009e)) (q (w 0x172c57f8351069e 0x4e37a86f70bea 0x58c0b2810d0639 0x11ac2f9806b0472) (w 0x6a412880110f56 0x1b9c37b876b0026 0x1bd403085090c8a 0x213c3e68855115a))) (q (q (w 0x17d4005800510a6 0x3c2ce80030002 0x22c04489928017 0x1c9445e806b0052) (w 0x21c2e3400f8dea 0x1ac0144015810a 0x213c000800f002a 0x2c42d85d90f9a)) (q (w 0x187c50e4005800a 0x8d402786a705de 0x19b438081650332 0x1bd437b85f50bc2) (w 0x2e0098251049e 0x146c28e8b0d1105 0x660628602802f 0x1dc4ab81a90eed))))))) (q (q (q (q (q (w 0x17d45f7895904ae 0x76000870f0e2e 0x108c0d48acf0f71 0x743bc886710ea) (w 0xb403085a90046 0x1a1c45686e70002 0x144fc85290c5a 0x7040c685cc803b)) (q (w 0x45f782ef009e 0xe342c686b8803f 0x4447288c50d4e 0x4c0058239046e) (w 0x7c44b8891064a 0xb400b806700d6 0x9c2fa83ff0002 0x1c3c38b862d0d0e))) (q (q (w 0x14d42c382288017 0x93411c82370b66 0xf3c02782ef15fe 0x10342a583610712) (w 0x7400589e7081e 0x1bd43fd86f70e12 0xc00280270002 0x3c00a80288017)) (q (w 0x46035886b0bb2 0x5c417388f5043d 0x40bf81e50256 0x281c56585b88027) (w 0x72406e801300a2 0x256417782b1067a 0x19c35a82cd17de 0xe2449f839f00d6)))) (q (q (q (w 0x4445686df081e 0x1c94011861d00c2 0x1a1c0168b3f0dea 0x428781db0c5a) (w 0x4c014889e8027 0x442078389127e 0xb403580230c3a 0x1bd436f86870e4a)) (q (w 0x143c0ed88ad0c5a 0x2c00180050002 0x134292802e8027 0x54301401782d6) (w 0x343be876f0b9e 0x350c56585b9002e 0x1ad45f7806b05de 0x42f780610306))) (q (q (w 0x17aa00ac62d0046 0x22f405a855304fa 0x1de436380171aae 0x60c03085ef002a) (w 0x8c00086f50e4a 0xe140c5815c802b 0x40f28d430aa6 0x149403e8466802f)) (q (w 0x24000816b009a 0x643b7400981ae 0x5a006c06b001a 0x2b2c2dc800d0012) (w 0x256400882ef067a 0xb403086b517de 0x1bd439280150c3a 0x431686870046))))) (q (q (q (w 0x21d4192849a8013 0x54004889f10ce 0x1400580130046 0xc00280070006) (w 0x31406580288007 0x13f45564007801e 0x1df456787bd0ac6 0x21ac43c80610846)) (q (w 0x2645686e70002 0x3732003c0070021 0x1a006c17502ee 0x1bd4392800d0c3a) (w 0x449c80230012 0x1e00280030016 0x2c003823d0005 0x6c0004003800a))) (w 0x12400140018006 0x650002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h15 h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h104 h112 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4028,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1057,(R u7 Z1965 7),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z406,(R Z4144 u117 117),Z406,Z406⟩,Z1239,(R (R Z2219 u111 111) u123 123),Z3524⟩,⟨Z613,(R u32 Z1411 32),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3794⟩,⟨(R u18 Z890 18),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1107 82),Z2070,(R u62 Z3196 62)⟩,⟨⟨Z460,Z4165,Z460,Z460⟩,Z1282,Z2257,Z3593⟩,⟨Z643,Z1447,(R u98 (R u82 Z2577 82) 98),Z3833⟩,⟨Z934,Z1779,Z2875,Z3941⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4091,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1176 u71 71) u95 95),(R Z2111 u97 97),Z3333⟩,⟨Z522,(R u82 Z1325 82),(R Z2299 u61 61),Z3641⟩,⟨Z719,(R u32 Z1502 32),(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨Z966,(R u34 Z1813 34),Z2932,Z3982⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z4117,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,(R u32 Z1202 32),(R u98 Z2154 98),Z3458⟩,⟨(R Z559 u79 79),Z1375,(R u112 Z2359 112),Z3724⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 Z1620 32),Z2678,Z3899⟩,⟨(R u82 Z1009 82),(R (R Z1899 u97 97) u117 117),(R u62 Z2972 62),(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1074 u117 117),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4148,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1251,Z2226,Z3545⟩,⟨Z618,Z1423,Z2499,Z3803⟩,⟨(R u82 Z903 82),Z1746,(R u62 Z2755 62),Z3924⟩⟩,⟨⟨⟨Z172,Z4055,Z172,Z172⟩,(R u82 Z1114 82),Z2083,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z489,Z1288,(R u112 Z2262 112),Z3613⟩,⟨Z653,(R (R Z1469 u31 31) u61 61),Z2594,Z3841⟩,⟨Z938,Z1790,(R (R Z2883 u55 55) u64 64),Z3947⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4099,(R Z244 u71 71),(R Z244 u71 71)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2116 u97 97),Z3341⟩,⟨(R u15 Z529 15),(R u82 Z1334 82),Z2307,Z3651⟩,⟨(R u15 Z725 15),(R u62 Z1507 62),(R (R Z2646 u119 119) u123 123),Z3877⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z4121,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,Z1214,(R u98 Z2163 98),Z3465⟩,⟨Z565,(R (R Z1390 u95 95) u123 123),(R u112 Z2370 112),Z3741⟩,⟨(R u112 Z816 112),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2682,Z3904⟩,⟨Z1023,(R u34 Z1910 34),Z2994,Z4011⟩⟩⟩,⟨⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R u18 Z1081 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1260,Z2233,Z3560⟩,⟨(R u15 Z622 15),Z1430,(R (R Z2537 u97 97) u117 117),Z3813⟩,⟨(R u82 Z910 82),Z1764,(R u62 Z2767 62),Z3930⟩⟩,⟨⟨⟨Z194,(R Z4060 u117 117),Z194,Z194⟩,(R u82 Z1121 82),Z2091,Z3318⟩,⟨(R Z509 u66 66),(R u18 Z1299 18),(R u112 Z2268 112),Z3617⟩,⟨(R Z666 u79 79),(R u125 Z1480 125),(R (R Z2615 u55 55) u59 59),Z3858⟩,⟨Z950,(R Z1795 u97 97),(R (R Z2907 u119 119) u128 128),Z3953⟩⟩,⟨⟨⟨Z277,Z4107,Z277,Z277⟩,(R u32 Z1187 32),(R u34 Z2128 34),Z3424⟩,⟨Z536,Z1344,(R u125 Z2319 125),Z3691⟩,⟨(R u15 Z737 15),(R u62 (R u32 Z1515 32) 62),Z2654,Z3882⟩,⟨(R u18 Z983 18),Z1860,(R u125 Z2955 125),Z3995⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4127,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1227,(R Z2193 u59 59),Z3491⟩,⟨Z590,(R u32 Z1395 32),(R u63 (R u15 Z2398 15) 63),Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),Z2694,Z3910⟩,⟨Z1038,(R u34 Z1924 34),(R Z3016 u126 126),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4044,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1089 18),(R Z2033 u48 48),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z447 65),(R Z4159 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,Z2253,Z3579⟩,⟨(R u15 Z631 15),(R Z1442 u96 96),(R u34 (R u18 Z2551 18) 34),Z3827⟩,⟨Z917,Z1769,(R (R Z2801 u117 117) u126 126),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4079,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1135 7),Z2102,Z3324⟩,⟨Z516,(R u82 Z1316 82),Z2277,Z3632⟩,⟨Z694,(R u125 Z1493 125),Z2623,Z3862⟩,⟨Z961,(R u34 Z1801 34),Z2912,Z3957⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4111,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1196 32),(R u98 Z2145 98),Z3445⟩,⟨Z547,(R (R Z1366 u31 31) u59 59),(R u62 Z2337 62),Z3716⟩,⟨(R u15 Z779 15),(R (R Z1548 u96 96) u126 126),Z2665,Z3886⟩,⟨(R u82 Z999 82),Z1874,(R u62 Z2966 62),Z4002⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),Z4131,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,(R Z1233 u96 96),Z2200,Z3498⟩,⟨Z607,Z1403,(R u112 Z2474 112),Z3789⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),Z2706,Z3914⟩,⟨Z1046,(R u98 Z1948 98),Z3086,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4029 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z1969,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4145,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1242,(R (R Z2221 u111 111) u123 123),Z3536⟩,⟨Z614,(R u32 Z1412 32),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3799⟩,⟨(R u18 Z891 18),(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1108 82),Z2076,(R u62 Z3197 62)⟩,⟨(R Z483 u2 2),Z1283,Z2258,Z3594⟩,⟨Z650,Z1452,(R u98 (R u82 Z2583 82) 98),Z3835⟩,⟨Z935,Z1780,Z2878,Z3943⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4093 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2112 u97 97),Z3335⟩,⟨(R u15 Z524 15),(R u82 Z1328 82),(R Z2300 u61 61),Z3642⟩,⟨Z720,(R u32 Z1503 32),(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨Z967,(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),Z4118,(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,Z1205,(R u98 Z2157 98),Z3460⟩,⟨(R Z560 u79 79),Z1381,Z2362,Z3733⟩,⟨(R u32 Z789 32),(R u32 Z1623 32),Z2679,Z3900⟩,⟨(R u82 Z1010 82),(R (R Z1901 u97 97) u117 117),(R u62 Z2977 62),(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4034,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1075 u117 117),(R (R (R Z2006 u71 71) u104 104) u111 111),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4149,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1254,Z2227,Z3546⟩,⟨(R u15 Z619 15),Z1424,Z2511,Z3805⟩,⟨(R u82 Z906 82),Z1751,Z2756,Z3926⟩⟩,⟨⟨⟨Z185,Z4057,Z185,Z185⟩,(R u82 Z1115 82),Z2086,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z491,(R u18 Z1290 18),Z2265,Z3614⟩,⟨Z654,(R (R Z1470 u31 31) u61 61),Z2597,Z3848⟩,⟨Z940,Z1791,(R (R Z2884 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4103,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2119 34),Z3375⟩,⟨(R u15 Z530 15),Z1337,(R u125 Z2308 125),Z3665⟩,⟨(R u15 (R u7 Z726 7) 15),(R u62 Z1509 62),Z2647,Z3879⟩,⟨(R u18 Z974 18),(R u98 Z1840 98),(R u125 Z2944 125),Z3989⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),Z4122,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,Z1215,Z2170,Z3467⟩,⟨Z572,(R (R Z1392 u95 95) u123 123),(R Z2380 u126 126),Z3756⟩,⟨(R u112 Z818 112),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2690,Z3906⟩,⟨Z1025,(R u34 Z1916 34),Z2995,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4040,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u18 Z1082 18),Z2014,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1262,Z2243,Z3561⟩,⟨Z625,Z1436,(R Z2538 u97 97),Z3814⟩,⟨(R u82 Z912 82),Z1765,(R u62 Z2768 62),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4061,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1129,Z2093,Z3319⟩,⟨(R Z510 u66 66),(R u18 Z1303 18),Z2269,Z3618⟩,⟨(R Z667 u79 79),(R u125 Z1482 125),(R (R Z2616 u55 55) u59 59),Z3859⟩,⟨Z951,(R Z1796 u97 97),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3954⟩⟩,⟨⟨⟨Z281,Z4108,Z281,Z281⟩,Z1189,(R u34 Z2132 34),Z3432⟩,⟨Z541,Z1349,(R Z2324 u111 111),Z3697⟩,⟨(R (R u15 Z747 15) u31 31),(R u62 (R u32 Z1516 32) 62),Z2655,Z3883⟩,⟨(R u18 Z985 18),Z1866,(R u125 Z2957 125),Z3996⟩⟩,⟨⟨⟨Z353,(R Z4128 u117 117),Z353,Z353⟩,(R Z1229 u96 96),(R Z2195 u59 59),Z3493⟩,⟨Z597,(R u32 Z1399 32),(R u63 Z2399 63),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),Z2696,Z3911⟩,⟨Z1039,(R u98 Z1936 98),(R Z3017 u126 126),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4045 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),Z2064,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨(R u65 Z450 65),(R Z4160 u117 117),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,(R u112 Z2254 112),Z3582⟩,⟨(R u15 Z632 15),(R Z1443 u96 96),(R u34 (R u18 Z2557 18) 34),Z3828⟩,⟨Z922,Z1770,(R (R Z2804 u117 117) u126 126),Z3936⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4081,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u7 Z1141 7),Z2103,Z3325⟩,⟨(R u15 Z517 15),(R u82 Z1319 82),Z2285,Z3633⟩,⟨Z695,(R Z1494 u95 95),Z2624,Z3864⟩,⟨Z962,(R u34 Z1802 34),Z2920,Z3958⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4112,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1197 32),(R u98 Z2148 98),Z3447⟩,⟨Z548,(R (R Z1367 u31 31) u59 59),(R u62 Z2339 62),Z3718⟩,⟨(R u32 (R u15 Z780 15) 32),(R (R Z1552 u96 96) u126 126),Z2670,Z3895⟩,⟨(R u82 Z1000 82),Z1880,Z2968,Z4004⟩⟩,⟨⟨⟨(R (R Z402 u71 71) u104 104),Z4141,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,(R Z1234 u96 96),Z2205,Z3505⟩,⟨Z609,Z1404,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3791⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),Z2710,Z3915⟩,⟨Z1048,(R u98 Z1949 98),Z3087,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1071 u117 117),(R u7 Z1971 7),Z3111⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1247,(R (R Z2222 u111 111) u123 123),Z3540⟩,⟨Z615,(R u32 Z1413 32),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4053,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),Z2077,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z486,Z1285,Z2259,Z3595⟩,⟨Z651,Z1453,(R u98 (R u82 Z2586 82) 98),Z3837⟩,⟨Z936,Z1781,(R (R Z2880 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4095,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1178 u71 71) u119 119),(R Z2114 u97 97),Z3337⟩,⟨(R u15 Z525 15),(R u82 Z1329 82),(R Z2301 u61 61),Z3644⟩,⟨Z721,(R u62 (R u32 Z1504 32) 62),(R Z2644 u123 123),Z3875⟩,⟨Z970,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4119 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1211,(R u98 Z2160 98),Z3462⟩,⟨(R Z561 u79 79),(R Z1388 u95 95),Z2364,Z3735⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2680,Z3901⟩,⟨(R u82 Z1011 82),(R (R Z1903 u97 97) u117 117),(R u62 Z2978 62),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R (R (R (R Z2008 u71 71) u104 104) u111 111) u119 119),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4150,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1256,Z2231,Z3553⟩,⟨(R u15 Z620 15),Z1428,Z2512,Z3806⟩,⟨(R u82 Z907 82),Z1754,(R u62 Z2761 62),Z3928⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4058,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1119 82),Z2088,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z497,(R u18 Z1293 18),(R u112 Z2266 112),Z3615⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),Z2604,Z3849⟩,⟨Z941,Z1792,Z2898,Z3950⟩⟩,⟨⟨⟨Z275,Z4104,Z275,Z275⟩,Z1182,(R u34 Z2122 34),Z3385⟩,⟨(R u15 Z531 15),Z1341,Z2309,Z3684⟩,⟨(R u15 (R u7 Z729 7) 15),(R u62 Z1510 62),Z2652,Z3880⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),(R u125 Z2945 125),Z3993⟩⟩,⟨⟨⟨(R u15 (R u7 Z318 7) 15),Z4125,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,Z1218,Z2172,Z3488⟩,⟨Z575,(R (R Z1393 u95 95) u123 123),(R u63 Z2394 63),Z3763⟩,⟨(R u112 Z821 112),(R u34 (R u1 Z1663 1) 34),Z2691,Z3907⟩,⟨Z1027,(R u34 Z1917 34),Z3007,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4042,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1083 18),Z2017,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1264,(R u112 Z2250 112),Z3572⟩,⟨Z628,Z1440,(R (R Z2539 u97 97) u117 117),Z3823⟩,⟨(R u82 Z914 82),Z1766,Z2776,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4062,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1130,Z2094,Z3321⟩,⟨Z512,(R u18 Z1305 18),Z2273,Z3619⟩,⟨(R Z668 u79 79),(R u125 Z1491 125),(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨Z952,Z1799,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨Z282,(R Z4109 u117 117),Z282,Z282⟩,(R u32 Z1190 32),(R u34 Z2134 34),Z3437⟩,⟨Z542,(R (R Z1363 u31 31) u59 59),Z2329,Z3703⟩,⟨Z777,Z1532,Z2656,Z3884⟩,⟨(R u82 Z997 82),Z1867,(R Z2962 u123 123),Z3997⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4129,(R u7 Z356 7),(R u7 Z356 7)⟩,(R Z1230 u96 96),(R Z2196 u59 59),Z3495⟩,⟨Z598,(R u32 Z1400 32),(R u63 (R u15 Z2401 15) 63),Z3784⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1714 34),Z2697,Z3912⟩,⟨Z1043,(R u98 Z1937 98),Z3071,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1095 18),Z2065,(R u62 Z3194 62)⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,(R u112 Z2255 112),Z3589⟩,⟨(R u15 Z633 15),(R Z1445 u96 96),(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z924,Z1777,Z2859,Z3937⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4083,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1151 u31 31) u55 55),Z2106,Z3327⟩,⟨(R u15 Z518 15),(R u82 Z1322 82),Z2294,Z3635⟩,⟨Z715,Z1500,Z2630,Z3866⟩,⟨Z963,(R u34 Z1810 34),Z2921,Z3959⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z4114,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,(R u32 Z1199 32),(R u98 Z2151 98),Z3451⟩,⟨Z554,Z1369,(R u112 Z2356 112),Z3719⟩,⟨(R u15 Z782 15),(R u32 Z1617 32),Z2671,Z3896⟩,⟨(R u82 Z1007 82),Z1882,Z2969,Z4005⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),Z4142,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,Z1235,Z2211,Z3517⟩,⟨Z610,(R u32 Z1406 32),(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3792⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),Z2719,Z3916⟩,⟨Z1051,(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1072 u117 117),(R Z1979 u55 55),Z3117⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1248,Z2223,Z3543⟩,⟨Z616,Z1418,Z2488,Z3801⟩,⟨(R u82 Z901 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1113 82),Z2080,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z488,Z1286,(R u112 Z2261 112),Z3596⟩,⟨Z652,Z1455,(R u98 (R u82 Z2587 82) 98),Z3840⟩,⟨Z937,Z1789,(R (R Z2881 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4097,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2115 u97 97),Z3339⟩,⟨Z528,(R u82 Z1332 82),(R Z2302 u61 61),Z3649⟩,⟨Z722,Z1506,(R (R Z2645 u119 119) u123 123),Z3876⟩,⟨(R u18 Z971 18),(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4120,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1212,(R u98 Z2161 98),Z3463⟩,⟨(R Z563 u79 79),(R (R Z1389 u95 95) u123 123),(R u112 Z2368 112),Z3739⟩,⟨Z814,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2681,Z3902⟩,⟨(R u82 Z1012 82),Z1905,Z2989,Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4038,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1077 18),(R (R (R (R Z2009 u71 71) u104 104) u111 111) u119 119),(R Z3121 u123 123)⟩,⟨⟨(R u65 Z434 65),(R Z4153 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1259,Z2232,Z3559⟩,⟨(R u15 Z621 15),Z1429,Z2513,Z3809⟩,⟨(R u82 Z909 82),Z1763,(R u62 Z2762 62),Z3929⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4059,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),Z2089,Z3317⟩,⟨(R Z507 u66 66),(R u18 Z1297 18),(R u112 Z2267 112),Z3616⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),Z2610,Z3854⟩,⟨Z948,(R Z1794 u97 97),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨Z276,Z4106,Z276,Z276⟩,(R u32 Z1184 32),(R u34 Z2125 34),Z3415⟩,⟨Z532,Z1343,(R u125 Z2310 125),Z3686⟩,⟨(R u15 (R u7 Z735 7) 15),(R u62 (R u32 Z1513 32) 62),Z2653,Z3881⟩,⟨(R u18 Z982 18),Z1852,Z2948,Z3994⟩⟩,⟨⟨⟨(R u15 (R u7 Z320 7) 15),Z4126,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,Z1224,(R Z2191 u59 59),Z3489⟩,⟨Z588,Z1394,(R u63 Z2396 63),Z3765⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 (R u1 Z1666 1) 34),Z2693,Z3908⟩,⟨Z1032,(R u34 Z1922 34),(R Z3012 u126 126),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4043,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1087 18),Z2021,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u65 Z446 65),(R Z4158 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1265,Z2252,Z3575⟩,⟨(R u15 Z630 15),(R Z1441 u96 96),Z2541,Z3826⟩,⟨(R u82 (R Z916 u66 66) 82),Z1768,Z2795,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4063,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1132 7),Z2096,Z3323⟩,⟨(R u15 Z513 15),(R u18 Z1308 18),Z2276,Z3620⟩,⟨Z671,(R u125 Z1492 125),(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨Z960,(R u34 Z1800 34),(R (R Z2911 u104 104) u128 128),(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z288,Z4110,Z288,Z288⟩,(R u32 Z1191 32),(R u34 Z2137 34),Z3439⟩,⟨Z546,(R (R Z1364 u31 31) u59 59),(R u62 Z2335 62),Z3706⟩,⟨(R u15 Z778 15),Z1534,Z2664,Z3885⟩,⟨(R u82 Z998 82),Z1872,Z2965,Z3998⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4130,(R u7 Z362 7),(R u7 Z362 7)⟩,(R Z1232 u96 96),Z2198,Z3496⟩,⟨Z604,(R u32 Z1401 32),(R u63 (R u15 Z2402 15) 63),Z3787⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1719 34),Z2699,(R Z3913 u117 117)⟩,⟨Z1044,(R u98 Z1938 98),Z3085,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),Z2067,(R u62 Z3195 62)⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,Z1277,(R u112 Z2256 112),Z3591⟩,⟨(R u15 Z634 15),(R Z1446 u96 96),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨Z926,Z1778,Z2872,Z3938⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4088,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1156,Z2109,Z3328⟩,⟨(R u15 Z519 15),(R u82 Z1323 82),(R Z2297 u61 61),Z3639⟩,⟨Z718,(R u32 Z1501 32),Z2636,Z3868⟩,⟨Z964,(R u34 Z1811 34),Z2922,Z3981⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z4116,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,(R u32 Z1200 32),(R u98 Z2152 98),Z3452⟩,⟨Z558,Z1370,(R u112 Z2357 112),Z3722⟩,⟨(R u32 (R u15 Z783 15) 32),(R u32 Z1618 32),Z2673,Z3898⟩,⟨(R u82 Z1008 82),Z1893,(R u62 Z2971 62),Z4006⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),(R Z4143 u117 117),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,Z1236,(R (R Z2217 u111 111) u123 123),Z3521⟩,⟨Z612,(R u32 Z1407 32),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3793⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨Z1052,Z1958,(R (R Z3093 u59 59) u64 64),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
